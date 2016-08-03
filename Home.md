Potential recursive implementation

    let rec getFieldName = function
    | Patterns.FieldGet (_,field) -> field.Name
    | pattern -> failwith <| sprintf "Expected FieldGet, got %A" pattern

    type RecursiveFunc<'a,'result> (makeRecursiveFunction:(Expression->InvocationExpression)->Func<'a,'result>) as this =
        inherit FSharpFunc<'a,'result>()

        let rec _recursiveFunction =
            let ``function`` =
                Expression.Field(
                    Expression.Constant(
                        this,
                        typeof<RecursiveFunc<'a,'result>>),
                    getFieldName <@ _recursiveFunction @>)

            makeRecursiveFunction (fun a -> Expression.Invoke(``function``,a));

        override __.Invoke a = _recursiveFunction.Invoke a

    type RecursiveFunc<'a,'b,'result> (makeRecursiveFunction:(Expression->Expression->InvocationExpression)->Func<'a,'b,'result>) as this =
        inherit OptimizedClosures.FSharpFunc<'a,'b,'result>()

        let rec _recursiveFunction =
            let ``function`` =
                Expression.Field(
                    Expression.Constant(
                        this,
                        typeof<RecursiveFunc<'a,'b,'result>>),
                    getFieldName <@ _recursiveFunction @>)

            makeRecursiveFunction (fun a b -> Expression.Invoke(``function``,a,b));

        override __.Invoke (a,b) = _recursiveFunction.Invoke (a,b)
        override __.Invoke a = fun b -> _recursiveFunction.Invoke (a,b)

    type RecursiveFunc<'a,'b,'c,'result> (makeRecursiveFunction:(Expression->Expression->Expression->InvocationExpression)->Func<'a,'b,'c,'result>) as this =
        inherit OptimizedClosures.FSharpFunc<'a,'b,'c,'result>()

        let rec _recursiveFunction =
            let ``function`` =
                Expression.Field(
                    Expression.Constant(
                        this,
                        typeof<RecursiveFunc<'a,'b,'c,'result>>),
                    getFieldName <@ _recursiveFunction @>)

            makeRecursiveFunction (fun a b c -> Expression.Invoke(``function``,a,b,c));

        override __.Invoke (a,b,c) = _recursiveFunction.Invoke (a,b,c)
        override __.Invoke a = fun b c -> _recursiveFunction.Invoke (a,b,c)

    type RecursiveFunc<'a,'b,'c,'d,'result> (makeRecursiveFunction:(Expression->Expression->Expression->Expression->InvocationExpression)->Func<'a,'b,'c,'d,'result>) as this =
        inherit OptimizedClosures.FSharpFunc<'a,'b,'c,'d,'result>()

        let rec _recursiveFunction =
            let ``function`` =
                Expression.Field(
                    Expression.Constant(
                        this,
                        typeof<RecursiveFunc<'a,'b,'c,'d,'result>>),
                    getFieldName <@ _recursiveFunction @>)

            makeRecursiveFunction (fun a b c d -> Expression.Invoke(``function``,a,b,c,d));

        override __.Invoke (a,b,c,d) = _recursiveFunction.Invoke (a,b,c,d)
        override __.Invoke a = fun b c d -> _recursiveFunction.Invoke (a,b,c,d)

    type RecursiveFunc<'a,'b,'c,'d,'e,'result> (makeRecursiveFunction:(Expression->Expression->Expression->Expression->Expression->InvocationExpression)->Func<'a,'b,'c,'d,'e,'result>) as this =
        inherit OptimizedClosures.FSharpFunc<'a,'b,'c,'d,'e,'result>()

        let rec _recursiveFunction =
            let ``function`` =
                Expression.Field(
                    Expression.Constant(
                        this,
                        typeof<RecursiveFunc<'a,'b,'c,'d,'e,'result>>),
                    getFieldName <@ _recursiveFunction @>)

            makeRecursiveFunction (fun a b c d e -> Expression.Invoke(``function``,a,b,c,d,e));

        override __.Invoke (a,b,c,d,e) = _recursiveFunction.Invoke (a,b,c,d,e)
        override __.Invoke a = fun b c d e -> _recursiveFunction.Invoke (a,b,c,d,e)

Custom Operators

    module ``Custom Enumerables`` =
        let CurrentIsState preStartState (moveNext:Func<_,_>) =
            let getEnumerator () =
                let current = ref preStartState
                { new IEnumerator<'a> with
                    member __.Dispose() =  ()
                    member __.Current : 'a = !current
                    member __.Current : obj = upcast (!current)
                    member __.MoveNext()  = 
                        match moveNext.Invoke (!current) with
                        | None -> false
                        | Some next -> current := next; true
                    member __.Reset() = current := preStartState }

            { new IEnumerable<'a> with
                member __.GetEnumerator() = getEnumerator ()
                member __.GetEnumerator(): Collections.IEnumerator = upcast (getEnumerator ()) }

    let inline IsType<'a,'b> = typeof<'a> = typeof<'b>

    [<Sealed>]
    type ``Custom Operators``<'a> private () =
        static let one =
            if   IsType<'a, sbyte>   then Expression.Constant 1y
            elif IsType<'a, byte>    then Expression.Constant 1uy
            elif IsType<'a, int16>   then Expression.Constant 1s
            elif IsType<'a, uint16>  then Expression.Constant 1us
            elif IsType<'a, int32>   then Expression.Constant 1
            elif IsType<'a, uint32>  then Expression.Constant 1ul
            elif IsType<'a, int64>   then Expression.Constant 1L
            elif IsType<'a, uint64>  then Expression.Constant 1UL
            elif IsType<'a, float32> then Expression.Constant 1.f
            elif IsType<'a, float>   then Expression.Constant 1.
            elif IsType<'a, bigint>  then Expression.Constant 1I
            elif IsType<'a, decimal> then Expression.Constant 1M
            else failwith <| sprintf "Don't support type %A" typeof<'a>

        static let optionType = typeof<option<'a>>
        static let optionConstructor = optionType.GetConstructor [| typeof<'a> |]

        static let subtractOne =
            let n = Expression.Parameter (typeof<'a>, "n")
            let subtractOne = Expression.Lambda<Func<'a,'a>>( Expression.Subtract(n, one), n)
            subtractOne.Compile()
        
        static let boundedIncrement =
            let upper = Expression.Parameter (typeof<'a>, "upper")
            let n     = Expression.Parameter (typeof<'a>, "n")

            let next = Expression.Variable (typeof<'a>)
            let innerIncrement =
                Expression.Lambda(
                    Expression.Block(
                        [next],
                        [   Expression.Assign (next, Expression.Add(n, one)) :> Expression
                            Expression.Condition (
                                Expression.LessThanOrEqual (next, upper),
                                Expression.New (optionConstructor, next),
                                Expression.Property (null, optionType, "None")) :> Expression ]),
                    n)

            let outerBounding =
                Expression.Lambda<Func<'a, Func<'a, option<'a>>>> (innerIncrement, upper)

            outerBounding.Compile ()

        static member (..) lower upper =
            let preStartState = subtractOne.Invoke lower
            let moveNext = boundedIncrement.Invoke upper
            ``Custom Enumerables``.CurrentIsState preStartState moveNext

Potential Native Helpers

    type IFunc<'a> = abstract InterfaceInvoke : unit->'a
    type IFunc<'a,'b> = abstract InterfaceInvoke : 'a->'b
    type IFunc<'a,'b,'c> = abstract InterfaceInvoke : 'a->'b->'c
    type IFunc<'a,'b,'c,'d> = abstract InterfaceInvoke : 'a->'b->'c->'d
    type IFunc<'a,'b,'c,'d,'e> = abstract InterfaceInvoke : 'a->'b->'c->'d->'e
    type IFunc<'a,'b,'c,'d,'e,'f> = abstract InterfaceInvoke : 'a->'b->'c->'d->'e->'f
    type IFunc<'a,'b,'c,'d,'e,'f,'g> = abstract InterfaceInvoke : 'a->'b->'c->'d->'e->'f->'g
    type IFunc<'a,'b,'c,'d,'e,'f,'g,'h> = abstract InterfaceInvoke : 'a->'b->'c->'d->'e->'f->'g->'h
    type IFunc<'a,'b,'c,'d,'e,'f,'g,'h,'i> = abstract InterfaceInvoke : 'a->'b->'c->'d->'e->'f->'g->'h->'i
    type IFunc<'a,'b,'c,'d,'e,'f,'g,'h,'i,'j> = abstract InterfaceInvoke : 'a->'b->'c->'d->'e->'f->'g->'h->'i->'j
    type IFunc<'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k> = abstract InterfaceInvoke : 'a->'b->'c->'d->'e->'f->'g->'h->'i->'j->'k
    type IFunc<'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l> = abstract InterfaceInvoke : 'a->'b->'c->'d->'e->'f->'g->'h->'i->'j->'k->'l
    type IFunc<'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m> = abstract InterfaceInvoke : 'a->'b->'c->'d->'e->'f->'g->'h->'i->'j->'k->'l->'m
    type IFunc<'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m,'n> = abstract InterfaceInvoke : 'a->'b->'c->'d->'e->'f->'g->'h->'i->'j->'k->'l->'m->'n
    type IFunc<'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m,'n,'o> = abstract InterfaceInvoke : 'a->'b->'c->'d->'e->'f->'g->'h->'i->'j->'k->'l->'m->'n->'o
    type IFunc<'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m,'n,'o,'p> = abstract InterfaceInvoke : 'a->'b->'c->'d->'e->'f->'g->'h->'i->'j->'k->'l->'m->'n->'o->'p
    type IFunc<'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m,'n,'o,'p,'q> = abstract InterfaceInvoke : 'a->'b->'c->'d->'e->'f->'g->'h->'i->'j->'k->'l->'m->'n->'o->'p->'q
    type IFunc<'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m,'n,'o,'p,'q,'r> = abstract InterfaceInvoke : 'a->'b->'c->'d->'e->'f->'g->'h->'i->'j->'k->'l->'m->'n->'o->'p->'q->'r
    type IFunc<'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m,'n,'o,'p,'q,'r,'s> = abstract InterfaceInvoke : 'a->'b->'c->'d->'e->'f->'g->'h->'i->'j->'k->'l->'m->'n->'o->'p->'q->'r->'s
    type IFunc<'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m,'n,'o,'p,'q,'r,'s,'t> = abstract InterfaceInvoke : 'a->'b->'c->'d->'e->'f->'g->'h->'i->'j->'k->'l->'m->'n->'o->'p->'q->'r->'s->'t
    type IFunc<'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m,'n,'o,'p,'q,'r,'s,'t,'u> = abstract InterfaceInvoke : 'a->'b->'c->'d->'e->'f->'g->'h->'i->'j->'k->'l->'m->'n->'o->'p->'q->'r->'s->'t->'u
            
    type FuncFSharp<'state,'a> (func:Func<'state,'a>) =
        inherit FSharpFunc<unit, 'a>()
        [<Core.DefaultValue false>] val mutable State : 'state
        member __.Function = func
        override this.Invoke _ = func.Invoke this.State
        interface IFunc<'a> with member this.InterfaceInvoke () = func.Invoke this.State

    type FuncFSharp<'state,'a,'b> (func:Func<'state,'a,'b>) =
        inherit FSharpFunc<'a,'b>()
        [<Core.DefaultValue false>] val mutable State : 'state
        member __.Function = func
        override this.Invoke a = func.Invoke (this.State,a)
        interface IFunc<'a,'b> with member this.InterfaceInvoke a = func.Invoke (this.State,a)

    type FuncFSharp<'state,'a,'b,'c> (func:Func<'state,'a,'b,'c>) =
        inherit OptimizedClosures.FSharpFunc<'a,'b,'c>()
        [<Core.DefaultValue false>] val mutable State : 'state
        override this.Invoke (a,b) = func.Invoke (this.State,a,b)
        member __.Function = func
        override this.Invoke a = fun b -> func.Invoke (this.State,a,b)
        interface IFunc<'a,'b,'c> with member this.InterfaceInvoke a b = func.Invoke (this.State,a,b)

    type FuncFSharp<'state,'a,'b,'c,'d> (func:Func<'state,'a,'b,'c,'d>) =
        inherit OptimizedClosures.FSharpFunc<'a,'b,'c,'d>()
        [<Core.DefaultValue false>] val mutable State : 'state
        member __.Function = func
        override this.Invoke (a,b,c) = func.Invoke (this.State,a,b,c)
        override this.Invoke a = fun b c -> func.Invoke (this.State,a,b,c)
        interface IFunc<'a,'b,'c,'d> with member this.InterfaceInvoke a b c = func.Invoke (this.State,a,b,c)

    type FuncFSharp<'state,'a,'b,'c,'d,'e> (func:Func<'state,'a,'b,'c,'d,'e>) =
        inherit OptimizedClosures.FSharpFunc<'a,'b,'c,'d,'e>()
        [<Core.DefaultValue false>] val mutable State : 'state
        member __.Function = func
        override this.Invoke (a,b,c,d) = func.Invoke (this.State,a,b,c,d)
        override this.Invoke a = fun b c d -> func.Invoke (this.State,a,b,c,d)
        interface IFunc<'a,'b,'c,'d,'e> with member this.InterfaceInvoke a b c d = func.Invoke (this.State,a,b,c,d)

    type FuncFSharp<'state,'a,'b,'c,'d,'e,'f> (func:Func<'state,'a,'b,'c,'d,'e,'f>) =
        inherit OptimizedClosures.FSharpFunc<'a,'b,'c,'d,'e,'f>()
        [<Core.DefaultValue false>] val mutable State : 'state
        member __.Function = func
        override this.Invoke (a,b,c,d,e) = func.Invoke (this.State,a,b,c,d,e)
        override this.Invoke a = fun b c d e -> func.Invoke (this.State,a,b,c,d,e)
        interface IFunc<'a,'b,'c,'d,'e,'f> with member this.InterfaceInvoke a b c d e = func.Invoke (this.State,a,b,c,d,e)

    type FuncFSharp<'state,'a,'b,'c,'d,'e,'f,'g> (func:Func<'state,'a,'b,'c,'d,'e,'f,'g>) =
        inherit OptimizedClosures.FSharpFunc<'a,'b,'c,'d,'e,'f->'g>()
        [<Core.DefaultValue false>] val mutable State : 'state
        member __.Function = func
        override this.Invoke (a,b,c,d,e) = fun f -> func.Invoke (this.State,a,b,c,d,e,f)
        override this.Invoke a = fun b c d e f -> func.Invoke (this.State,a,b,c,d,e,f)
        interface IFunc<'a,'b,'c,'d,'e,'f,'g> with member this.InterfaceInvoke a b c d e f = func.Invoke (this.State,a,b,c,d,e,f)

    type FuncFSharp<'state,'a,'b,'c,'d,'e,'f,'g,'h> (func:Func<'state,'a,'b,'c,'d,'e,'f,'g,'h>) =
        inherit OptimizedClosures.FSharpFunc<'a,'b,'c,'d,'e,'f->'g->'h>()
        [<Core.DefaultValue false>] val mutable State : 'state
        member __.Function = func
        override this.Invoke (a,b,c,d,e) = fun f g -> func.Invoke (this.State,a,b,c,d,e,f,g)
        override this.Invoke a = fun b c d e f g -> func.Invoke (this.State,a,b,c,d,e,f,g)
        interface IFunc<'a,'b,'c,'d,'e,'f,'g,'h> with member this.InterfaceInvoke a b c d e f g = func.Invoke (this.State,a,b,c,d,e,f,g)

    type FuncFSharp<'state,'a,'b,'c,'d,'e,'f,'g,'h,'i> (func:Func<'state,'a,'b,'c,'d,'e,'f,'g,'h,'i>) =
        inherit OptimizedClosures.FSharpFunc<'a,'b,'c,'d,'e,'f->'g->'h->'i>()
        [<Core.DefaultValue false>] val mutable State : 'state
        member __.Function = func
        override this.Invoke (a,b,c,d,e) = fun f g h -> func.Invoke (this.State,a,b,c,d,e,f,g,h)
        override this.Invoke a = fun b c d e f g h -> func.Invoke (this.State,a,b,c,d,e,f,g,h)
        interface IFunc<'a,'b,'c,'d,'e,'f,'g,'h,'i> with member this.InterfaceInvoke a b c d e f g h = func.Invoke (this.State,a,b,c,d,e,f,g,h)

    type FuncFSharp<'state,'a,'b,'c,'d,'e,'f,'g,'h,'i,'j> (func:Func<'state,'a,'b,'c,'d,'e,'f,'g,'h,'i,'j>) =
        inherit OptimizedClosures.FSharpFunc<'a,'b,'c,'d,'e,'f->'g->'h->'i->'j>()
        [<Core.DefaultValue false>] val mutable State : 'state
        member __.Function = func
        override this.Invoke (a,b,c,d,e) = fun f g h i -> func.Invoke (this.State,a,b,c,d,e,f,g,h,i)
        override this.Invoke a = fun b c d e f g h i -> func.Invoke (this.State,a,b,c,d,e,f,g,h,i)
        interface IFunc<'a,'b,'c,'d,'e,'f,'g,'h,'i,'j> with member this.InterfaceInvoke a b c d e f g h i = func.Invoke (this.State,a,b,c,d,e,f,g,h,i)

    type FuncFSharp<'state,'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k> (func:Func<'state,'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k>) =
        inherit OptimizedClosures.FSharpFunc<'a,'b,'c,'d,'e,'f->'g->'h->'i->'j->'k>()
        [<Core.DefaultValue false>] val mutable State : 'state
        member __.Function = func
        override this.Invoke (a,b,c,d,e) = fun f g h i j -> func.Invoke (this.State,a,b,c,d,e,f,g,h,i,j)
        override this.Invoke a = fun b c d e f g h i j -> func.Invoke (this.State,a,b,c,d,e,f,g,h,i,j)
        interface IFunc<'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k> with member this.InterfaceInvoke a b c d e f g h i j = func.Invoke (this.State,a,b,c,d,e,f,g,h,i,j)

    type FuncFSharp<'state,'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l> (func:Func<'state,'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l>) =
        inherit OptimizedClosures.FSharpFunc<'a,'b,'c,'d,'e,'f->'g->'h->'i->'j->'k->'l>()
        [<Core.DefaultValue false>] val mutable State : 'state
        member __.Function = func
        override this.Invoke (a,b,c,d,e) = fun f g h i j k -> func.Invoke (this.State,a,b,c,d,e,f,g,h,i,j,k)
        override this.Invoke a = fun b c d e f g h i j k -> func.Invoke (this.State,a,b,c,d,e,f,g,h,i,j,k)
        interface IFunc<'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l> with member this.InterfaceInvoke a b c d e f g h i j k = func.Invoke (this.State,a,b,c,d,e,f,g,h,i,j,k)

    type FuncFSharp<'state,'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m> (func:Func<'state,'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m>) =
        inherit OptimizedClosures.FSharpFunc<'a,'b,'c,'d,'e,'f->'g->'h->'i->'j->'k->'l->'m>()
        [<Core.DefaultValue false>] val mutable State : 'state
        member __.Function = func
        override this.Invoke (a,b,c,d,e) = fun f g h i j k l -> func.Invoke (this.State,a,b,c,d,e,f,g,h,i,j,k,l)
        override this.Invoke a = fun b c d e f g h i j k l -> func.Invoke (this.State,a,b,c,d,e,f,g,h,i,j,k,l)
        interface IFunc<'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m> with member this.InterfaceInvoke a b c d e f g h i j k l = func.Invoke (this.State,a,b,c,d,e,f,g,h,i,j,k,l)

    type FuncFSharp<'state,'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m,'n> (func:Func<'state,'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m,'n>) =
        inherit OptimizedClosures.FSharpFunc<'a,'b,'c,'d,'e,'f->'g->'h->'i->'j->'k->'l->'m->'n>()
        [<Core.DefaultValue false>] val mutable State : 'state
        member __.Function = func
        override this.Invoke (a,b,c,d,e) = fun f g h i j k l m -> func.Invoke (this.State,a,b,c,d,e,f,g,h,i,j,k,l,m)
        override this.Invoke a = fun b c d e f g h i j k l m -> func.Invoke (this.State,a,b,c,d,e,f,g,h,i,j,k,l,m)
        interface IFunc<'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m,'n> with member this.InterfaceInvoke a b c d e f g h i j k l m = func.Invoke (this.State,a,b,c,d,e,f,g,h,i,j,k,l,m)

    type FuncFSharp<'state,'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m,'n,'o> (func:Func<'state,'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m,'n,'o>) =
        inherit OptimizedClosures.FSharpFunc<'a,'b,'c,'d,'e,'f->'g->'h->'i->'j->'k->'l->'m->'n->'o>()
        [<Core.DefaultValue false>] val mutable State : 'state
        member __.Function = func
        override this.Invoke (a,b,c,d,e) = fun f g h i j k l m n -> func.Invoke (this.State,a,b,c,d,e,f,g,h,i,j,k,l,m,n)
        override this.Invoke a = fun b c d e f g h i j k l m n -> func.Invoke (this.State,a,b,c,d,e,f,g,h,i,j,k,l,m,n)
        interface IFunc<'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m,'n,'o> with member this.InterfaceInvoke a b c d e f g h i j k l m n = func.Invoke (this.State,a,b,c,d,e,f,g,h,i,j,k,l,m,n)

    type FuncFSharp<'state,'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m,'n,'o,'p> (func:Func<'state,'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m,'n,'o,'p>) =
        inherit OptimizedClosures.FSharpFunc<'a,'b,'c,'d,'e,'f->'g->'h->'i->'j->'k->'l->'m->'n->'o->'p>()
        [<Core.DefaultValue false>] val mutable State : 'state
        member __.Function = func
        override this.Invoke (a,b,c,d,e) = fun f g h i j k l m n o -> func.Invoke (this.State,a,b,c,d,e,f,g,h,i,j,k,l,m,n,o)
        override this.Invoke a = fun b c d e f g h i j k l m n o -> func.Invoke (this.State,a,b,c,d,e,f,g,h,i,j,k,l,m,n,o)
        interface IFunc<'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m,'n,'o,'p> with member this.InterfaceInvoke a b c d e f g h i j k l m n o = func.Invoke (this.State,a,b,c,d,e,f,g,h,i,j,k,l,m,n,o)

    type FuncFSharp<'state,'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m,'n,'o,'p,'q> (func:FuncHelper<'state,'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m,'n,'o,'p,'q>) =
        inherit OptimizedClosures.FSharpFunc<'a,'b,'c,'d,'e,'f->'g->'h->'i->'j->'k->'l->'m->'n->'o->'p->'q>()
        [<Core.DefaultValue false>] val mutable State : 'state
        member __.Function = func
        override this.Invoke (a,b,c,d,e) = fun f g h i j k l m n o p -> func.Invoke (this.State,a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p)
        override this.Invoke a = fun b c d e f g h i j k l m n o p -> func.Invoke (this.State,a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p)
        interface IFunc<'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m,'n,'o,'p,'q> with member this.InterfaceInvoke a b c d e f g h i j k l m n o p = func.Invoke (this.State,a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p)

    type FuncFSharp<'state,'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m,'n,'o,'p,'q,'r> (func:FuncHelper<'state,'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m,'n,'o,'p,'q,'r>) =
        inherit OptimizedClosures.FSharpFunc<'a,'b,'c,'d,'e,'f->'g->'h->'i->'j->'k->'l->'m->'n->'o->'p->'q->'r>()
        [<Core.DefaultValue false>] val mutable State : 'state
        override this.Invoke (a,b,c,d,e) = fun f g h i j k l m n o p q -> func.Invoke (this.State,a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q)
        override this.Invoke a = fun b c d e f g h i j k l m n o p q -> func.Invoke (this.State,a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q)
        interface IFunc<'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m,'n,'o,'p,'q,'r> with member this.InterfaceInvoke a b c d e f g h i j k l m n o p q = func.Invoke (this.State,a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q)

    type FuncFSharp<'state,'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m,'n,'o,'p,'q,'r,'s> (func:FuncHelper<'state,'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m,'n,'o,'p,'q,'r,'s>) =
        inherit OptimizedClosures.FSharpFunc<'a,'b,'c,'d,'e,'f->'g->'h->'i->'j->'k->'l->'m->'n->'o->'p->'q->'r->'s>()
        [<Core.DefaultValue false>] val mutable State : 'state
        member __.Function = func
        override this.Invoke (a,b,c,d,e) = fun f g h i j k l m n o p q r -> func.Invoke (this.State,a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r)
        override this.Invoke a = fun b c d e f g h i j k l m n o p q r -> func.Invoke (this.State,a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r)
        interface IFunc<'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m,'n,'o,'p,'q,'r,'s> with member this.InterfaceInvoke a b c d e f g h i j k l m n o p q r = func.Invoke (this.State,a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r)

    type FuncFSharp<'state,'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m,'n,'o,'p,'q,'r,'s,'t> (func:FuncHelper<'state,'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m,'n,'o,'p,'q,'r,'s,'t>) =
        inherit OptimizedClosures.FSharpFunc<'a,'b,'c,'d,'e,'f->'g->'h->'i->'j->'k->'l->'m->'n->'o->'p->'q->'r->'s->'t>()
        [<Core.DefaultValue false>] val mutable State : 'state
        member __.Function = func
        override this.Invoke (a,b,c,d,e) = fun f g h i j k l m n o p q r s -> func.Invoke (this.State,a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s)
        override this.Invoke a = fun b c d e f g h i j k l m n o p q r s -> func.Invoke (this.State,a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s)
        interface IFunc<'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m,'n,'o,'p,'q,'r,'s,'t> with member this.InterfaceInvoke a b c d e f g h i j k l m n o p q r s = func.Invoke (this.State,a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s)

    let getIFuncTypedef varsCount =
        match varsCount with
        | 1  -> Some typedefof<IFunc<_>>
        | 2  -> Some typedefof<IFunc<_,_>>
        | 3  -> Some typedefof<IFunc<_,_,_>>
        | 4  -> Some typedefof<IFunc<_,_,_,_>>
        | 5  -> Some typedefof<IFunc<_,_,_,_,_>>
        | 6  -> Some typedefof<IFunc<_,_,_,_,_,_>>
        | 7  -> Some typedefof<IFunc<_,_,_,_,_,_,_>>
        | 8  -> Some typedefof<IFunc<_,_,_,_,_,_,_,_>>
        | 9  -> Some typedefof<IFunc<_,_,_,_,_,_,_,_,_>>
        | 10 -> Some typedefof<IFunc<_,_,_,_,_,_,_,_,_,_>>
        | 11 -> Some typedefof<IFunc<_,_,_,_,_,_,_,_,_,_,_>>
        | 12 -> Some typedefof<IFunc<_,_,_,_,_,_,_,_,_,_,_,_>>
        | 13 -> Some typedefof<IFunc<_,_,_,_,_,_,_,_,_,_,_,_,_>>
        | 14 -> Some typedefof<IFunc<_,_,_,_,_,_,_,_,_,_,_,_,_,_>>
        | 15 -> Some typedefof<IFunc<_,_,_,_,_,_,_,_,_,_,_,_,_,_,_>>
        | 16 -> Some typedefof<IFunc<_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_>>
        | 17 -> Some typedefof<IFunc<_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_>>
        | 18 -> Some typedefof<IFunc<_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_>>
        | 19 -> Some typedefof<IFunc<_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_>>
        | _ -> None



        | Patterns.Application(_) as application ->
            let c = ConvExpr env

            let rec getApplications args n = function
            | Patterns.Application (Patterns.Application(_) as f, arg) ->
                getApplications ((c arg)::args) (n+1) f
            | Patterns.Application (Patterns.Var v, arg) ->
                let args = (c arg)::args
                match Map.find v env.varEnv with
                | f, Some nativeType -> f, v.Type, nativeType, args
                | f, None -> f, f.Type, f.Type, args
            | Patterns.Application (f, arg) ->
                let args = (c arg)::args
                let fP = ConvExpr env f
                let funcType = fP.Type
                fP, funcType, funcType, args
            | _ -> failwith "Invalid state"

            let f, funcType, nativeType, args =
                getApplications [] 0 application

            let func = nativeType.GetProperty ("Function", BindingFlags.NonPublic ||| BindingFlags.Instance)
            let state = nativeType.GetField ("State", BindingFlags.NonPublic ||| BindingFlags.Instance)
            if nativeType.GetGenericArguments().Length = args.Length + 2 && func <> null && state <> null then
                let asFuncType = Expression.Variable nativeType

                let invokeArgs =
                    seq { yield Expression.Field(asFuncType, state) |> asExpression
                          yield! args }
                    |> Seq.map (fun e ->
                        if e.Type = typeof<Unit>
                            then Expression.Constant(null, typeof<Unit>) |> asExpression
                            else e)

                let invoke = 
                    Expression.Block(
                        [ asFuncType ],
                        [
                            Expression.Assign(
                                asFuncType,
                                Expression.Convert(f, nativeType)) |> asExpression;
                            Expression.Invoke(
                                Expression.Property(asFuncType, func),
                                invokeArgs) |> asExpression
                        ])

                invoke |> asExpr
            else
                let rec calls (fP:Expression) args = 
                    match args with
                    | [] -> fP
                    | (arg1:Expression) :: (arg2:Expression) :: (arg3:Expression) :: (arg4:Expression) :: tl ->
                        let domainTy1, rangeTy = getFunctionType fP.Type
                        let domainTy2, rangeTy = getFunctionType rangeTy
                        let domainTy3, rangeTy = getFunctionType rangeTy
                        let domainTy4, rangeTy = getFunctionType rangeTy
                        let (-->) ty1 ty2 = Reflection.FSharpType.MakeFunctionType(ty1,ty2)
                        let ty = domainTy1 --> domainTy2 
                        let meth = (ty.GetMethods() |> Array.find (fun minfo -> minfo.Name = "InvokeFast" && minfo.GetParameters().Length = 5)).MakeGenericMethod [| domainTy3; domainTy4; rangeTy |]
                        let e = Expression.Call((null:Expression), meth, [fP;arg1;arg2;arg3;arg4]) |> asExpression
                        calls e tl
                    | (arg1:Expression) :: (arg2:Expression) :: (arg3:Expression) :: tl ->
                        let domainTy1, rangeTy = getFunctionType fP.Type
                        let domainTy2, rangeTy = getFunctionType rangeTy
                        let domainTy3, rangeTy = getFunctionType rangeTy
                        let (-->) ty1 ty2 = Reflection.FSharpType.MakeFunctionType(ty1,ty2)
                        let ty = domainTy1 --> domainTy2 
                        let meth = (ty.GetMethods() |> Array.find (fun minfo -> minfo.Name = "InvokeFast" && minfo.GetParameters().Length = 4)).MakeGenericMethod [| domainTy3; rangeTy |]
                        let e = Expression.Call((null:Expression), meth, [fP;arg1;arg2;arg3]) |> asExpression
                        calls e tl
                    | (arg1:Expression) :: (arg2:Expression) :: tl ->
                        let domainTy1, rangeTy = getFunctionType fP.Type
                        let domainTy2, rangeTy = getFunctionType rangeTy
                        let (-->) ty1 ty2 = Reflection.FSharpType.MakeFunctionType(ty1,ty2)
                        let ty = domainTy1 --> domainTy2 
                        let meth = (ty.GetMethods() |> Array.find (fun minfo -> minfo.Name = "InvokeFast" && minfo.GetParameters().Length = 3)).MakeGenericMethod [| rangeTy |]
                        let e = Expression.Call((null:Expression), meth, [fP;arg1;arg2]) |> asExpression
                        calls e tl
                    | (arg:Expression) :: tl ->
                        let theType = fP.Type
                        let meth = theType.GetMethod("Invoke", [|arg.Type|])
                        let e = Expression.Call(fP, meth, [| arg |]) |> asExpression
                        calls e tl

                let defaultInvokes =
                    calls f args

                match getIFuncTypedef (args.Length+1) with
                | None -> defaultInvokes |> asExpr
                | Some iFuncTypeDef ->
                    let rec getFSharpFuncTypes funcTypes (theType:Type) =
                        if theType.IsGenericType && theType.GetGenericTypeDefinition() = typedefof<FSharpFunc<_,_>> then
                            let genericTypes = theType.GetGenericArguments ()
                            getFSharpFuncTypes (genericTypes.[0]::funcTypes) genericTypes.[1]
                        else
                            theType::funcTypes

                    let funcTypes =
                        getFSharpFuncTypes [] funcType

                    let iFuncType = iFuncTypeDef.MakeGenericType (List.toArray funcTypes)
                    let iFuncVar = Expression.Variable (iFuncType, "iFunc")

                    let iFuncInvoke = iFuncType.GetMethod "InterfaceInvoke"
                    let iFuncArgs = args

                    let block = 
                        Expression.Block(
                            [ iFuncVar ],
                            [   Expression.Assign(iFuncVar, Expression.TypeAs(f, iFuncType)) |> asExpression
                                Expression.Condition(
                                    Expression.Equal(iFuncVar, Expression.Constant(null, iFuncType)),
                                    defaultInvokes,
                                    Expression.Call(iFuncVar, iFuncInvoke, iFuncArgs)
                                ) |> asExpression ]
                        )
                    block |> asExpr


Potential byref on funcs

    module HelperTypes = 
        type Ref1Func<'result> = delegate of unit -> 'result
        type Ref1Func<'a,'result> = delegate of byref<'a> -> 'result
        type Ref1Func<'a,'b,'result> = delegate of byref<'a>*'b -> 'result
        type Ref1Func<'a,'b,'c,'result> = delegate of byref<'a>*'b*'c -> 'result
        type Ref1Func<'a,'b,'c,'d,'result> = delegate of byref<'a>*'b*'c*'d -> 'result
        type Ref1Func<'a,'b,'c,'d,'e,'result> = delegate of byref<'a>*'b*'c*'d*'e -> 'result
        type Ref1Func<'a,'b,'c,'d,'e,'f,'result> = delegate of byref<'a>*'b*'c*'d*'e*'f -> 'result
        type Ref1Func<'a,'b,'c,'d,'e,'f,'g,'result> = delegate of byref<'a>*'b*'c*'d*'e*'f*'g -> 'result
        type Ref1Func<'a,'b,'c,'d,'e,'f,'g,'h,'result> = delegate of byref<'a>*'b*'c*'d*'e*'f*'g*'h -> 'result
        type Ref1Func<'a,'b,'c,'d,'e,'f,'g,'h,'i,'result> = delegate of byref<'a>*'b*'c*'d*'e*'f*'g*'h*'i -> 'result
        type Ref1Func<'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'result> = delegate of byref<'a>*'b*'c*'d*'e*'f*'g*'h*'i*'j -> 'result
        type Ref1Func<'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'result> = delegate of byref<'a>*'b*'c*'d*'e*'f*'g*'h*'i*'j*'k -> 'result
        type Ref1Func<'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'result> = delegate of byref<'a>*'b*'c*'d*'e*'f*'g*'h*'i*'j*'k*'l -> 'result
        type Ref1Func<'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m,'result> = delegate of byref<'a>*'b*'c*'d*'e*'f*'g*'h*'i*'j*'k*'l*'m -> 'result
        type Ref1Func<'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m,'n,'result> = delegate of byref<'a>*'b*'c*'d*'e*'f*'g*'h*'i*'j*'k*'l*'m*'n -> 'result
        type Ref1Func<'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m,'n,'o,'result> = delegate of byref<'a>*'b*'c*'d*'e*'f*'g*'h*'i*'j*'k*'l*'m*'n*'o -> 'result
        type Ref1Func<'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m,'n,'o,'p,'result> = delegate of byref<'a>*'b*'c*'d*'e*'f*'g*'h*'i*'j*'k*'l*'m*'n*'o*'p -> 'result
        type Ref1Func<'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m,'n,'o,'p,'q,'result> = delegate of byref<'a>*'b*'c*'d*'e*'f*'g*'h*'i*'j*'k*'l*'m*'n*'o*'p*'q -> 'result
        type Ref1Func<'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m,'n,'o,'p,'q,'r,'result> = delegate of byref<'a>*'b*'c*'d*'e*'f*'g*'h*'i*'j*'k*'l*'m*'n*'o*'p*'q*'r -> 'result
        type Ref1Func<'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m,'n,'o,'p,'q,'r,'s,'result> = delegate of byref<'a>*'b*'c*'d*'e*'f*'g*'h*'i*'j*'k*'l*'m*'n*'o*'p*'q*'r*'s -> 'result
        type Ref1Func<'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m,'n,'o,'p,'q,'r,'s,'t,'result> = delegate of byref<'a>*'b*'c*'d*'e*'f*'g*'h*'i*'j*'k*'l*'m*'n*'o*'p*'q*'r*'s*'t -> 'result



        | Patterns.Lambda (firstVar, firstBody) as lambda ->
            let rec getArguments args maybeBody = function
            | Lambda (v, body) -> getArguments (v::args) (Some body) body
            | _ -> List.rev args, maybeBody.Value

            let arguments, body =
                getArguments [] None lambda

            let capturedVars =
                let parameterVars = Set arguments

                body.GetFreeVars ()
                |> Seq.filter (fun freeVar -> not <| Set.contains freeVar parameterVars)
                |> Seq.sortBy (fun freeVar -> freeVar.Name)
                |> Seq.toList

            let argsCount = arguments.Length
            if argsCount > 19 then
                // due to limitations of compiling linq quotations we have this fallback where we just pop
                // off a single argument and try again. This gives very poor runtime performance, but I'm
                // guessing (hoping?) that there aren't too many real world functions that have > 19 arguments.
                let v, body = firstVar, firstBody

                let vP = ConvVar v
                let env = { env with varEnv = Map.add v (vP |> asExpression) env.varEnv }
                let tyargs = [| v.Type; body.Type |]
                let bodyP = ConvExpr env body
#if PORTABLE 
                failwith "argument counts > 19 not supported when using the portable version of FSharp.Quotations.Evaluator"
#else
                let convType = typedefof<System.Converter<obj,obj>>.MakeGenericType tyargs
                let convDelegate = Expression.Lambda(convType, bodyP, [| vP |]) |> asExpression
                Expression.Call(typeof<FuncConvert>,"ToFSharpFunc",tyargs,[| convDelegate |]) |> asExpr
#endif
            else
                let stateType, makeStatePopulator =
                    match capturedVars |> List.map (fun v -> v.Type) |> List.toArray with
                    | [|t|] -> t, (fun _ b -> Seq.head b)
                    | types -> StateTypeAndPopulator.create types

                let stateParameter =
                    Expression.Parameter (stateType.MakeByRefType(), "capturedState")

                let stateEnvironment =
                    match capturedVars with
                    | v1 :: [] -> [v1, stateParameter |> asExpression]
                    | _ -> List.mapi (fun idx var -> var, getExpressionFromState stateParameter idx) capturedVars

                let varParameters =
                    arguments
                    |> List.map (fun var -> var, Expression.Parameter (var.Type, var.Name))

                let lambdaEnv =
                    { env with
                         varEnv =
                            let environmentVariables =
                                varParameters
                                |> List.map (fun (v,p) -> v, p |> asExpression)
                                |> List.append stateEnvironment

                            (env.varEnv, environmentVariables)
                            ||> List.fold (fun varEnv (var, parameter) ->
                                varEnv
                                |> Map.add var parameter) }

                let linqBody = ConvExpr lambdaEnv body

                let parameters = 
                    [ yield stateParameter
                      yield! varParameters |> List.map snd ]

                let funcTypes =
                    [| yield! parameters |> List.map (fun p -> p.Type )
                       yield linqBody.Type |]

                let linqLambda =
                    Expression.Lambda (getRef1FuncType funcTypes, linqBody, parameters)

                let compiledFunction =
                    linqLambda.Compile ()
              
                let funcFSharpTypeDef =
                    getFuncFSharpTypedef argsCount

                let parameterTypes =
                    [|  yield stateType
                        yield! varParameters |> List.map (fun (vars,_) -> vars.Type)
                        yield linqBody.Type |]
                  
                let funcFSharpType =
                    funcFSharpTypeDef.MakeGenericType parameterTypes

                let funcFSharpConstructor =
                    funcFSharpType.GetConstructor [| compiledFunction.GetType () |]

                match capturedVars with
                | [] ->
                    let obj = funcFSharpConstructor.Invoke [| compiledFunction |]
                    Expression.Constant obj |> asExpr
                | _ ->
                    let funcFSharpObject =
                        Expression.Variable (funcFSharpType, makeUniqueIdentifier "funcObject")

                    let newObject = 
                        Expression.New (
                            funcFSharpConstructor,
                            [ Expression.Constant compiledFunction |> asExpression ])

                    let setState =
                        let stateField = 
                            Expression.Field (funcFSharpObject, "State")

                        let getVar var =
                            match letrec with
                            | Some letrecvar when letrecvar = var -> funcFSharpObject :> Expression
                            | _ -> Map.find var env.varEnv

                        match capturedVars with
                        | v1 :: [] ->
                            Expression.Assign (stateField, getVar v1) :> Expression
                        | _ ->
                            capturedVars
                            |> List.map getVar
                            |> makeStatePopulator stateField

                    let assignToConstruction =
                        Expression.Assign(funcFSharpObject, newObject) |> asExpression

                    if letrec.IsSome then
                        AsLetRecFunction (funcFSharpObject, assignToConstruction, setState)
                    else
                        Expression.Block (
                            [ funcFSharpObject ],
                            [
                                assignToConstruction;
                                setState;
                                funcFSharpObject |> asExpression
                            ]) |> asExpr
    


    let mutable private counter = 0
    let makeUniqueIdentifier (name:string) =
        let n = System.Threading.Interlocked.Increment (&counter)
        String.Concat (name, "/", n.ToString())

    [<Struct; NoComparison; NoEquality>]
    type State<'item1> =
        val mutable Item1 : 'item1

    [<Struct; NoComparison; NoEquality>]
    type State<'item1, 'item2> =
        val mutable Item1 : 'item1
        val mutable Item2 : 'item2

    [<Struct; NoComparison; NoEquality>]
    type State<'item1, 'item2, 'item3> =
        val mutable Item1 : 'item1
        val mutable Item2 : 'item2
        val mutable Item3 : 'item3

    [<Struct; NoComparison; NoEquality>]
    type State<'item1, 'item2, 'item3, 'item4> =
        val mutable Item1 : 'item1
        val mutable Item2 : 'item2
        val mutable Item3 : 'item3
        val mutable Item4 : 'item4

    [<Struct; NoComparison; NoEquality>]
    type State<'item1, 'item2, 'item3, 'item4, 'item5> =
        val mutable Item1 : 'item1
        val mutable Item2 : 'item2
        val mutable Item3 : 'item3
        val mutable Item4 : 'item4
        val mutable Item5 : 'item5

    [<Struct; NoComparison; NoEquality>]
    type State<'item1, 'item2, 'item3, 'item4, 'item5, 'item6> =
        val mutable Item1 : 'item1
        val mutable Item2 : 'item2
        val mutable Item3 : 'item3
        val mutable Item4 : 'item4
        val mutable Item5 : 'item5
        val mutable Item6 : 'item6

    [<Struct; NoComparison; NoEquality>]
    type State<'item1, 'item2, 'item3, 'item4, 'item5, 'item6, 'item7> =
        val mutable Item1 : 'item1
        val mutable Item2 : 'item2
        val mutable Item3 : 'item3
        val mutable Item4 : 'item4
        val mutable Item5 : 'item5
        val mutable Item6 : 'item6
        val mutable Item7 : 'item7

    [<Struct; NoComparison; NoEquality>]
    type State<'item1, 'item2, 'item3, 'item4, 'item5, 'item6, 'item7, 'item8> =
        val mutable Item1 : 'item1
        val mutable Item2 : 'item2
        val mutable Item3 : 'item3
        val mutable Item4 : 'item4
        val mutable Item5 : 'item5
        val mutable Item6 : 'item6
        val mutable Item7 : 'item7
        val mutable Item8 : 'item8

    [<Struct; NoComparison; NoEquality>]
    type State<'item1, 'item2, 'item3, 'item4, 'item5, 'item6, 'item7, 'item8, 'item9> =
        val mutable Item1 : 'item1
        val mutable Item2 : 'item2
        val mutable Item3 : 'item3
        val mutable Item4 : 'item4
        val mutable Item5 : 'item5
        val mutable Item6 : 'item6
        val mutable Item7 : 'item7
        val mutable Item8 : 'item8
        val mutable Item9 : 'item9

    [<Struct; NoComparison; NoEquality>]
    type State<'item1, 'item2, 'item3, 'item4, 'item5, 'item6, 'item7, 'item8, 'item9, 'item10> =
        val mutable Item1  : 'item1
        val mutable Item2  : 'item2
        val mutable Item3  : 'item3
        val mutable Item4  : 'item4
        val mutable Item5  : 'item5
        val mutable Item6  : 'item6
        val mutable Item7  : 'item7
        val mutable Item8  : 'item8
        val mutable Item9  : 'item9
        val mutable Item10 : 'item10

    [<Struct; NoComparison; NoEquality>]
    type State<'item1, 'item2, 'item3, 'item4, 'item5, 'item6, 'item7, 'item8, 'item9, 'item10, 'item11> =
        val mutable Item1  : 'item1
        val mutable Item2  : 'item2
        val mutable Item3  : 'item3
        val mutable Item4  : 'item4
        val mutable Item5  : 'item5
        val mutable Item6  : 'item6
        val mutable Item7  : 'item7
        val mutable Item8  : 'item8
        val mutable Item9  : 'item9
        val mutable Item10 : 'item10
        val mutable Item11 : 'item11

    [<Struct; NoComparison; NoEquality>]
    type State<'item1, 'item2, 'item3, 'item4, 'item5, 'item6, 'item7, 'item8, 'item9, 'item10, 'item11, 'item12> =
        val mutable Item1  : 'item1
        val mutable Item2  : 'item2
        val mutable Item3  : 'item3
        val mutable Item4  : 'item4
        val mutable Item5  : 'item5
        val mutable Item6  : 'item6
        val mutable Item7  : 'item7
        val mutable Item8  : 'item8
        val mutable Item9  : 'item9
        val mutable Item10 : 'item10
        val mutable Item11 : 'item11
        val mutable Item12 : 'item12

    [<Struct; NoComparison; NoEquality>]
    type State<'item1, 'item2, 'item3, 'item4, 'item5, 'item6, 'item7, 'item8, 'item9, 'item10, 'item11, 'item12, 'item13> =
        val mutable Item1  : 'item1
        val mutable Item2  : 'item2
        val mutable Item3  : 'item3
        val mutable Item4  : 'item4
        val mutable Item5  : 'item5
        val mutable Item6  : 'item6
        val mutable Item7  : 'item7
        val mutable Item8  : 'item8
        val mutable Item9  : 'item9
        val mutable Item10 : 'item10
        val mutable Item11 : 'item11
        val mutable Item12 : 'item12
        val mutable Item13 : 'item13

    [<Struct; NoComparison; NoEquality>]
    type State<'item1, 'item2, 'item3, 'item4, 'item5, 'item6, 'item7, 'item8, 'item9, 'item10, 'item11, 'item12, 'item13, 'item14> =
        val mutable Item1  : 'item1
        val mutable Item2  : 'item2
        val mutable Item3  : 'item3
        val mutable Item4  : 'item4
        val mutable Item5  : 'item5
        val mutable Item6  : 'item6
        val mutable Item7  : 'item7
        val mutable Item8  : 'item8
        val mutable Item9  : 'item9
        val mutable Item10 : 'item10
        val mutable Item11 : 'item11
        val mutable Item12 : 'item12
        val mutable Item13 : 'item13
        val mutable Item14 : 'item14

    [<Struct; NoComparison; NoEquality>]
    type State<'item1, 'item2, 'item3, 'item4, 'item5, 'item6, 'item7, 'item8, 'item9, 'item10, 'item11, 'item12, 'item13, 'item14, 'item15> =
        val mutable Item1  : 'item1
        val mutable Item2  : 'item2
        val mutable Item3  : 'item3
        val mutable Item4  : 'item4
        val mutable Item5  : 'item5
        val mutable Item6  : 'item6
        val mutable Item7  : 'item7
        val mutable Item8  : 'item8
        val mutable Item9  : 'item9
        val mutable Item10 : 'item10
        val mutable Item11 : 'item11
        val mutable Item12 : 'item12
        val mutable Item13 : 'item13
        val mutable Item14 : 'item14
        val mutable Item15 : 'item15

    [<Struct; NoComparison; NoEquality>]
    type State<'item1, 'item2, 'item3, 'item4, 'item5, 'item6, 'item7, 'item8, 'item9, 'item10, 'item11, 'item12, 'item13, 'item14, 'item15, 'rest> =
        val mutable Item1  : 'item1
        val mutable Item2  : 'item2
        val mutable Item3  : 'item3
        val mutable Item4  : 'item4
        val mutable Item5  : 'item5
        val mutable Item6  : 'item6
        val mutable Item7  : 'item7
        val mutable Item8  : 'item8
        val mutable Item9  : 'item9
        val mutable Item10 : 'item10
        val mutable Item11 : 'item11
        val mutable Item12 : 'item12
        val mutable Item13 : 'item13
        val mutable Item14 : 'item14
        val mutable Item15 : 'item15
        val mutable Rest   : 'rest

    let rec getExpressionFromState (state:Expression) idx =
        if idx >= 15
            then getExpressionFromState (Expression.Field(state, "Rest")) (idx-15)
            else Expression.Field (state, "Item" + (idx+1).ToString()) :> Expression



    module StateTypeAndPopulator =
        let private getStateItem (state:Expression) idx =
            match idx with
            | n when n < 15 -> Expression.Field (state, "Item" + string (idx+1)) :> Expression
            | 15 -> Expression.Field (state, "Rest") :> Expression
            | _ -> failwith "Expected idx to be <= 15"

        let private assignToState (state:Expression) (items) =
            items
            |> Seq.mapi (fun idx item -> Expression.Assign(getStateItem state idx, item) :> Expression)

        let private createStateTypeAndPopulator<'a> types =
            let state = typedefof<'a>.MakeGenericType types
            let statePopulator (theStateObject:Expression) (items:seq<Expression>) =
                let assignItems =
                    assignToState theStateObject items
                Expression.Block assignItems :> Expression
            state, statePopulator

        let rec create (types:array<_>) =
            match types.Length with
            |  0 -> typeof<Unit>, (fun (_:Expression) _ -> unitNull)
            |  1 -> types |> createStateTypeAndPopulator<State<_>>
            |  2 -> types |> createStateTypeAndPopulator<State<_,_>>
            |  3 -> types |> createStateTypeAndPopulator<State<_,_,_>>
            |  4 -> types |> createStateTypeAndPopulator<State<_,_,_,_>>
            |  5 -> types |> createStateTypeAndPopulator<State<_,_,_,_,_>>
            |  6 -> types |> createStateTypeAndPopulator<State<_,_,_,_,_,_>>
            |  7 -> types |> createStateTypeAndPopulator<State<_,_,_,_,_,_,_>>
            |  8 -> types |> createStateTypeAndPopulator<State<_,_,_,_,_,_,_,_>>
            |  9 -> types |> createStateTypeAndPopulator<State<_,_,_,_,_,_,_,_,_>>
            | 10 -> types |> createStateTypeAndPopulator<State<_,_,_,_,_,_,_,_,_,_>>
            | 11 -> types |> createStateTypeAndPopulator<State<_,_,_,_,_,_,_,_,_,_,_>>
            | 12 -> types |> createStateTypeAndPopulator<State<_,_,_,_,_,_,_,_,_,_,_,_>>
            | 13 -> types |> createStateTypeAndPopulator<State<_,_,_,_,_,_,_,_,_,_,_,_,_>>
            | 14 -> types |> createStateTypeAndPopulator<State<_,_,_,_,_,_,_,_,_,_,_,_,_,_>>
            | 15 -> types |> createStateTypeAndPopulator<State<_,_,_,_,_,_,_,_,_,_,_,_,_,_,_>>
            | _ ->
                let slice = types.[15..]
                let innerState, innerPopulator = create slice
                let sliceTypes = [| yield! types.[0..14]; yield innerState |]
                let stateType = typedefof<State<_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_>>.MakeGenericType sliceTypes
                let statePopulator (populatee:Expression) (items:seq<Expression>) =
                    let args = [|
                        yield! Seq.take 15 items |> assignToState populatee
                        yield innerPopulator (getStateItem populatee 15) (Seq.skip 15 items) |]
                    Expression.Block args :> Expression
                stateType, statePopulator

    let getRef1FuncType (args:Type[])  = 
        match args.Length with 
        |  1 -> typedefof<Ref1Func<_>>.MakeGenericType args
        |  2 -> typedefof<Ref1Func<_,_>>.MakeGenericType args
        |  3 -> typedefof<Ref1Func<_,_,_>>.MakeGenericType args
        |  4 -> typedefof<Ref1Func<_,_,_,_>>.MakeGenericType args
        |  5 -> typedefof<Ref1Func<_,_,_,_,_>>.MakeGenericType args
        |  6 -> typedefof<Ref1Func<_,_,_,_,_,_>>.MakeGenericType args
        |  7 -> typedefof<Ref1Func<_,_,_,_,_,_,_>>.MakeGenericType args
        |  8 -> typedefof<Ref1Func<_,_,_,_,_,_,_,_>>.MakeGenericType args
        |  9 -> typedefof<Ref1Func<_,_,_,_,_,_,_,_,_>>.MakeGenericType args
        | 10 -> typedefof<Ref1Func<_,_,_,_,_,_,_,_,_,_>>.MakeGenericType args
        | 11 -> typedefof<Ref1Func<_,_,_,_,_,_,_,_,_,_,_>>.MakeGenericType args
        | 12 -> typedefof<Ref1Func<_,_,_,_,_,_,_,_,_,_,_,_>>.MakeGenericType args
        | 13 -> typedefof<Ref1Func<_,_,_,_,_,_,_,_,_,_,_,_,_>>.MakeGenericType args
        | 14 -> typedefof<Ref1Func<_,_,_,_,_,_,_,_,_,_,_,_,_,_>>.MakeGenericType args
        | 15 -> typedefof<Ref1Func<_,_,_,_,_,_,_,_,_,_,_,_,_,_,_>>.MakeGenericType args
        | 16 -> typedefof<Ref1Func<_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_>>.MakeGenericType args
        | 17 -> typedefof<Ref1Func<_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_>>.MakeGenericType args
        | 18 -> typedefof<Ref1Func<_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_>>.MakeGenericType args
        | 19 -> typedefof<Ref1Func<_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_>>.MakeGenericType args
        | 20 -> typedefof<Ref1Func<_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_>>.MakeGenericType args
        | 21 -> typedefof<Ref1Func<_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_>>.MakeGenericType args
        | _ -> raise <| NotSupportedException "Quotation expressions with statements or closures containing more then 20 free variables may not be translated in this release of the F# PowerPack. This is due to limitations in the variable binding expression forms available in LINQ expression trees"
            
    type FuncFSharp<'state,'a> (f:Ref1Func<'state,'a>) =
        inherit FSharpFunc<unit, 'a>()
        [<Core.DefaultValue false>] val mutable State : 'state
        override this.Invoke _ = f.Invoke (&this.State)

    type FuncFSharp<'state,'a,'b> (f:Ref1Func<'state,'a,'b>) =
        inherit FSharpFunc<'a,'b>()
        [<Core.DefaultValue false>] val mutable State : 'state
        override this.Invoke a = f.Invoke (&this.State,a)

    type FuncFSharp<'state,'a,'b,'c> (f:Ref1Func<'state,'a,'b,'c>) =
        inherit OptimizedClosures.FSharpFunc<'a,'b,'c>()
        [<Core.DefaultValue false>] val mutable State : 'state
        override this.Invoke (a,b) = f.Invoke (&this.State,a,b)
        override this.Invoke a = fun b -> f.Invoke (&this.State,a,b)

    type FuncFSharp<'state,'a,'b,'c,'d> (f:Ref1Func<'state,'a,'b,'c,'d>) =
        inherit OptimizedClosures.FSharpFunc<'a,'b,'c,'d>()
        [<Core.DefaultValue false>] val mutable State : 'state
        override this.Invoke (a,b,c) = f.Invoke (&this.State,a,b,c)
        override this.Invoke a = fun b c -> f.Invoke (&this.State,a,b,c)

    type FuncFSharp<'state,'a,'b,'c,'d,'e> (f:Ref1Func<'state,'a,'b,'c,'d,'e>) =
        inherit OptimizedClosures.FSharpFunc<'a,'b,'c,'d,'e>()
        [<Core.DefaultValue false>] val mutable State : 'state
        override this.Invoke (a,b,c,d) = f.Invoke (&this.State,a,b,c,d)
        override this.Invoke a = fun b c d -> f.Invoke (&this.State,a,b,c,d)

    type FuncFSharp<'state,'a,'b,'c,'d,'e,'f> (f:Ref1Func<'state,'a,'b,'c,'d,'e,'f>) =
        inherit OptimizedClosures.FSharpFunc<'a,'b,'c,'d,'e,'f>()
        [<Core.DefaultValue false>] val mutable State : 'state
        override this.Invoke (a,b,c,d,e) = f.Invoke (&this.State,a,b,c,d,e)
        override this.Invoke a = fun b c d e -> f.Invoke (&this.State,a,b,c,d,e)

    type FuncFSharp<'state,'a,'b,'c,'d,'e,'f,'g> (func:Ref1Func<'state,'a,'b,'c,'d,'e,'f,'g>) =
        inherit OptimizedClosures.FSharpFunc<'a,'b,'c,'d,'e,'f->'g>()
        [<Core.DefaultValue false>] val mutable State : 'state
        override this.Invoke (a,b,c,d,e) = fun f -> func.Invoke (&this.State,a,b,c,d,e,f)
        override this.Invoke a = fun b c d e f -> func.Invoke (&this.State,a,b,c,d,e,f)

    type FuncFSharp<'state,'a,'b,'c,'d,'e,'f,'g,'h> (func:Ref1Func<'state,'a,'b,'c,'d,'e,'f,'g,'h>) =
        inherit OptimizedClosures.FSharpFunc<'a,'b,'c,'d,'e,'f->'g->'h>()
        [<Core.DefaultValue false>] val mutable State : 'state
        override this.Invoke (a,b,c,d,e) = fun f g -> func.Invoke (&this.State,a,b,c,d,e,f,g)
        override this.Invoke a = fun b c d e f g -> func.Invoke (&this.State,a,b,c,d,e,f,g)

    type FuncFSharp<'state,'a,'b,'c,'d,'e,'f,'g,'h,'i> (func:Ref1Func<'state,'a,'b,'c,'d,'e,'f,'g,'h,'i>) =
        inherit OptimizedClosures.FSharpFunc<'a,'b,'c,'d,'e,'f->'g->'h->'i>()
        [<Core.DefaultValue false>] val mutable State : 'state
        override this.Invoke (a,b,c,d,e) = fun f g h -> func.Invoke (&this.State,a,b,c,d,e,f,g,h)
        override this.Invoke a = fun b c d e f g h -> func.Invoke (&this.State,a,b,c,d,e,f,g,h)

    type FuncFSharp<'state,'a,'b,'c,'d,'e,'f,'g,'h,'i,'j> (func:Ref1Func<'state,'a,'b,'c,'d,'e,'f,'g,'h,'i,'j>) =
        inherit OptimizedClosures.FSharpFunc<'a,'b,'c,'d,'e,'f->'g->'h->'i->'j>()
        [<Core.DefaultValue false>] val mutable State : 'state
        override this.Invoke (a,b,c,d,e) = fun f g h i -> func.Invoke (&this.State,a,b,c,d,e,f,g,h,i)
        override this.Invoke a = fun b c d e f g h i -> func.Invoke (&this.State,a,b,c,d,e,f,g,h,i)

    type FuncFSharp<'state,'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k> (func:Ref1Func<'state,'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k>) =
        inherit OptimizedClosures.FSharpFunc<'a,'b,'c,'d,'e,'f->'g->'h->'i->'j->'k>()
        [<Core.DefaultValue false>] val mutable State : 'state
        override this.Invoke (a,b,c,d,e) = fun f g h i j -> func.Invoke (&this.State,a,b,c,d,e,f,g,h,i,j)
        override this.Invoke a = fun b c d e f g h i j -> func.Invoke (&this.State,a,b,c,d,e,f,g,h,i,j)

    type FuncFSharp<'state,'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l> (func:Ref1Func<'state,'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l>) =
        inherit OptimizedClosures.FSharpFunc<'a,'b,'c,'d,'e,'f->'g->'h->'i->'j->'k->'l>()
        [<Core.DefaultValue false>] val mutable State : 'state
        override this.Invoke (a,b,c,d,e) = fun f g h i j k -> func.Invoke (&this.State,a,b,c,d,e,f,g,h,i,j,k)
        override this.Invoke a = fun b c d e f g h i j k -> func.Invoke (&this.State,a,b,c,d,e,f,g,h,i,j,k)

    type FuncFSharp<'state,'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m> (func:Ref1Func<'state,'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m>) =
        inherit OptimizedClosures.FSharpFunc<'a,'b,'c,'d,'e,'f->'g->'h->'i->'j->'k->'l->'m>()
        [<Core.DefaultValue false>] val mutable State : 'state
        override this.Invoke (a,b,c,d,e) = fun f g h i j k l -> func.Invoke (&this.State,a,b,c,d,e,f,g,h,i,j,k,l)
        override this.Invoke a = fun b c d e f g h i j k l -> func.Invoke (&this.State,a,b,c,d,e,f,g,h,i,j,k,l)

    type FuncFSharp<'state,'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m,'n> (func:Ref1Func<'state,'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m,'n>) =
        inherit OptimizedClosures.FSharpFunc<'a,'b,'c,'d,'e,'f->'g->'h->'i->'j->'k->'l->'m->'n>()
        [<Core.DefaultValue false>] val mutable State : 'state
        override this.Invoke (a,b,c,d,e) = fun f g h i j k l m -> func.Invoke (&this.State,a,b,c,d,e,f,g,h,i,j,k,l,m)
        override this.Invoke a = fun b c d e f g h i j k l m -> func.Invoke (&this.State,a,b,c,d,e,f,g,h,i,j,k,l,m)

    type FuncFSharp<'state,'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m,'n,'o> (func:Ref1Func<'state,'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m,'n,'o>) =
        inherit OptimizedClosures.FSharpFunc<'a,'b,'c,'d,'e,'f->'g->'h->'i->'j->'k->'l->'m->'n->'o>()
        [<Core.DefaultValue false>] val mutable State : 'state
        override this.Invoke (a,b,c,d,e) = fun f g h i j k l m n -> func.Invoke (&this.State,a,b,c,d,e,f,g,h,i,j,k,l,m,n)
        override this.Invoke a = fun b c d e f g h i j k l m n -> func.Invoke (&this.State,a,b,c,d,e,f,g,h,i,j,k,l,m,n)

    type FuncFSharp<'state,'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m,'n,'o,'p> (func:Ref1Func<'state,'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m,'n,'o,'p>) =
        inherit OptimizedClosures.FSharpFunc<'a,'b,'c,'d,'e,'f->'g->'h->'i->'j->'k->'l->'m->'n->'o->'p>()
        [<Core.DefaultValue false>] val mutable State : 'state
        override this.Invoke (a,b,c,d,e) = fun f g h i j k l m n o -> func.Invoke (&this.State,a,b,c,d,e,f,g,h,i,j,k,l,m,n,o)
        override this.Invoke a = fun b c d e f g h i j k l m n o -> func.Invoke (&this.State,a,b,c,d,e,f,g,h,i,j,k,l,m,n,o)

    type FuncFSharp<'state,'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m,'n,'o,'p,'q> (func:Ref1Func<'state,'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m,'n,'o,'p,'q>) =
        inherit OptimizedClosures.FSharpFunc<'a,'b,'c,'d,'e,'f->'g->'h->'i->'j->'k->'l->'m->'n->'o->'p->'q>()
        [<Core.DefaultValue false>] val mutable State : 'state
        override this.Invoke (a,b,c,d,e) = fun f g h i j k l m n o p -> func.Invoke (&this.State,a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p)
        override this.Invoke a = fun b c d e f g h i j k l m n o p -> func.Invoke (&this.State,a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p)

    type FuncFSharp<'state,'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m,'n,'o,'p,'q,'r> (func:Ref1Func<'state,'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m,'n,'o,'p,'q,'r>) =
        inherit OptimizedClosures.FSharpFunc<'a,'b,'c,'d,'e,'f->'g->'h->'i->'j->'k->'l->'m->'n->'o->'p->'q->'r>()
        [<Core.DefaultValue false>] val mutable State : 'state
        override this.Invoke (a,b,c,d,e) = fun f g h i j k l m n o p q -> func.Invoke (&this.State,a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q)
        override this.Invoke a = fun b c d e f g h i j k l m n o p q -> func.Invoke (&this.State,a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q)

    type FuncFSharp<'state,'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m,'n,'o,'p,'q,'r,'s> (func:Ref1Func<'state,'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m,'n,'o,'p,'q,'r,'s>) =
        inherit OptimizedClosures.FSharpFunc<'a,'b,'c,'d,'e,'f->'g->'h->'i->'j->'k->'l->'m->'n->'o->'p->'q->'r->'s>()
        [<Core.DefaultValue false>] val mutable State : 'state
        override this.Invoke (a,b,c,d,e) = fun f g h i j k l m n o p q r -> func.Invoke (&this.State,a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r)
        override this.Invoke a = fun b c d e f g h i j k l m n o p q r -> func.Invoke (&this.State,a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r)

    type FuncFSharp<'state,'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m,'n,'o,'p,'q,'r,'s,'t> (func:Ref1Func<'state,'a,'b,'c,'d,'e,'f,'g,'h,'i,'j,'k,'l,'m,'n,'o,'p,'q,'r,'s,'t>) =
        inherit OptimizedClosures.FSharpFunc<'a,'b,'c,'d,'e,'f->'g->'h->'i->'j->'k->'l->'m->'n->'o->'p->'q->'r->'s->'t>()
        [<Core.DefaultValue false>] val mutable State : 'state
        override this.Invoke (a,b,c,d,e) = fun f g h i j k l m n o p q r s -> func.Invoke (&this.State,a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s)
        override this.Invoke a = fun b c d e f g h i j k l m n o p q r s -> func.Invoke (&this.State,a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s)
