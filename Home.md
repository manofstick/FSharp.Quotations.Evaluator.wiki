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

