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
