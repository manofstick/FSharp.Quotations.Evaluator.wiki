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
