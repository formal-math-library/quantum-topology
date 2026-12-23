import Canon.AlgebraicTopology.Quasicategory.TwoCategory.Adjunction
import Canon.CategoryTheory.InfinityTwo.Functor

universe u

open CategoryTheory Simplicial

namespace CategoryTheory.SimplicialObject

/-- A *left-lax functor* `S ⇢ T` between (∞,2)-categories is a right-lax functor
`S^{2-op} ⇢ T^{2-op}`. It consists of a functor `S^{2-op,♮} → T^{2-op,♮}` over `Δᵒᵖ` sending
coCartesian edges over idle maps of `Δ` to coCartesian edges. Concretely it has functors
`F_n : Seq_n(S) → Seq_n(T)` and, for `θ : [n] → [m]`, 2-cells `F_n ∘ θ^* ⇒ θ^* ∘ F_m` in `T`,
invertible for idle `θ`. In particular it is unital, and its composition cells run
`F(β ∘ α) ⇒ F(β) ∘ F(α)`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §3.1.3, p. 443.
Catalogue: rt-def-left-lax-functor-between-categories. -/
abbrev LeftLaxFunctor (S T : SimplicialObject SSet.{u}) :=
  RightLaxFunctor (twoOpFunctor.obj S) (twoOpFunctor.obj T)

/-- A *non-unital left-lax functor* `S ⇢ T` between (∞,2)-categories is a non-unital right-lax
functor `S^{2-op} ⇢ T^{2-op}`. This is a functor `S^{2-op,♮} → T^{2-op,♮}` over `Δᵒᵖ` sending
coCartesian edges over inert maps of `Δ` to coCartesian edges. Its 2-cells
`F_n ∘ θ^* ⇒ θ^* ∘ F_m` are invertible for inert `θ`; the unit cells (over degeneracies) need
not be.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §3.1.3, p. 443.
Catalogue: rt-def-non-unital-left-lax-functor-between-categories. -/
abbrev NonUnitalLeftLaxFunctor (S T : SimplicialObject SSet.{u}) :=
  NonUnitalRightLaxFunctor (twoOpFunctor.obj S) (twoOpFunctor.obj T)

end CategoryTheory.SimplicialObject
