import Canon.CategoryTheory.Omega.Basic.OppositeSimplices.Reversal

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace SSet

/-- Precomposition with the reversal of `Δᵒᵖ_S`, from `Fun_{N(Δᵒᵖ)}(Δᵒᵖ_S, V⊗)` to the
functors over `N(Δᵒᵖ)` into `V^rev`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.1.3.
Catalogue: ht-con-opposite-enriched-category. -/
def categoricalAlgebras.functorSpaceOp {V : SSet.{u}} (p : V ⟶ deltaOpNerve.{u}) (S : Type u) :
    relativeFunctorSpace (deltaOpOver.proj S) p ⟶
      relativeFunctorSpace (deltaOpOver.proj S) (monoidalRev p) :=
  pullback.lift (pullback.fst _ _ ≫ (pre (nerveMap (deltaOpOver.revFunctor S))).app V)
    (pullback.snd _ _) (by
      rw [monoidalRev, Functor.map_comp, Category.assoc, ← Category.assoc ((pre _).app V),
        ← (pre _).naturality p, Category.assoc, ← Category.assoc (pullback.fst _ _),
        pullback.condition, Category.assoc, const_comp, ← yonedaEquiv_comp,
        curry_proj_pre_revFunctor])

/-- The involution `(−)○ : Alg_{Δᵒᵖ_S}(V) ⟶ Alg_{Δᵒᵖ_S}(V^rev)` on all simplices: precomposition
with the reversal of `Δᵒᵖ_S`.
This is the map underlying the involution, for one fixed set of objects `S`; a map only. The
equivalence, naturality in `S`, `V−Cat` over varying objects and `ι(C○) ≃ ι(C)op` are not
rendered; `V^rev` is this library's, the page does not define it; regime: `p` a monoidal
∞-category.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.1.3.
Catalogue: ht-con-opposite-enriched-category. -/
def categoricalAlgebras.opMap {V : SSet.{u}} (p : V ⟶ deltaOpNerve.{u}) (S : Type u) :
    (categoricalAlgebras p S : SSet.{u}) ⟶ (categoricalAlgebras (monoidalRev p) S : SSet.{u}) :=
  Subcomplex.lift ((categoricalAlgebras p S).ι ≫ functorSpaceOp p S)
    (range_le_of_fst _ (pullback.lift_fst _ _ _))

end SSet
