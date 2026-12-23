import Canon.Lemmas.ComplementaryLemmas.Spectral.SubsetGrid
import Canon.Lemmas.InfinityCat.NFinOperad
import Canon.Lemmas.InfinityCat.NerveElements

/-!
# The presentation by grids

A category over the finite pointed sets, in two directions, gives a simplicial set over
`N(Fin∗) × N(Fin∗)ᵒᵖ`. For the grids of types this presents the symmetric monoidal category of
types with functions and subsets.

## Main definitions

* `ComplementaryLemmas.overPairs`
* `ComplementaryLemmas.SubsetGrid.presentation`

## Main results

* `ComplementaryLemmas.isCocartesianEdge_overPairs_iff`
-/

noncomputable section

open CategoryTheory Opposite MonoidalCategory Simplicial SSet

namespace ComplementaryLemmas

/-- The nerve of a category over the finite pointed sets, in two directions. -/
def overPairs {D : Type 1} [Category.{0} D] (R : D ⥤ FinBasedSet.Skel × FinBasedSet.Skelᵒᵖ) :
    nerve D ⟶ nerve (AsSmall.{1} FinBasedSet.Skel) ⊗ nerve (AsSmall.{1} FinBasedSet.Skel)ᵒᵖ where
  app _ := ↾fun x => (x ⋙ R ⋙ CategoryTheory.Prod.fst _ _ ⋙ AsSmall.up,
    x ⋙ R ⋙ CategoryTheory.Prod.snd _ _ ⋙ AsSmall.up.op)

/-- The category of types with functions and subsets, presented by the grids. -/
abbrev SubsetGrid.presentation : nerve SubsetGrid ⟶
    nerve (AsSmall.{1} FinBasedSet.Skel) ⊗ nerve (AsSmall.{1} FinBasedSet.Skel)ᵒᵖ :=
  overPairs SubsetGrid.proj

attribute [local instance] uliftCategory

/-- The nerve of the category of pairs of finite pointed sets is a product. -/
def pairsIso : nerve (ULift.{1} (FinBasedSet.Skel × FinBasedSet.Skelᵒᵖ)) ≅
    nerve (AsSmall.{1} FinBasedSet.Skel) ⊗ nerve (AsSmall.{1} FinBasedSet.Skel)ᵒᵖ where
  hom := overPairs ULift.downFunctor
  inv := { app d := ↾fun (p : ComposableArrows (AsSmall.{1} FinBasedSet.Skel) d.unop.len ×
    ComposableArrows (AsSmall.{1} FinBasedSet.Skel)ᵒᵖ d.unop.len) =>
      (p.1 ⋙ AsSmall.down).prod' (p.2 ⋙ AsSmall.down.op) ⋙ ULift.upFunctor }

/-- A morphism gives a coCartesian edge exactly when it is coCartesian in the category. -/
theorem isCocartesianEdge_overPairs_iff {D : Type 1} [Category.{0} D]
    (R : D ⥤ FinBasedSet.Skel × FinBasedSet.Skelᵒᵖ) {x y : D} (f : x ⟶ y) :
    IsCocartesianEdge (overPairs R) (ComposableArrows.mk₁ f) ↔
      ∀ ⦃z : D⦄ (g : x ⟶ z) (w : R.obj y ⟶ R.obj z), R.map f ≫ w = R.map g →
        ∃! h : y ⟶ z, R.map h = w ∧ f ≫ h = g := by
  have w : (Iso.refl (nerve D)).hom ≫ overPairs R = nerveMap (R ⋙ ULift.upFunctor) ≫ pairsIso.hom :=
    rfl
  exact Iff.trans ⟨InfinityCat.isCoCartesianEdge_of_iso (.refl _) pairsIso w,
    InfinityCat.isCocartesianEdge_of_iso (.refl _) pairsIso w⟩
    (InfinityCat.isCoCartesianEdge_nerveMap_mk₁_iff (R ⋙ ULift.upFunctor) f)

end ComplementaryLemmas

end
