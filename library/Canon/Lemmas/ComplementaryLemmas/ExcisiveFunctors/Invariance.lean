import Canon.Lemmas.InfinityCat.CatTransfer.EdgeEnds
import Canon.Lemmas.InfinityCat.Limits.LimitInterchange
import Canon.Lemmas.InfinityCat.ModuleCategory.SectionEquivalence
import Canon.Lemmas.InfinityCat.Monadicity.InvertibleArrows
import Canon.Lemmas.InfinityCat.Monadicity.OppositeAdjunction
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.SpectrumDiagrams
import Canon.Lemmas.InfinityCat.Transport.Equivalence
import Canon.Lemmas.Quasicategory.CartesianSquare

/-!
# Excisive functors under natural equivalence

A functor between quasicategories is `n`-excisive when it carries strongly cocartesian cubes to
cartesian cubes.  A naturally equivalent functor is then `n`-excisive too, and so is the composite
with an equivalence.

## Main results

* `ComplementaryLemmas.isNExcisive_iff_of_areNaturallyEquivalent`: naturally equivalent functors.
* `ComplementaryLemmas.isNExcisive_homOfVertex_iff`: equivalent objects of the category of functors.
* `ComplementaryLemmas.isNExcisive_comp_iff_of_isEquivalence`: composites with an equivalence.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace ComplementaryLemmas

variable {K X Y Z : SSet.{u}} [Quasicategory Y]

/-- Naturally equivalent functors carry the same cones to limit cones. -/
theorem isFinalCone_comp_iff_of_areNaturallyEquivalent {F G : X ⟶ Y}
    (h : AreNaturallyEquivalent F G) {c : K ⊗ Δ[1] ⟶ X} {x : X _⦋0⦌} (hx : ι₀ ≫ c = SSet.const x) :
    IsFinalCone (c ≫ F) (F.app _ x) ↔ IsFinalCone (c ≫ G) (G.app _ x) := by
  have : Quasicategory Y.op := SSet.JoyalHorn.quasicategory_op
  have hx' (H : X ⟶ Y) : ι₀ ≫ c ≫ H = SSet.const (H.app _ x) := by
    rw [reassoc_of% hx, SSet.const_comp]
  rw [isFinalCone_iff_opCylinder (hx' F), isFinalCone_iff_opCylinder (hx' G), Functor.map_comp,
    Functor.map_comp, ← Category.assoc, ← Category.assoc]
  refine (IsColimitCocone.comp_iff_of_areNaturallyEquivalent h.op ?_).symm
  rw [reassoc_of% ι₁_opCylinder, ← Functor.map_comp, hx]
  rfl

/-- **Excisive functors are invariant under natural equivalence.** -/
theorem isNExcisive_iff_of_areNaturallyEquivalent (n : ℕ) {F G : X ⟶ Y}
    (h : AreNaturallyEquivalent F G) : IsNExcisive n F ↔ IsNExcisive n G := by
  refine forall₂_congr fun q _ ↦ ?_
  rw [IsCartesianCube, IsCartesianCube, isLimitOver_iff_isFinalCone, isLimitOver_iff_isFinalCone,
    ← Category.assoc, ← Category.assoc]
  refine isFinalCone_comp_iff_of_areNaturallyEquivalent h ?_
  exact (congrArg (· ≫ q) (ι₀_overCone _ _ _)).trans (SSet.const_comp _ _)

/-- **Excisive functors among all functors.**  Equivalent objects of the quasicategory of functors
are excisive together. -/
theorem isNExcisive_homOfVertex_iff (n : ℕ) {F G : ((ihom X).obj Y) _⦋0⦌} (e : Edge F G)
    (he : IsInvertibleEdge e) : IsNExcisive n (homOfVertex F) ↔ IsNExcisive n (homOfVertex G) := by
  refine isNExcisive_iff_of_areNaturallyEquivalent n ⟨_, ?_, ?_,
    isInvertibleTransformation_uncurry he.nonempty_invStruct⟩
  · exact (CatTransfer.homVertexEquiv_symm_ends e).1.trans
      (InfinityFoundations.homVertexEquiv_symm_eq_homOfVertex F)
  · exact (CatTransfer.homVertexEquiv_symm_ends e).2.trans
      (InfinityFoundations.homVertexEquiv_symm_eq_homOfVertex G)

omit [Quasicategory Y] in
/-- An equivalence keeps and reflects limit cones. -/
theorem isFinalCone_comp_iff {E : Y ⟶ Z} (hE : IsEquivalence E) {c : K ⊗ Δ[1] ⟶ Y} {y : Y _⦋0⦌}
    (hy : ι₀ ≫ c = SSet.const y) : IsFinalCone (c ≫ E) (E.app _ y) ↔ IsFinalCone c y := by
  have := hE.1
  have := hE.2.1
  rw [isFinalCone_iff_opCylinder hy, isFinalCone_iff_opCylinder
    (by rw [reassoc_of% hy, SSet.const_comp]), Functor.map_comp, ← Category.assoc]
  refine hE.op.isColimitCocone_comp_iff ?_
  rw [reassoc_of% ι₁_opCylinder, ← Functor.map_comp, hy]
  rfl

omit [Quasicategory Y] in
/-- A functor is excisive exactly when its composite with an equivalence is. -/
theorem isNExcisive_comp_iff_of_isEquivalence (n : ℕ) {F : X ⟶ Y} {E : Y ⟶ Z}
    (hE : IsEquivalence E) : IsNExcisive n (F ≫ E) ↔ IsNExcisive n F := by
  have := hE.1
  have := hE.2.1
  refine forall₂_congr fun q _ ↦ ?_
  rw [IsCartesianCube, IsCartesianCube, isLimitOver_iff_isFinalCone, isLimitOver_iff_isFinalCone,
    ← Category.assoc, ← Category.assoc]
  refine isFinalCone_comp_iff hE ?_
  exact (congrArg (· ≫ q ≫ F) (ι₀_overCone _ _ _)).trans (SSet.const_comp _ _)

end ComplementaryLemmas
