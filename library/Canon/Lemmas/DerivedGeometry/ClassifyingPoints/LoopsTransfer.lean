import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.QuotientFibre
import Canon.Lemmas.DerivedGeometry.MappingPrestack.SliceEdges
import Canon.Lemmas.InfinityCat.LocalRigidification
import Canon.Lemmas.InfinityCat.PathReplacementFibration
import Canon.Lemmas.InfinityCat.SlicePairsInitial
import Canon.Lemmas.InfinityCat.UniversalMapUnique

/-!
# The loops of classifying stacks do not depend on the universal map

Composing a map from the points of `pt/G` with a trivial fibration composes the pairs of arrows of
trivial torsors with the induced map, so it neither creates nor destroys the property that the
loops at the trivial torsor are `G`.  Two universal maps are the composites of one map with the
two projections of a fibre product by paths, both trivial fibrations, so they have this property
together.

## Main results

* `DerivedGeometry.torsorArrows_slicePairsMap`: the pairs of a composite.
* `DerivedGeometry.isInitialOver_torsorArrows_iff_of_isUniversalMapTo`: the theorem.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet InfinityCat InfinityCat.LeftLocalization SSet.ArrowRetraction
open InfinityCat.CatTransfer

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {W S : Over (animatedAlgebras k)} (η : classifyingPoints k H ⟶ W) (r : W ⟶ S)

/-- The arrows out of the trivial torsor of a composite. -/
theorem torsorSlice_sliceMap :
    torsorSlice H η ≫ sliceMap r.left (torsorVertex H η) = torsorSlice H (η ≫ r) := by
  refine slice_hom_ext ?_
  rw [MonoidalCategory.whiskerLeft_comp_assoc, sliceMap_sliceEval, torsorSlice, torsorSlice,
    ← Category.assoc, whiskerLeft_sliceLift_sliceEval]
  refine Eq.trans ?_ (whiskerLeft_sliceLift_sliceEval _ _).symm
  simp only [Category.assoc]
  rfl

/-- The pairs of arrows of trivial torsors of a composite. -/
theorem torsorArrows_slicePairsMap :
    torsorArrows η ≫ slicePairsMap r.left (torsorVertex H η) = torsorArrows (η ≫ r) := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (torsorArrows η ≫ ·) (pullback.lift_fst _ _ _)).trans ?_
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ sliceMap r.left _)
      (pullback.lift_fst _ _ _))).trans ?_
    exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (torsorSlice_sliceMap η r)).trans (pullback.lift_fst _ _ _).symm)
  · refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (torsorArrows η ≫ ·) (pullback.lift_snd _ _ _)).trans ?_
    refine ((Category.assoc _ _ _).symm.trans (congrArg
      (· ≫ (ihom (Δ[1] : SSet.{u + 1})).map r.left) (pullback.lift_snd _ _ _))).trans ?_
    refine Eq.trans ?_ (pullback.lift_snd _ _ _).symm
    refine toHomotopy_injective ?_
    rw [toHomotopy, MonoidalClosed.uncurry_natural_right]
    simp only [torsorArrow, toArrows, MonoidalClosed.uncurry_curry, toHomotopy, Category.assoc]
    rfl

variable {r} in
/-- Composing with a trivial fibration keeps and reflects the loops at the trivial torsor. -/
theorem isInitialOver_torsorArrows_comp_iff (hr : trivialFibrations r.left)
    (R : TrivialTorsors k H) :
    IsInitialOver (slicePairsSource (torsorVertex H (η ≫ r)))
        ((torsorArrows (η ≫ r)).app _ (universalPair R)) ↔
      IsInitialOver (slicePairsSource (torsorVertex H η))
        ((torsorArrows η).app _ (universalPair R)) := by
  rw [← torsorArrows_slicePairsMap η r]
  exact isInitialOver_slicePairsMap_iff hr _ _

/-- **The loops at the trivial torsor do not depend on the universal map.** -/
theorem isInitialOver_torsorArrows_iff_of_isUniversalMapTo {W₁ : Over (animatedAlgebras k)}
    {η₁ : classifyingPoints k H ⟶ W₁} (hη : IsUniversalMapTo IsDerivedStack η)
    (hη₁ : IsUniversalMapTo IsDerivedStack η₁) (R : TrivialTorsors k H) :
    IsInitialOver (slicePairsSource (torsorVertex H η))
        ((torsorArrows η).app _ (universalPair R)) ↔
      IsInitialOver (slicePairsSource (torsorVertex H η₁))
        ((torsorArrows η₁).app _ (universalPair R)) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨e, he, h⟩ := hη₁.exists_isEquivalenceOver hη
  obtain ⟨l, hl, hl₁⟩ := pathFibreProduct.exists_map_of_areNaturallyEquivalentOver (f := 𝟙 W)
    (g := e) η η₁ (by
      rw [Category.comp_id]
      exact areNaturallyEquivalentOver_symm hη.1.isCoCartesianFibration h)
  have h₀ := isInitialOver_torsorArrows_comp_iff l
    (pathFibreProduct.rlp_monomorphisms_fst_id_of_isEquivalenceOver hη₁.1 hη.1 e he) R
  have h₁ := isInitialOver_torsorArrows_comp_iff l
    (pathFibreProduct.trivialFibrations_snd_id e hη.1) R
  rw [hl] at h₀
  rw [hl₁] at h₁
  exact h₀.trans h₁.symm

end DerivedGeometry
