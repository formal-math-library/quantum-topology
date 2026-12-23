import Canon.ClassicalLanglands.DModule.InverseImage
import Canon.Lemmas.ClassicalLanglands.SixOperations.ComponentShiftProperties

/-!
# The extraordinary inverse image vanishes where the derived inverse image does

A componentwise shift has the opposite one as inverse, so it reflects zero objects.  Hence `f^!`
and `Lf^*` kill the same complexes.

## Main results

* `ClassicalLanglands.isZero_componentShift_iff`
* `ClassicalLanglands.isZero_shriekPullback_iff`
-/

universe w w' u t

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace DerivedGeometry

namespace ClassicalLanglands

/-- A componentwise shift reflects and preserves zero objects. -/
theorem isZero_componentShift_iff {X : TopCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} [CompactSpace X] {ι : Type t}
    {W : ι → Opens X} (hdisj : Pairwise fun i j => W i ⊓ W j = ⊥) (hcov : ⨆ i, W i = ⊤)
    [HasDerivedCategory.{w} (SheafOfModules.{u} R)] (d : ι → ℤ)
    (A : DerivedCategory (SheafOfModules.{u} R)) :
    IsZero ((componentShift R hdisj hcov d).obj A) ↔ IsZero A := by
  have hback : ∀ (e : ι → ℤ) (B : DerivedCategory (SheafOfModules.{u} R)),
      IsZero B → IsZero ((componentShift R hdisj hcov e).obj B) := fun e B hB => by
    have := finite_nonempty_of_cover hdisj hcov
    refine (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ fun i => ?_)
    refine IsZero.eq_of_tgt ?_ _ _
    have := preservesHomology_extendFromOpen R (isClosed_of_cover hdisj hcov i.1)
    have := (extendFromOpen (W i.1) R).preservesFiniteLimits_of_preservesHomology
    have := (extendFromOpen (W i.1) R).preservesFiniteColimits_of_preservesHomology
    exact (shiftFunctor _ _).map_isZero
      ((extendFromOpen (W i.1) R).mapDerivedCategory.map_isZero hB)
  refine ⟨fun h => ?_, hback d A⟩
  have := fun i => HasDerivedCategory.standard (SheafOfModules.{u} (restrictSheafRing (W i) R))
  exact (hback (fun i => -d i) _ h).of_iso
    (((componentShiftAddIso hdisj hcov d fun i => -d i) ≪≫
      componentShiftCongr hdisj hcov (fun i _ => add_neg_cancel (d i)) ≪≫
      componentShiftZeroIso hdisj hcov).app A).symm

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))}
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- `f^! M` is zero exactly when `Lf^* M` is. -/
theorem isZero_shriekPullback_iff (f : X ⟶ Y) [Smooth X.hom] [Smooth Y.hom] [QuasiCompact X.hom]
    (M : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y))) :
    IsZero ((shriekPullback f).obj M) ↔ IsZero ((derivedInverseImage f).obj M) := by
  have : CompactSpace X.left := compactSpace_of_quasiCompact X
  unfold shriekPullback
  rw [Functor.comp_obj]
  exact isZero_componentShift_iff (pairwise_disjoint_dimensionPairLocus f)
    (iSup_dimensionPairLocus f) _ ((derivedInverseImage f).obj M)

end ClassicalLanglands
