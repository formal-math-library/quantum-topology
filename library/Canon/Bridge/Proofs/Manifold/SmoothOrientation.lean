/-
Orientations of smooth manifolds in the two parts of the library.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation.Basic
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold.Orientation.Pullback
import Canon.Manifold.Orientation.Prod
import Canon.Lemmas.LinearAlgebra.Orientation.Prod
import Canon.Other.Proofs.Manifold.ProductOrientation
import Canon.Other.Proofs.Manifold.StandardOrientation

/-!
# Smooth orientations in the two parts of the library

`Canon.ManifoldOrientation` says with `Canon.PreservesOrientation`, a condition on positive
frames, what `Manifold.Orientation` says with a linear equivalence that carries one ray of top
forms to the other.  The two structures are in bijection, and the bijection respects reversal,
orientation preserving maps, Euclidean spaces and products.

## Main results

* `Manifold.Orientation.otherEquiv`: the two types of orientations of a manifold are equivalent.
* `Manifold.Orientation.preserves_toOther_iff`: preservation of orientation agrees.
-/

open Module
open scoped Manifold Topology ContDiff

noncomputable section

namespace Canon

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- A basis is positive for an orientation exactly when that orientation is its own. -/
theorem isPositiveFrame_basis_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (o : _root_.Orientation ℝ E ι) (b : Basis ι ℝ E) :
    IsPositiveFrame o b ↔ o = b.orientation := by
  refine ⟨fun h => ?_, fun h => h ▸ isPositiveFrame_orientation_self b⟩
  obtain ⟨f, hf, rfl, hpos⟩ := h
  refine (ray_eq_iff hf (b.det_ne_zero)).2 ?_
  rw [f.eq_smul_basis_det b]
  exact SameRay.sameRay_pos_smul_left _ hpos

/-- The product of orientations with first factor first is one operation in both parts of the library. -/
theorem prodOrientation_eq_prod [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (o : _root_.Orientation ℝ E (Fin (finrank ℝ E)))
    (o' : _root_.Orientation ℝ F (Fin (finrank ℝ F))) :
    prodOrientation o o' = _root_.Orientation.prod o o' := by
  have key : prodOrientation (finBasis ℝ E).orientation (finBasis ℝ F).orientation =
      (((finBasis ℝ E).prod (finBasis ℝ F)).reindex
        (_root_.Orientation.finSumFinrankEquiv ℝ E F)).orientation := by
    refine (prodOrientation_rayOfNeZero _ _).trans ?_
    refine (ray_eq_iff _ _).2 ?_
    simp only [prodForm, Basis.det_self, one_mul, one_smul]
    exact SameRay.refl _
  rcases (finBasis ℝ E).orientation_eq_or_eq_neg o with rfl | rfl <;>
    rcases (finBasis ℝ F).orientation_eq_or_eq_neg o' with rfl | rfl <;>
    simp only [prodOrientation_neg_left, prodOrientation_neg_right,
      _root_.Orientation.prod_neg_left, _root_.Orientation.prod_neg_right, key,
      _root_.Orientation.prod_of_iff (oE := (finBasis ℝ E).orientation)
        (oF := (finBasis ℝ F).orientation) ⟨fun _ => rfl, fun _ => rfl⟩]

end Canon

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- The passage from one structure to the other keeps every tangent orientation. -/
@[simp] theorem Orientation.toOther_orient (o : Orientation I M) (x : M) :
    o.toOther.orient x = o.toFun x := rfl

/-- The passage back keeps every tangent orientation. -/
@[simp] theorem Orientation.ofOther_toFun (o : Canon.ManifoldOrientation I M) (x : M) :
    (Orientation.ofOther o).toFun x = o.orient x := rfl

/-- The two types of orientations of a manifold are in bijection. -/
@[simps] def Orientation.otherEquiv : Orientation I M ≃ Canon.ManifoldOrientation I M where
  toFun := Orientation.toOther
  invFun := Orientation.ofOther
  left_inv _ := rfl
  right_inv _ := rfl

/-- Orientation after the round trip from the positive-frame structure. -/
@[simp] theorem Orientation.toOther_ofOther (o : Canon.ManifoldOrientation I M) :
    (Orientation.ofOther o).toOther = o := rfl

/-- Orientation after the round trip to the positive-frame structure. -/
@[simp] theorem Orientation.ofOther_toOther (o : Orientation I M) :
    Orientation.ofOther o.toOther = o := rfl

/-- The bijection of orientations commutes with reversal. -/
@[simp] theorem Orientation.toOther_neg (o : Orientation I M) : (-o).toOther = -o.toOther := rfl

/-- The inverse bijection commutes with reversal. -/
@[simp] theorem Orientation.ofOther_neg (o : Canon.ManifoldOrientation I M) :
    Orientation.ofOther (-o) = -Orientation.ofOther o := rfl

/-- Orientation preserving maps are the same for the two structures. -/
theorem Orientation.preserves_toOther_iff (o : Orientation I M) (o' : Orientation I' M')
    (f : M → M') :
    Canon.IsOrientationPreserving o.toOther o'.toOther f ↔ o.Preserves o' f :=
  forall_congr' fun x => (o.preservesAt_iff_other o' f x).symm

/-- Orientation preserving maps are the same, starting from the positive-frame structures. -/
theorem Orientation.preserves_ofOther_iff (o : Canon.ManifoldOrientation I M)
    (o' : Canon.ManifoldOrientation I' M') (f : M → M') :
    (Orientation.ofOther o).Preserves (Orientation.ofOther o') f ↔
      Canon.IsOrientationPreserving o o' f :=
  ((Orientation.ofOther o).preserves_toOther_iff (Orientation.ofOther o') f).symm

/-- Orientation reversing maps are the same for the two structures. -/
theorem Orientation.reverses_toOther_iff (o : Orientation I M) (o' : Orientation I' M')
    (f : M → M') :
    Canon.IsOrientationReversing o.toOther o'.toOther f ↔ o.Reverses o' f :=
  o.preserves_toOther_iff (-o') f

/-- The constant orientation of a vector space is the same in both parts of the library. -/
@[simp] theorem Orientation.toOther_ofModel (o : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    (Orientation.ofModel 𝓘(ℝ, E) o).toOther = Canon.ManifoldOrientation.ofVectorSpace o := rfl

/-- The standard orientation of Euclidean space is the same in both parts of the library. -/
theorem Orientation.toOther_euclidean (n : ℕ) :
    (Orientation.euclidean n).toOther = Canon.standardOrientation n := by
  ext1
  funext x
  exact (Basis.orientation_reindex _ _).symm

/-- The product orientation of manifolds is the same in both parts of the library. -/
theorem Orientation.toOther_prod (o : Orientation I M) (o' : Orientation I' M') :
    (o.prod o').toOther = o.toOther.prod o'.toOther := by
  ext1
  funext p
  exact (Canon.prodOrientation_eq_prod (E := E) (F := E') _ _).symm

end Manifold
