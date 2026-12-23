import Canon.ClassicalLanglands.StackLineBundle.TensorPower
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.BundleLine
import Canon.Lemmas.ClassicalLanglands.SquareRoot.StackConst

/-!
# Classes of tensor powers of line bundles on a stack

The tensor powers of a line bundle are line bundles, with the powers of its class.

## Main results

* `AlgebraicGeometry.StackModule.IsLineBundle.class_tensorPow`.
-/

noncomputable section

universe u v w

open CategoryTheory Limits

namespace AlgebraicGeometry.StackModule

open Scheme.Modules hiding pullback

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over B}

/-- The structure sheaf of the base is a line. -/
theorem isLocallyFreeOfRank_one_structureModule (X : Scheme.{u}) :
    IsLocallyFreeOfRank 1 (structureModule X) :=
  isLocallyFreeOfRank_of_frames fun _ => ⟨⊤, _, trivial, isFrame_structureModule ⊤⟩

variable (π) in
/-- The constant structure sheaf has the trivial class. -/
theorem constClass_structureModule :
    constClass π (isLocallyFreeOfRank_one_structureModule B) = 1 := by
  refine mul_eq_left.1 ((constClass_tensor (π := π) (isLocallyFreeOfRank_one_structureModule B)
    (isLocallyFreeOfRank_one_structureModule B)).symm.trans ?_)
  exact constClass_congr _ _ (tensorUnitIso (structureModule B))

/-- A tensor power of a line bundle is a line bundle. -/
theorem IsLineBundle.tensorPow {L : StackModule π} (hL : L.IsLineBundle) :
    ∀ m, (L.tensorPow m).IsLineBundle
  | 0 => isLineBundle_const π (isLocallyFreeOfRank_one_structureModule B)
  | m + 1 => (IsLineBundle.tensorPow hL m).tensor hL

/-- The class of a tensor power is the power of the class. -/
theorem IsLineBundle.class_tensorPow {L : StackModule π} (hL : L.IsLineBundle) :
    ∀ m, (hL.tensorPow m).class = hL.class ^ m
  | 0 => (constClass_structureModule π).trans (pow_zero _).symm
  | m + 1 => by
    rw [pow_succ, ← class_tensorPow hL m]
    exact IsLineBundle.class_eq_mul _ (hL.tensorPow m) hL (Iso.refl _)

/-- The powers of a square are the even powers. -/
theorem IsLineBundle.nonempty_tensorPow_tensor_self {L : StackModule π} (hL : L.IsLineBundle)
    (m : ℕ) : Nonempty ((L.tensor L).tensorPow m ≅ L.tensorPow (m * 2)) := by
  refine ((hL.tensor hL).tensorPow m |>.class_eq_iff (hL.tensorPow (m * 2))).1 ?_
  rw [(hL.tensor hL).class_tensorPow, hL.class_tensorPow,
    IsLineBundle.class_eq_mul (hL.tensor hL) hL hL (Iso.refl _), pow_mul', sq]

end AlgebraicGeometry.StackModule

end
