/-
Intersection numbers are the values of a bilinear form.
-/
import Canon.Knot.Solvable.Statements.IntersectionNumber.Witnesses.NumberChange
import Canon.Lemmas.MixedLemmas.Duality.Number
import Canon.Lemmas.MixedLemmas.HalfSolvable.NumberSymmetry
import Mathlib.LinearAlgebra.BilinearForm.Basic

/-!
# The intersection form of an oriented manifold

The intersection numbers of the middle classes of an oriented manifold, with or without boundary,
compact or not, are the values of a bilinear form.

## Main results

* `MixedLemmas.exists_bilinForm_isIntersectionNumber`
-/

open AlgebraicTopology CategoryTheory TopManifold

noncomputable section

namespace MixedLemmas

/-- **The intersection form.**  The intersection numbers are the values of a bilinear form, which is
symmetric or skew-symmetric. -/
theorem exists_bilinForm_isIntersectionNumber {X : Type} [TopologicalSpace X] {k : ℕ}
    (hX : IsTopologicalManifold (k + k) X) (hk : 0 < k) (o : Orientation (k + k) X) :
    ∃ B : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)),
      (∀ x y, B y x = (-1) ^ k * B x y) ∧ ∀ x y m, IsIntersectionNumber o x y m ↔ m = B x y := by
  choose B hB using exists_isIntersectionNumber hX hk o
  have hu : ∀ {x y m}, IsIntersectionNumber o x y m → B x y = m := fun h' => (hB _ _).eq hX hk h'
  have hs : ∀ x y, B y x = (-1) ^ k * B x y := fun x y => (hB x y).symm hX hk (hB y x)
  have hadd : ∀ x y y', B x (y + y') = B x y + B x y' := fun x y y' =>
    hu ((hB x y).add_right hX hk (hB x y'))
  have hadd' : ∀ x x' y, B (x + x') y = B x y + B x' y := fun x x' y => by
    rw [hs, hadd, mul_add, ← hs, ← hs]
  -- the scalars of the module are the multiples of its group
  have hsm := int_smul_eq_zsmul (ModuleCat.isModule (((singularHomologyFunctor
    (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)))
  exact ⟨LinearMap.mk₂ ℤ B hadd'
      (fun n x y => (congrArg (B · y) (hsm n x)).trans (hu ((hB x y).zsmul_left n)))
      hadd fun n x y => (congrArg (B x) (hsm n y)).trans (hu ((hB x y).zsmul_right n)),
    hs, fun x y m => ⟨fun h' => (hu h').symm, fun h' => h' ▸ hB x y⟩⟩

end MixedLemmas
