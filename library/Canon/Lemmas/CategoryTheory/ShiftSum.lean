/-
Dimensions of direct sums of shifts of a complex of rational vector spaces.
-/
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Homology.Single
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Direct sums of shifts of complexes of rational vector spaces

The category of cochain complexes of vector spaces over `ℚ` is preadditive, has finite direct
sums, and has the shift `x ↦ x⟦t⟧` with `(x⟦t⟧).X b = x.X (b + t)`.  This file computes the
dimension, in every degree, of a finite direct sum of shifts of one complex, and in particular
of the complex `ℚ` placed in degree `0`.

## Main results

* `CategoryTheory.ShiftSum.finrank_biproduct_shift_X`: the dimension of the degree `b` part of
  `⨁ₖ x⟦s k⟧` is the sum of the dimensions of the `x.X (b + s k)`.
* `CategoryTheory.ShiftSum.finrank_biproduct_shift_rationalLine_X`: for `x` the complex `ℚ` in
  degree `0` it is the number of the `k` with `b + s k = 0`.
-/

namespace CategoryTheory.ShiftSum

open Limits

/-- The category of cochain complexes of vector spaces over `ℚ` has finite direct sums. -/
theorem hasFiniteBiproducts_cochainComplex :
    HasFiniteBiproducts (CochainComplex (ModuleCat.{0} ℚ) ℤ) :=
  HasFiniteBiproducts.of_hasFiniteProducts

attribute [local instance] hasFiniteBiproducts_cochainComplex

/-- For a complex `x` of finite-dimensional vector spaces over `ℚ` and integers `s 0, …`, the
dimension of the degree `b` part of the direct sum of the shifts `x⟦s k⟧` is the sum of the
dimensions of the parts of `x` of degree `b + s k`. -/
theorem finrank_biproduct_shift_X {n : ℕ} (s : Fin n → ℤ)
    (x : CochainComplex (ModuleCat.{0} ℚ) ℤ) [∀ i, Module.Finite ℚ (x.X i)] (b : ℤ) :
    Module.finrank ℚ ((⨁ fun k => x⟦s k⟧).X b) = ∑ k, Module.finrank ℚ (x.X (b + s k)) := by
  let F := HomologicalComplex.eval (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) b
  let f : Fin n → CochainComplex (ModuleCat.{0} ℚ) ℤ := fun k => x⟦s k⟧
  have e₁ : F.obj (⨁ f) ≅ ⨁ (F.obj ∘ f) := F.mapBiproduct f
  have e₂ : (⨁ (F.obj ∘ f)) ≅ ModuleCat.of ℚ (∀ k, (F.obj ∘ f) k) := ModuleCat.biproductIsoPi _
  have h := (e₁ ≪≫ e₂).toLinearEquiv.finrank_eq
  have : ∀ k, Module.Finite ℚ ((F.obj ∘ f) k) := fun k =>
    inferInstanceAs (Module.Finite ℚ (x.X (b + s k)))
  have : ∀ k, Module.Free ℚ ((F.obj ∘ f) k) := fun k =>
    inferInstanceAs (Module.Free ℚ (x.X (b + s k)))
  rw [Module.finrank_pi_fintype] at h
  exact h

/-- The complex of vector spaces over `ℚ` with `ℚ` in degree `0` and zero in the other
degrees. -/
noncomputable def rationalLine : CochainComplex (ModuleCat.{0} ℚ) ℤ :=
  (HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) 0).obj (ModuleCat.of ℚ ℚ)

/-- The complex `rationalLine` has dimension `1` in degree `0` and `0` in the other degrees. -/
theorem finrank_rationalLine_X (i : ℤ) :
    Module.finrank ℚ (rationalLine.X i) = if i = 0 then 1 else 0 := by
  split_ifs with h
  · subst h
    have e : rationalLine.X 0 ≅ ModuleCat.of ℚ ℚ :=
      HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℚ ℚ)
    rw [e.toLinearEquiv.finrank_eq]
    exact Module.finrank_self ℚ
  · have hz : IsZero (rationalLine.X i) :=
      HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (ModuleCat.of ℚ ℚ) i h
    have : Subsingleton (rationalLine.X i) := ModuleCat.subsingleton_of_isZero hz
    exact Module.finrank_zero_of_subsingleton

/-- The parts of the complex `rationalLine` are finite-dimensional. -/
theorem finite_rationalLine_X (i : ℤ) : Module.Finite ℚ (rationalLine.X i) := by
  by_cases h : i = 0
  · exact Module.finite_of_finrank_pos (by rw [finrank_rationalLine_X, if_pos h]; exact one_pos)
  · have hz : IsZero (rationalLine.X i) :=
      HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (ModuleCat.of ℚ ℚ) i h
    have : Subsingleton (rationalLine.X i) := ModuleCat.subsingleton_of_isZero hz
    exact Module.Finite.of_finite

attribute [local instance] finite_rationalLine_X

/-- For integers `s 0, …`, the dimension of the degree `b` part of the direct sum of the shifts
`rationalLine⟦s k⟧` is the number of the `k` with `b + s k = 0`. -/
theorem finrank_biproduct_shift_rationalLine_X {n : ℕ} (s : Fin n → ℤ) (b : ℤ) :
    Module.finrank ℚ ((⨁ fun k => rationalLine⟦s k⟧).X b) =
      (Finset.univ.filter fun k => b + s k = 0).card := by
  rw [finrank_biproduct_shift_X, Finset.card_filter]
  exact Finset.sum_congr rfl fun k _ => finrank_rationalLine_X _

end CategoryTheory.ShiftSum
