/-
A unit connection determinant makes the shifted linear relations injective.
-/
import Canon.KnotFloer.Proofs.Fibred.StateParity
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Unit determinants and shifted relations

Laurent polynomials modulo two act on integer sequences, the variable by the shift.  If the
determinant of the connection matrix is a unit, the only family of sequences that satisfies the
shifted relation of every zero of index two is zero.

## Main results

* `FarFloer.FibredDetection.eq_zero_of_isUnit_det`
-/

noncomputable section

open Canon Canon.Sutured
open scoped Manifold ContDiff LaurentPolynomial

namespace FarFloer.FibredDetection

/-- The action of a power of the variable on integer sequences. -/
def shiftPower : Multiplicative ℤ →* Module.End (ZMod 2) (ℤ → ZMod 2) where
  toFun d :=
    { toFun := fun v m => v (m - Multiplicative.toAdd d)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun v => funext fun m => by simp
  map_mul' d e := LinearMap.ext fun v => funext fun m => by
    simp [sub_sub]

/-- The action of Laurent polynomials on integer sequences. -/
def shiftAction : (ZMod 2)[T;T⁻¹] →ₐ[ZMod 2] Module.End (ZMod 2) (ℤ → ZMod 2) :=
  AddMonoidAlgebra.lift (ZMod 2) (Module.End (ZMod 2) (ℤ → ZMod 2)) ℤ shiftPower

/-- A power of the variable shifts. -/
theorem shiftAction_natCast_mul_T (n : ℕ) (d : ℤ) (v : ℤ → ZMod 2) (m : ℤ) :
    shiftAction ((n : (ZMod 2)[T;T⁻¹]) * LaurentPolynomial.T d) v m = (n : ZMod 2) * v (m - d) := by
  rw [← nsmul_eq_mul, map_nsmul, LinearMap.smul_apply, Pi.smul_apply, nsmul_eq_mul]
  congr 1
  show AddMonoidAlgebra.lift (ZMod 2) _ ℤ shiftPower (AddMonoidAlgebra.single d (1 : ZMod 2)) v m =
    v (m - d)
  rw [AddMonoidAlgebra.lift_single, one_smul]
  rfl

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {h s : N → ℝ}

/-- **Unit determinant.** With a unit determinant no non-zero family satisfies all relations. -/
theorem eq_zero_of_isUnit_det (F : SideFlow o h s) (δ : Fin F.size → Fin F.size → ℤ)
    (hdet : IsUnit (connectionMatrix F δ).det) (u : Fin F.size → ℤ → ZMod 2)
    (hrel : ∀ j m, ∑ i, ((connectionOrbits F i j).ncard : ZMod 2) * u i (m - δ i j) = 0) :
    u = 0 := by
  have h1 : ∀ j, ∑ i, shiftAction (connectionMatrix F δ i j) (u i) = 0 := fun j =>
      funext fun m => by
    simp only [Finset.sum_apply, connectionMatrix, Matrix.of_apply, shiftAction_natCast_mul_T,
      Pi.zero_apply]
    exact hrel j m
  funext k
  have h2 : shiftAction (connectionMatrix F δ).det (u k) = 0 := by
    calc shiftAction (connectionMatrix F δ).det (u k)
        = ∑ i, shiftAction ((connectionMatrix F δ * (connectionMatrix F δ).adjugate) i k)
            (u i) := by
          rw [Matrix.mul_adjugate, Finset.sum_eq_single k (fun i _ hik => by
            simp [Matrix.one_apply_ne hik]) (by simp)]
          simp
      _ = ∑ j, shiftAction ((connectionMatrix F δ).adjugate j k)
            (∑ i, shiftAction (connectionMatrix F δ i j) (u i)) := by
          simp only [Matrix.mul_apply, map_sum, LinearMap.sum_apply]
          rw [Finset.sum_comm]
          simp_rw [mul_comm (connectionMatrix F δ _ _), map_mul, Module.End.mul_apply]
      _ = 0 := by simp [h1]
  obtain ⟨w, hw⟩ := hdet
  have h3 : shiftAction ((↑w⁻¹ : (ZMod 2)[T;T⁻¹]) * (connectionMatrix F δ).det) (u k) = 0 := by
    rw [map_mul, Module.End.mul_apply, h2, map_zero]
  rw [← hw, Units.inv_mul, map_one] at h3
  simpa using h3

end FarFloer.FibredDetection
