/-
The potential of an oper for SL₂.
-/
import Canon.RingTheory.LaurentSeries.Derivation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The potential of an oper for `SL₂`

Let `D` be a derivation of a commutative ring in which two is invertible.  A connection `D + M` on
the trivial bundle of rank two, where `M` has trace zero and an invertible entry in the lower left
corner, is equivalent to an equation of second order without a term of first order.  Its
coefficient is the potential of `M`.  Gauge transformations by upper triangular matrices do not
change it (`potential_eq_of_gauge`).

On the punctured disc this gives a form with a pole that extends to the disc after a gauge
transformation (`exists_gauge_disc`), and one that does not extend (`not_exists_gauge_disc`).
-/

noncomputable section

namespace ComplementaryLemmas.OperPotential

variable {k S : Type*} [CommRing k] [CommRing S] [Algebra k S] (D : Derivation k S S) (c : S)

/-- The potential of the second order equation of a connection `∂ + M` on a bundle of rank two,
where `c` is the half of one. -/
def potential (M : Matrix (Fin 2) (Fin 2) S) : S :=
  (M 0 0 - c * (D (M 1 0) * Ring.inverse (M 1 0))) ^ 2 +
    D (M 0 0 - c * (D (M 1 0) * Ring.inverse (M 1 0))) + M 0 1 * M 1 0

/-- **Gauge equivalent forms have the same potential.** -/
theorem potential_eq_of_gauge (hc : 2 * c = 1) {M M' g : Matrix (Fin 2) (Fin 2) S}
    (hM : M.trace = 0) (hr : IsUnit (M 1 0)) (hg : g 1 0 = 0)
    (hdet : g.det = 1) (h : M' * g = g * M - g.map D) :
    potential D c M' = potential D c M := by
  have h00 := congr_fun (congr_fun h 0) 0
  have h01 := congr_fun (congr_fun h 0) 1
  have h10 := congr_fun (congr_fun h 1) 0
  rw [Matrix.trace_fin_two] at hM
  rw [Matrix.det_fin_two, hg, mul_zero, sub_zero] at hdet
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.map_apply, hg, mul_zero,
    add_zero, zero_mul, zero_add, map_zero, sub_zero] at h00 h01 h10
  generalize g 0 0 = a at *
  generalize g 0 1 = b at *
  generalize g 1 1 = d at *
  have hD : D a * d + a * D d = 0 := by
    have := congr_arg D hdet
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at this
    linear_combination this
  obtain ⟨r, hr⟩ := hr
  have hr1 : M' 1 0 = d ^ 2 * r := by
    rw [hr]
    linear_combination d * h10 - M' 1 0 * hdet
  have hinv : Ring.inverse (M 1 0) = ↑r⁻¹ := by rw [← hr, Ring.inverse_unit]
  have hinv' : Ring.inverse (M' 1 0) = a ^ 2 * ↑r⁻¹ := by
    have h1 := r.mul_inv
    have h2 : d ^ 2 * r * (a ^ 2 * ↑r⁻¹) = 1 := by
      linear_combination (a * d + 1) * r * ↑r⁻¹ * hdet + h1
    rw [hr1]
    exact Ring.inverse_unit (⟨d ^ 2 * r, a ^ 2 * ↑r⁻¹, h2, by rw [mul_comm, h2]⟩ : Sˣ)
  have hp : M' 0 0 = M 0 0 + b * d * r - d * D a := by
    rw [hr]
    linear_combination d * h00 - M' 0 0 * hdet + M 0 0 * hdet
  have hDr : D (M' 1 0) = d ^ 2 * D r + 2 * d * r * D d := by
    rw [hr1, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  have hP : M' 0 0 - c * (D (M' 1 0) * Ring.inverse (M' 1 0)) =
      M 0 0 - c * (D (M 1 0) * Ring.inverse (M 1 0)) + b * d * r := by
    have h1 := r.mul_inv
    rw [hinv, hinv', hp, hDr, ← hr]
    linear_combination -hD - c * D r * ↑r⁻¹ * (a * d + 1) * hdet - a * D d * hc -
      2 * c * a * D d * (r * ↑r⁻¹ * hdet + h1)
  rw [potential, potential, hP, map_add, Derivation.leibniz, Derivation.leibniz]
  simp only [smul_eq_mul]
  have hDr' : D (M 1 0) * Ring.inverse (M 1 0) * r = D r := by
    rw [hinv, ← hr, Units.inv_mul_cancel_right]
  rw [hr1, ← hr] at *
  linear_combination d * r * h01 - d * r * b * hp + d * r * b * hM + M 0 1 * r * hdet -
    2 * c * b * d * hDr' - b * d * D r * hc + r * b * d * hD - r * b * D d * hdet

/-- The potential of a form over a subring that is stable under the derivation lies in the
subring. -/
theorem potential_map_mem {O : Type*} [CommRing O] (φ : O →+* S)
    (hD : ∀ x, D (φ x) ∈ φ.range) (c : O) {M : Matrix (Fin 2) (Fin 2) O} (hr : IsUnit (M 1 0)) :
    potential D (φ c) (M.map φ) ∈ φ.range := by
  obtain ⟨r, hr⟩ := hr
  have h1 : Ring.inverse ((M.map φ) 1 0) = φ ↑r⁻¹ := by
    rw [Matrix.map_apply, ← hr]
    exact Ring.inverse_unit (Units.map φ.toMonoidHom r)
  have h2 : (M.map φ) 0 0 - φ c * (D ((M.map φ) 1 0) * Ring.inverse ((M.map φ) 1 0)) ∈ φ.range := by
    rw [h1]
    exact sub_mem (φ.mem_range_self _) (mul_mem (φ.mem_range_self _)
      (mul_mem (hD _) (φ.mem_range_self _)))
  obtain ⟨P, hP⟩ := h2
  rw [potential, ← hP]
  exact add_mem (add_mem (pow_mem (φ.mem_range_self _) 2) (hD _))
    (mul_mem (φ.mem_range_self _) (φ.mem_range_self _))

section Disc

open scoped LaurentSeries PowerSeries

open LaurentSeries HahnSeries

variable (k : Type*) [Field k]

/-- A form with a pole that is gauge equivalent to a form without one. -/
theorem exists_gauge_disc : ∃ g : Matrix (Fin 2) (Fin 2) k⸨X⸩, g 1 0 = 0 ∧ g.det = 1 ∧
    !![single (-1) 1, 0; 1, -single (-1) 1] * g =
      g * (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧).map (ofPowerSeries ℤ k) -
        g.map (derivationT k k) := by
  refine ⟨!![1, single (-1) 1; 0, 1], rfl, by simp [Matrix.det_fin_two], ?_⟩
  ext i j : 2
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  all_goals simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- A form that is not gauge equivalent to a form without a pole. -/
theorem not_exists_gauge_disc (h2 : (2 : k) ≠ 0) : ¬ ∃ (M : Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (g : Matrix (Fin 2) (Fin 2) k⸨X⸩), M.trace = 0 ∧ IsUnit (M 1 0) ∧ g 1 0 = 0 ∧ g.det = 1 ∧
      !![0, single (-1) 1; 1, 0] * g = g * M.map (ofPowerSeries ℤ k) - g.map (derivationT k k) := by
  rintro ⟨M, g, hM, hr, hg, hdet, h⟩
  have hc : 2 * ofPowerSeries ℤ k (PowerSeries.C 2⁻¹) = 1 := by
    rw [← map_ofNat (ofPowerSeries ℤ k) 2, ← map_mul, ← map_ofNat (PowerSeries.C (R := k)) 2,
      ← map_mul, mul_inv_cancel₀ h2, map_one, map_one]
  have h1 := potential_eq_of_gauge (derivationT k k) _ hc (M := M.map (ofPowerSeries ℤ k)) (by
    rw [Matrix.trace_fin_two, Matrix.map_apply, Matrix.map_apply, ← map_add,
      ← Matrix.trace_fin_two, hM, map_zero]) (hr.map (ofPowerSeries ℤ k)) hg hdet h
  have h3 : potential (derivationT k k) (ofPowerSeries ℤ k (PowerSeries.C 2⁻¹))
      !![0, single (-1) 1; 1, 0] = single (-1) 1 := by
    simp [potential]
  have hD (f : k⟦X⟧) : derivationT k k (ofPowerSeries ℤ k f) ∈ (ofPowerSeries ℤ k).range := by
    refine ⟨PowerSeries.derivative k f, ?_⟩
    ext m
    rw [derivationT_apply, derivative_apply, hasseDeriv_coeff, Nat.cast_one, Ring.choose_one_right,
      PowerSeries.coeff_coe, PowerSeries.coeff_coe]
    rcases lt_trichotomy m (-1) with h | rfl | h
    · rw [if_pos (by lia), if_pos (by lia), smul_zero]
    · simp
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m by lia)
      rw [if_neg (by lia), if_neg (by lia), Int.natAbs_natCast, PowerSeries.coeff_derivative,
        zsmul_eq_mul, mul_comm]
      norm_cast
  obtain ⟨f, hf⟩ := potential_map_mem (derivationT k k) (ofPowerSeries ℤ k) hD
    (PowerSeries.C 2⁻¹) hr
  rw [← h1, h3] at hf
  have h4 := congr_arg (fun f : k⸨X⸩ => f.coeff (-1)) hf
  rw [PowerSeries.coeff_coe, if_pos (by norm_num), coeff_single_same] at h4
  exact zero_ne_one h4

end Disc

end ComplementaryLemmas.OperPotential
