/-
Tests for the specialised motivic series.
-/
import Canon.Homfly.SymmetricColoured
import Canon.KnotsQuivers.Specialization
import Canon.Lemmas.KnotsQuivers.NormalForm
import Canon.Lemmas.QuiverSeries.PlethysticExp
import Canon.Lemmas.QuiverSeries.RationalForm.Pochhammer
import Canon.Lemmas.QuiverSeries.Specialization
import Mathlib.Algebra.Order.Antidiag.Finsupp
import Mathlib.Data.Fin.VecNotation
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring

/-!
# Tests for the motivic series at `x_i = c_i x`

* it is the motivic series at `x_i = c_i q⁻¹ x`, and shifting all entries changes the framing;
* values in degree zero and one, and at zero multipliers;
* the quiver of the unknot: two vertices, one loop at the second.
-/

noncomputable section

namespace KnotsQuivers.SpecializationSanity

open Homfly

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The variable `q` is no root of unity. -/
lemma q_sq_pow_ne_one {m : ℕ} (hm : 0 < m) : ((AQField.q : AQField) ^ 2) ^ m ≠ 1 := by
  intro h
  rw [← pow_mul] at h
  have h2 : (Polynomial.X ^ (2 * m) : Polynomial ℚ) = 1 := AQField.aeval_q_injective (by simpa using h)
  have h3 := congrArg Polynomial.natDegree h2
  simp at h3
  omega

/-- The series is the motivic series at `x_i = c_i q⁻¹ x`. -/
theorem eq_motivicSeries (C : Matrix σ σ ℤ) (c : σ → AQField) :
    specializedSeries C c =
      MvPowerSeries.subst (fun i => PowerSeries.C (c i / (AQField.q : AQField)) * PowerSeries.X)
        ((motivicSeries C).map AQField.ofQ) := by
  refine MvPowerSeries.ext fun e => ?_
  rw [QuiverSeries.coeff_specialize, ← PowerSeries.coeff_def (n := e ())
    (Finsupp.unique_single e ▸ by simp), coeff_specializedSeries]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hq : ∀ x : AQField, x * ((AQField.q : AQField) ^ (∑ i, d i))⁻¹ *
      (AQField.q : AQField) ^ (∑ i, d i) = x := fun x => by
    rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ AQField.q.ne_zero), mul_one]
  rw [coeff_motivicSeries]
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, map_mul, map_div₀,
    map_zpow₀, map_neg, map_prod, map_pow, qPochhammerSelf, map_sub, map_one, ofQ_X]
  field_simp [hq]

/-- The specialisation `x_i = (-1) ^ (t i) a ^ (α i) q ^ (l i - 1) x` of the source gives the form
with the multipliers `(-1) ^ (t i) a ^ (α i) q ^ (l i)`. -/
theorem specialization_at_knot (C : Matrix σ σ ℤ) (t : σ → ℕ) (α l : σ → ℤ) :
    specializedSeries C
        (fun i => (((-1) ^ t i * AQField.a ^ α i * AQField.q ^ l i : AQFieldˣ) : AQField)) =
      MvPowerSeries.subst (fun i => PowerSeries.C
        (((-1) ^ t i * AQField.a ^ α i * AQField.q ^ (l i - 1) : AQFieldˣ) : AQField) * PowerSeries.X)
        ((motivicSeries C).map AQField.ofQ) := by
  rw [eq_motivicSeries]
  congr! 4 with i
  simp [zpow_sub₀ AQField.q.ne_zero, mul_div_assoc]

/-- Adding `f` to every entry of `C` is a change of framing: the coefficient of `x ^ r` is
multiplied by `(-q) ^ (f r²)`. -/
theorem framing_shift (C : Matrix σ σ ℤ) (c : σ → AQField) (f : ℤ) (r : ℕ) :
    PowerSeries.coeff r (specializedSeries (C + Matrix.of fun _ _ => f) c) =
      (-(AQField.q : AQField)) ^ (f * r ^ 2) * PowerSeries.coeff r (specializedSeries C c) := by
  rw [coeff_specializedSeries, coeff_specializedSeries, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hr : ∑ i, (d i : ℤ) = r := by
    rw [← (Finset.mem_finsuppAntidiag.1 hd).1]
    push_cast
    rfl
  have : quadraticForm (C + Matrix.of fun _ _ => f) d = f * r ^ 2 + quadraticForm C d := by
    simp only [quadraticForm, dotProduct, Matrix.mulVec, Matrix.add_apply, Matrix.of_apply,
      add_mul, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
    rw [add_comm, ← hr, pow_two, Finset.sum_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [this, zpow_add₀ (neg_ne_zero.2 AQField.q.ne_zero)]
  ring

/-- The constant term is one. -/
theorem coeff_zero (C : Matrix σ σ ℤ) (c : σ → AQField) :
    PowerSeries.coeff 0 (specializedSeries C c) = 1 := by
  rw [coeff_specializedSeries, Finset.finsuppAntidiag_zero]
  simp [quadraticForm, qPochhammerSelf, dotProduct]

/-- With all multipliers zero the series is one. -/
theorem at_zero (C : Matrix σ σ ℤ) : specializedSeries C 0 = 1 := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [coeff_zero]
  rw [coeff_specializedSeries, PowerSeries.coeff_one, if_neg hn, Finset.sum_eq_zero]
  intro d hd
  simp only [Finset.mem_finsuppAntidiag] at hd
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hd.1.trans_ne hn)
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero, zero_div]

/-- One vertex with `m` loops in degree one. -/
theorem coeff_one (m : ℤ) (c : Fin 1 → AQField) :
    PowerSeries.coeff 1 (specializedSeries !![m] c) =
      c 0 * ((-(AQField.q : AQField)) ^ m / (1 - (AQField.q : AQField) ^ 2)) := by
  have hset : (Finset.univ : Finset (Fin 1)).finsuppAntidiag 1 = {Finsupp.single 0 1} := by
    ext d
    simp [Finset.mem_finsuppAntidiag, Finsupp.ext_iff, Fin.forall_fin_one]
    exact fun h => Or.inr (Finset.ext fun i => by simp [Fin.eq_zero i, h])
  rw [coeff_specializedSeries, hset, Finset.sum_singleton]
  simp [quadraticForm, qPochhammerSelf, dotProduct, Matrix.mulVec]
  ring

/-- For one vertex without loops the motivic series at `x_1 = q⁻¹ x` has `1 / (1 - q²)` in degree
one: its factor `q` cancels the `q⁻¹`. -/
theorem coeff_one_at_inv_q :
    PowerSeries.coeff 1 (MvPowerSeries.subst
      (fun _ : Fin 1 => PowerSeries.C (1 / (AQField.q : AQField)) * PowerSeries.X)
      ((motivicSeries !![0]).map AQField.ofQ)) = 1 / (1 - (AQField.q : AQField) ^ 2) := by
  exact (congrArg _ (eq_motivicSeries !![0] 1)).symm.trans (by rw [coeff_one]; simp)

/-- The unreduced invariant of the unknot is `a ^ (-r) q ^ r (a²; q²)_r / (q²; q²)_r`. -/
lemma symmetricUnknotValue_eq (r : ℕ) : symmetricUnknotValue r =
    (AQField.q : AQField) ^ r / (AQField.a : AQField) ^ r *
      Ring.qPochhammer ((AQField.a : AQField) ^ 2) ((AQField.q : AQField) ^ 2) r /
        qPochhammerSelf ((AQField.q : AQField) ^ 2) r := by
  induction r with
  | zero => simp [symmetricUnknotValue, Ring.qPochhammer]
  | succ r ih =>
    rw [symmetricUnknotValue] at ih ⊢
    rw [Finset.prod_range_succ, ih, QuiverSeries.qPochhammerSelf_succ',
      show Ring.qPochhammer ((AQField.a : AQField) ^ 2) ((AQField.q : AQField) ^ 2) (r + 1) =
        Ring.qPochhammer ((AQField.a : AQField) ^ 2) ((AQField.q : AQField) ^ 2) r *
          (1 - (AQField.a : AQField) ^ 2 * ((AQField.q : AQField) ^ 2) ^ r) from
      Finset.prod_range_succ _ _]
    have hq : (AQField.q : AQField) ≠ 0 := AQField.q.ne_zero
    have ha : (AQField.a : AQField) ≠ 0 := AQField.a.ne_zero
    have hf : (((AQField.a * AQField.q ^ r : AQFieldˣ) : AQField) -
        ↑(AQField.a * AQField.q ^ r)⁻¹) /
        (((AQField.q ^ (r + 1) : AQFieldˣ) : AQField) - ↑(AQField.q ^ (r + 1))⁻¹) =
        (AQField.q : AQField) / (AQField.a : AQField) *
          ((1 - (AQField.a : AQField) ^ 2 * ((AQField.q : AQField) ^ 2) ^ r) /
            (1 - ((AQField.q : AQField) ^ 2) ^ (r + 1))) := by
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
      have h1 : 1 - ((AQField.q : AQField) ^ 2) ^ (r + 1) ≠ 0 :=
        sub_ne_zero.2 (q_sq_pow_ne_one r.succ_pos).symm
      have h2 : (AQField.q : AQField) ^ (r + 1) - ((AQField.q : AQField) ^ (r + 1))⁻¹ ≠ 0 := by
        intro h
        apply h1
        field_simp at h
        linear_combination -h
      rw [div_eq_iff h2]
      field_simp
      ring
    rw [hf, pow_succ, pow_succ]
    have h1 : 1 - ((AQField.q : AQField) ^ 2) ^ (r + 1) ≠ 0 :=
      sub_ne_zero.2 (q_sq_pow_ne_one r.succ_pos).symm
    field_simp
    ring

/-- The quiver of the unknot has two vertices and one loop, at the second. -/
theorem unknot : specializedSeries !![0, 0; 0, 1]
    ![((AQField.a ^ (-1 : ℤ) * AQField.q ^ (1 : ℤ) : AQFieldˣ) : AQField),
      ((AQField.a ^ (1 : ℤ) * AQField.q ^ (0 : ℤ) : AQFieldˣ) : AQField)] =
    PowerSeries.mk symmetricUnknotValue := by
  ext n
  have hp : ∀ m, 0 < m → ((AQField.q : AQField) ^ 2) ^ m ≠ 1 := fun m hm => q_sq_pow_ne_one hm
  rw [PowerSeries.coeff_mk, symmetricUnknotValue_eq, coeff_specializedSeries]
  have hsum := QuiverSeries.qPochhammer_eq_sum_pochCoeff (A := AQField) hp
    ((AQField.a : AQField) ^ 2) n
  rw [Algebra.algebraMap_self, RingHom.id_apply] at hsum
  simp only [RingHom.id_apply] at hsum
  rw [hsum, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_nbij' (fun d => d 1)
    (fun u => Finsupp.equivFunOnFinite.symm ![n - u, u]) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    simp [Finset.mem_finsuppAntidiag, Fin.sum_univ_two] at hd
    simp
    omega
  · intro u hu
    simp at hu
    simp [Finset.mem_finsuppAntidiag, Fin.sum_univ_two]
    omega
  · intro d hd
    simp [Finset.mem_finsuppAntidiag, Fin.sum_univ_two] at hd
    ext i
    fin_cases i <;> simp <;> omega
  · intro u hu
    simp
  · intro d hd
    simp [Finset.mem_finsuppAntidiag, Fin.sum_univ_two] at hd
    subst hd
    have hne := QuiverSeries.qPochhammerSelf_ne_zero hp
    have h0 := hne (d 0)
    have h1 := hne (d 1)
    have h2 := hne (d 0 + d 1)
    have ha : (AQField.a : AQField) ≠ 0 := AQField.a.ne_zero
    simp [quadraticForm, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.prod_univ_two,
      QuiverSeries.pochCoeff]
    rw [show (d 1 : ℤ) * d 1 = ((d 1 * d 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, neg_pow,
      show d 1 * d 1 = 2 * (d 1).choose 2 + d 1 by
        induction d 1 with
        | zero => rfl
        | succ k ih => rw [Nat.choose_succ_succ, Nat.choose_one_right]; nlinarith]
    field_simp
    ring_nf
    have e1 : ((-1 : AQField)) ^ ((d 1).choose 2 * 2) = 1 := by rw [mul_comm, pow_mul]; simp
    have e2 : (AQField.a : AQField) ^ d 0 * (AQField.a : AQField)⁻¹ ^ d 0 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ ha, one_pow]
    rw [e1]
    linear_combination ((AQField.q : AQField) ^ d 0 * (AQField.q : AQField) ^ d 1 *
      (AQField.q : AQField) ^ ((d 1).choose 2 * 2) * (AQField.a : AQField) ^ (d 1 * 2) *
      (-1) ^ d 1) * e2

end KnotsQuivers.SpecializationSanity

end
