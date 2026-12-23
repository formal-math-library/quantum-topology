/-
Two expansions of the sum of the `Y_i⁻¹` in a double affine Hecke algebra of type A.
-/
import Canon.DAHA.TypeA.Algebra
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

/-!
# The element `δ₁` in the two orientations

With `d = v - v⁻¹ = T - T⁻¹`, the sum of the words `T_(i+1) ⋯ T_n π⁻¹ T_1⁻¹ ⋯ T_i⁻¹` is the sum
of the words with all exponents of the `T_j` reversed, which are the `Y_(i+1)⁻¹`.

## Main results

* `DAHA.TypeA.sum_up_eq_sum_down`: the identity between the two sums of words.
* `DAHA.TypeA.sum_deltaWord_eq`: the sum of the Gorsky–Negut words is that of the `Y_(i+1)⁻¹`.
-/

namespace DAHA.TypeA

open Finset Words

section Ring

variable {A : Type*} [Ring A] {t : ℕ → Aˣ} {d : A}

/-- The inverse of `t_m ⋯ t_0` is that of `t_(m-1) ⋯ t_0` times that of `t_m`. -/
theorem down_succ_inv (t : ℕ → Aˣ) (m : ℕ) :
    (down t (m + 1))⁻¹ = (down t m)⁻¹ * (t m)⁻¹ := by
  rw [down, mul_inv_rev]

/-- The sum of the words `t_i⁻¹ ⋯ t_(m-1)⁻¹ r t_0 ⋯ t_(i-1)`. -/
theorem sum_downWord_succ (t : ℕ → Aˣ) (r : A) (m : ℕ) :
    (∑ i ∈ range (m + 2), (↑(down t i * (down t (m + 1))⁻¹) : A) * r * ↑(up t i)) =
      (∑ i ∈ range (m + 1),
          (↑(down t i * (down t m)⁻¹) : A) * (↑(t m)⁻¹ * r) * ↑(up t i)) + r * ↑(up t (m + 1)) := by
  rw [sum_range_succ, mul_inv_cancel, Units.val_one, one_mul]
  simp [down_succ_inv, ← mul_assoc]

/-- The difference of the two end terms is `d` times the sum for one letter fewer. -/
theorem end_terms (hc : ∀ a : A, Commute d a) (r : A) :
    ∀ m : ℕ, (∀ j ≤ m, (t j : A) = ↑(t j)⁻¹ + d) → (∀ j < m, r * ↑(t (j + 1)) = (t j : A) * r) →
      (∀ i j, i + 1 < j → j ≤ m → Commute (t i) (t j)) →
      r * (↑(up t (m + 1)) - ↑(down t (m + 1))⁻¹) =
        d * ∑ i ∈ range (m + 1), (↑(down t i * (down t m)⁻¹) : A) * r * ↑(up t i) := by
  intro m
  induction m with
  | zero =>
    intro hd _ _
    simp [up, down, hd 0 le_rfl, (hc r).eq]
  | succ m ih =>
    intro hd hr hfar
    specialize ih (fun j hj => hd j (by omega)) (fun j hj => hr j (by omega)) fun i j h hj => hfar i j h (by omega)
    have hpull : (↑(t m)⁻¹ : A) * r = r * ↑(t (m + 1))⁻¹ := by
      rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hr m m.lt_succ_self, mul_assoc,
        Units.mul_inv, mul_one]
    have hcomm : ∀ i ∈ range (m + 1),
        (↑(down t i * (down t m)⁻¹) : A) * (↑(t m)⁻¹ * r) * ↑(up t i) =
          (↑(down t i * (down t m)⁻¹) : A) * r * ↑(up t i) * ↑(t (m + 1))⁻¹ := fun i hi => by
      rw [mem_range] at hi
      have h : Commute (↑(t (m + 1))⁻¹ : A) ↑(up t i) :=
        Commute.units_val (commute_up t _ i fun j hj =>
          (hfar j (m + 1) (by omega) le_rfl).symm.inv_left)
      rw [hpull, ← mul_assoc (↑(down t i * (down t m)⁻¹) : A) r, mul_assoc _ (↑(t (m + 1))⁻¹ : A),
        h.eq, ← mul_assoc]
    rw [sum_downWord_succ, sum_congr rfl hcomm, ← sum_mul, mul_add, ← mul_assoc, ← ih,
      show up t (m + 1 + 1) = up t (m + 1) * t (m + 1) from rfl, down_succ_inv t (m + 1),
      Units.val_mul, Units.val_mul, hd (m + 1) le_rfl, ← mul_assoc d r, (hc r).eq, mul_assoc r d,
      (hc (↑(up t (m + 1)) : A)).eq]
    noncomm_ring

/-- The sum of the words `t_i ⋯ t_(m-1) r t_0⁻¹ ⋯ t_(i-1)⁻¹` is unchanged when every exponent is
reversed, if the letters satisfy `t - t⁻¹ = d`. -/
theorem sum_up_eq_sum_down (hc : ∀ a : A, Commute d a) :
    ∀ (m : ℕ) (r : A), (∀ j < m, (t j : A) = ↑(t j)⁻¹ + d) →
      (∀ j, j + 1 < m → r * ↑(t (j + 1)) = (t j : A) * r) →
      (∀ i j, i + 1 < j → j < m → Commute (t i) (t j)) →
      ∑ i ∈ range (m + 1), (↑((up t i)⁻¹ * up t m) : A) * r * ↑(down t i)⁻¹ =
        ∑ i ∈ range (m + 1), (↑(down t i * (down t m)⁻¹) : A) * r * ↑(up t i) := by
  intro m
  induction m with
  | zero =>
    intro r _ _ _
    simp [up, down]
  | succ m ih =>
    intro r hd hr hfar
    have hr' : ∀ j, j + 1 < m → (t m : A) * r * ↑(t (j + 1)) = (t j : A) * ((t m : A) * r) :=
      fun j hj => by
        have h : Commute (t j : A) ↑(t m) := Commute.units_val (hfar j m (by omega) (by omega))
        rw [mul_assoc, hr j (by omega), ← mul_assoc, ← h.eq, mul_assoc]
    have hsum := ih ((t m : A) * r) (fun j hj => hd j (by omega)) hr'
      fun i j h hj => hfar i j h (by omega)
    have hend := end_terms (t := t) hc r m (fun j hj => hd j (by omega))
      (fun j hj => hr j (by omega)) fun i j h hj => hfar i j h (by omega)
    rw [sum_downWord_succ, sum_range_succ]
    have hup : ∑ i ∈ range (m + 1), (↑((up t i)⁻¹ * up t (m + 1)) : A) * r * ↑(down t i)⁻¹ =
        ∑ i ∈ range (m + 1), (↑((up t i)⁻¹ * up t m) : A) * ((t m : A) * r) * ↑(down t i)⁻¹ :=
      sum_congr rfl fun i _ => by simp [up, ← mul_assoc]
    rw [hup, hsum, inv_mul_cancel, Units.val_one, one_mul, eq_comm, ← sub_eq_zero]
    have hsplit : ∀ i, (↑(down t i * (down t m)⁻¹) : A) * ((t m : A) * r) * ↑(up t i) =
        (↑(down t i * (down t m)⁻¹) : A) * (↑(t m)⁻¹ * r) * ↑(up t i) +
          d * ((↑(down t i * (down t m)⁻¹) : A) * r * ↑(up t i)) := fun i => by
      rw [hd m m.lt_succ_self, add_mul, mul_add, add_mul, ← mul_assoc _ d r,
        ← (hc (↑(down t i * (down t m)⁻¹) : A)).eq]
      simp only [mul_assoc]
    simp only [hsplit, sum_add_distrib, ← mul_sum, ← hend, mul_sub]
    abel

end Ring

variable {K : Type*} [Field K] {n : ℕ} {q e v : Kˣ}

/-- The sum of Gorsky–Negut's words `T_(i+1) ⋯ T_n π⁻¹ T_1⁻¹ ⋯ T_i⁻¹` is the sum of the
`Y_(i+1)⁻¹`. -/
theorem sum_deltaWord_eq :
    ∑ i ∈ range (n + 1), (((Words.up tUnit i)⁻¹ * Words.up tUnit n * piUnit⁻¹ *
        (Words.down tUnit i)⁻¹ : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) =
      ∑ i ∈ range (n + 1), (((y i)⁻¹ : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) := by
  have hy : ∀ i, (y i : (ScaledAlgebra n q e v)ˣ)⁻¹ =
      Words.down tUnit i * (Words.down tUnit n)⁻¹ * piUnit⁻¹ * Words.up tUnit i := fun i => by
    induction i with
    | zero => simp [y, Words.up, Words.down, mul_inv_rev]
    | succ i ih =>
      rw [y, mul_inv_rev, mul_inv_rev, inv_inv, ih, Words.up, Words.down]
      simp only [mul_assoc]
  simp only [hy, Units.val_mul (Words.down tUnit _ * _ * _), Units.val_mul (_ * piUnit⁻¹)]
  simp only [Units.val_mul (_ * Words.up tUnit n)]
  simp only [Units.val_mul (Words.down tUnit _ * _)]
  have R := rels (n := n) (q := q) (e := e) (v := v)
  refine sum_up_eq_sum_down (t := tUnit) (d := algebraMap K _ ((v : K) - ↑v⁻¹))
    (Algebra.commutes _) n _ (fun j hj => ?_) (fun j hj => ?_) R.far
  · have h := mk_rel (n := n) (q := q) (e := e) (v := v) (.quadratic j hj)
    simp only [map_mul, map_sub, map_add, AlgHom.commutes, map_zero, ← val_tUnit] at h
    rw [Units.inv_eq_of_mul_eq_one_right (hecke_inv h).1, sub_add_cancel]
  · have h : (tUnit (j + 1) : (ScaledAlgebra n q e v)ˣ) * piUnit = piUnit * tUnit j :=
      (R.p_shift j hj).symm
    rw [← Units.val_mul, ← Units.val_mul]
    congr 1
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq, h]

end DAHA.TypeA
