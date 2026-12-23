/-
The colours of the boundary points of a Fuss–Catalan diagram, by Jones's formula.
-/
import Canon.TemperleyLieb.FussCatalan.Admissible
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Boundary points of one colour

* `Checks.TemperleyLieb.colour_eq_iff`: with places counted from `1`, the places of the colour `p`
  on an edge with `n` blocks are `j * k + (-1) ^ j * p + sin (j * π / 2) ^ 2 * (k + 1)`, `j < n`.
* `Checks.TemperleyLieb.isColoured_iff`: a diagram is admissible exactly when, for every colour,
  the places of that colour are connected among themselves.
-/

namespace Checks.TemperleyLieb

open TemperleyLiebB

variable {k : ℕ} [NeZero k]

/-- For even `j` the term `sin (j * π / 2) ^ 2` is `0`. -/
theorem sin_sq_of_even {j : ℕ} (h : Even j) : Real.sin (j * Real.pi / 2) ^ 2 = 0 := by
  obtain ⟨m, rfl⟩ := h
  have : ((m + m : ℕ) : ℝ) * Real.pi / 2 = m * Real.pi := by push_cast; ring
  rw [this, Real.sin_nat_mul_pi]
  norm_num

/-- For odd `j` the term `sin (j * π / 2) ^ 2` is `1`. -/
theorem sin_sq_of_odd {j : ℕ} (h : Odd j) : Real.sin (j * Real.pi / 2) ^ 2 = 1 := by
  obtain ⟨m, rfl⟩ := h
  have : ((2 * m + 1 : ℕ) : ℝ) * Real.pi / 2 = m * Real.pi + Real.pi / 2 := by push_cast; ring
  rw [this, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi, ← pow_mul, mul_comm, pow_mul]
  norm_num

/-- The places of one colour on an edge with `n` blocks of `k` places, by Jones's formula: places
and colours are counted from `1` there. -/
theorem colour_eq_iff {n t : ℕ} (ht : t < n * k) (p : Fin k) :
    FussCatalan.colour k t = p ↔ ∃ j < n, ((t + 1 : ℕ) : ℝ) =
      j * k + (-1) ^ j * ((p + 1 : ℕ) : ℝ) + Real.sin (j * Real.pi / 2) ^ 2 * (k + 1) := by
  have hk : 0 < k := NeZero.pos k
  have hp := p.isLt
  have key (j : ℕ) : ((t + 1 : ℕ) : ℝ) =
      j * k + (-1) ^ j * ((p + 1 : ℕ) : ℝ) + Real.sin (j * Real.pi / 2) ^ 2 * (k + 1) ↔
      t = j * k + if Even j then (p : ℕ) else k - 1 - p := by
    rcases Nat.even_or_odd j with h | h
    · rw [if_pos h, h.neg_one_pow, sin_sq_of_even h]
      push_cast
      rw [← Nat.cast_inj (R := ℝ)]
      push_cast
      constructor <;> intro e <;> linarith
    · rw [if_neg (Nat.not_even_iff_odd.2 h), h.neg_one_pow, sin_sq_of_odd h,
        ← Nat.cast_inj (R := ℝ)]
      have : ((k - 1 - p : ℕ) : ℝ) = k - 1 - p := by
        rw [Nat.sub_sub, Nat.cast_sub (by omega)]
        push_cast
        ring
      push_cast
      rw [this]
      constructor <;> intro e <;> linarith
  simp_rw [key]
  constructor
  · rintro rfl
    refine ⟨t / k, Nat.div_lt_of_lt_mul (by rwa [mul_comm]), ?_⟩
    have := Nat.div_add_mod' t k
    have hr := Nat.mod_lt t hk
    by_cases h : Even (t / k)
    · simp only [FussCatalan.colour, if_pos h, Fin.ofNat]
      omega
    · simp only [FussCatalan.colour, if_neg h, Fin.ofNat, Fin.val_rev]
      omega
  · rintro ⟨j, -, e⟩
    have hr : (if Even j then (p : ℕ) else k - 1 - p) < k := by split_ifs <;> omega
    have hd : t / k = j := by
      rw [e, mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt hr, add_zero]
    have hm : t % k = if Even j then (p : ℕ) else k - 1 - p := by
      rw [e, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    ext
    by_cases h : Even j
    · rw [if_pos h] at hm
      simp only [FussCatalan.colour, hd, if_pos h, Fin.ofNat, hm]
    · rw [if_neg h] at hm
      simp only [FussCatalan.colour, hd, if_neg h, Fin.ofNat, hm, Fin.val_rev]
      omega

/-- A diagram on `n` blocks of `k` places is a Fuss–Catalan diagram exactly when, for every colour
`p`, its arcs carry the boundary points at the places of `p` in Jones's formula to such points. -/
theorem isColoured_iff {n : ℕ} (D : Diagram (n * k) (n * k)) :
    D.IsColoured (FussCatalan.colour k) ↔ ∀ p : Fin k,
      Set.MapsTo D.1 {x | ∃ j < n, ((x.elim Fin.val Fin.val + 1 : ℕ) : ℝ) =
          j * k + (-1) ^ j * ((p + 1 : ℕ) : ℝ) + Real.sin (j * Real.pi / 2) ^ 2 * (k + 1)}
        {x | ∃ j < n, ((x.elim Fin.val Fin.val + 1 : ℕ) : ℝ) =
          j * k + (-1) ^ j * ((p + 1 : ℕ) : ℝ) + Real.sin (j * Real.pi / 2) ^ 2 * (k + 1)} := by
  have hc (x : Fin (n * k) ⊕ Fin (n * k)) (p : Fin k) :
      boundaryColour (FussCatalan.colour k) x = p ↔
        ∃ j < n, ((x.elim Fin.val Fin.val + 1 : ℕ) : ℝ) =
          j * k + (-1) ^ j * ((p + 1 : ℕ) : ℝ) + Real.sin (j * Real.pi / 2) ^ 2 * (k + 1) := by
    rcases x with x | x
    · exact colour_eq_iff x.isLt p
    · exact colour_eq_iff x.isLt p
  constructor
  · intro h p x hx
    exact (hc _ p).1 ((h x).trans ((hc x p).2 hx))
  · intro h x
    exact (hc _ _).2 (h _ ((hc x _).1 rfl))

end Checks.TemperleyLieb
