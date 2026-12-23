/-
The group of order nine acting on the hexagonal torus.
-/
import Canon.Lemmas.CassonGordon.Trefoil.HexTorus
import Canon.Lemmas.Manifold.FlatTorusDiffeo

/-!
# The group of order nine acting on the hexagonal torus

The turn commutes with the translation by the fixed point `cusp`, so the pairs `(i, j)` of
residues modulo three act by `q ↦ turnʲ q + i cusp`.  The deck of three cube roots of unity is
acted on by the second residue.

## Main definitions

* `Knot.CassonGordon.Hex.Deck`, `Knot.CassonGordon.Hex.deck`, `Knot.CassonGordon.Hex.phase`.

## Main results

* `Knot.CassonGordon.Hex.deck_deck`, `Knot.CassonGordon.Hex.contMDiff_deck`,
  `Knot.CassonGordon.Hex.deck_eq_self_of_snd_eq_zero`.
-/

open scoped Manifold ContDiff
open Manifold (FlatTorus)

noncomputable section

namespace Knot.CassonGordon.Hex

/-- The group of order nine: the translations by multiples of `cusp`, and the turns. -/
abbrev Deck : Type := ZMod 3 × ZMod 3

/-- The action of the group of order nine on the torus. -/
def deck (g : Deck) (q : FlatTorus 2) : FlatTorus 2 := turn^[g.2.val] q + g.1.val • cusp

/-- The cube root of unity `ωʲ` as a point of the circle. -/
def phase (j : ZMod 3) : Circle := Circle.exp ((j.val : ℝ) * (2 * Real.pi / 3))

theorem coe_phase (j : ZMod 3) : (phase j : ℂ) = omega ^ j.val := by
  rw [phase, Circle.coe_exp, omega, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem turn_iterate_three (q : FlatTorus 2) : turn^[3] q = q := turn_turn_turn q

theorem turn_iterate_mod (k : ℕ) (q : FlatTorus 2) : turn^[k % 3] q = turn^[k] q := by
  conv_rhs => rw [← Nat.mod_add_div k 3, Function.iterate_add_apply, Function.iterate_mul]
  rw [show (turn^[3] : FlatTorus 2 → FlatTorus 2) = id from funext turn_iterate_three,
    Function.iterate_id, id]

theorem three_nsmul_cusp : 3 • cusp = (0 : FlatTorus 2) := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, two_nsmul, one_nsmul, two_nsmul_cusp,
    neg_add_cancel]

theorem nsmul_cusp_mod (k : ℕ) : (k % 3) • cusp = k • cusp := by
  conv_rhs => rw [← Nat.mod_add_div k 3, add_nsmul, mul_comm, mul_nsmul', three_nsmul_cusp,
    nsmul_zero, add_zero]

theorem turn_iterate_nsmul_cusp (i k : ℕ) : turn^[i] (k • cusp) = k • cusp := by
  refine Function.iterate_fixed ?_ i
  induction k with
  | zero => rw [zero_nsmul, turn_zero]
  | succ k ih => rw [add_nsmul, one_nsmul, turn_add, ih, turn_cusp]

theorem turn_iterate_add (i : ℕ) (p q : FlatTorus 2) :
    turn^[i] (p + q) = turn^[i] p + turn^[i] q := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [Function.iterate_succ_apply', ih, turn_add]

theorem deck_zero (q : FlatTorus 2) : deck 0 q = q := by simp [deck]

/-- **The action.** -/
theorem deck_deck (g h : Deck) (q : FlatTorus 2) : deck g (deck h q) = deck (g + h) q := by
  simp only [deck, Prod.fst_add, Prod.snd_add, ZMod.val_add, turn_iterate_mod, nsmul_cusp_mod,
    turn_iterate_add, turn_iterate_nsmul_cusp, Function.iterate_add_apply, add_nsmul]
  abel

theorem contMDiff_turn : ContMDiff (𝓡 2) (𝓡 2) ∞ turn := by
  have h := (Manifold.FlatTorus.matrixDiffeo
    (⟨turnMatrix, by decide⟩ : Matrix.SpecialLinearGroup (Fin 2) ℤ)).contMDiff
  exact h

theorem contMDiff_deck (g : Deck) : ContMDiff (𝓡 2) (𝓡 2) ∞ (deck g) := by
  have h : ∀ k : ℕ, ContMDiff (𝓡 2) (𝓡 2) ∞ turn^[k] := fun k => by
    induction k with
    | zero => exact contMDiff_id
    | succ k ih => rw [Function.iterate_succ']; exact contMDiff_turn.comp ih
  have h1 : deck g = Manifold.FlatTorus.addDiffeo (g.1.val • cusp) ∘ turn^[g.2.val] :=
    funext fun q => (add_comm _ _)
  rw [h1]
  exact (Manifold.FlatTorus.addDiffeo _).contMDiff.comp (h _)

/-- A translation of the torus is free. -/
theorem deck_eq_self_of_snd_eq_zero {g : Deck} (hg : g.2 = 0) {q : FlatTorus 2}
    (h : deck g q = q) : g = 0 := by
  obtain ⟨i, j⟩ := g
  subst hg
  simp only [deck, ZMod.val_zero, Function.iterate_zero_apply, add_eq_left] at h
  refine Prod.ext ?_ rfl
  have hi : ∀ i : ZMod 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases hi i with rfl | rfl | rfl
  · rfl
  · exact absurd (by simpa [ZMod.val_one] using h) cusp_ne_zero
  · have h' : cusp + cusp = 0 := by rw [← two_nsmul]; exact h
    rw [two_nsmul_cusp, neg_eq_zero] at h'
    exact absurd h' cusp_ne_zero

theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_add (i j : ZMod 3) : phase (i + j) = phase i * phase j := by
  refine Circle.ext ?_
  rw [Circle.coe_mul, coe_phase, coe_phase, coe_phase, ZMod.val_add, ← pow_add]
  conv_rhs => rw [← Nat.mod_add_div (i.val + j.val) 3, pow_add, pow_mul, omega_pow_three, one_pow,
    mul_one]

theorem phase_eq_one_iff {j : ZMod 3} : phase j = 1 ↔ j = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ phase_zero⟩
  have h1 : omega ^ j.val = 1 := by rw [← coe_phase, h, Circle.coe_one]
  have hj : ∀ i : ZMod 3, i = 0 ∨ i.val = 1 ∨ i.val = 2 := by decide
  rcases hj j with h0 | h0 | h0
  · exact h0
  · rw [h0, pow_one] at h1
    exact absurd h1 omega_ne_one
  · rw [h0] at h1
    exact absurd (by simpa [pow_succ, h1] using omega_pow_three) omega_ne_one

@[simp] theorem wp_turn_iterate (k : ℕ) (q : FlatTorus 2) : wp (turn^[k] q) = omega ^ k * wp q := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', wp_turn, ih, pow_succ]; ring

@[simp] theorem slope_turn_iterate (k : ℕ) (q : FlatTorus 2) :
    slope (turn^[k] q) = omega ^ k * slope q := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', slope_turn, ih, pow_succ]; ring

end Knot.CassonGordon.Hex

end
