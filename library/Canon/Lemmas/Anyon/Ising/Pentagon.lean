/-
The pentagon equation for the Ising F-symbols.
-/
import Canon.Anyon.Basic
import Canon.Lemmas.Anyon.Ising.Fusion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The pentagon equation for the Ising F-symbols

The F-symbols `kitaevF κ` of the Ising sectors satisfy the pentagon equation exactly when
`κ² = 1`. The proof checks all admissible labellings of the pentagon; the only identity that is
not a sign computation is `(κ/√2)² + (κ/√2)² = 1`. They satisfy the duality axiom when `κ ≠ 0`:
every sector is its own antiparticle, and the amplitudes `F a a a a 1 1` are `1`, `1` and `κ/√2`.
-/

namespace Anyon.Ising

/-- For a sign `κ`, the number `κ/√2` squares to `1/2`. -/
theorem div_sqrt_two_mul_self {κ : ℂ} (hκ : κ ^ 2 = 1) :
    κ / ((√2 : ℝ) : ℂ) * (κ / ((√2 : ℝ) : ℂ)) = 1 / 2 := by
  have h := sqrt_two_mul_self
  have h0 := sqrt_two_ne_zero
  field_simp
  linear_combination 2 * hκ - h

set_option maxHeartbeats 1600000 in
/-- The Ising F-symbols with `κ² = 1` satisfy the pentagon equation. -/
theorem pentagon_kitaevF {κ : ℂ} (hκ : κ ^ 2 = 1) : Pentagon fusion (kitaevF κ) := by
  have hh := div_sqrt_two_mul_self hκ
  intro x y z w u p q s t h1 h2 h3 h4 h5 h6
  cases x <;> cases y <;> cases p <;> simp [fusion] at h1 <;>
  cases z <;> cases q <;> simp [fusion] at h2 <;>
  cases w <;> cases u <;> simp [fusion] at h3 <;>
  cases s <;> simp [fusion] at h4 <;>
  cases t <;> simp [fusion] at h5 h6 <;>
  simp [sum_univ, kitaevF, fusion] <;>
  linear_combination -2 * hh

/-- The Ising F-symbols satisfy the pentagon equation if and only if `κ² = 1`. -/
theorem pentagon_kitaevF_iff (κ : ℂ) : Pentagon fusion (kitaevF κ) ↔ κ ^ 2 = 1 := by
  refine ⟨fun h => ?_, pentagon_kitaevF⟩
  have h1 := h σ σ σ σ one one σ σ one (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  simp [sum_univ, kitaevF, fusion] at h1
  have hs := sqrt_two_mul_self
  have h0 := sqrt_two_ne_zero
  field_simp at h1
  linear_combination (-1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * hs

/-- The duality axiom for the Ising F-symbols with `κ ≠ 0`: the vacuum fuses with a sector to
that sector only, every sector is its own antiparticle, the four vertices of the amplitude
`F a a a a 1 1` are allowed, and no amplitude vanishes. -/
theorem kitaevF_duality {κ : ℂ} (hκ : κ ≠ 0) :
    (∀ x s, fusion one x s → s = x) ∧
      ∀ b, fusion b (id b) one ∧ fusion (id b) b one ∧ fusion b one b ∧ fusion one b b ∧
        kitaevF κ b (id b) b b one one ≠ 0 := by
  have h0 := sqrt_two_ne_zero
  refine ⟨fun x s h => ?_, fun b => ?_⟩
  · cases x <;> cases s <;> simp [fusion] at h ⊢
  · cases b <;> simp [kitaevF, fusion, hκ]

/-- The triangle equations for the Ising F-symbols: every F-move on a tree with a vacuum leg is
trivial. -/
theorem kitaevF_triangle (κ : ℂ) (x w u : Ising) (h : fusion x w u) :
    kitaevF κ x one w u x w = 1 ∧ kitaevF κ one x w u x u = 1 ∧ kitaevF κ x w one u u w = 1 := by
  cases x <;> cases w <;> cases u <;> simp [fusion] at h <;> simp [kitaevF, fusion]

end Anyon.Ising
