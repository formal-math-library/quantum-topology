/-
The three ends of the plane without two points and the roots over them.
-/
import Canon.Lemmas.CassonGordon.Gadget.PantsCentre
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The ends of the pants

The punctured discs of radius `1/4` round `0`, `1` and `∞`, each with its coordinate `v`. On each
the function `xᵃ (x - 1)ᵇ` is `vᵐ` times a function with a root which has no zero, `m` being `a`,
`b` or `-(a + b)`: the monodromy round the end.

## Main definitions and results

* `CassonGordon.PantsEnd`, `PantsEnd.point`, `PantsEnd.coord`, `PantsEnd.order`, `PantsEnd.rest`.
* `CassonGordon.PantsEnd.rest_pow`: the root over the end.
* `CassonGordon.PantsEnd.eq_of_point_eq`: the three discs are disjoint.
-/

open Set Complex

noncomputable section

namespace CassonGordon

/-- The three ends. -/
inductive PantsEnd
  /-- The end at `0`. -/
  | zero
  /-- The end at `1`. -/
  | one
  /-- The end at infinity. -/
  | infty
deriving DecidableEq

namespace PantsEnd

variable {n : ℕ} {a b : ℤ}

/-- The point with coordinate `v`. -/
def point : PantsEnd → ℂ → ℂ
  | zero, v => v
  | one, v => 1 + v
  | infty, v => v⁻¹

/-- The coordinate of a point. -/
def coord : PantsEnd → ℂ → ℂ
  | zero, x => x
  | one, x => x - 1
  | infty, x => x⁻¹

/-- The exponent of the coordinate. -/
def order : PantsEnd → ℤ → ℤ → ℤ
  | zero, a, _ => a
  | one, _, b => b
  | infty, a, b => -(a + b)

/-- The root of the function divided by the power of the coordinate. -/
def rest : PantsEnd → ℕ → ℤ → ℤ → ℂ → ℂ
  | zero, n, _, b, v => exp ((b : ℂ) * (log (1 - v) + Real.pi * I) / n)
  | one, n, a, _, v => exp ((a : ℂ) * log (1 + v) / n)
  | infty, n, _, b, v => exp ((b : ℂ) * log (1 - v) / n)

@[simp] theorem coord_point (e : PantsEnd) (v : ℂ) : e.coord (e.point v) = v := by
  cases e <;> simp [coord, point]

@[simp] theorem point_coord (e : PantsEnd) (x : ℂ) : e.point (e.coord x) = x := by
  cases e <;> simp [coord, point]

theorem coord_ne_zero {e : PantsEnd} {x : ℂ} (h₀ : x ≠ 0) (h₁ : x ≠ 1) : e.coord x ≠ 0 := by
  cases e <;> simp [coord, sub_eq_zero, h₀, h₁]

theorem continuousAt_coord (e : PantsEnd) {x : ℂ} (h₀ : x ≠ 0) : ContinuousAt e.coord x := by
  cases e
  · exact continuousAt_id
  · exact continuousAt_id.sub continuousAt_const
  · exact continuousAt_inv₀ h₀

/-- The coordinate has a regular inverse off its origin. -/
theorem contDiffAt_point (e : PantsEnd) {v : ℂ} (hv : v ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) e.point v := by
  cases e
  · exact contDiffAt_id
  · exact contDiffAt_const.add contDiffAt_id
  · exact contDiffAt_inv ℝ hv

/-- The coordinate is regular. -/
theorem contDiffAt_coord (e : PantsEnd) {x : ℂ} (h₀ : x ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) e.coord x := by
  cases e
  · exact contDiffAt_id
  · exact contDiffAt_id.sub contDiffAt_const
  · exact contDiffAt_inv ℝ h₀

/-- A point near an end is neither `0` nor `1`. -/
theorem point_ne (e : PantsEnd) {v : ℂ} (hv : v ≠ 0) (hv' : ‖v‖ < 1 / 4) :
    e.point v ≠ 0 ∧ e.point v ≠ 1 := by
  have h1 : v ≠ 1 := fun h => by norm_num [h] at hv'
  have h2 : 1 + v ≠ 0 := fun h => by
    rw [add_eq_zero_iff_eq_neg'.1 h] at hv'
    norm_num at hv'
  cases e
  · exact ⟨hv, h1⟩
  · exact ⟨h2, by simpa [point] using hv⟩
  · exact ⟨inv_ne_zero hv, fun h => h1 (inv_eq_one.1 h)⟩

/-- The three discs are disjoint. -/
theorem eq_of_point_eq {e e' : PantsEnd} {v v' : ℂ} (hv : v ≠ 0) (hv₄ : ‖v‖ < 1 / 4)
    (hv' : v' ≠ 0) (hv₄' : ‖v'‖ < 1 / 4) (h : e.point v = e'.point v') : e = e' := by
  have far : ∀ {u : ℂ}, u ≠ 0 → ‖u‖ < 1 / 4 → (4 : ℝ) < ‖u⁻¹‖ := fun {u} hu hu' => by
    rw [norm_inv, lt_inv_comm₀ (by norm_num) (norm_pos_iff.2 hu)]
    linarith
  have one_add : ∀ {u : ℂ}, ‖u‖ < 1 / 4 → 3 / 4 < ‖1 + u‖ ∧ ‖1 + u‖ < 5 / 4 := fun {u} hu =>
    ⟨by have := norm_le_add_norm_add (1 : ℂ) u; simp only [norm_one] at this; linarith,
      by have := norm_add_le (1 : ℂ) u; simp only [norm_one] at this; linarith⟩
  have hn := congrArg norm h
  cases e <;> cases e' <;> (try rfl) <;> exfalso <;> simp only [point] at hn
  · linarith [(one_add hv₄').1]
  · linarith [far hv' hv₄']
  · linarith [(one_add hv₄).1]
  · linarith [(one_add hv₄).2, far hv' hv₄']
  · linarith [far hv hv₄]
  · linarith [(one_add hv₄').2, far hv hv₄]

/-- The rest is continuous on the disc. -/
theorem continuousAt_rest (e : PantsEnd) {v : ℂ} (hv : ‖v‖ < 1) :
    ContinuousAt (e.rest n a b) v := by
  have hp : 1 + v ∈ slitPlane := mem_slitPlane_of_norm_lt_one hv
  have hm : 1 - v ∈ slitPlane := by
    rw [sub_eq_add_neg]
    exact mem_slitPlane_of_norm_lt_one (by rwa [norm_neg])
  cases e
  · exact ((continuousAt_const.mul (((continuousAt_const.sub continuousAt_id).clog hm).add
      continuousAt_const)).div_const _).cexp
  · exact ((continuousAt_const.mul ((continuousAt_const.add continuousAt_id).clog hp)).div_const
      _).cexp
  · exact ((continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).clog hm)).div_const
      _).cexp

theorem rest_ne_zero (e : PantsEnd) (v : ℂ) : e.rest n a b v ≠ 0 := by
  cases e <;> exact exp_ne_zero _

/-- **The root over an end.** -/
theorem rest_pow [NeZero n] (e : PantsEnd) {v : ℂ} (hv : v ≠ 0) (hv' : ‖v‖ < 1) :
    v ^ e.order a b * e.rest n a b v ^ n = pantsFunction a b (e.point v) := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hp : 1 + v ≠ 0 := slitPlane_ne_zero (mem_slitPlane_of_norm_lt_one hv')
  have hm : 1 - v ≠ 0 := sub_ne_zero.2 fun h => by simp [← h] at hv'
  have key : ∀ (c : ℤ) (t : ℂ), exp ((c : ℂ) * t / n) ^ n = exp t ^ c := fun c t => by
    rw [← exp_nat_mul, mul_div_cancel₀ _ hn, exp_int_mul]
  cases e
  · show v ^ a * exp ((b : ℂ) * (log (1 - v) + Real.pi * I) / n) ^ n = v ^ a * (v - 1) ^ b
    rw [key, exp_add, exp_log hm, exp_pi_mul_I, mul_neg_one, neg_sub]
  · show v ^ b * exp ((a : ℂ) * log (1 + v) / n) ^ n = (1 + v) ^ a * (1 + v - 1) ^ b
    rw [key, exp_log hp, add_sub_cancel_left, mul_comm]
  · show v ^ (-(a + b)) * exp ((b : ℂ) * log (1 - v) / n) ^ n = v⁻¹ ^ a * (v⁻¹ - 1) ^ b
    rw [key, exp_log hm, show v⁻¹ - 1 = v⁻¹ * (1 - v) by field_simp, mul_zpow, ← mul_assoc,
      ← zpow_add₀ (inv_ne_zero hv), inv_zpow']

end PantsEnd

end CassonGordon
