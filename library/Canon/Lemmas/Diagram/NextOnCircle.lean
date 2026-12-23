/-
The next member of a periodic set of real numbers in a given direction.
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The next place on a circle

Let `S` be a set of real numbers, `T` a period and `τ` a direction, `1` or `-1`.  A number `y` is
*next* to `x` when some translate `y + z * T` is met strictly after `x` in the direction `τ`, and
no translate `s + w * T` of a member of `S` lies strictly between `x` and that translate of `y`.
This is the condition by which the arcs of the diagram of a polygon are read off: `S` holds the
places of the crossings along the polygon, and `T` is the length of the parameter circle.

The statements below spell the condition out instead of naming a definition, so that they apply to
every definition that unfolds to it.

* `NextOnCircle.unique`: two members of `S` that are both next to `x` differ by a multiple of `T`.
* `NextOnCircle.gap_le`: the next member after a member `x` of `S` is met after at most one
  period.
* `NextOnCircle.of_gaps`: a criterion for being next.
* `NextOnCircle.subset_of_both`: if `y` is next to `x` in both directions, then `S` consists of
  translates of `x` and of `y` only.
-/

namespace Diagram

namespace NextOnCircle

/-- A direction is `1` or `-1`, so its square is `1`. -/
theorem dir_mul_self {τ : ℤ} (hτ : τ = 1 ∨ τ = -1) : ((τ : ℝ)) * τ = 1 := by
  rcases hτ with rfl | rfl <;> norm_num

/-- Two members `y`, `y'` of `S` that are both next to `x` in the direction `τ` differ by a
multiple of the period. -/
theorem unique {S : Set ℝ} {T : ℝ} {τ : ℤ} {x y y' : ℝ} (hτ : τ = 1 ∨ τ = -1)
    (hy : y ∈ S) (hy' : y' ∈ S)
    (h : ∃ z : ℤ, 0 < τ * (y + z * T - x) ∧
      ∀ s ∈ S, ∀ w : ℤ, ¬ (0 < τ * (s + w * T - x) ∧ 0 < τ * (y + z * T - (s + w * T))))
    (h' : ∃ z : ℤ, 0 < τ * (y' + z * T - x) ∧
      ∀ s ∈ S, ∀ w : ℤ, ¬ (0 < τ * (s + w * T - x) ∧ 0 < τ * (y' + z * T - (s + w * T)))) :
    ∃ n : ℤ, y' = y + n * T := by
  obtain ⟨z, hz, hmin⟩ := h
  obtain ⟨z', hz', hmin'⟩ := h'
  have h1 := hmin' y hy z
  have h2 := hmin y' hy' z'
  have hsq := dir_mul_self hτ
  have e1 : (τ : ℝ) * (y' + z' * T - (y + z * T)) ≤ 0 := by
    by_contra hc
    exact h1 ⟨hz, not_le.1 hc⟩
  have e2 : (τ : ℝ) * (y + z * T - (y' + z' * T)) ≤ 0 := by
    by_contra hc
    exact h2 ⟨hz', not_le.1 hc⟩
  have e3 : (τ : ℝ) * (y' + z' * T - (y + z * T)) = 0 := by linarith
  have e4 : y' + z' * T - (y + z * T) = 0 := by
    have : (τ : ℝ) * ((τ : ℝ) * (y' + z' * T - (y + z * T))) = 0 := by rw [e3, mul_zero]
    rw [← mul_assoc, hsq, one_mul] at this
    exact this
  refine ⟨z - z', ?_⟩
  push_cast
  linarith

/-- If `x` itself belongs to `S`, the next member of `S` after `x` in the direction `τ` is met
after at most one period. -/
theorem gap_le {S : Set ℝ} {T : ℝ} {τ : ℤ} {x y : ℝ} {z : ℤ} (hτ : τ = 1 ∨ τ = -1) (hT : 0 < T)
    (hx : x ∈ S)
    (hmin : ∀ s ∈ S, ∀ w : ℤ, ¬ (0 < τ * (s + w * T - x) ∧ 0 < τ * (y + z * T - (s + w * T)))) :
    τ * (y + z * T - x) ≤ T := by
  have hsq := dir_mul_self hτ
  have h1 := hmin x hx τ
  by_contra hc
  apply h1
  constructor
  · have : (τ : ℝ) * (x + τ * T - x) = (τ * τ) * T := by ring
    rw [this, hsq, one_mul]
    exact hT
  · have : (τ : ℝ) * (y + z * T - (x + τ * T)) = τ * (y + z * T - x) - (τ * τ) * T := by ring
    rw [this, hsq, one_mul]
    exact sub_pos.2 (not_le.1 hc)

/-- A criterion for `y` to be next to `x` in the direction `τ`: a translate `y + z * T` lies
strictly after `x`, and every member `s` of `S` has a translate `s + n * T` that is not after `x`
but within one period before that translate of `y`.  Then no translate of `s` lies strictly
between `x` and `y + z * T`. -/
theorem of_gaps {S : Set ℝ} {T : ℝ} {τ : ℤ} {x y : ℝ} (hτ : τ = 1 ∨ τ = -1) (hT : 0 < T) (z : ℤ)
    (hz : 0 < τ * (y + z * T - x))
    (hS : ∀ s ∈ S, ∃ n : ℤ, τ * (s + n * T - x) ≤ 0 ∧
      τ * (y + z * T - x) ≤ τ * (s + n * T - x) + T) :
    ∃ z : ℤ, 0 < τ * (y + z * T - x) ∧
      ∀ s ∈ S, ∀ w : ℤ, ¬ (0 < τ * (s + w * T - x) ∧ 0 < τ * (y + z * T - (s + w * T))) := by
  refine ⟨z, hz, ?_⟩
  rintro s hs w ⟨h1, h2⟩
  obtain ⟨n, hn1, hn2⟩ := hS s hs
  have hsq := dir_mul_self hτ
  -- the translate `s + w * T` is `τ * (w - n)` periods after `s + n * T`
  have key : (τ : ℝ) * (s + w * T - x) = τ * (s + n * T - x) + (τ * (w - n) : ℤ) * T := by
    push_cast
    ring
  have key2 : (τ : ℝ) * (y + z * T - (s + w * T)) =
      τ * (y + z * T - x) - τ * (s + w * T - x) := by ring
  rw [key2] at h2
  rw [key] at h1 h2
  -- so the integer `τ * (w - n)` is positive and less than one
  have hpos : (0 : ℝ) < ((τ * (w - n) : ℤ) : ℝ) := by
    by_contra hc
    have : ((τ * (w - n) : ℤ) : ℝ) * T ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) hT.le
    exact h1.not_ge (add_le_of_le_of_nonpos hn1 this)
  have hlt : ((τ * (w - n) : ℤ) : ℝ) < 1 := by
    by_contra hc
    have : T ≤ ((τ * (w - n) : ℤ) : ℝ) * T := by
      have := mul_le_mul_of_nonneg_right (not_lt.1 hc) hT.le
      linarith
    exact h2.not_ge (sub_nonpos.2 (hn2.trans (add_le_add le_rfl this)))
  have hpos' : (0 : ℤ) < τ * (w - n) := by exact_mod_cast hpos
  have hlt' : τ * (w - n) < 1 := by exact_mod_cast hlt
  omega

/-- If `y` is next to the member `x` of `S` both in the direction `1` and in the direction `-1`,
then every member of `S` is a translate of `x` or of `y` by a multiple of the period. -/
theorem subset_of_both {S : Set ℝ} {T : ℝ} {x y : ℝ} (hT : 0 < T) (hx : x ∈ S)
    (hup : ∃ z : ℤ, 0 < ((1 : ℤ) : ℝ) * (y + z * T - x) ∧
      ∀ s ∈ S, ∀ w : ℤ, ¬ (0 < ((1 : ℤ) : ℝ) * (s + w * T - x) ∧
        0 < ((1 : ℤ) : ℝ) * (y + z * T - (s + w * T))))
    (hdown : ∃ z : ℤ, 0 < ((-1 : ℤ) : ℝ) * (y + z * T - x) ∧
      ∀ s ∈ S, ∀ w : ℤ, ¬ (0 < ((-1 : ℤ) : ℝ) * (s + w * T - x) ∧
        0 < ((-1 : ℤ) : ℝ) * (y + z * T - (s + w * T))))
    {s : ℝ} (hs : s ∈ S) : (∃ n : ℤ, s = x + n * T) ∨ ∃ n : ℤ, s = y + n * T := by
  obtain ⟨z, hz, hmin⟩ := hup
  obtain ⟨z', hz', hmin'⟩ := hdown
  have hgap := gap_le (τ := 1) (Or.inl rfl) hT hx hmin
  have hgap' := gap_le (τ := -1) (Or.inr rfl) hT hx hmin'
  push_cast at hz hz' hmin hmin' hgap hgap'
  simp only [one_mul, neg_mul] at hz hz' hmin hmin' hgap hgap'
  -- the translate of `s` in the half-open period starting at `x`
  obtain ⟨w, hw1, hw2⟩ : ∃ w : ℤ, x ≤ s + w * T ∧ s + w * T < x + T := by
    refine ⟨-⌊(s - x) / T⌋, ?_, ?_⟩
    · have h := Int.floor_le ((s - x) / T)
      have h' : (⌊(s - x) / T⌋ : ℝ) * T ≤ s - x := by
        have := mul_le_mul_of_nonneg_right h hT.le
        rwa [div_mul_cancel₀ _ hT.ne'] at this
      push_cast
      linarith
    · have h := Int.lt_floor_add_one ((s - x) / T)
      have h' : s - x < ((⌊(s - x) / T⌋ : ℝ) + 1) * T := by
        have := mul_lt_mul_of_pos_right h hT
        rwa [div_mul_cancel₀ _ hT.ne'] at this
      push_cast
      linarith
  rcases eq_or_lt_of_le hw1 with h0 | h0
  · left
    refine ⟨-w, ?_⟩
    push_cast
    linarith
  · right
    -- a translate of `s` strictly after `x` is not before the upper translate of `y`
    have h1 : y + z * T ≤ s + w * T := by
      by_contra hc
      exact hmin s hs w ⟨sub_pos.2 h0, sub_pos.2 (not_le.1 hc)⟩
    -- going down one period, it is not after the lower translate of `y`
    have h2 : s + (w - 1 : ℤ) * T ≤ y + z' * T := by
      by_contra hc
      refine hmin' s hs (w - 1) ⟨?_, ?_⟩
      · push_cast at hc ⊢
        linarith
      · push_cast at hc ⊢
        exact neg_pos.2 (sub_neg.2 (not_le.1 hc))
    push_cast at h2
    -- the two translates of `y` are at most one period apart on each side of `x`
    have h3 : ((z - z' : ℤ) : ℝ) * T ≤ (1 : ℝ) * T := by
      push_cast
      linarith
    have h4 : (0 : ℝ) < ((z - z' : ℤ) : ℝ) * T := by
      push_cast
      linarith
    have h5 : (0 : ℝ) < ((z - z' : ℤ) : ℝ) := by
      by_contra hc
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) hT.le
      exact h4.not_ge this
    have h6 : ((z - z' : ℤ) : ℝ) ≤ 1 := by
      by_contra hc
      have := mul_lt_mul_of_pos_right (not_le.1 hc) hT
      exact h3.not_gt this
    have h7 : z - z' = 1 := by
      have a : (0 : ℤ) < z - z' := by exact_mod_cast h5
      have b : z - z' ≤ 1 := by exact_mod_cast h6
      omega
    have h8 : (z : ℝ) = z' + 1 := by
      have : ((z - z' : ℤ) : ℝ) = 1 := by rw [h7]; norm_num
      push_cast at this
      exact le_antisymm (sub_le_iff_le_add'.1 this.le) (le_sub_iff_add_le'.1 this.ge)
    refine ⟨z - w, ?_⟩
    push_cast
    rw [h8] at h1 ⊢
    linarith

end NextOnCircle

end Diagram
