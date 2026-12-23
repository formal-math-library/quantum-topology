/-
The boundary loop of the unit square and the square as a cone over it.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The boundary loop of the square

The circle is mapped onto the boundary of the unit square: the points `exp (2π i s)` with `s` in
the quarters about `1 / 4`, `1 / 2`, `3 / 4` and `0` go affinely onto the four sides.  The square
is the cone over this loop from its centre.

## Main definitions

* `BordismPresentation.Model.Anomaly.squareLoop`: the loop.
* `BordismPresentation.Model.Anomaly.squareCone`: the cone.
-/

open Set Real

noncomputable section

namespace BordismPresentation.Model.Anomaly

/-- The point `exp (2π i s)` of the circle. -/
def turn (s : ℝ) : Circle := Circle.exp (2 * π * s)

/-- The coordinate of the loop which is `0` near the quarter `c` and `1` opposite to it. -/
def loopCoord (c : ℝ) (ζ : Circle) : ℝ :=
  max 0 (min 1 (4 * (arccos ((ζ : ℂ) * turn (-c)).re / (2 * π)) - 1 / 2))

/-- The boundary loop of the unit square. -/
def squareLoop (ζ : Circle) : ℝ × ℝ := (loopCoord (1 / 4) ζ, loopCoord (1 / 2) ζ)

/-- The point of the unit square at height `ρ` over the point `ζ` of its boundary loop, in the
cone from the centre. -/
def squareCone (p : ℝ × Circle) : ℝ × ℝ :=
  (1 / 2 + p.1 * ((squareLoop p.2).1 - 1 / 2), 1 / 2 + p.1 * ((squareLoop p.2).2 - 1 / 2))

theorem continuous_squareCone : Continuous squareCone := by
  unfold squareCone squareLoop loopCoord
  fun_prop

theorem turn_add (s t : ℝ) : turn (s + t) = turn s * turn t := by
  rw [turn, mul_add, Circle.exp_add]; rfl

theorem turn_zero : turn 0 = 1 := by simp [turn]

theorem turn_one : turn 1 = 1 := by simp [turn, Circle.exp_two_pi]

theorem continuous_turn : Continuous turn := by unfold turn; fun_prop

/-- Every point of the circle is `turn s` for an `s` in `[1 / 8, 9 / 8)`. -/
theorem exists_turn_eq (ζ : Circle) : ∃ s, 1 / 8 ≤ s ∧ s < 9 / 8 ∧ turn s = ζ := by
  have hπ := Real.pi_pos
  have h₁ := Complex.neg_pi_lt_arg (ζ : ℂ)
  have h₂ := Complex.arg_le_pi (ζ : ℂ)
  let t := Complex.arg ζ / (2 * π)
  have ht : turn t = ζ := by
    rw [turn, show 2 * π * t = Complex.arg ζ by simp only [t]; field_simp, Circle.exp_arg]
  have ht₁ : -(1 / 2) < t := by
    simp only [t]; rw [lt_div_iff₀ (by positivity)]; linarith
  have ht₂ : t ≤ 1 / 2 := by
    simp only [t]; rw [div_le_iff₀ (by positivity)]; linarith
  by_cases h : 1 / 8 ≤ t
  · exact ⟨t, h, by linarith, ht⟩
  · exact ⟨t + 1, by linarith, by linarith [not_le.1 h], by rw [turn_add, turn_one, mul_one, ht]⟩

/-- The coordinate at `turn s` depends on the distance of `s` from `c`. -/
theorem loopCoord_turn {c s : ℝ} (h : |s - c| ≤ 1 / 2) :
    loopCoord c (turn s) = max 0 (min 1 (4 * |s - c| - 1 / 2)) := by
  have hπ := Real.pi_pos
  rw [loopCoord, ← Circle.coe_mul, ← turn_add, turn, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_re, ← Real.cos_abs, Real.arccos_cos (abs_nonneg _)]
  · rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π), sub_eq_add_neg s c]
    field_simp
  · rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π), ← sub_eq_add_neg]
    nlinarith

/-- The coordinate is periodic. -/
theorem loopCoord_turn_add_one (c s : ℝ) : loopCoord c (turn (s + 1)) = loopCoord c (turn s) := by
  rw [turn_add, turn_one, mul_one]

/-- The loop runs down the left side, along the bottom, up the right side and back along the
top. -/
theorem squareLoop_left {u : ℝ} (h₀ : 0 ≤ u) (h₁ : u ≤ 1) :
    squareLoop (turn (3 / 8 - u / 4)) = (0, u) := by
  have a : |(3 / 8 - u / 4 : ℝ) - 1 / 4| ≤ 1 / 8 := abs_le.2 ⟨by linarith, by linarith⟩
  have b : |(3 / 8 - u / 4 : ℝ) - 1 / 2| = 1 / 8 + u / 4 := by
    rw [abs_of_neg (by linarith)]; ring
  rw [squareLoop, loopCoord_turn (by linarith), loopCoord_turn (by linarith), b,
    max_eq_left (by rw [min_le_iff]; right; linarith), show 4 * (1 / 8 + u / 4) - 1 / 2 = u by ring,
    min_eq_right h₁, max_eq_right h₀]

/-- The bottom side. -/
theorem squareLoop_bottom {u : ℝ} (h₀ : 0 ≤ u) (h₁ : u ≤ 1) :
    squareLoop (turn (3 / 8 + u / 4)) = (u, 0) := by
  have a : |(3 / 8 + u / 4 : ℝ) - 1 / 2| ≤ 1 / 8 := abs_le.2 ⟨by linarith, by linarith⟩
  have b : |(3 / 8 + u / 4 : ℝ) - 1 / 4| = 1 / 8 + u / 4 := by
    rw [abs_of_pos (by linarith)]; ring
  rw [squareLoop, loopCoord_turn (by linarith), loopCoord_turn (by linarith), b,
    show 4 * (1 / 8 + u / 4) - 1 / 2 = u by ring, min_eq_right h₁, max_eq_right h₀,
    max_eq_left (by rw [min_le_iff]; right; linarith)]

/-- The right side. -/
theorem squareLoop_right {u : ℝ} (h₀ : 0 ≤ u) (h₁ : u ≤ 1) :
    squareLoop (turn (5 / 8 + u / 4)) = (1, u) := by
  have a : 3 / 8 ≤ |(5 / 8 + u / 4 : ℝ) - 1 / 4| ∧ |(5 / 8 + u / 4 : ℝ) - 1 / 4| ≤ 1 := by
    rw [abs_of_pos (by linarith)]; constructor <;> linarith
  have a' : loopCoord (1 / 4) (turn (5 / 8 + u / 4)) = 1 := by
    by_cases hu : u ≤ 1 / 2
    · rw [loopCoord_turn (by rw [abs_of_pos (by linarith)]; linarith),
        min_eq_left (by linarith [a.1]), max_eq_right zero_le_one]
    · rw [show (5 / 8 + u / 4 : ℝ) = (u / 4 - 3 / 8) + 1 by ring, loopCoord_turn_add_one,
        loopCoord_turn (by rw [abs_of_neg (by linarith)]; linarith),
        min_eq_left (by rw [abs_of_neg (by linarith)]; linarith), max_eq_right zero_le_one]
  have b : |(5 / 8 + u / 4 : ℝ) - 1 / 2| = 1 / 8 + u / 4 := by
    rw [abs_of_pos (by linarith)]; ring
  rw [squareLoop, a', loopCoord_turn (by linarith), b,
    show 4 * (1 / 8 + u / 4) - 1 / 2 = u by ring, min_eq_right h₁, max_eq_right h₀]

/-- The top side. -/
theorem squareLoop_top {u : ℝ} (h₀ : 0 ≤ u) (h₁ : u ≤ 1) :
    squareLoop (turn (1 / 8 - u / 4)) = (u, 1) := by
  have b : |(1 / 8 - u / 4 : ℝ) - 1 / 4| = 1 / 8 + u / 4 := by
    rw [abs_of_neg (by linarith)]; ring
  have b' : loopCoord (1 / 2) (turn (1 / 8 - u / 4)) = 1 := by
    by_cases hu : u ≤ 1 / 2
    · rw [loopCoord_turn (by rw [abs_of_neg (by linarith)]; linarith),
        min_eq_left (by rw [abs_of_neg (by linarith)]; linarith), max_eq_right zero_le_one]
    · rw [← loopCoord_turn_add_one, loopCoord_turn (by rw [abs_of_pos (by linarith)]; linarith),
        min_eq_left (by rw [abs_of_pos (by linarith)]; linarith), max_eq_right zero_le_one]
  rw [squareLoop, b', loopCoord_turn (by linarith), b,
    show 4 * (1 / 8 + u / 4) - 1 / 2 = u by ring, min_eq_right h₁, max_eq_right h₀]

/-- Every point of the circle lies on one of the four sides. -/
theorem exists_side (ζ : Circle) : ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧
    (ζ = turn (3 / 8 - u / 4) ∨ ζ = turn (3 / 8 + u / 4) ∨ ζ = turn (5 / 8 + u / 4) ∨
      ζ = turn (1 / 8 - u / 4)) := by
  obtain ⟨s, h₀, h₁, rfl⟩ := exists_turn_eq ζ
  by_cases ha : s ≤ 3 / 8
  · exact ⟨4 * (3 / 8 - s), by linarith, by linarith, Or.inl (congrArg turn (by ring))⟩
  by_cases hb : s ≤ 5 / 8
  · exact ⟨4 * (s - 3 / 8), by linarith, by linarith, Or.inr (Or.inl (congrArg turn (by ring)))⟩
  by_cases hc : s ≤ 7 / 8
  · exact ⟨4 * (s - 5 / 8), by linarith, by linarith,
      Or.inr (Or.inr (Or.inl (congrArg turn (by ring))))⟩
  · refine ⟨4 * (9 / 8 - s), by linarith, by linarith, Or.inr (Or.inr (Or.inr ?_))⟩
    rw [show (1 / 8 - 4 * (9 / 8 - s) / 4 : ℝ) = s - 1 by ring,
      show turn s = turn (s - 1 + 1) by rw [sub_add_cancel], turn_add, turn_one, mul_one]

/-- The loop lies on the boundary of the square. -/
theorem squareLoop_boundary (ζ : Circle) :
    max |(squareLoop ζ).1 - 1 / 2| |(squareLoop ζ).2 - 1 / 2| = 1 / 2 := by
  obtain ⟨u, h₀, h₁, h⟩ := exists_side ζ
  have hu : |u - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  rcases h with rfl | rfl | rfl | rfl <;>
    simp only [squareLoop_left h₀ h₁, squareLoop_bottom h₀ h₁, squareLoop_right h₀ h₁,
      squareLoop_top h₀ h₁] <;> norm_num <;> exact hu

/-- The loop is injective. -/
theorem injective_squareLoop : Function.Injective squareLoop := by
  intro ζ ζ' h
  have key : ∀ ζ, (squareLoop ζ).1 = 0 → ζ = turn (3 / 8 - (squareLoop ζ).2 / 4) := by
    intro ζ hζ
    obtain ⟨u, h₀, h₁, h⟩ := exists_side ζ
    rcases h with rfl | rfl | rfl | rfl
    · rw [squareLoop_left h₀ h₁]
    · rw [squareLoop_bottom h₀ h₁] at hζ ⊢; exact congrArg turn (by simp_all)
    · rw [squareLoop_right h₀ h₁] at hζ; exact absurd hζ one_ne_zero
    · rw [squareLoop_top h₀ h₁] at hζ ⊢; exact congrArg turn (by simp_all; norm_num)
  have key₁ : ∀ ζ, (squareLoop ζ).1 = 1 → ζ = turn (5 / 8 + (squareLoop ζ).2 / 4) := by
    intro ζ hζ
    obtain ⟨u, h₀, h₁, h⟩ := exists_side ζ
    rcases h with rfl | rfl | rfl | rfl
    · rw [squareLoop_left h₀ h₁] at hζ; exact absurd hζ zero_ne_one
    · rw [squareLoop_bottom h₀ h₁] at hζ ⊢; exact congrArg turn (by simp_all; norm_num)
    · rw [squareLoop_right h₀ h₁]
    · rw [squareLoop_top h₀ h₁] at hζ ⊢
      obtain rfl : u = 1 := hζ
      rw [show (5 / 8 + (1 : ℝ) / 4 : ℝ) = (1 / 8 - 1 / 4) + 1 by norm_num, turn_add, turn_one,
        mul_one]
  have key₂ : ∀ ζ, (squareLoop ζ).1 ≠ 0 → (squareLoop ζ).1 ≠ 1 →
      ζ = if (squareLoop ζ).2 = 0 then turn (3 / 8 + (squareLoop ζ).1 / 4)
        else turn (1 / 8 - (squareLoop ζ).1 / 4) := by
    intro ζ hζ hζ'
    obtain ⟨u, h₀, h₁, h⟩ := exists_side ζ
    rcases h with rfl | rfl | rfl | rfl
    · simp [squareLoop_left h₀ h₁] at hζ
    · simp [squareLoop_bottom h₀ h₁]
    · simp [squareLoop_right h₀ h₁] at hζ'
    · rw [squareLoop_top h₀ h₁]; simp
  by_cases a : (squareLoop ζ).1 = 0
  · rw [key ζ a, key ζ' (h ▸ a), h]
  by_cases b : (squareLoop ζ).1 = 1
  · rw [key₁ ζ b, key₁ ζ' (h ▸ b), h]
  · rw [key₂ ζ a b, key₂ ζ' (h ▸ a) (h ▸ b), h]

/-- The height in the cone is twice the sup norm about the centre. -/
theorem max_squareCone {ρ : ℝ} (hρ : 0 ≤ ρ) (ζ : Circle) :
    max |(squareCone (ρ, ζ)).1 - 1 / 2| |(squareCone (ρ, ζ)).2 - 1 / 2| = ρ / 2 := by
  simp only [squareCone, add_sub_cancel_left, abs_mul, abs_of_nonneg hρ]
  rw [← mul_max_of_nonneg _ _ hρ, squareLoop_boundary]
  ring

/-- The fibres of the cone. -/
theorem squareCone_eq_iff {ρ ρ' : ℝ} (hρ : 0 ≤ ρ) (hρ' : 0 ≤ ρ') (ζ ζ' : Circle) :
    squareCone (ρ, ζ) = squareCone (ρ', ζ') ↔ ρ = ρ' ∧ (ρ = 0 ∨ ζ = ζ') := by
  constructor
  · intro h
    have e : ρ = ρ' := by
      have h₁ := max_squareCone hρ ζ
      rw [h, max_squareCone hρ' ζ'] at h₁
      linarith
    subst e
    refine ⟨rfl, (eq_or_ne ρ 0).imp id fun h0 => injective_squareLoop ?_⟩
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    simp only [squareCone, add_right_inj] at h₁ h₂
    refine Prod.ext ?_ ?_
    · have := mul_left_cancel₀ h0 h₁; linarith
    · have := mul_left_cancel₀ h0 h₂; linarith
  · rintro ⟨rfl, rfl | rfl⟩
    · simp [squareCone]
    · rfl

/-- The cone stays in the square. -/
theorem squareCone_mem {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (ζ : Circle) :
    (squareCone (ρ, ζ)).1 ∈ Icc (0 : ℝ) 1 ∧ (squareCone (ρ, ζ)).2 ∈ Icc (0 : ℝ) 1 := by
  have h := max_squareCone hρ ζ
  have h₁ := abs_le.1 ((le_max_left _ _).trans_eq h)
  have h₂ := abs_le.1 ((le_max_right _ _).trans_eq h)
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The cone fills the square. -/
theorem exists_squareCone_eq {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    ∃ ρ ∈ Icc (0 : ℝ) 1, ∃ ζ, squareCone (ρ, ζ) = (a, b) := by
  obtain ⟨ha₀, ha₁⟩ := ha
  obtain ⟨hb₀, hb₁⟩ := hb
  let ρ := 2 * max |a - 1 / 2| |b - 1 / 2|
  have hρ₀ : 0 ≤ ρ := mul_nonneg two_pos.le ((abs_nonneg _).trans (le_max_left _ _))
  have hρ₁ : ρ ≤ 1 := by
    have := max_le (abs_le.2 ⟨by linarith, by linarith⟩ : |a - 1 / 2| ≤ 1 / 2)
      (abs_le.2 ⟨by linarith, by linarith⟩ : |b - 1 / 2| ≤ 1 / 2)
    simp only [ρ]; linarith
  refine ⟨ρ, ⟨hρ₀, hρ₁⟩, ?_⟩
  rcases hρ₀.eq_or_lt with h0 | h0
  · refine ⟨1, ?_⟩
    have h' : max |a - 1 / 2| |b - 1 / 2| = 0 := by simp only [ρ] at h0; linarith
    have e₁ := abs_nonpos_iff.1 ((le_max_left _ _).trans_eq h')
    have e₂ := abs_nonpos_iff.1 ((le_max_right _ _).trans_eq h')
    rw [← h0]
    simp only [squareCone, zero_mul, add_zero]
    exact Prod.ext (by linarith) (by linarith)
  · let x := 1 / 2 + (a - 1 / 2) / ρ
    let y := 1 / 2 + (b - 1 / 2) / ρ
    have hm : max |x - 1 / 2| |y - 1 / 2| = 1 / 2 := by
      simp only [x, y, add_sub_cancel_left, abs_div, abs_of_pos h0]
      rw [max_div_div_right h0.le, div_eq_iff h0.ne']
      simp only [ρ]; ring
    have hx := abs_le.1 ((le_max_left _ _).trans_eq hm)
    have hy := abs_le.1 ((le_max_right _ _).trans_eq hm)
    have hu₀ : (0 : ℝ) ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 :=
      ⟨by linarith, by linarith, by linarith, by linarith⟩
    obtain ⟨ζ, hζ⟩ : ∃ ζ, squareLoop ζ = (x, y) := by
      rcases max_choice |x - 1 / 2| |y - 1 / 2| with e | e <;> rw [e] at hm <;>
        rcases (abs_eq (by norm_num)).1 hm with e' | e'
      · exact ⟨_, (squareLoop_right hu₀.2.2.1 hu₀.2.2.2).trans (Prod.ext (by linarith) rfl)⟩
      · exact ⟨_, (squareLoop_left hu₀.2.2.1 hu₀.2.2.2).trans (Prod.ext (by linarith) rfl)⟩
      · exact ⟨_, (squareLoop_top hu₀.1 hu₀.2.1).trans (Prod.ext rfl (by linarith))⟩
      · exact ⟨_, (squareLoop_bottom hu₀.1 hu₀.2.1).trans (Prod.ext rfl (by linarith))⟩
    refine ⟨ζ, ?_⟩
    simp only [squareCone, hζ, x, y, add_sub_cancel_left]
    rw [mul_div_cancel₀ _ h0.ne', mul_div_cancel₀ _ h0.ne']
    simp

end BordismPresentation.Model.Anomaly
