/-
Lengths of chords in an equilateral triangle.
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chords of an equilateral triangle

The simplices of a complex are given the metric in which every edge has length one, so that two
points with barycentric coordinates `p` and `q` in a face `F` have squared distance half the sum
of the squared differences of their coordinates. Seen from one edge of a triangle this is the
plane, with the place along the edge as first and `√3 / 2` times the coordinate at the opposite
vertex as second coordinate.

## Main definitions

* `SmithConjecture.Engine.chordLength`: the distance of two points of a face.
* `SmithConjecture.Engine.cosine`: the cosine of the angle at the edge, as a function of the
  slope of a chord.

## Main results

* `SmithConjecture.Engine.chordLength_eq_plane`: the distance seen from an edge.
* `SmithConjecture.Engine.cosine_strictMono`: a steeper chord has a smaller angle.
* `SmithConjecture.Engine.sqrt_le_tangent`: a square root lies below its tangents.
* `SmithConjecture.Engine.le_sum_sub_of_sq_le`: what a corner of a broken path costs.
-/

noncomputable section

namespace SmithConjecture.Engine

variable {V : Type*}

/-- The distance of two points of the face `F`, given by barycentric coordinates, when all edges
have length one. -/
def chordLength (F : Finset V) (p q : V → ℝ) : ℝ :=
  √((∑ v ∈ F, (p v - q v) ^ 2) / 2)

/-- A distance is not negative. -/
theorem chordLength_nonneg (F : Finset V) (p q : V → ℝ) : 0 ≤ chordLength F p q :=
  Real.sqrt_nonneg _

/-- The distance is symmetric. -/
theorem chordLength_comm (F : Finset V) (p q : V → ℝ) :
    chordLength F p q = chordLength F q p := by
  unfold chordLength
  congr 2
  exact Finset.sum_congr rfl fun v _ => by ring

/-- The distance depends only on the coordinates on the face. -/
theorem chordLength_congr {F : Finset V} {p q p' q' : V → ℝ} (hp : ∀ v ∈ F, p v = p' v)
    (hq : ∀ v ∈ F, q v = q' v) : chordLength F p q = chordLength F p' q' := by
  unfold chordLength
  congr 2
  exact Finset.sum_congr rfl fun v hv => by rw [hp v hv, hq v hv]

/-- The first plane coordinate seen from the edge of `lo` and `hi`, with `r` the third vertex. -/
def abscissa (hi r : V) (p : V → ℝ) : ℝ := p hi + p r / 2

/-- The distance of two points of a triangle, seen from one of its edges. -/
theorem chordLength_eq_plane [DecidableEq V] {lo hi r : V} (h₁ : lo ≠ hi) (h₂ : lo ≠ r)
    (h₃ : hi ≠ r) {p q : V → ℝ} (hp : p lo + p hi + p r = 1) (hq : q lo + q hi + q r = 1) :
    chordLength {lo, hi, r} p q =
      √((abscissa hi r q - abscissa hi r p) ^ 2 + 3 / 4 * (q r - p r) ^ 2) := by
  unfold chordLength abscissa
  congr 1
  rw [Finset.sum_insert (by simp [h₁, h₂]), Finset.sum_pair h₃]
  have hl : p lo - q lo = -(p hi - q hi) - (p r - q r) := by linarith
  rw [hl]
  ring

/-- The cosine of the angle with the edge of a direction of slope `a`, in the coordinates of an
equilateral triangle. -/
def cosine (a : ℝ) : ℝ := a / √(a ^ 2 + 3 / 4)

/-- The cosine grows strictly with the slope. -/
theorem cosine_strictMono : StrictMono cosine := by
  intro a b hab
  have ha : 0 < √(a ^ 2 + 3 / 4) := by positivity
  have hb : 0 < √(b ^ 2 + 3 / 4) := by positivity
  have ha2 := Real.sq_sqrt (show (0 : ℝ) ≤ a ^ 2 + 3 / 4 by positivity)
  have hb2 := Real.sq_sqrt (show (0 : ℝ) ≤ b ^ 2 + 3 / 4 by positivity)
  rw [cosine, cosine, div_lt_div_iff₀ ha hb]
  by_contra hle
  rw [not_lt] at hle
  rcases le_total 0 a with h0 | h0
  · have h0b : 0 ≤ b := h0.trans hab.le
    have hsq : (b * √(a ^ 2 + 3 / 4)) ^ 2 ≤ (a * √(b ^ 2 + 3 / 4)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg h0b ha.le) hle 2
    rw [mul_pow, mul_pow, ha2, hb2] at hsq
    nlinarith [mul_pos (sub_pos.2 hab) (show 0 < a + b by linarith)]
  · rcases le_total 0 b with h1 | h1
    · rcases h0.lt_or_eq with h0' | rfl
      · nlinarith [mul_neg_of_neg_of_pos h0' hb, mul_nonneg h1 ha.le]
      · have : 0 < b := hab
        nlinarith [mul_pos this ha]
    · have hsq : (-(a * √(b ^ 2 + 3 / 4))) ^ 2 ≤ (-(b * √(a ^ 2 + 3 / 4))) ^ 2 :=
        pow_le_pow_left₀ (by nlinarith [mul_nonneg (neg_nonneg.2 h0) hb.le]) (by linarith) 2
      rw [neg_sq, neg_sq, mul_pow, mul_pow, ha2, hb2] at hsq
      nlinarith [mul_pos (sub_pos.2 hab) (show 0 < -(a + b) by linarith)]

/-- A square root lies below its tangent: the root of `l ^ 2 + x` is at most `l + x / (2 l)`. -/
theorem sqrt_le_tangent {l x : ℝ} (hl : 0 < l) (hx : 0 ≤ l ^ 2 + x) :
    √(l ^ 2 + x) ≤ l + x / (2 * l) := by
  have h : l + x / (2 * l) = ((l ^ 2 + x) + l ^ 2) / (2 * l) := by field_simp; ring
  rw [h, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (√(l ^ 2 + x) - l), Real.sq_sqrt hx]

/-- A path of two segments of lengths `a` and `b` with an angle between them is longer than the
segment `c` between its ends, by at least a share of the shorter piece. -/
theorem le_sum_sub_of_sq_le {a b c κ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hκ : κ ≤ 1) (h : c ^ 2 ≤ a ^ 2 + b ^ 2 + 2 * a * b * κ) :
    min a b * (1 - κ) / 2 ≤ a + b - c := by
  have hκ' : 0 ≤ 1 - κ := by linarith
  have hcab : c ≤ a + b := by
    refine (pow_le_pow_iff_left₀ hc (by linarith) two_ne_zero).1 (h.trans ?_)
    nlinarith [mul_nonneg (mul_nonneg ha hb) hκ']
  rcases (add_nonneg ha hb).lt_or_eq with hpos | h0
  · have key : a * b * (1 - κ) ≤ (a + b - c) * (a + b) := by nlinarith
    have hmin : min a b * (a + b) ≤ 2 * (a * b) := by
      rcases le_total a b with hab | hab
      · rw [min_eq_left hab]; nlinarith
      · rw [min_eq_right hab]; nlinarith
    refine le_of_mul_le_mul_right ?_ hpos
    nlinarith [mul_le_mul_of_nonneg_right hmin hκ']
  · rw [show a = 0 by linarith, min_eq_left hb]
    linarith

end SmithConjecture.Engine
