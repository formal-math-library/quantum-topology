/-
Piecewise linear pinches of the line and the absorption of a box along curves through it.
-/
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Lattice
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic

/-!
# Absorbing a box

`pinch a b c d` is the piecewise linear homeomorphism of the line which is the identity outside
`[a, d]` and carries `b` to `c`.

The cube `[-1, 1]³` is attached to a set `K` along some of its faces: along its last axis by the
face `1`, along each of the first two axes by both faces, by none or by the face `1`.  Pinching
along the straight lines which in each of these axes diverge from the middle, converge to it, or
diverge from a point beyond the free face gives a homeomorphism of space which carries `K` with
the cube onto `K` and moves no point away from small neighbourhoods of the faces.

## Main results

* `FiniteTypeFoundations.Clasp.exists_absorb`.
-/

open Set Topology

noncomputable section

namespace FiniteTypeFoundations

namespace Clasp

/-! ### Pinches -/

/-- The piecewise linear map of the line which is the identity outside `[a, d]` and carries `b`
to `c`. -/
def pinch (a b c d t : ℝ) : ℝ :=
  t + (c - b) * max 0 (min ((t - a) / (b - a)) ((d - t) / (d - b)))

variable {a b c d t : ℝ}

theorem pinch_of_le (h : t ≤ a) (hab : a < b) : pinch a b c d t = t := by
  rw [pinch, max_eq_left ((min_le_left _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))), mul_zero, add_zero]

theorem pinch_of_ge (h : d ≤ t) (hbd : b < d) : pinch a b c d t = t := by
  rw [pinch, max_eq_left ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))), mul_zero, add_zero]

theorem pinch_self (a b d t : ℝ) : pinch a b b d t = t := by
  simp [pinch]

theorem pinch_left (hab : a < b) (hbd : b < d) (h : t ∈ Icc a b) :
    pinch a b c d t = a + (t - a) * (c - a) / (b - a) := by
  obtain ⟨h0, h1⟩ := h
  have hb : 0 < b - a := by linarith
  have hd : 0 < d - b := by linarith
  rw [pinch, min_eq_left, max_eq_right (div_nonneg (by linarith) hb.le)]
  · field_simp; ring
  · rw [div_le_div_iff₀ hb hd]; nlinarith

theorem pinch_right (hab : a < b) (hbd : b < d) (h : t ∈ Icc b d) :
    pinch a b c d t = d - (d - t) * (d - c) / (d - b) := by
  obtain ⟨h0, h1⟩ := h
  have hb : 0 < b - a := by linarith
  have hd : 0 < d - b := by linarith
  rw [pinch, min_eq_right, max_eq_right (div_nonneg (by linarith) hd.le)]
  · field_simp; ring
  · rw [div_le_div_iff₀ hd hb]; nlinarith

theorem pinch_apply_knot (hab : a < b) (hbd : b < d) : pinch a b c d b = c := by
  have hb : b - a ≠ 0 := by linarith
  rw [pinch_left hab hbd ⟨hab.le, le_rfl⟩]
  field_simp
  ring

/-- The knot and the ends of a pinch go to those of the opposite one, linearly between. -/
theorem pinch_pinch (hab : a < b) (hbd : b < d) (hac : a < c) (hcd : c < d) (t : ℝ) :
    pinch a c b d (pinch a b c d t) = t := by
  have hb : 0 < b - a := by linarith
  have hd : 0 < d - b := by linarith
  rcases le_or_gt t a with h | h
  · rw [pinch_of_le h hab, pinch_of_le h hac]
  rcases le_or_gt d t with h' | h'
  · rw [pinch_of_ge h' hbd, pinch_of_ge h' hcd]
  rcases le_or_gt t b with h'' | h''
  · have e := pinch_left (c := c) hab hbd ⟨h.le, h''⟩
    have hm : pinch a b c d t ∈ Icc a c := by
      rw [e]
      refine ⟨le_add_of_nonneg_right (div_nonneg (mul_nonneg (by linarith) (by linarith)) hb.le),
        ?_⟩
      rw [← le_sub_iff_add_le', div_le_iff₀ hb]
      nlinarith
    rw [pinch_left hac hcd hm, e]
    have : c - a ≠ 0 := by linarith
    field_simp
    ring
  · have e := pinch_right (c := c) hab hbd ⟨h''.le, h'.le⟩
    have hm : pinch a b c d t ∈ Icc c d := by
      rw [e]
      refine ⟨?_, sub_le_self _ (div_nonneg (mul_nonneg (by linarith) (by linarith)) hd.le)⟩
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hd]
      nlinarith
    rw [pinch_right hac hcd hm, e]
    have : d - c ≠ 0 := by linarith
    field_simp
    ring

theorem pinch_mem (hab : a < b) (hbd : b < d) (hac : a < c) (hcd : c < d) (h : t ∈ Icc a d) :
    pinch a b c d t ∈ Icc a d := by
  by_contra hout
  rw [mem_Icc, not_and_or, not_le, not_le] at hout
  have e : pinch a c b d (pinch a b c d t) = pinch a b c d t := by
    rcases hout with h' | h'
    exacts [pinch_of_le h'.le hac, pinch_of_ge h'.le hcd]
  rw [pinch_pinch hab hbd hac hcd] at e
  rcases hout with h' | h' <;> linarith [h.1, h.2]

theorem strictMono_pinch (hab : a < b) (hbd : b < d) (hac : a < c) (hcd : c < d) :
    StrictMono (pinch a b c d) := by
  refine (Continuous.strictMono_of_inj ?_ (Function.LeftInverse.injective
    (pinch_pinch hab hbd hac hcd))).resolve_right fun hanti => ?_
  · unfold pinch; fun_prop
  · have h1 := hanti (show a - 2 < a - 1 by linarith)
    rw [pinch_of_le (by linarith) hab, pinch_of_le (by linarith) hab] at h1
    linarith

theorem continuous_pinch {X : Type*} [TopologicalSpace X] {a b c d t : X → ℝ} (ha : Continuous a)
    (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) (ht : Continuous t)
    (hab : ∀ x, a x < b x) (hbd : ∀ x, b x < d x) :
    Continuous fun x => pinch (a x) (b x) (c x) (d x) (t x) := by
  refine ht.add ((hc.sub hb).mul (continuous_const.max (((ht.sub ha).div (hb.sub ha) ?_).min
    ((hd.sub ht).div (hd.sub hb) ?_))))
  · exact fun x => (sub_pos.2 (hab x)).ne'
  · exact fun x => (sub_pos.2 (hbd x)).ne'

/-! ### The lines through a cube -/

/-- How the cube is attached along a transversal axis: by both faces, by none, or by the face
`1`. -/
inductive Attach : Type
  | both
  | free
  | high
  deriving DecidableEq

namespace Attach

variable (k : Attach) {u s η : ℝ}

/-- The centre of the lines. -/
def centre : Attach → ℝ
  | high => -4
  | _ => 0

/-- The spread of the lines at the height `s`. -/
def spread : Attach → ℝ → ℝ
  | free, s => 3 - max (-2) (min 2 s)
  | _, s => 3 + max (-2) (min 2 s)

theorem spread_pos (s : ℝ) : 1 ≤ k.spread s := by
  have h1 : -2 ≤ max (-2 : ℝ) (min 2 s) := le_max_left _ _
  have h2 : max (-2 : ℝ) (min 2 s) ≤ 2 := max_le (by norm_num) (min_le_left _ _)
  cases k <;> simp only [spread] <;> linarith

theorem continuous_spread : Continuous k.spread := by
  cases k
  · exact (by fun_prop : Continuous fun s : ℝ => 3 + max (-2) (min 2 s))
  · exact (by fun_prop : Continuous fun s : ℝ => 3 - max (-2) (min 2 s))
  · exact (by fun_prop : Continuous fun s : ℝ => 3 + max (-2) (min 2 s))

/-- The coordinate of the line `u` at the height `s`. -/
def point (u s : ℝ) : ℝ :=
  k.centre + u * k.spread s

/-- The line through `x` at the height `s`. -/
def line (x s : ℝ) : ℝ :=
  (x - k.centre) / k.spread s

theorem point_line (x s : ℝ) : k.point (k.line x s) s = x := by
  have := k.spread_pos s
  rw [point, line, div_mul_cancel₀ _ (by linarith)]
  ring

theorem line_point (u s : ℝ) : k.line (k.point u s) s = u := by
  have := k.spread_pos s
  rw [point, line, add_sub_cancel_left, mul_div_assoc, div_self (by linarith), mul_one]

/-- The condition of the free faces. -/
def Free : Attach → ℝ → Prop
  | both, _ => True
  | free, x => |x| ≤ 1
  | high, x => -1 ≤ x

/-- The strict condition of the free faces. -/
def FreeStrict : Attach → ℝ → Prop
  | both, _ => True
  | free, x => |x| < 1
  | high, x => -1 < x

/-- The condition of the attached faces. -/
def Bound : Attach → ℝ → Prop
  | free, _ => True
  | both, x => |x| ≤ 1
  | high, x => x ≤ 1

/-- The strict condition of the attached faces. -/
def BoundStrict : Attach → ℝ → Prop
  | free, _ => True
  | both, x => |x| < 1
  | high, x => x < 1

theorem free_and_bound {x : ℝ} : k.Free x ∧ k.Bound x ↔ |x| ≤ 1 := by
  cases k <;> simp [Free, Bound, abs_le]

/-- Where the line `u` enters between the free faces. -/
def enter : Attach → ℝ → ℝ
  | both, _ => -3
  | free, u => 3 - 1 / max |u| (1 / 9)
  | high, u => 3 / max u (1 / 9) - 3

/-- Where the line `u` leaves between the attached faces. -/
def leave : Attach → ℝ → ℝ
  | free, _ => 3
  | both, u => 1 / max |u| (1 / 9) - 3
  | high, u => 5 / max u (1 / 9) - 3

theorem continuous_enter : Continuous k.enter := by
  have h : ∀ x : ℝ, max x (1 / 9) ≠ 0 := fun x =>
    ((show (0 : ℝ) < 1 / 9 by norm_num).trans_le (le_max_right _ _)).ne'
  cases k
  · exact continuous_const
  · exact continuous_const.sub (continuous_const.div
      (by fun_prop : Continuous fun u : ℝ => max |u| (1 / 9)) fun u => h _)
  · exact (continuous_const.div
      (by fun_prop : Continuous fun u : ℝ => max u (1 / 9)) fun u => h _).sub continuous_const

theorem continuous_leave : Continuous k.leave := by
  have h : ∀ x : ℝ, max x (1 / 9) ≠ 0 := fun x =>
    ((show (0 : ℝ) < 1 / 9 by norm_num).trans_le (le_max_right _ _)).ne'
  cases k
  · exact (continuous_const.div
      (by fun_prop : Continuous fun u : ℝ => max |u| (1 / 9)) fun u => h _).sub continuous_const
  · exact continuous_const
  · exact (continuous_const.div
      (by fun_prop : Continuous fun u : ℝ => max u (1 / 9)) fun u => h _).sub continuous_const

/-- The clamps do not change the conditions at the heights up to `2`. -/
private theorem div_max_conditions {v A c : ℝ} (hA : 0 < A) (hA5 : A ≤ 5) (hc : c ∈ Icc 1 5) :
    (v * A ≤ c ↔ A ≤ c / max v (1 / 9)) ∧ (v * A < c ↔ A < c / max v (1 / 9)) := by
  have hm : (0 : ℝ) < max v (1 / 9) := (by norm_num : (0 : ℝ) < 1 / 9).trans_le (le_max_right _ _)
  rw [le_div_iff₀ hm, lt_div_iff₀ hm]
  rcases le_or_gt (1 / 9) v with h | h
  · rw [max_eq_left h, mul_comm]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · rw [max_eq_right h.le]
    constructor <;> constructor <;> intro _ <;> nlinarith [hc.1]

theorem conditions (hs : s ∈ Icc (-2 : ℝ) 2) :
    (k.Free (k.point u s) ↔ k.enter u ≤ s) ∧ (k.FreeStrict (k.point u s) ↔ k.enter u < s) ∧
      (k.Bound (k.point u s) ↔ s ≤ k.leave u) ∧
      (k.BoundStrict (k.point u s) ↔ s < k.leave u) := by
  have hclamp : max (-2 : ℝ) (min 2 s) = s := by rw [min_eq_right hs.2, max_eq_right hs.1]
  obtain ⟨h0, h1⟩ := hs
  cases k with
  | both =>
    have e : |(Attach.both).point u s| = |u| * (3 + s) := by
      simp [point, centre, spread, hclamp, abs_mul, abs_of_nonneg (show 0 ≤ 3 + s by linarith)]
    obtain ⟨hle, hlt⟩ := div_max_conditions (v := |u|) (A := 3 + s) (c := 1) (by linarith)
      (by linarith) ⟨le_rfl, by norm_num⟩
    simp only [Free, FreeStrict, Bound, BoundStrict, enter, leave, e, hle, hlt, le_sub_iff_add_le',
      lt_sub_iff_add_lt', true_iff]
    exact ⟨by linarith, by linarith, trivial, trivial⟩
  | free =>
    have e : |(Attach.free).point u s| = |u| * (3 - s) := by
      simp [point, centre, spread, hclamp, abs_mul, abs_of_nonneg (show 0 ≤ 3 - s by linarith)]
    obtain ⟨hle, hlt⟩ := div_max_conditions (v := |u|) (A := 3 - s) (c := 1) (by linarith)
      (by linarith) ⟨le_rfl, by norm_num⟩
    simp only [Free, FreeStrict, Bound, BoundStrict, enter, leave, e, hle, hlt, true_iff]
    refine ⟨?_, ?_, by linarith, by linarith⟩ <;> constructor <;> intro _ <;> linarith
  | high =>
    have e : (Attach.high).point u s = -4 + u * (3 + s) := by
      simp [point, centre, spread, hclamp]
    obtain ⟨hle, hlt⟩ := div_max_conditions (v := u) (A := 3 + s) (c := 5) (by linarith)
      (by linarith) ⟨by norm_num, le_rfl⟩
    obtain ⟨hle', hlt'⟩ := div_max_conditions (v := u) (A := 3 + s) (c := 3) (by linarith)
      (by linarith) ⟨by norm_num, by norm_num⟩
    simp only [Free, FreeStrict, Bound, BoundStrict, enter, leave, e]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show -1 ≤ -4 + u * (3 + s) ↔ ¬ u * (3 + s) < 3 by
        constructor <;> intro <;> linarith, hlt', not_lt]
      constructor <;> intro <;> linarith
    · rw [show -1 < -4 + u * (3 + s) ↔ ¬ u * (3 + s) ≤ 3 by
        constructor <;> intro <;> linarith, hle', not_le]
      constructor <;> intro <;> linarith
    · rw [show -4 + u * (3 + s) ≤ 1 ↔ u * (3 + s) ≤ 5 by constructor <;> intro <;> linarith, hle]
      constructor <;> intro <;> linarith
    · rw [show -4 + u * (3 + s) < 1 ↔ u * (3 + s) < 5 by constructor <;> intro <;> linarith, hlt]
      constructor <;> intro <;> linarith

/-- Lines through the cube move slowly. -/
theorem abs_point_sub_le {s' : ℝ} (hs' : s' ∈ Icc (-1 : ℝ) 1) (h : |k.point u s'| ≤ 1)
    (hs : s ∈ Icc (-2 : ℝ) 2) : |k.point u s| ≤ 1 + 5 / 2 * |s - s'| := by
  have hc : max (-2 : ℝ) (min 2 s') = s' := by
    rw [min_eq_right (by linarith [hs'.2]), max_eq_right (by linarith [hs'.1])]
  have hc' : max (-2 : ℝ) (min 2 s) = s := by rw [min_eq_right hs.2, max_eq_right hs.1]
  obtain ⟨h2, h2'⟩ := hs'
  have hu : |u| * k.spread s' ≤ 5 := by
    rw [← abs_of_pos (lt_of_lt_of_le one_pos (k.spread_pos s')), ← abs_mul]
    have := abs_sub (k.point u s') k.centre
    have e : k.point u s' - k.centre = u * k.spread s' := by rw [point]; ring
    rw [e] at this
    have : |k.centre| ≤ 4 := by cases k <;> norm_num [centre]
    linarith
  have h2s : 2 ≤ k.spread s' := by cases k <;> simp only [spread, hc] <;> linarith
  have hd : |k.spread s - k.spread s'| = |s - s'| := by
    cases k <;> simp only [spread, hc, hc']
    · congr 1; ring
    · rw [← abs_neg]; congr 1; ring
    · congr 1; ring
  have e : k.point u s = k.point u s' + u * (k.spread s - k.spread s') := by
    simp only [point]; ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add h ?_)
  rw [abs_mul, hd]
  exact mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg u]) (abs_nonneg _)

/-- A point of the cube moved by `ε` toward the attached faces. -/
def nudge : Attach → ℝ → ℝ → ℝ
  | both, ε, x => x * (1 + ε)
  | free, ε, x => x * (1 - ε)
  | high, ε, x => x + ε

theorem nudge_zero (x : ℝ) : k.nudge 0 x = x := by
  cases k <;> simp [nudge]

theorem continuous_nudge (x : ℝ) : Continuous fun ε => k.nudge ε x := by
  cases k <;> simp only [nudge] <;> fun_prop

theorem nudge_free {ε x : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hε : ε ∈ Ioc 0 η) (hf : k.Free x)
    (hx : |x| ≤ 1) : k.FreeStrict (k.nudge ε x) ∧ |k.nudge ε x| ≤ 1 + 5 / 2 * η := by
  obtain ⟨h0, h1⟩ := hε
  cases k <;> simp only [nudge, FreeStrict, Free, true_and] at hf ⊢
  · rw [abs_mul, abs_of_pos (show 0 < 1 + ε by linarith)]
    nlinarith [abs_nonneg x]
  · rw [abs_mul, abs_of_pos (show 0 < 1 - ε by linarith)]
    constructor <;> nlinarith [abs_nonneg x]
  · rw [abs_le] at hx ⊢
    refine ⟨?_, ?_, ?_⟩ <;> linarith [hx.1, hx.2]

theorem nudge_bound {ε x : ℝ} (hε : ε ∈ Ioc 0 η)  (h : ¬ k.BoundStrict x) :
    ¬ k.BoundStrict (k.nudge ε x) := by
  obtain ⟨h0, h1⟩ := hε
  cases k <;> simp only [nudge, BoundStrict, not_true, not_lt] at h ⊢
  · rw [abs_mul, abs_of_pos (show 0 < 1 + ε by linarith)]
    nlinarith
  · linarith

end Attach

/-! ### Absorption -/

variable (k₁ k₂ : Attach)

/-- The unit cube `[-1, 1]³`. -/
def unitBox : Set (ℝ × ℝ × ℝ) :=
  {p | |p.1| ≤ 1 ∧ |p.2.1| ≤ 1 ∧ |p.2.2| ≤ 1}

/-- The neighbourhood of the cube beyond its free faces, off the attached ones. -/
def freeSide (η : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | (k₁.BoundStrict p.1 ∧ |p.1| ≤ 1 + 5 / 2 * η) ∧
    (k₂.BoundStrict p.2.1 ∧ |p.2.1| ≤ 1 + 5 / 2 * η) ∧ -1 - η ≤ p.2.2 ∧ p.2.2 < 1}

/-- The neighbourhood of the cube beyond its attached faces, off the free ones. -/
def boundSide (η : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | (k₁.FreeStrict p.1 ∧ |p.1| ≤ 1 + 5 / 2 * η) ∧
    (k₂.FreeStrict p.2.1 ∧ |p.2.1| ≤ 1 + 5 / 2 * η) ∧ -1 < p.2.2 ∧ p.2.2 ≤ 1 + η}

/-- **A box is absorbed.**  If `K` is closed, misses the free side of the cube and contains the
attached side off the free one, a homeomorphism fixed outside these two sides carries `K` with the
cube onto `K`. -/
theorem exists_absorb {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) {K : Set (ℝ × ℝ × ℝ)}
    (hK : IsClosed K) (hF : Disjoint (freeSide k₁ k₂ η) K)
    (hA : boundSide k₁ k₂ η ⊆ freeSide k₁ k₂ η ∪ K) :
    ∃ φ : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ),
      (∀ p, p ∉ freeSide k₁ k₂ η ∪ boundSide k₁ k₂ η → φ p = p) ∧
      ∀ p, φ p ∈ K ↔ p ∈ K ∪ unitBox := by
  let e₀ : ℝ → ℝ → ℝ := fun u v => max (-1) (max (k₁.enter u) (k₂.enter v))
  let e₁ : ℝ → ℝ → ℝ := fun u v => max (e₀ u v) (min 1 (min (k₁.leave u) (k₂.leave v)))
  have he₀ : Continuous fun q : ℝ × ℝ => e₀ q.1 q.2 :=
    continuous_const.max ((k₁.continuous_enter.comp continuous_fst).max
      (k₂.continuous_enter.comp continuous_snd))
  have he₁ : Continuous fun q : ℝ × ℝ => e₁ q.1 q.2 :=
    he₀.max (continuous_const.min ((k₁.continuous_leave.comp continuous_fst).min
      (k₂.continuous_leave.comp continuous_snd)))
  -- the pinch from the knot `b` to the knot `c` on the lines
  let mv : (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ) → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun b c p =>
    let u := k₁.line p.1 p.2.2
    let v := k₂.line p.2.1 p.2.2
    let s := pinch (e₀ u v - η) (b u v) (c u v) (e₁ u v + η) p.2.2
    (k₁.point u s, k₂.point v s, s)
  have hle : ∀ u v, e₀ u v ≤ e₁ u v := fun u v => le_max_left _ _
  have hcont : ∀ b c : ℝ → ℝ → ℝ, (Continuous fun q : ℝ × ℝ => b q.1 q.2) →
      (Continuous fun q : ℝ × ℝ => c q.1 q.2) →
      (∀ u v, e₀ u v - η < b u v ∧ b u v < e₁ u v + η) → Continuous (mv b c) := by
    intro b c hb hc hbb
    have hu : Continuous fun p : ℝ × ℝ × ℝ => k₁.line p.1 p.2.2 :=
      (continuous_fst.sub continuous_const).div (k₁.continuous_spread.comp (by fun_prop))
        fun p => (lt_of_lt_of_le one_pos (k₁.spread_pos _)).ne'
    have hv : Continuous fun p : ℝ × ℝ × ℝ => k₂.line p.2.1 p.2.2 :=
      ((continuous_fst.comp continuous_snd).sub continuous_const).div
        (k₂.continuous_spread.comp (by fun_prop))
        fun p => (lt_of_lt_of_le one_pos (k₂.spread_pos _)).ne'
    have hs := continuous_pinch ((he₀.comp (hu.prodMk hv)).sub continuous_const)
      (hb.comp (hu.prodMk hv)) (hc.comp (hu.prodMk hv))
      ((he₁.comp (hu.prodMk hv)).add continuous_const)
      (continuous_snd.comp continuous_snd) (fun p => (hbb _ _).1) fun p => (hbb _ _).2
    exact (continuous_const.add (hu.mul (k₁.continuous_spread.comp hs))).prodMk
      ((continuous_const.add (hv.mul (k₂.continuous_spread.comp hs))).prodMk hs)
  have hinv : ∀ b c : ℝ → ℝ → ℝ, (∀ u v, e₀ u v - η < b u v ∧ b u v < e₁ u v + η) →
      (∀ u v, e₀ u v - η < c u v ∧ c u v < e₁ u v + η) → ∀ p, mv c b (mv b c p) = p := by
    intro b c hb hc p
    simp only [mv, Attach.line_point]
    rw [pinch_pinch (hb _ _).1 (hb _ _).2 (hc _ _).1 (hc _ _).2, Attach.point_line,
      Attach.point_line]
  have hb0 : ∀ u v, e₀ u v - η < e₀ u v ∧ e₀ u v < e₁ u v + η :=
    fun u v => ⟨by linarith, by linarith [hle u v]⟩
  have hb1 : ∀ u v, e₀ u v - η < e₁ u v ∧ e₁ u v < e₁ u v + η :=
    fun u v => ⟨by linarith [hle u v], by linarith⟩
  let φ : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ) :=
    { toFun := mv e₀ e₁
      invFun := mv e₁ e₀
      left_inv := hinv _ _ hb0 hb1
      right_inv := hinv _ _ hb1 hb0
      continuous_toFun := hcont _ _ he₀ he₁ hb0
      continuous_invFun := hcont _ _ he₁ he₀ hb1 }
  -- the points of a line which is moved
  have hseg : ∀ u v, e₀ u v < e₁ u v → ∀ s ∈ Icc (e₀ u v - η) (e₁ u v + η),
      (s < e₁ u v → (k₁.point u s, k₂.point v s, s) ∈ freeSide k₁ k₂ η) ∧
      (e₁ u v ≤ s → (k₁.point u s, k₂.point v s, s) ∈ boundSide k₁ k₂ η) ∧
      (e₁ u v < s → (k₁.point u s, k₂.point v s, s) ∉ freeSide k₁ k₂ η) ∧
      ((k₁.point u s, k₂.point v s, s) ∈ unitBox ↔ s ∈ Icc (e₀ u v) (e₁ u v)) := by
    intro u v hlt s hs
    have heq : e₁ u v = min 1 (min (k₁.leave u) (k₂.leave v)) := by
      rcases max_choice (e₀ u v) (min 1 (min (k₁.leave u) (k₂.leave v))) with h | h
      · exact absurd (show e₀ u v = e₁ u v from h.symm) hlt.ne
      · exact h
    have hd₀ : -1 ≤ e₀ u v := le_max_left _ _
    have hd₁ : e₁ u v ≤ 1 := heq.le.trans (min_le_left _ _)
    have h0 : k₁.enter u ≤ e₀ u v ∧ k₂.enter v ≤ e₀ u v :=
      ⟨(le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
    have h1 : e₁ u v ≤ k₁.leave u ∧ e₁ u v ≤ k₂.leave v :=
      ⟨heq.le.trans ((min_le_right _ _).trans (min_le_left _ _)),
        heq.le.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
    have hsI : s ∈ Icc (-2 : ℝ) 2 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hin : ∀ s' ∈ Icc (e₀ u v) (e₁ u v),
        |k₁.point u s'| ≤ 1 ∧ |k₂.point v s'| ≤ 1 := fun s' hs' => by
      have hI : s' ∈ Icc (-2 : ℝ) 2 := ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
      exact ⟨(k₁.free_and_bound).1 ⟨(k₁.conditions hI).1.2 (h0.1.trans hs'.1),
          (k₁.conditions hI).2.2.1.2 (hs'.2.trans h1.1)⟩,
        (k₂.free_and_bound).1 ⟨(k₂.conditions hI).1.2 (h0.2.trans hs'.1),
          (k₂.conditions hI).2.2.1.2 (hs'.2.trans h1.2)⟩⟩
    have hnear : |k₁.point u s| ≤ 1 + 5 / 2 * η ∧ |k₂.point v s| ≤ 1 + 5 / 2 * η := by
      obtain ⟨s', hs', hd⟩ : ∃ s' ∈ Icc (e₀ u v) (e₁ u v), |s - s'| ≤ η := by
        refine ⟨max (e₀ u v) (min (e₁ u v) s), ⟨le_max_left _ _, max_le hlt.le (min_le_left _ _)⟩,
          ?_⟩
        rcases le_total s (e₁ u v) with h | h
        · rw [min_eq_right h]
          rcases le_total s (e₀ u v) with h' | h'
          · rw [max_eq_left h', abs_le]; constructor <;> linarith [hs.1]
          · rw [max_eq_right h', sub_self, abs_zero]; exact hη.le
        · rw [min_eq_left h, max_eq_right hlt.le, abs_le]; constructor <;> linarith [hs.2]
      have hI' : s' ∈ Icc (-1 : ℝ) 1 := ⟨hd₀.trans hs'.1, hs'.2.trans hd₁⟩
      constructor
      · linarith [k₁.abs_point_sub_le hI' (hin s' hs').1 hsI]
      · linarith [k₂.abs_point_sub_le hI' (hin s' hs').2 hsI]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, ?_⟩
    · exact ⟨⟨(k₁.conditions hsI).2.2.2.2 (h.trans_le h1.1), hnear.1⟩,
        ⟨(k₂.conditions hsI).2.2.2.2 (h.trans_le h1.2), hnear.2⟩, by linarith [hs.1],
        h.trans_le hd₁⟩
    · exact ⟨⟨(k₁.conditions hsI).2.1.2 (h0.1.trans_lt (hlt.trans_le h)), hnear.1⟩,
        ⟨(k₂.conditions hsI).2.1.2 (h0.2.trans_lt (hlt.trans_le h)), hnear.2⟩,
        (hd₀.trans_lt (hlt.trans_le h)), by linarith [hs.2]⟩
    · rintro ⟨⟨hb, -⟩, ⟨hb', -⟩, -, hb''⟩
      have := lt_min hb'' (lt_min ((k₁.conditions hsI).2.2.2.1 hb)
        ((k₂.conditions hsI).2.2.2.1 hb'))
      linarith [show s < e₁ u v from heq ▸ this]
    · refine ⟨fun ⟨hx, hy, hz⟩ => ?_, fun h => ⟨(hin s h).1, (hin s h).2, abs_le.2
        ⟨hd₀.trans h.1, h.2.trans hd₁⟩⟩⟩
      obtain ⟨hf, hb⟩ := (k₁.free_and_bound).2 hx
      obtain ⟨hf', hb'⟩ := (k₂.free_and_bound).2 hy
      rw [abs_le] at hz
      exact ⟨max_le hz.1 (max_le ((k₁.conditions hsI).1.1 hf) ((k₂.conditions hsI).1.1 hf')),
        heq ▸ le_min hz.2 (le_min ((k₁.conditions hsI).2.2.1.1 hb)
          ((k₂.conditions hsI).2.2.1.1 hb'))⟩
  have hout : ∀ (u v s : ℝ), |k₁.point u s| ≤ 1 → |k₂.point v s| ≤ 1 → |s| ≤ 1 →
      s ∈ Icc (e₀ u v) (e₁ u v) := by
    intro u v s hx hy hz
    obtain ⟨hf, hb⟩ := (k₁.free_and_bound).2 hx
    obtain ⟨hf', hb'⟩ := (k₂.free_and_bound).2 hy
    rw [abs_le] at hz
    have hI : s ∈ Icc (-2 : ℝ) 2 := ⟨by linarith, by linarith⟩
    exact ⟨max_le hz.1 (max_le ((k₁.conditions hI).1.1 hf) ((k₂.conditions hI).1.1 hf')),
      le_max_of_le_right (le_min hz.2 (le_min ((k₁.conditions hI).2.2.1.1 hb)
        ((k₂.conditions hI).2.2.1.1 hb')))⟩
  refine ⟨φ, fun p hp => ?_, fun p => ?_⟩
  all_goals
    obtain ⟨u, v, s, rfl⟩ : ∃ u v s, p = (k₁.point u s, k₂.point v s, s) :=
      ⟨k₁.line p.1 p.2.2, k₂.line p.2.1 p.2.2, p.2.2,
        by rw [Attach.point_line, Attach.point_line]⟩
    have hφ : φ (k₁.point u s, k₂.point v s, s) =
        (k₁.point u (pinch (e₀ u v - η) (e₀ u v) (e₁ u v) (e₁ u v + η) s),
          k₂.point v (pinch (e₀ u v - η) (e₀ u v) (e₁ u v) (e₁ u v + η) s),
          pinch (e₀ u v - η) (e₀ u v) (e₁ u v) (e₁ u v + η) s) := by
      show mv e₀ e₁ _ = _
      simp only [mv, Attach.line_point]
  · rw [hφ]
    rcases (hle u v).eq_or_lt with heq | hlt
    · rw [← heq, pinch_self]
    rcases le_or_gt s (e₀ u v - η) with h | h
    · rw [pinch_of_le h (hb0 u v).1]
    rcases le_or_gt (e₁ u v + η) s with h' | h'
    · rw [pinch_of_ge h' (hb0 u v).2]
    obtain ⟨hf, hb, -, -⟩ := hseg u v hlt s ⟨h.le, h'.le⟩
    rcases lt_or_ge s (e₁ u v) with h'' | h''
    · exact absurd (Or.inl (hf h'')) hp
    · exact absurd (Or.inr (hb h'')) hp
  · rw [hφ]
    rcases (hle u v).eq_or_lt with heq | hlt
    · -- a line which only touches the cube
      rw [← heq, pinch_self]
      refine ⟨Or.inl, fun h => h.elim id fun ⟨hx, hy, hz⟩ => ?_⟩
      have hs := hout u v s hx hy hz
      have hs' : s = e₀ u v := le_antisymm (heq ▸ hs.2) hs.1
      obtain ⟨hf, hb⟩ := (k₁.free_and_bound).2 hx
      obtain ⟨hf', hb'⟩ := (k₂.free_and_bound).2 hy
      -- nudged toward the attached faces the point is on the attached side, off the free one
      have hI : s ∈ Icc (-2 : ℝ) 2 := by
        rw [abs_le] at hz; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have hcl : (0 : ℝ) ∈ closure (Ioc 0 η) := by
        rw [closure_Ioc hη.ne]; exact ⟨le_rfl, hη.le⟩
      have hd : k₁.point u s = k₁.nudge 0 (k₁.point u s) ∧
          k₂.point v s = k₂.nudge 0 (k₂.point v s) := ⟨(k₁.nudge_zero _).symm, (k₂.nudge_zero _).symm⟩
      rw [hd.1, hd.2, ← add_zero s]
      refine hK.closure_subset (map_mem_closure (f := fun ε =>
        (k₁.nudge ε (k₁.point u (s + 0)), k₂.nudge ε (k₂.point v (s + 0)), s + ε)) ?_ hcl ?_)
      · exact (k₁.continuous_nudge _).prodMk ((k₂.continuous_nudge _).prodMk (by fun_prop))
      rw [add_zero]
      intro ε hε
      have hz' := abs_le.1 hz
      refine (hA ⟨k₁.nudge_free hη hη1 hε hf hx, k₂.nudge_free hη hη1 hε hf' hy,
        by linarith [hε.1], by linarith [hε.2]⟩).resolve_left ?_
      rintro ⟨⟨hb₁, -⟩, ⟨hb₂, -⟩, -, hs1⟩
      have hmin : min 1 (min (k₁.leave u) (k₂.leave v)) ≤ s :=
        hs' ▸ heq ▸ le_max_right _ _
      rcases min_le_iff.1 hmin with h | h
      · linarith [hε.1]
      rcases min_le_iff.1 h with h | h
      · exact k₁.nudge_bound hε ((mt (k₁.conditions hI).2.2.2.1) (not_lt.2 h)) hb₁
      · exact k₂.nudge_bound hε ((mt (k₂.conditions hI).2.2.2.1) (not_lt.2 h)) hb₂
    have hmono := strictMono_pinch (hb0 u v).1 (hb0 u v).2 (hb1 u v).1 (hb1 u v).2
    have hknot := pinch_apply_knot (c := e₁ u v) (hb0 u v).1 (hb0 u v).2
    -- on the moved segment `K` starts at the end of the cube
    have hKiff : ∀ s ∈ Icc (e₀ u v - η) (e₁ u v + η),
        (k₁.point u s, k₂.point v s, s) ∈ K ↔ e₁ u v ≤ s := by
      intro s hs
      refine ⟨fun h => not_lt.1 fun hlt' => hF.le_bot ⟨(hseg u v hlt s hs).1 hlt', h⟩, ?_⟩
      intro h
      have hopen : ∀ s' ∈ Ioc (e₁ u v) (e₁ u v + η),
          (k₁.point u s', k₂.point v s', s') ∈ K := fun s' hs' => by
        have hsI : s' ∈ Icc (e₀ u v - η) (e₁ u v + η) := ⟨by linarith [hs'.1, hle u v], hs'.2⟩
        exact (hA ((hseg u v hlt s' hsI).2.1 hs'.1.le)).resolve_left
          ((hseg u v hlt s' hsI).2.2.1 hs'.1)
      rcases h.lt_or_eq with h' | h'
      · exact hopen s ⟨h', hs.2⟩
      · have hcl : s ∈ closure (Ioc (e₁ u v) (e₁ u v + η)) := by
          rw [closure_Ioc (by linarith), ← h']; exact ⟨le_rfl, by linarith⟩
        refine hK.closure_subset (map_mem_closure (f := fun s' =>
          (k₁.point u s', k₂.point v s', s')) ?_ hcl hopen)
        exact (continuous_const.add (continuous_const.mul k₁.continuous_spread)).prodMk
          ((continuous_const.add (continuous_const.mul k₂.continuous_spread)).prodMk continuous_id)
    by_cases hs : s ∈ Icc (e₀ u v - η) (e₁ u v + η)
    · have hps := pinch_mem (hb0 u v).1 (hb0 u v).2 (hb1 u v).1 (hb1 u v).2 hs
      rw [hKiff _ hps, mem_union, hKiff _ hs, (hseg u v hlt s hs).2.2.2]
      have hk := hmono.le_iff_le (a := e₀ u v) (b := s)
      rw [hknot] at hk
      rw [hk]
      refine ⟨fun h => (le_total (e₁ u v) s).imp id fun h' => ⟨h, h'⟩, ?_⟩
      rintro (h | h)
      exacts [(hle u v).trans h, h.1]
    · have hid : pinch (e₀ u v - η) (e₀ u v) (e₁ u v) (e₁ u v + η) s = s := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hs
        rcases hs with h | h
        exacts [pinch_of_le h.le (hb0 u v).1, pinch_of_ge h.le (hb0 u v).2]
      rw [hid, mem_union, or_iff_left]
      intro hQ
      obtain ⟨hx, hy, hz⟩ := hQ
      have := hout u v s hx hy hz
      exact hs ⟨by linarith [this.1], by linarith [this.2]⟩

end Clasp

end FiniteTypeFoundations

end
