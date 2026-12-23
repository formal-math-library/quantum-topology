/-
Straight chords between the cusps of a Farey set placed on a convex curve.
-/
import Canon.Lemmas.FareySet.Circular
import Mathlib.Algebra.Group.Action.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Straight chords between cusps

A placement gives every cusp a vector of `ℝ³` so that the determinant of three vectors is
positive when the cusps follow each other counterclockwise, and so that the group multiplies the
determinants by positive factors, one for each cusp. The cusps then lie on a convex curve in the
projective plane, the chord from `a` to `b` is the set of the positive combinations of the two
vectors, and two chords meet exactly when the pairs cross.

The point at which the chord `t` meets the chord `s` has a position on `s`, the ratio of its two
coefficients, which grows from the first end to the second. These positions are the only metric
input of the theory of unicorn arcs.

* `FareySet.Placement.pos`, `meet`, `meet_comm`: positions and points of intersection.
* `FareySet.Placement.pos_lt_pos_smul_iff`: the group preserves the order along the chords.
* `FareySet.Placement.exists_hit_of_crosses`: two broken paths with linked ends meet.
-/

namespace FareySet

/-- The determinant of three vectors of `ℝ³`. -/
def det3 (u v w : ℝ × ℝ × ℝ) : ℝ :=
  u.1 * (v.2.1 * w.2.2 - v.2.2 * w.2.1) - u.2.1 * (v.1 * w.2.2 - v.2.2 * w.1) +
    u.2.2 * (v.1 * w.2.1 - v.2.1 * w.1)

/-- The determinant is invariant under cyclic exchanges. -/
theorem det3_cyclic (u v w : ℝ × ℝ × ℝ) : det3 v w u = det3 u v w := by
  simp only [det3]; ring

/-- Exchanging two vectors negates the determinant. -/
theorem det3_swap (u v w : ℝ × ℝ × ℝ) : det3 v u w = -det3 u v w := by
  simp only [det3]; ring

/-- The determinant is linear in the last vector. -/
theorem det3_smul_add (u v z w : ℝ × ℝ × ℝ) (x y : ℝ) :
    det3 u v (x • z + y • w) = x * det3 u v z + y * det3 u v w := by
  simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- Four vectors of `ℝ³` are related with the determinants of three of them as coefficients. -/
theorem det3_relation (a b c e : ℝ × ℝ × ℝ) :
    det3 b c e • a + (-det3 a c e) • b = (-det3 a b e) • c + det3 a b c • e := by
  simp only [det3, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩ <;> ring

variable {G C : Type*} [Group G] [CircularOrder C] [MulAction G C]

variable (G C) in
/-- A placement of the cusps on a convex curve, on which the group acts projectively. -/
structure Placement where
  /-- The vector of a cusp. -/
  vec : C → ℝ × ℝ × ℝ
  /-- The curve is convex and runs counterclockwise. -/
  det_pos : ∀ a b c, sbtw a b c → 0 < det3 (vec a) (vec b) (vec c)
  /-- The group acts projectively and preserves the orientation. -/
  det_smul : ∀ g : G, ∃ (m : ℝ) (l : C → ℝ), 0 < m ∧ (∀ c, 0 < l c) ∧ ∀ a b c,
    det3 (vec (g • a)) (vec (g • b)) (vec (g • c)) =
      m * (l a * l b * l c) * det3 (vec a) (vec b) (vec c)

/-- Two oriented chords cross. -/
abbrev Cr (s t : C × C) : Prop := Crosses s(s.1, s.2) s(t.1, t.2)

/-- Two oriented chords have the same ends. -/
abbrev SamePair (s t : C × C) : Prop := s(s.1, s.2) = s(t.1, t.2)

namespace Placement

variable (P : Placement G C)

/-- The orientation determinant of three cusps. -/
def det (a b c : C) : ℝ := det3 (P.vec a) (P.vec b) (P.vec c)

/-- The determinant of cusps is invariant under cyclic exchanges. -/
theorem det_cyclic (a b c : C) : P.det b c a = P.det a b c := det3_cyclic _ _ _

/-- Exchanging two cusps negates the determinant. -/
theorem det_swap (a b c : C) : P.det b a c = -P.det a b c := det3_swap _ _ _

/-- The determinant with the first cusp repeated vanishes. -/
theorem det_self_left (a c : C) : P.det a a c = 0 := by
  have := P.det_swap a a c; linarith

/-- The determinant with equal first and last cusp vanishes. -/
theorem det_self_fst (a b : C) : P.det a b a = 0 := by
  rw [P.det_cyclic a a b, P.det_self_left]

/-- The determinant with the last cusp repeated vanishes. -/
theorem det_self_snd (a b : C) : P.det a b b = 0 := by
  rw [← P.det_cyclic a b b, P.det_self_left]

/-- The determinant is positive exactly for cusps in counterclockwise order. -/
theorem det_pos_iff {a b c : C} : 0 < P.det a b c ↔ sbtw a b c := by
  refine ⟨fun h => ?_, P.det_pos a b c⟩
  have hab : a ≠ b := by rintro rfl; simp [P.det_self_left] at h
  have hbc : b ≠ c := by rintro rfl; simp [P.det_self_snd] at h
  have hac : a ≠ c := by rintro rfl; simp [P.det_self_fst] at h
  refine (sbtw_or_sbtw hab hac hbc).resolve_right fun h' => ?_
  have := P.det_pos a c b h'
  have e : P.det a c b = -P.det a b c := by
    rw [P.det_cyclic b a c, P.det_swap]
  simp only [det] at *
  linarith

/-- The determinant is negative exactly for cusps in clockwise order. -/
theorem det_neg_iff {a b c : C} : P.det a b c < 0 ↔ sbtw b a c := by
  rw [← P.det_pos_iff (a := b), P.det_swap a b c, neg_pos]

/-- The determinant vanishes exactly when two cusps are equal. -/
theorem det_eq_zero_iff {a b c : C} : P.det a b c = 0 ↔ a = b ∨ b = c ∨ a = c := by
  refine ⟨fun h => ?_, ?_⟩
  · by_contra hn
    push Not at hn
    rcases sbtw_or_sbtw hn.1 hn.2.2 hn.2.1 with h' | h'
    · exact absurd h (P.det_pos_iff.2 h').ne'
    · have := P.det_pos_iff.2 h'
      rw [P.det_cyclic b a c, P.det_swap, h] at this
      simp at this
  · rintro (rfl | rfl | rfl)
    · exact P.det_self_left _ _
    · exact P.det_self_snd _ _
    · exact P.det_self_fst _ _

/-- Two pairs cross when the ends of one lie on different sides of the other. -/
theorem cr_iff {s t : C × C} :
    Cr s t ↔ P.det s.1 s.2 t.1 * P.det s.1 s.2 t.2 < 0 := by
  obtain ⟨a, b⟩ := s
  obtain ⟨c, e⟩ := t
  simp only [Cr]
  rw [crosses_iff, mul_neg_iff, P.det_pos_iff, P.det_neg_iff, P.det_pos_iff, P.det_neg_iff]
  obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw a
  simp only [hL]
  grind

/-- The first end of a crossing chord is off the line of the chord. -/
theorem det_left_ne_zero {s t : C × C} (h : Cr s t) : P.det s.1 s.2 t.1 ≠ 0 :=
  left_ne_zero_of_mul (P.cr_iff.1 h).ne

/-- The second end of a crossing chord is off the line of the chord. -/
theorem det_right_ne_zero {s t : C × C} (h : Cr s t) : P.det s.1 s.2 t.2 ≠ 0 :=
  right_ne_zero_of_mul (P.cr_iff.1 h).ne

/-- The position on the chord `s` of its point of intersection with the chord `t`: it grows from
`0` at the first end of `s` to infinity at the second. -/
noncomputable def pos (s t : C × C) : ℝ :=
  |P.det t.1 t.2 s.1| / |P.det t.1 t.2 s.2|

/-- The position of a crossing is positive. -/
theorem pos_pos {s t : C × C} (h : Cr s t) : 0 < P.pos s t :=
  div_pos (abs_pos.2 (P.det_left_ne_zero h.symm)) (abs_pos.2 (P.det_right_ne_zero h.symm))

/-- The point of intersection of two crossing chords. -/
noncomputable def meet (s t : C × C) : ℝ × ℝ × ℝ :=
  |P.det t.1 t.2 s.2| • P.vec s.1 + |P.det t.1 t.2 s.1| • P.vec s.2

/-- The side of a vector with respect to a chord. -/
def side (u : C × C) (z : ℝ × ℝ × ℝ) : ℝ := det3 (P.vec u.1) (P.vec u.2) z

/-- The side of the meeting point of two chords. -/
theorem side_meet (u s t : C × C) : P.side u (P.meet s t) =
    |P.det t.1 t.2 s.2| * P.det u.1 u.2 s.1 + |P.det t.1 t.2 s.1| * P.det u.1 u.2 s.2 :=
  det3_smul_add _ _ _ _ _ _

/-- The point of intersection does not depend on the order of the two chords. -/
theorem meet_comm {s t : C × C} (h : Cr s t) : P.meet s t = P.meet t s := by
  obtain ⟨a, b⟩ := s
  obtain ⟨c, e⟩ := t
  have hr := det3_relation (P.vec a) (P.vec b) (P.vec c) (P.vec e)
  change P.det b c e • P.vec a + (-P.det a c e) • P.vec b =
    (-P.det a b e) • P.vec c + P.det a b c • P.vec e at hr
  have e1 : P.det c e b = P.det b c e := P.det_cyclic b c e
  have e2 : P.det c e a = P.det a c e := P.det_cyclic a c e
  simp only [meet]
  rw [e1, e2]
  rcases crosses_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have k1 : P.det a b c < 0 := P.det_neg_iff.2 (sbtw_cyclic_right h1)
    obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw a
    have k2 : 0 < P.det a b e := P.det_pos_iff.2 (by simp only [hL] at *; grind)
    have k3 : P.det b c e < 0 := P.det_neg_iff.2 (by simp only [hL] at *; grind)
    have k4 : 0 < P.det a c e := P.det_pos_iff.2 (by simp only [hL] at *; grind)
    rw [abs_of_neg k1, abs_of_pos k2, abs_of_neg k3, abs_of_pos k4]
    have := congrArg (fun z => (-1 : ℝ) • z) hr
    simpa [smul_add, smul_smul] using this
  · have k2 : P.det a b e < 0 := P.det_neg_iff.2 (sbtw_cyclic_right h1)
    obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw a
    have k1 : 0 < P.det a b c := P.det_pos_iff.2 (by simp only [hL] at *; grind)
    have k3 : 0 < P.det b c e := P.det_pos_iff.2 (by simp only [hL] at *; grind)
    have k4 : P.det a c e < 0 := P.det_neg_iff.2 (by simp only [hL] at *; grind)
    rw [abs_of_pos k1, abs_of_neg k2, abs_of_pos k3, abs_of_neg k4]
    exact hr

/-- Sign of one chord at the intersection of two others, by positions. -/
theorem side_meet_mul_left {s t u : C × C} (ht : Cr s t) (hu : Cr s u) :
    P.side u (P.meet s t) * P.det u.1 u.2 s.1 =
      |P.det t.1 t.2 s.2| * |P.det u.1 u.2 s.2| * |P.det u.1 u.2 s.1| *
        (P.pos s u - P.pos s t) := by
  have hA := abs_pos.2 (P.det_right_ne_zero ht.symm)
  have hB := abs_pos.2 (P.det_right_ne_zero hu.symm)
  have hop := P.cr_iff.1 hu.symm
  rw [side_meet, pos, pos]
  field_simp
  have : P.det u.1 u.2 s.2 * P.det u.1 u.2 s.1 =
      -(|P.det u.1 u.2 s.2| * |P.det u.1 u.2 s.1|) := by
    rw [← abs_mul, abs_of_neg (by linarith)]
    ring
  have sq : P.det u.1 u.2 s.1 * P.det u.1 u.2 s.1 =
      |P.det u.1 u.2 s.1| * |P.det u.1 u.2 s.1| := (abs_mul_abs_self _).symm
  linear_combination |P.det t.1 t.2 s.1| * this + |P.det t.1 t.2 s.2| * sq

/-- A chord is on the side of the first end of `s` at the meeting with `t` when it meets `s`
later. -/
theorem side_meet_pos_iff {s t u : C × C} (ht : Cr s t) (hu : Cr s u) :
    0 < P.side u (P.meet s t) * P.det u.1 u.2 s.1 ↔ P.pos s t < P.pos s u := by
  have hK : 0 < |P.det t.1 t.2 s.2| * |P.det u.1 u.2 s.2| * |P.det u.1 u.2 s.1| :=
    mul_pos (mul_pos (abs_pos.2 (P.det_right_ne_zero ht.symm))
      (abs_pos.2 (P.det_right_ne_zero hu.symm))) (abs_pos.2 (P.det_left_ne_zero hu.symm))
  rw [P.side_meet_mul_left ht hu, mul_pos_iff_of_pos_left hK, sub_pos]

/-- The same with weak inequalities. -/
theorem side_meet_nonneg_iff {s t u : C × C} (ht : Cr s t) (hu : Cr s u) :
    0 ≤ P.side u (P.meet s t) * P.det u.1 u.2 s.1 ↔ P.pos s t ≤ P.pos s u := by
  have hK : 0 < |P.det t.1 t.2 s.2| * |P.det u.1 u.2 s.2| * |P.det u.1 u.2 s.1| :=
    mul_pos (mul_pos (abs_pos.2 (P.det_right_ne_zero ht.symm))
      (abs_pos.2 (P.det_right_ne_zero hu.symm))) (abs_pos.2 (P.det_left_ne_zero hu.symm))
  rw [P.side_meet_mul_left ht hu, mul_nonneg_iff_of_pos_left hK, sub_nonneg]

/-- A chord through the meeting of two chords crosses each of them there, unless it has the same
ends. -/
theorem pos_eq_of_side_meet_eq_zero {s t u : C × C} (ht : Cr s t) (hd : u.1 ≠ u.2)
    (h : P.side u (P.meet s t) = 0) :
    SamePair s u ∨ (Cr s u ∧ P.pos s u = P.pos s t) := by
  have hA := abs_pos.2 (P.det_right_ne_zero ht.symm)
  have hB := abs_pos.2 (P.det_left_ne_zero ht.symm)
  have hs : s.1 ≠ s.2 := by simpa using ht.not_isDiag_left
  by_cases h0 : P.det u.1 u.2 s.1 = 0
  · left
    rw [side_meet, h0, mul_zero, zero_add, mul_eq_zero, or_iff_right hB.ne'] at h
    have e1 := P.det_eq_zero_iff.1 h0
    have e2 := P.det_eq_zero_iff.1 h
    show s(s.1, s.2) = s(u.1, u.2)
    rw [Sym2.eq_iff]
    grind
  · right
    have hu : Cr s u := by
      refine (P.cr_iff.2 ?_).symm
      rw [side_meet] at h
      have hh : |P.det t.1 t.2 s.1| * (P.det u.1 u.2 s.1 * P.det u.1 u.2 s.2) =
          -(|P.det t.1 t.2 s.2| * (P.det u.1 u.2 s.1 * P.det u.1 u.2 s.1)) := by
        linear_combination P.det u.1 u.2 s.1 * h
      have hsq : 0 < P.det u.1 u.2 s.1 * P.det u.1 u.2 s.1 := mul_self_pos.2 h0
      exact neg_of_mul_neg_right (by rw [hh]; have := mul_pos hA hsq; linarith) hB.le
    refine ⟨hu, ?_⟩
    have h' := P.side_meet_mul_left ht hu
    rw [h, zero_mul, zero_eq_mul, or_iff_right, sub_eq_zero] at h'
    · exact h'
    · exact (mul_pos (mul_pos hA (abs_pos.2 (P.det_right_ne_zero hu.symm)))
        (abs_pos.2 h0)).ne'

/-- Two chords which meet `s` at the same point meet each other there. -/
theorem concurrent {s t u : C × C} (ht : Cr s t) (hu : Cr s u)
    (h : P.pos s t = P.pos s u) : SamePair t u ∨ (Cr t u ∧ P.pos t u = P.pos t s) := by
  refine P.pos_eq_of_side_meet_eq_zero ht.symm (by simpa using hu.not_isDiag_right) ?_
  have h' := P.side_meet_mul_left ht hu
  rw [h, sub_self, mul_zero, mul_eq_zero, or_iff_left (P.det_left_ne_zero hu.symm)] at h'
  rwa [P.meet_comm ht] at h'

section Action

/-- A group element multiplies determinants by positive factors at the cusps. -/
theorem det_smul_eq (g : G) : ∃ (m : ℝ) (l : C → ℝ), 0 < m ∧ (∀ c, 0 < l c) ∧
    ∀ a b c, P.det (g • a) (g • b) (g • c) = m * (l a * l b * l c) * P.det a b c :=
  P.det_smul g

/-- The group preserves the order of the intersection points along a chord. -/
theorem pos_lt_pos_smul_iff (g : G) {s t u : C × C} :
    P.pos (g • s) (g • t) < P.pos (g • s) (g • u) ↔ P.pos s t < P.pos s u := by
  obtain ⟨m, l, hm, hl, hd⟩ := P.det_smul_eq g
  have key : ∀ w : C × C, P.pos (g • s) (g • w) = l s.1 / l s.2 * P.pos s w := fun w => by
    simp only [pos, Prod.smul_fst, Prod.smul_snd, hd, abs_mul, abs_of_pos hm, abs_of_pos (hl _)]
    have := hl w.1
    have := hl w.2
    have := hl s.2
    rcases eq_or_ne (P.det w.1 w.2 s.2) 0 with h0 | h0
    · simp [h0]
    · have := abs_pos.2 h0
      field_simp
  rw [key, key, mul_lt_mul_iff_right₀ (div_pos (hl _) (hl _))]

/-- The group keeps the order of crossings along a chord. -/
theorem pos_le_pos_smul_iff (g : G) {s t u : C × C} :
    P.pos (g • s) (g • t) ≤ P.pos (g • s) (g • u) ↔ P.pos s t ≤ P.pos s u :=
  not_lt.symm.trans ((not_congr (P.pos_lt_pos_smul_iff g)).trans not_lt)

/-- The group keeps coincidences of crossings along a chord. -/
theorem pos_eq_pos_smul_iff (g : G) {s t u : C × C} :
    P.pos (g • s) (g • t) = P.pos (g • s) (g • u) ↔ P.pos s t = P.pos s u := by
  simp only [le_antisymm_iff, P.pos_le_pos_smul_iff]

end Action

/-- The first chord, up to its meeting with the second, touches the third, up to its meeting
with the fourth. -/
def Hit (s s' t t' : C × C) : Prop :=
  SamePair s t ∨ (Cr s t ∧ P.pos s t ≤ P.pos s s' ∧ P.pos t s ≤ P.pos t t')

/-- A chord that leaves, or enters, the region between the first halves of two crossing chords
touches one of them. -/
private theorem exists_hit_exit {p q t t' : C × C} (hpq : Cr p q) (ht : Cr t t')
    (ho : sbtw p.1 q.1 p.2) (hnp : t.1 ≠ p.1) (hnq : t.1 ≠ q.1)
    (hne : (P.det p.1 p.2 t.1 < 0 ∧ 0 < P.det q.1 q.2 t.1) ↔
      ¬ (P.side p (P.meet t t') < 0 ∧ 0 < P.side q (P.meet t t'))) :
    P.Hit p q t t' ∨ P.Hit q p t t' := by
  have hA := abs_pos.2 (P.det_right_ne_zero ht.symm)
  set r0 := P.pos t t' with hr0
  set f1 : ℝ → ℝ := fun r => P.det p.1 p.2 t.1 + r * P.det p.1 p.2 t.2 with hf1
  set f2 : ℝ → ℝ := fun r => P.det q.1 q.2 t.1 + r * P.det q.1 q.2 t.2 with hf2
  have hZ : ∀ w : C × C, P.side w (P.meet t t') = |P.det t'.1 t'.2 t.2| *
      (P.det w.1 w.2 t.1 + r0 * P.det w.1 w.2 t.2) := fun w => by
    rw [side_meet, hr0, pos]
    field_simp
  set f : ℝ → ℝ := fun r => max (f1 r) (-f2 r) with hf
  have hfc : Continuous f := by fun_prop
  have hr : (0 : ℝ) ≤ r0 := (P.pos_pos ht).le
  have h00 : (P.det p.1 p.2 t.1 < 0 ∧ 0 < P.det q.1 q.2 t.1) ↔ f 0 < 0 := by
    simp [hf, hf1, hf2]
  have h0r : (P.side p (P.meet t t') < 0 ∧ 0 < P.side q (P.meet t t')) ↔ f r0 < 0 := by
    rw [hZ, hZ, mul_neg_iff, mul_pos_iff_of_pos_left hA]
    simp only [hf, hf1, hf2, max_lt_iff, neg_lt_zero, hA, hA.not_gt, true_and, false_and,
      or_false]
  rw [h00, h0r, not_lt] at hne
  obtain ⟨r, ⟨hr1, hr2⟩, hfr⟩ : ∃ r ∈ Set.Icc (0 : ℝ) r0, f r = 0 := by
    by_cases h : f 0 < 0
    · exact intermediate_value_Icc hr hfc.continuousOn ⟨h.le, hne.1 h⟩
    · exact intermediate_value_Icc' hr hfc.continuousOn
        ⟨(lt_of_not_ge fun k => h (hne.2 k)).le, not_lt.1 h⟩
  have hp : p.1 ≠ p.2 := by simpa using hpq.not_isDiag_left
  have hq : q.1 ≠ q.2 := by simpa using hpq.not_isDiag_right
  obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw p.1
  have hpq' := crosses_iff.1 hpq
  have kq : 0 < P.det q.1 q.2 p.1 := P.det_pos_iff.2 (by simp only [hL] at *; grind)
  have kp : P.det p.1 p.2 q.1 < 0 := P.det_neg_iff.2 (sbtw_cyclic_right ho)
  -- the boundary point is not the first end
  have hr0' : r ≠ 0 := by
    rintro rfl
    simp only [hf, hf1, hf2, zero_mul, add_zero] at hfr
    rcases max_cases (P.det p.1 p.2 t.1) (-P.det q.1 q.2 t.1) with ⟨e, h⟩ | ⟨e, h⟩ <;>
      rw [hfr] at e
    · rcases P.det_eq_zero_iff.1 e.symm with k | k | k
      · exact hp k
      · rw [← k] at hnq hnp
        have k' : P.det q.1 q.2 p.2 < 0 :=
          (mul_neg_iff.1 (P.cr_iff.1 hpq.symm)).resolve_right (fun k => k.1.not_gt kq) |>.2
        rw [← k, P.det_self_snd] at h
        linarith
      · exact hnp k.symm
    · rcases P.det_eq_zero_iff.1 (neg_eq_zero.1 e.symm) with k | k | k
      · exact hq k
      · have k' : 0 < P.det p.1 p.2 q.2 :=
          (mul_neg_iff.1 (P.cr_iff.1 hpq)).resolve_left (fun k => k.1.not_gt kp) |>.2
        rw [← k, P.det_self_snd, neg_zero] at h
        linarith
      · exact hnq k.symm
  have hrpos : 0 < r := lt_of_le_of_ne hr1 (Ne.symm hr0')
  -- a zero of one functional is a crossing with its chord at that position
  have zero : ∀ w : C × C, w.1 ≠ w.2 → P.det w.1 w.2 t.1 + r * P.det w.1 w.2 t.2 = 0 →
      SamePair w t ∨ (Cr w t ∧ P.pos t w = r) := by
    intro w hw hz
    by_cases h2 : P.det w.1 w.2 t.2 = 0
    · left
      rw [h2, mul_zero, add_zero] at hz
      have e1 := P.det_eq_zero_iff.1 hz
      have e2 := P.det_eq_zero_iff.1 h2
      have ht' : t.1 ≠ t.2 := by simpa using ht.not_isDiag_left
      show s(w.1, w.2) = s(t.1, t.2)
      rw [Sym2.eq_iff]
      grind
    · right
      have e : P.det w.1 w.2 t.1 = -(r * P.det w.1 w.2 t.2) := by linarith
      refine ⟨P.cr_iff.2 ?_, ?_⟩
      · rw [e]
        have := mul_pos hrpos (mul_self_pos.2 h2)
        linarith
      · rw [pos, e, abs_neg, abs_mul, abs_of_pos hrpos, mul_div_assoc, div_self
          (abs_ne_zero.2 h2), mul_one]
  -- the sign of the other functional gives the position on that chord
  have other : ∀ w w' : C × C, Cr w w' → Cr w t → P.pos t w = r →
      0 ≤ (P.det w'.1 w'.2 t.1 + r * P.det w'.1 w'.2 t.2) * P.det w'.1 w'.2 w.1 →
      P.pos w t ≤ P.pos w w' := by
    intro w w' hw hwt he hs
    refine (P.side_meet_nonneg_iff hwt hw).1 ?_
    have hB := abs_pos.2 (P.det_right_ne_zero hwt)
    have : P.side w' (P.meet w t) = |P.det w.1 w.2 t.2| *
        (P.det w'.1 w'.2 t.1 + r * P.det w'.1 w'.2 t.2) := by
      rw [P.meet_comm hwt, side_meet, ← he, pos]
      field_simp
    rw [this, mul_assoc]
    exact mul_nonneg hB.le hs
  simp only [hf, hf1, hf2] at hfr
  rcases max_cases (P.det p.1 p.2 t.1 + r * P.det p.1 p.2 t.2)
    (-(P.det q.1 q.2 t.1 + r * P.det q.1 q.2 t.2)) with ⟨e, h⟩ | ⟨e, h⟩ <;> rw [hfr] at e
  · left
    rcases zero p hp e.symm with k | ⟨k, hk⟩
    · exact Or.inl k
    · exact Or.inr ⟨k, other p q hpq k hk (mul_nonneg (by linarith) kq.le), hk ▸ hr2⟩
  · right
    rcases zero q hq (neg_eq_zero.1 e.symm) with k | ⟨k, hk⟩
    · exact Or.inl k
    · exact Or.inr ⟨k, other q p hpq.symm k hk
        (mul_nonneg_of_nonpos_of_nonpos (by linarith) kp.le), hk ▸ hr2⟩

/-- Two crossings in one order give a hit after exchanges. -/
private theorem exists_hit_aux {p q p' q' : C × C} (hpq : Cr p q) (hpq' : Cr p' q')
    (ho : sbtw p.1 q.1 p.2) (h1 : sbtw p.1 p'.1 q.1) (h2 : sbtw q.1 q'.1 p.1) :
    P.Hit p q p' q' ∨ P.Hit q p p' q' ∨ P.Hit p q q' p' ∨ P.Hit q p q' p' := by
  obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw p.1
  have hc := crosses_iff.1 hpq
  have hin : P.det p.1 p.2 p'.1 < 0 ∧ 0 < P.det q.1 q.2 p'.1 := by
    rw [P.det_neg_iff, P.det_pos_iff]
    simp only [hL] at *
    grind
  have hout : ¬ (P.det p.1 p.2 q'.1 < 0 ∧ 0 < P.det q.1 q.2 q'.1) := by
    rw [P.det_neg_iff, P.det_pos_iff]
    simp only [hL] at *
    grind
  by_cases hZ : P.side p (P.meet p' q') < 0 ∧ 0 < P.side q (P.meet p' q')
  · rw [P.meet_comm hpq'] at hZ
    rcases P.exists_hit_exit hpq hpq'.symm ho
      (by rintro e; rw [e] at h2; exact sbtw_irrefl_right h2)
      (by rintro e; rw [e] at h2; exact sbtw_irrefl_left h2) (iff_of_false hout (not_not.2 hZ))
      with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · rcases P.exists_hit_exit hpq hpq' ho
      (by rintro e; rw [e] at h1; exact sbtw_irrefl_left h1)
      (by rintro e; rw [e] at h1; exact sbtw_irrefl_right h1) (iff_of_true hin hZ) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- **Two broken paths with linked ends meet.** The path of `(p, q)` runs from the first end of
`p` along `p` to `q` and along `q` to its first end; likewise for `(p', q')`. -/
theorem exists_hit_of_crosses {p q p' q' : C × C} (hpq : Cr p q) (hpq' : Cr p' q')
    (h : Cr (p.1, q.1) (p'.1, q'.1)) :
    P.Hit p q p' q' ∨ P.Hit q p p' q' ∨ P.Hit p q q' p' ∨ P.Hit q p q' p' := by
  have hp : p.1 ≠ p.2 := by simpa using hpq.not_isDiag_left
  have hpq1 : p.1 ≠ q.1 := by simpa using h.not_isDiag_left
  have hqp2 : q.1 ≠ p.2 := by
    intro e
    exact not_crosses_of_mem (e ▸ Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _) hpq.symm
  rcases sbtw_or_sbtw hpq1 hp hqp2 with ho | ho
  · rcases crosses_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact P.exists_hit_aux hpq hpq' ho h1 h2
    · have := P.exists_hit_aux hpq hpq'.symm ho h1 h2
      tauto
  · have ho' : sbtw q.1 p.1 q.2 := by
      have hc := crosses_iff.1 hpq
      obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw p.1
      simp only [hL] at *
      grind
    rcases crosses_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := P.exists_hit_aux hpq.symm hpq'.symm ho' h2 h1
      tauto
    · have := P.exists_hit_aux hpq.symm hpq' ho' h2 h1
      tauto

end Placement

end FareySet
