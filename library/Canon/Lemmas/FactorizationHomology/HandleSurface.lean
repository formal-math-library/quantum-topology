/-
A disc with handles, and the surface of a gluing pattern.
-/
import Canon.AlgebraicTopology.FactorizationHomology.GluingPattern.Surface
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# A disc with handles

A gluing pattern of rank `n` says how `n` handles are glued to a disc, the boundary of which carries
`2 n + 1` intervals.  The library draws the resulting surface over the plane, without its boundary
(`GluingPattern.markedInterval`).  Here the surface is glued from the closed disc and the closed
handles, and the two surfaces are compared.

The glued surface is drawn in space: the handle is bent to two legs under the disc and a bar between
them.  The drawing is an embedding because the glued surface is compact.

## Main definitions and results

* `GluingPattern.HandleSurface P`: the disc with the handles glued to it.
* `GluingPattern.HandleSurface.exists_isOpenEmbedding`: the surface over the plane is the interior
  of the disc with handles, and its collar ends at the marked interval.
-/

open Set Topology Filter FactorizationHomology
open scoped unitInterval

noncomputable section

universe u

namespace GluingPattern

variable {n : ℕ}

/-- The pieces of the surface of a gluing pattern: the disc `[-∞, ∞] × [0, 1]` and the `n` handles
`[0, 1] × [0, 1]`. -/
abbrev HandlePieces (n : ℕ) : Type :=
  (EReal × I) ⊕ (Fin n × I × I)

/-- The end `0` of the handle `i` is glued to the interval `P(i)` of the lower edge of the disc,
from the left to the right, and its end `1` to the interval `P(i')`, from the right to the left. -/
inductive HandleGlue (P : Surface.GluingPattern n) : HandlePieces n → HandlePieces n → Prop
  | source (i : Fin n) (s : I) : HandleGlue P (.inr (i, 0, s))
      (.inl (((P.toEquiv (.inl i) : ℕ) + 1 / 4 + s / 2 : ℝ), 0))
  | target (i : Fin n) (s : I) : HandleGlue P (.inr (i, 1, s))
      (.inl (((P.toEquiv (.inr i) : ℕ) + 3 / 4 - s / 2 : ℝ), 0))

/-- The **disc with handles** of a gluing pattern `P` of rank `n`.  The disc `[-∞, ∞] × [0, 1]` has
the interval `0` as its upper edge and the intervals `k = 1, …, 2 n`, which are
`k - 3/4 ≤ x ≤ k - 1/4`, on its lower edge, so that `0, …, 2 n` follow one another counterclockwise.
The ends of the handle `i`, a band `[0, 1] × [0, 1]`, are glued to the intervals `P(i)` and `P(i')`
against the orientations of the boundaries.

See more: bzbj-integrating-quantum-groups p.35 -/
def HandleSurface (P : Surface.GluingPattern n) : Type := Quot (HandleGlue P)

namespace HandleSurface

variable (P : Surface.GluingPattern n)

instance : TopologicalSpace (HandleSurface P) :=
  inferInstanceAs (TopologicalSpace (Quot (HandleGlue P)))

instance : CompactSpace (HandleSurface P) :=
  inferInstanceAs (CompactSpace (Quot (HandleGlue P)))

/-- The points of the disc. -/
def disc (x : EReal) (y : I) : HandleSurface P := Quot.mk _ (.inl (x, y))

/-- The points of a handle. -/
def handle (i : Fin n) (v s : I) : HandleSurface P := Quot.mk _ (.inr (i, v, s))

/-! ### A handle drawn in the plane -/

/-- How far a point of a handle lies across the bar, as a part of its length. -/
def across (v : ℝ) : ℝ := min (max (3 * v - 1) 0) 1

/-- How far a point of a handle lies down its leg, as a part of the length of the leg. -/
def down (v : ℝ) : ℝ := min (min (3 * v) (3 - 3 * v)) 1

/-- A handle runs down the first leg, across the bar and up the second leg. -/
theorem across_down {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    (across v = 0 ∧ down v = 3 * v ∧ 3 * v ≤ 1) ∨
      (across v = 3 * v - 1 ∧ down v = 1 ∧ 1 ≤ 3 * v ∧ 3 * v ≤ 2) ∨
        (across v = 1 ∧ down v = 3 - 3 * v ∧ 2 ≤ 3 * v) := by
  obtain ⟨h0, h1⟩ := hv
  unfold across down
  rcases le_total (3 * v) 1 with h | h
  · refine .inl ⟨?_, ?_, h⟩
    · rw [max_eq_right (by linarith), min_eq_left zero_le_one]
    · rw [min_eq_left (a := 3 * v) (by linarith), min_eq_left h]
  rcases le_total (3 * v) 2 with h' | h'
  · refine .inr (.inl ⟨?_, min_eq_right (le_min h (by linarith)), h, h'⟩)
    rw [max_eq_left (by linarith), min_eq_left (by linarith)]
  · refine .inr (.inr ⟨?_, ?_, h'⟩)
    · rw [max_eq_left (by linarith), min_eq_right (by linarith)]
    · rw [min_eq_right (a := 3 * v) (by linarith), min_eq_left (by linarith)]

/-- The part of the bar is between none and all. -/
theorem across_mem (v : ℝ) : across v ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩

/-- The part of the leg is not negative. -/
theorem down_nonneg {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : 0 ≤ down v :=
  le_min (le_min (by linarith [hv.1]) (by linarith [hv.2])) zero_le_one

/-- The drawing of a handle knows the line along the handle on which a point lies. -/
theorem le_of_band_eq {a b : ℝ} (hab : a + 1 ≤ b) {v s v' s' : ℝ} (hv : v ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1)
    (hx : a + s / 2 + across v * (b - a + 1 / 2 - s) =
      a + s' / 2 + across v' * (b - a + 1 / 2 - s'))
    (hy : (2 - s) * down v = (2 - s') * down v') : s' ≤ s := by
  by_contra! h
  have h1 := across_mem v'
  have h2 : 0 < b - a + 1 / 2 - s' := by linarith [hs'.2]
  have h3 := mul_nonneg h1.1 h2.le
  have h4 := mul_nonneg (sub_nonneg.2 h1.2) h2.le
  rcases across_down hv with ⟨hc, -, -⟩ | ⟨-, hd, -⟩ | ⟨hc, -, -⟩
  · rw [hc] at hx
    linarith
  · have h5 : (2 - s') * down v' ≤ 2 - s' :=
      mul_le_of_le_one_right (by linarith [hs'.2]) (min_le_right _ _)
    rw [hd] at hy
    linarith
  · rw [hc] at hx
    linarith

/-- Different points of a handle are drawn at different places. -/
theorem eq_of_band_eq {a b : ℝ} (hab : a + 1 ≤ b) {v s v' s' : ℝ} (hv : v ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) (hv' : v' ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (hx : a + s / 2 + across v * (b - a + 1 / 2 - s) =
      a + s' / 2 + across v' * (b - a + 1 / 2 - s'))
    (hy : (2 - s) * down v = (2 - s') * down v') : v = v' ∧ s = s' := by
  obtain rfl : s = s' := le_antisymm (le_of_band_eq hab hv' hs hx.symm hy.symm)
    (le_of_band_eq hab hv hs' hx hy)
  have hd : down v = down v' := mul_left_cancel₀ (by linarith [hs.2]) hy
  have hc : across v = across v' :=
    mul_right_cancel₀ (b := b - a + 1 / 2 - s) (by linarith [hs.2]) (by linarith)
  refine ⟨?_, rfl⟩
  rcases across_down hv with h | h | h <;> rcases across_down hv' with h' | h' | h' <;>
    linarith [h.1, h.2.1, h.2.2, h'.1, h'.2.1, h'.2.2]

/-- The point `(x, y)` of the plane lies on the legs under the intervals that begin at `a` and `b`,
or on the bar between them. -/
def Below (a b x y : ℝ) : Prop :=
  -2 < y ∧ y ≤ 0 ∧
    (x ∈ Ioo a (a + 1 / 2) ∨ x ∈ Ioo b (b + 1 / 2) ∨ y < -1 ∧ x ∈ Ioo a (b + 1 / 2))

/-- A handle without its sides is drawn on the legs and the bar. -/
theorem below_band {a b v s : ℝ} (hab : a + 1 ≤ b) (hv : v ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    Below a b (a + s / 2 + across v * (b - a + 1 / 2 - s)) (-((2 - s) * down v)) := by
  obtain ⟨h0, h1⟩ := hs
  rcases across_down hv with ⟨hc, hd, h⟩ | ⟨hc, hd, h, h2⟩ | ⟨hc, hd, h⟩ <;> rw [hc, hd]
  · exact ⟨by nlinarith [hv.1], by nlinarith [hv.1], .inl ⟨by linarith, by linarith⟩⟩
  · exact ⟨by linarith, by linarith, .inr (.inr ⟨by linarith, by nlinarith, by nlinarith⟩)⟩
  · exact ⟨by nlinarith [hv.2], by nlinarith [hv.2], .inr (.inl ⟨by linarith, by linarith⟩)⟩

/-- The drawing of a handle covers the legs and the bar. -/
theorem Below.exists_eq {a b x y : ℝ} (h : Below a b x y) (hab : a + 1 ≤ b) :
    ∃ v ∈ Icc (0 : ℝ) 1, ∃ s ∈ Ioo (0 : ℝ) 1,
      a + s / 2 + across v * (b - a + 1 / 2 - s) = x ∧ -((2 - s) * down v) = y := by
  obtain ⟨h2, h0, h⟩ := h
  by_cases hl : x < a + 1 / 2 ∧ -y ≤ 2 - 2 * (x - a)
  · have hx : a < x := by rcases h with h | h | h <;> [exact h.1; linarith [h.1]; exact h.2.1]
    have hw : 0 < 2 - 2 * (x - a) := by linarith
    obtain ⟨v, hv⟩ : ∃ v, v * (3 * (2 - 2 * (x - a))) = -y :=
      ⟨_, div_mul_cancel₀ _ (by positivity)⟩
    have hv0 : 0 ≤ v := by by_contra! h; nlinarith
    have hv1 : 3 * v ≤ 1 := by by_contra! h; nlinarith
    have hm : v ∈ Icc (0 : ℝ) 1 := ⟨hv0, by linarith⟩
    obtain ⟨hc, hd⟩ : across v = 0 ∧ down v = 3 * v := by
      rcases across_down hm with h | h | h <;> constructor <;> linarith [h.1, h.2.1, h.2.2]
    exact ⟨v, hm, 2 * (x - a), ⟨by linarith, by linarith⟩, by rw [hc]; ring, by rw [hd]; linarith⟩
  by_cases hr : b < x ∧ -y ≤ 2 - 2 * (b + 1 / 2 - x)
  · have hx : x < b + 1 / 2 := by
      rcases h with h | h | h <;> [linarith [h.2]; exact h.2; exact h.2.2]
    have hw : 0 < 2 - 2 * (b + 1 / 2 - x) := by linarith
    obtain ⟨v, hv⟩ : ∃ v, v * (3 * (2 - 2 * (b + 1 / 2 - x))) = -y :=
      ⟨_, div_mul_cancel₀ _ (by positivity)⟩
    have hv0 : 0 ≤ v := by by_contra! h; nlinarith
    have hv1 : 3 * v ≤ 1 := by by_contra! h; nlinarith
    have hm : 1 - v ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    obtain ⟨hc, hd⟩ : across (1 - v) = 1 ∧ down (1 - v) = 3 * v := by
      rcases across_down hm with h | h | h <;> constructor <;> linarith [h.1, h.2.1, h.2.2]
    exact ⟨1 - v, hm, 2 * (b + 1 / 2 - x), ⟨by linarith, by linarith⟩, by rw [hc]; ring,
      by rw [hd]; linarith⟩
  · have hy : y < -1 := by
      rcases h with h | h | h
      · linarith [not_le.1 fun h' => hl ⟨h.2, h'⟩, h.2]
      · linarith [not_le.1 fun h' => hr ⟨h.1, h'⟩, h.1]
      · exact h.1
    have h1 : a + (2 + y) / 2 ≤ x := by
      by_contra! h1
      exact hl ⟨by linarith, by linarith⟩
    have h2' : x ≤ b + 1 / 2 - (2 + y) / 2 := by
      by_contra! h1
      exact hr ⟨by linarith, by linarith⟩
    have hw : 0 < b - a + 1 / 2 - (2 + y) := by linarith
    obtain ⟨c, hc⟩ : ∃ c, c * (b - a + 1 / 2 - (2 + y)) = x - a - (2 + y) / 2 :=
      ⟨_, div_mul_cancel₀ _ hw.ne'⟩
    have hc0 : 0 ≤ c := by by_contra! h; nlinarith
    have hc1 : c ≤ 1 := by by_contra! h; nlinarith
    have hm : (1 + c) / 3 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    obtain ⟨hc', hd⟩ : across ((1 + c) / 3) = c ∧ down ((1 + c) / 3) = 1 := by
      rcases across_down hm with h | h | h <;> constructor <;> linarith [h.1, h.2.1, h.2.2]
    exact ⟨_, hm, 2 + y, ⟨by linarith, by linarith⟩, by rw [hc']; linarith, by rw [hd]; ring⟩

/-! ### The surface drawn in space -/

/-- The left end of the interval to which the end of a handle is glued. -/
abbrev leftEnd (e : Fin n ⊕ Fin n) : ℝ := (P.toEquiv e : ℕ) + 1 / 4

/-- The first end of a handle is glued on the left of the second. -/
theorem leftEnd_add_one_le (i : Fin n) : leftEnd P (.inl i) + 1 ≤ leftEnd P (.inr i) := by
  have h : ((P.toEquiv (.inl i) : ℕ) : ℝ) + 1 ≤ (P.toEquiv (.inr i) : ℕ) := by
    exact_mod_cast P.lt' i
  unfold leftEnd
  linarith

/-- The pieces drawn in space: the disc at the height `0`, and the handles at different slopes. -/
def draw : HandlePieces n → EReal × ℝ × ℝ
  | .inl p => (p.1, p.2, 0)
  | .inr (i, v, s) => ((leftEnd P (.inl i) + s / 2 +
      across v * (leftEnd P (.inr i) - leftEnd P (.inl i) + 1 / 2 - s) : ℝ),
      -((2 - s) * down v), -((i + 1) * ((2 - s) * down v)))

/-- The drawing is continuous. -/
theorem continuous_draw : Continuous (draw P) := by
  refine continuous_sum_dom.2 ⟨?_, ?_⟩
  · exact continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).prodMk
      continuous_const)
  · refine continuous_prod_of_discrete_left.2 fun i => ?_
    have hc : Continuous across := by unfold across; fun_prop
    have hd : Continuous down := by unfold down; fun_prop
    exact (continuous_coe_real_ereal.comp (by fun_prop)).prodMk (by fun_prop)

/-- Points that are glued are drawn at the same place. -/
theorem draw_eq {x y : HandlePieces n} (h : HandleGlue P x y) : draw P x = draw P y := by
  rcases h with ⟨i, s⟩ | ⟨i, s⟩
  · refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [draw, across, down]
  · refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [draw, across, down]
      congr 1
      norm_num
      ring
    · simp [draw, across, down]
    · simp [draw, across, down]

/-- An end of a handle lies on the disc. -/
theorem mk_band_eq (i : Fin n) {v : I} (s : I) (h : (2 - s) * down v = 0) :
    (Quot.mk _ (.inr (i, v, s)) : HandleSurface P) =
      Quot.mk _ (.inl ((draw P (.inr (i, v, s))).1, 0)) := by
  have hd : down v = 0 := (mul_eq_zero.1 h).resolve_left (by linarith [s.2.2])
  have hv : v = 0 ∨ v = 1 := by
    rcases across_down v.2 with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩
    · exact .inl (Subtype.ext (show (v : ℝ) = 0 by linarith))
    · linarith
    · exact .inr (Subtype.ext (show (v : ℝ) = 1 by linarith))
  rcases hv with rfl | rfl
  · rw [draw_eq P (.source i s)]
    exact Quot.sound (.source i s)
  · rw [draw_eq P (.target i s)]
    exact Quot.sound (.target i s)

/-- A point of the disc and a point of a handle drawn at the same place are glued. -/
theorem mk_eq_mk_band {p : EReal × I} {i : Fin n} {v s : I}
    (h : draw P (.inl p) = draw P (.inr (i, v, s))) :
    (Quot.mk _ (.inl p) : HandleSurface P) = Quot.mk _ (.inr (i, v, s)) := by
  have h2 : (p.2 : ℝ) = -((2 - s) * down v) := congrArg (fun x => x.2.1) h
  have h3 : 0 ≤ (2 - s) * down v := mul_nonneg (by linarith [s.2.2]) (down_nonneg v.2)
  have h4 : p.2 = 0 := Subtype.ext (show (p.2 : ℝ) = 0 by linarith [p.2.2.1])
  rw [mk_band_eq P i s (by rw [h4] at h2; simpa using h2.symm), ← h, ← h4]
  rfl

/-- Points drawn at the same place are glued. -/
theorem mk_eq_of_draw_eq {x y : HandlePieces n} (h : draw P x = draw P y) :
    (Quot.mk _ x : HandleSurface P) = Quot.mk _ y := by
  rcases x with p | ⟨i, v, s⟩ <;> rcases y with q | ⟨j, v', s'⟩
  · have h1 : p.1 = q.1 := congrArg (fun x => x.1) h
    have h2 : (p.2 : ℝ) = q.2 := congrArg (fun x => x.2.1) h
    rw [Prod.ext h1 (Subtype.ext h2)]
  · exact mk_eq_mk_band P h
  · exact (mk_eq_mk_band P h.symm).symm
  · have h2 : -((2 - s) * down v) = -((2 - s') * down v') := congrArg (fun x => x.2.1) h
    have h3 : -((i + 1 : ℝ) * ((2 - s) * down v)) = -((j + 1) * ((2 - s') * down v')) :=
      congrArg (fun x => x.2.2) h
    rw [neg_inj] at h2 h3
    by_cases h4 : (2 - s) * down v = 0
    · rw [mk_band_eq P i s h4, mk_band_eq P j s' (h2 ▸ h4), h]
    · rw [← h2, mul_left_inj' h4, add_left_inj, Nat.cast_inj] at h3
      obtain rfl := Fin.ext h3
      have h1 := EReal.coe_injective (congrArg (fun x => x.1) h)
      obtain ⟨hv, hs⟩ := eq_of_band_eq (leftEnd_add_one_le P i) v.2 s.2 v'.2 s'.2 h1 h2
      rw [Subtype.ext hv, Subtype.ext hs]

/-- The glued surface is embedded in space. -/
theorem isClosedEmbedding_lift_draw :
    IsClosedEmbedding (Quot.lift (draw P) fun _ _ => draw_eq P : HandleSurface P → _) :=
  (continuous_quot_lift _ (continuous_draw P)).isClosedEmbedding fun x y =>
    Quot.induction_on₂ x y fun _ _ => mk_eq_of_draw_eq P

/-- A point of the surface of a gluing pattern as a point of space. -/
def place (m : Carrier.{u} P) : EReal × ℝ × ℝ :=
  ((m.down.1.1 0 : ℝ), m.down.1.1 1, m.down.1.2)

/-- The surface of a gluing pattern is embedded in space. -/
theorem isEmbedding_place : IsEmbedding (place.{u} P) := by
  have h : IsEmbedding fun p : EuclideanSpace ℝ (Fin 2) × ℝ => ((p.1 0 : EReal), p.1 1, p.2) :=
    (EReal.isEmbedding_coe.prodMap .id).comp ((Homeomorph.prodAssoc ℝ ℝ ℝ).isEmbedding.comp
      (((EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.trans
        Homeomorph.finTwoArrow).isEmbedding.prodMap .id))
  exact h.comp (.comp .subtypeVal Homeomorph.ulift.isEmbedding)

/-- The points of the surface of a gluing pattern lie on the disc, or on a handle below it. -/
theorem mem_points_iff {q : EuclideanSpace ℝ (Fin 2)} {z : ℝ} :
    (q, z) ∈ points P ↔ 0 < q 1 ∧ q 1 < 1 ∧ z = 0 ∨ ∃ i : Fin n,
      Below (leftEnd P (.inl i)) (leftEnd P (.inr i)) (q 0) (q 1) ∧ z = (i + 1) * q 1 := by
  have e (x : ℝ) : x + 1 / 4 + 1 / 2 = x + 3 / 4 := by ring
  unfold points markedInterval.band Below leftEnd
  simp only [mem_ofPred_eq, e]
  constructor
  · rintro (h | ⟨i, ⟨h2, h⟩, hz⟩)
    · exact .inl h
    · rcases lt_or_ge 0 (q 1) with h0 | h0
      · exact .inl ⟨h0, by rcases h with h | h <;> linarith [h.1],
          by rw [hz, min_eq_right h0.le, mul_zero]⟩
      · refine .inr ⟨i, ⟨h2, h0, ?_⟩, by rw [hz, min_eq_left h0]⟩
        rcases h with ⟨-, h | h⟩ | h
        exacts [.inl h, .inr (.inl h), .inr (.inr h)]
  · rintro (h | ⟨i, ⟨h2, h0, h⟩, hz⟩)
    · exact .inl h
    · refine .inr ⟨i, ⟨h2, ?_⟩, by rw [hz, min_eq_left h0]⟩
      rcases h with h | h | h
      exacts [.inl ⟨by linarith, .inl h⟩, .inl ⟨by linarith, .inr h⟩, .inr h]

/-- The places of the points of the surface of a gluing pattern. -/
theorem mem_range_place {x : EReal} {y z : ℝ} :
    (x, y, z) ∈ range (place.{u} P) ↔ ∃ x' : ℝ, x = x' ∧ (0 < y ∧ y < 1 ∧ z = 0 ∨ ∃ i : Fin n,
      Below (leftEnd P (.inl i)) (leftEnd P (.inr i)) x' y ∧ z = (i + 1) * y) := by
  constructor
  · rintro ⟨m, h⟩
    obtain ⟨rfl, rfl, rfl⟩ : (m.down.1.1 0 : ℝ) = x ∧ m.down.1.1 1 = y ∧ m.down.1.2 = z :=
      ⟨congrArg (fun x => x.1) h, congrArg (fun x => x.2.1) h, congrArg (fun x => x.2.2) h⟩
    exact ⟨_, rfl, (mem_points_iff P).1 m.down.2⟩
  · rintro ⟨x, rfl, h⟩
    exact ⟨⟨⟨(!₂[x, y], z), (mem_points_iff P).2 h⟩⟩, rfl⟩

/-- The intervals of the lower edge do not meet. -/
theorem mem_Ioo_of_leftEnd {e e' : Fin n ⊕ Fin n} {r : ℝ}
    (h : leftEnd P e + r ∈ Ioo (leftEnd P e') (leftEnd P e' + 1 / 2))
    (hr : r ∈ Icc (0 : ℝ) (1 / 2)) : r ∈ Ioo (0 : ℝ) (1 / 2) := by
  unfold leftEnd at h
  have h1 : ((P.toEquiv e' : ℕ) : ℝ) < (P.toEquiv e : ℕ) + 1 := by linarith [h.1, hr.2]
  have h2 : ((P.toEquiv e : ℕ) : ℝ) < (P.toEquiv e' : ℕ) + 1 := by linarith [h.2, hr.1]
  have h3 : (P.toEquiv e' : ℕ) = P.toEquiv e := by
    have h1 : (P.toEquiv e' : ℕ) < (P.toEquiv e : ℕ) + 1 := by exact_mod_cast h1
    have h2 : (P.toEquiv e : ℕ) < (P.toEquiv e' : ℕ) + 1 := by exact_mod_cast h2
    omega
  rw [h3] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- The points of the pieces that are drawn on the surface of the gluing pattern: those of the disc
off its boundary or inside an interval of the lower edge, and those of the handles off the sides. -/
theorem draw_mem_range_iff : ∀ q : HandlePieces n, draw P q ∈ range (place.{u} P) ↔
    Sum.elim (fun p : EReal × I => ∃ x : ℝ, p.1 = x ∧ p.2 < 1 ∧
        (0 < p.2 ∨ ∃ e, x ∈ Ioo (leftEnd P e) (leftEnd P e + 1 / 2)))
      (fun p : Fin n × I × I => 0 < p.2.2 ∧ p.2.2 < 1) q
  | .inl (x, y) => by
    rw [draw, mem_range_place]
    refine exists_congr fun x' => and_congr_right fun _ => ⟨?_, fun ⟨h1, h⟩ => ?_⟩
    · rintro (h | ⟨i, ⟨-, h0, h⟩, -⟩)
      · exact ⟨h.2.1, .inl h.1⟩
      · refine ⟨h0.trans_lt one_pos, .inr ?_⟩
        rcases h with h | h | h
        exacts [⟨_, h⟩, ⟨_, h⟩, by linarith [h.1, y.2.1]]
    · rcases h with h | ⟨e, h⟩
      · exact .inl ⟨h, h1, rfl⟩
      rcases y.2.1.lt_or_eq with h0 | h0
      · exact .inl ⟨h0, h1, rfl⟩
      · rcases e with i | i
        · exact .inr ⟨i, ⟨by simp [← h0], h0.ge, .inl h⟩, by simp [← h0]⟩
        · exact .inr ⟨i, ⟨by simp [← h0], h0.ge, .inr (.inl h)⟩, by simp [← h0]⟩
  | .inr (i, v, s) => by
    rw [draw, mem_range_place]
    constructor
    · rintro ⟨x, hx, h | ⟨j, h, hz⟩⟩
      · exact absurd h.1 (not_lt.2 (neg_nonpos.2
          (mul_nonneg (by linarith [s.2.2]) (down_nonneg v.2))))
      obtain rfl := EReal.coe_injective hx
      by_cases ht : (2 - s) * down v = 0
      · obtain ⟨e, he⟩ : ∃ e, leftEnd P (.inl i) + s / 2 + across v *
            (leftEnd P (.inr i) - leftEnd P (.inl i) + 1 / 2 - s) ∈
              Ioo (leftEnd P e) (leftEnd P e + 1 / 2) := by
          rcases h.2.2 with h | h | h
          exacts [⟨_, h⟩, ⟨_, h⟩, by linarith [h.1]]
        have hd : down v = 0 := (mul_eq_zero.1 ht).resolve_left (by linarith [s.2.2])
        rcases across_down v.2 with ⟨hc, h', -⟩ | ⟨hc, h', -⟩ | ⟨hc, h', -⟩
        · rw [hc, zero_mul, add_zero] at he
          have := mem_Ioo_of_leftEnd P he ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
          exact ⟨show (0 : ℝ) < s by linarith [this.1], show (s : ℝ) < 1 by linarith [this.2]⟩
        · linarith
        · rw [hc, show leftEnd P (.inl i) + s / 2 + 1 * (leftEnd P (.inr i) - leftEnd P (.inl i) +
            1 / 2 - s) = leftEnd P (.inr i) + (1 - s) / 2 by ring] at he
          have := mem_Ioo_of_leftEnd P he ⟨by linarith [s.2.2], by linarith [s.2.1]⟩
          exact ⟨show (0 : ℝ) < s by linarith [this.2], show (s : ℝ) < 1 by linarith [this.1]⟩
      · rw [mul_neg, neg_inj, mul_left_inj' ht, add_left_inj, Nat.cast_inj] at hz
        obtain rfl := Fin.ext hz
        obtain ⟨v', hv', s', hs', h1, h2⟩ := h.exists_eq (leftEnd_add_one_le P i)
        obtain ⟨-, rfl⟩ := eq_of_band_eq (leftEnd_add_one_le P i) hv' ⟨hs'.1.le, hs'.2.le⟩ v.2 s.2
          h1 (neg_injective h2)
        exact hs'
    · exact fun hs => ⟨_, rfl, .inr ⟨i, below_band (leftEnd_add_one_le P i) v.2 hs, by ring⟩⟩

/-- These points form an open set. -/
theorem isOpen_mk_preimage :
    IsOpen {q : HandlePieces n | draw P q ∈ range (place.{u} P)} := by
  simp only [draw_mem_range_iff]
  refine isOpen_sum_iff.2 ⟨?_, ?_⟩
  · have h : IsOpen ({p : ℝ × I | p.2 < 1} ∩ ({p | 0 < p.2} ∪
        ⋃ e, {p | p.1 ∈ Ioo (leftEnd P e) (leftEnd P e + 1 / 2)})) :=
      (isOpen_lt continuous_snd continuous_const).inter
        ((isOpen_lt continuous_const continuous_snd).union
          (isOpen_iUnion fun e => isOpen_Ioo.preimage continuous_fst))
    convert (EReal.isOpenEmbedding_coe.prodMap .id).isOpenMap _ h using 1
    ext ⟨x, y⟩
    constructor
    · rintro ⟨x, rfl, h1, h⟩
      exact ⟨(x, y), ⟨h1, h.imp_right mem_iUnion.2⟩, rfl⟩
    · rintro ⟨⟨x, y⟩, ⟨h1, h | h⟩, ⟨⟩⟩
      exacts [⟨x, rfl, h1, .inl h⟩, ⟨x, rfl, h1, .inr (by simpa using h)⟩]
  · have h : Continuous fun p : Fin n × I × I => p.2.2 := continuous_snd.comp continuous_snd
    exact (isOpen_Ioo (a := (0 : I)) (b := 1)).preimage h

/-- **The surface of a gluing pattern is a disc with handles.**  There is an open embedding `Φ` of
the surface `GluingPattern.markedInterval P` in the disc with handles.  Its image is the interior:
the disc without its boundary, and the handles without their sides.  On the disc it is given by the
coordinates of the plane, so it carries the orientation of the surface to that of the disc.  The
collar of the surface ends at the marked interval, the upper edge of the disc. -/
theorem exists_isOpenEmbedding :
    ∃ Φ : (markedInterval.{u} P).1.carrier → HandleSurface P, IsOpenEmbedding Φ ∧
      (∀ q, q ∈ range Φ ↔ (∃ (x : ℝ) (y : I), 0 < y ∧ y < 1 ∧ disc P x y = q) ∨
        ∃ (i : Fin n) (v s : I), 0 < s ∧ s < 1 ∧ handle P i v s = q) ∧
      (∀ m (y : I), 0 < y → (proj P m).1 1 = y → Φ m = disc P ((proj P m).1 0 : ℝ) y) ∧
      ∀ y : ℝ, Tendsto (fun x : ℝ => Φ (Surface.Hom.toContinuousMap (markedInterval P).2
        (ModelDisk.ofPlane !₂[x, y]))) atTop (𝓝 (disc P (-y : ℝ) 1)) := by
  let ψ : HandleSurface P → EReal × ℝ × ℝ := Quot.lift (draw P) fun _ _ => draw_eq P
  have hψ : IsClosedEmbedding ψ := isClosedEmbedding_lift_draw P
  have hex (m : Carrier.{u} P) : ∃ q, ψ q = place P m ∧ ((∃ (x : ℝ) (y : I), 0 < y ∧ y < 1 ∧
      disc P x y = q) ∨ ∃ (i : Fin n) (v s : I), 0 < s ∧ s < 1 ∧ handle P i v s = q) := by
    rcases (mem_points_iff P).1 m.down.2 with h | ⟨i, h, hz⟩
    · exact ⟨disc P (m.down.1.1 0 : ℝ) ⟨m.down.1.1 1, h.1.le, h.2.1.le⟩,
        Prod.ext rfl (Prod.ext rfl h.2.2.symm), .inl ⟨_, _, h.1, h.2.1, rfl⟩⟩
    · obtain ⟨v, hv, s, hs, hx, hy⟩ := h.exists_eq (leftEnd_add_one_le P i)
      refine ⟨handle P i ⟨v, hv⟩ ⟨s, hs.1.le, hs.2.le⟩,
        Prod.ext (congrArg Real.toEReal hx) (Prod.ext hy ?_),
        .inr ⟨_, _, _, hs.1, hs.2, rfl⟩⟩
      exact (mul_neg _ _).symm.trans ((congrArg _ hy).trans hz.symm)
  choose Φ hΦ hform using hex
  have hemb : IsEmbedding Φ := by
    refine hψ.isEmbedding.of_comp_iff.1 ?_
    rw [show ψ ∘ Φ = place P from funext hΦ]
    exact isEmbedding_place P
  have hrange (q : HandlePieces n) : (Quot.mk _ q : HandleSurface P) ∈ range Φ ↔
      draw P q ∈ range (place.{u} P) :=
    exists_congr fun m => ⟨fun h => (hΦ m).symm.trans (congrArg ψ h),
      fun h => hψ.injective ((hΦ m).trans h)⟩
  have hdisc (m : Carrier.{u} P) (y : I) (hy : 0 < y) (h : (proj P m).1 1 = y) :
      Φ m = disc P ((proj P m).1 0 : ℝ) y := by
    refine hψ.injective ((hΦ m).trans (Prod.ext rfl (Prod.ext h ?_)))
    rcases (mem_points_iff P).1 m.down.2 with h' | ⟨i, h', -⟩
    · exact h'.2.2
    · exact absurd (h.symm.trans_le h'.2.1) (not_le.2 hy)
  refine ⟨Φ, ⟨hemb, ?_⟩, fun q => ⟨?_, ?_⟩, hdisc, fun y => ?_⟩
  · refine isQuotientMap_quot_mk.isOpen_preimage.1 ?_
    convert isOpen_mk_preimage.{u} P using 1
    exact Set.ext hrange
  · rintro ⟨m, rfl⟩
    exact hform m
  · rintro (⟨x, y, h0, h1, rfl⟩ | ⟨i, v, s, h0, h1, rfl⟩)
    · exact (hrange _).2 ((draw_mem_range_iff P _).2 ⟨x, rfl, h1, .inl h0⟩)
    · exact (hrange _).2 ((draw_mem_range_iff P _).2 ⟨h0, h1⟩)
  · have hy (x : ℝ) : collarHeight x ∈ I := ⟨(collarHeight_pos x).le, (collarHeight_lt_one x).le⟩
    have h1 : Tendsto collarHeight atTop (𝓝 1) := by
      have := (Real.tendsto_sigmoid_atTop.const_add 1).div_const 2
      norm_num at this
      exact this
    have h2 : Tendsto (fun x => (⟨collarHeight x, hy x⟩ : I)) atTop (𝓝 1) :=
      tendsto_subtype_rng.2 h1
    have h3 : Continuous fun t : I => disc P (-y : ℝ) t :=
      continuous_quot_mk.comp (continuous_inl.comp (by fun_prop))
    exact ((h3.tendsto 1).comp h2).congr fun x => (hdisc _ ⟨_, hy x⟩ (collarHeight_pos x) rfl).symm

end HandleSurface

end GluingPattern
