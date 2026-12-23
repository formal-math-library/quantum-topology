/-
The circle of a node with three slots turned round about one of them.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Pattern.CrossPicture
import Canon.Bridge.Proofs.ShadowStateSum.Pattern.TwistCut.Pieces
import Canon.Bridge.Proofs.ShadowStateSum.Pattern.TwistCut.Semicircle
import Canon.Bridge.Proofs.ShadowStateSum.Rows.Shape

/-!
# The reversal of the circle of a node at a cross

The circle of a node runs along the bottom from left to right, here over a length `150`, and back
over the top.  A cross exchanges two neighbours and leaves the third slot, so its face map turns
this circle round about the middle of the third: the two others change places and the gaps beside
the third slot as well.  In the plane of the bottom no gap has a centre over or under it, but
where it passes the apex it leaves both on one side.

## Main definitions

* `Canon.CraneYetter.rimLoop`: the circle by its length;
* `Canon.CraneYetter.rimSwap`: the reversal;
* `Canon.CraneYetter.InGap`: the signs of a stretch from two centres.

## Main results

* `Canon.CraneYetter.exists_rimReversal`: the reversal of the circle;
* `Canon.CraneYetter.exists_crossGaps`: the three gaps of a cross;
* `Canon.CraneYetter.InGap.signs`: the signs in the plane.
-/

open Set Function Metric
open Geometry.SimplicialComplex.ShadowPicture Canon.ShadowRow

noncomputable section

namespace Canon.CraneYetter

private abbrev Circ : Type := sphere (0 : ℂ) 1

/-- The circle of a node by its length: along the bottom, back over the top and along again. -/
def rimLoop (u : ℝ) : Circ :=
  if u ≤ 150 then semiPoint false ((u - 75) / 75)
  else if u ≤ 300 then semiPoint true ((225 - u) / 75) else semiPoint false ((u - 375) / 75)

theorem semiPoint_end {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) (h : a ^ 2 = 1) :
    semiPoint true a = semiPoint false a := by
  obtain ⟨h1, h2⟩ := semiPoint_re ha true
  obtain ⟨h3, h4⟩ := semiPoint_re ha false
  exact Subtype.ext (Complex.ext (h1.trans h3.symm) (by rw [h2, h4, h]; simp))

theorem continuous_rimLoop : Continuous rimLoop := by
  refine Continuous.if_le ((continuous_semiPoint _).comp (by fun_prop))
    (Continuous.if_le ((continuous_semiPoint _).comp (by fun_prop))
      ((continuous_semiPoint _).comp (by fun_prop)) continuous_id continuous_const fun u hu => ?_)
    continuous_id continuous_const fun u hu => ?_
  · rw [show u = (300 : ℝ) from hu]
    norm_num
    exact semiPoint_end (by norm_num) (by norm_num)
  · rw [show u = (150 : ℝ) from hu]
    norm_num
    exact (semiPoint_end (by norm_num) (by norm_num)).symm

theorem rimLoop_cases (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 450) :
    (u ≤ 150 ∧ (rimLoop u : ℂ).re = (u - 75) / 75 ∧ (rimLoop u : ℂ).im ≤ 0) ∨
    ((u ∈ Ioc 150 300) ∧ (rimLoop u : ℂ).re = (225 - u) / 75 ∧ 0 ≤ (rimLoop u : ℂ).im ∧
      (u < 300 → 0 < (rimLoop u : ℂ).im)) ∨
    (300 < u ∧ (rimLoop u : ℂ).re = (u - 375) / 75 ∧ (rimLoop u : ℂ).im ≤ 0) := by
  obtain ⟨h0, h4⟩ := hu
  simp only [rimLoop]
  split_ifs with h1 h2
  · obtain ⟨a, b⟩ := semiPoint_re (a := (u - 75) / 75) ⟨by linarith, by linarith⟩ false
    exact .inl ⟨h1, a, by rw [b]; simp [Real.sqrt_nonneg]⟩
  · obtain ⟨a, b⟩ := semiPoint_re (a := (225 - u) / 75) ⟨by linarith, by linarith⟩ true
    refine .inr (.inl ⟨⟨not_le.1 h1, h2⟩, a, by rw [b]; simp [Real.sqrt_nonneg], fun h3 => ?_⟩)
    rw [b, cond_true, one_mul]
    exact Real.sqrt_pos.2 (by nlinarith)
  · obtain ⟨a, b⟩ := semiPoint_re (a := (u - 375) / 75) ⟨by linarith, by linarith⟩ false
    exact .inr (.inr ⟨not_le.1 h2, a, by rw [b]; simp [Real.sqrt_nonneg]⟩)

theorem rimLoop_add {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 150) : rimLoop (u + 300) = rimLoop u := by
  rcases h0.eq_or_lt with rfl | h
  · norm_num [rimLoop]
    exact semiPoint_end (by norm_num) (by norm_num)
  · simp only [rimLoop]
    rw [if_neg (by linarith), if_neg (by linarith), if_pos h1]
    congr 1
    ring

theorem rimLoop_injective {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 450)
    (h : rimLoop u = rimLoop v) : v = u + 300 := by
  have h' := congrArg (fun z : Circ => ((z : ℂ).re, (z : ℂ).im)) h
  simp only [Prod.mk.injEq] at h'
  rcases rimLoop_cases u ⟨hu, huv.le.trans hv⟩ with ⟨a, b, c⟩ | ⟨⟨a, a'⟩, b, -, c⟩ | ⟨a, b, c⟩ <;>
    rcases rimLoop_cases v ⟨hu.trans huv.le, hv⟩ with ⟨d, e, f⟩ | ⟨⟨d, d'⟩, e, -, f⟩ | ⟨d, e, f⟩
  all_goals try linarith [h'.1]
  · rcases d'.eq_or_lt with g | g
    · linarith [h'.1]
    · linarith [f g, h'.2]
  · rcases a'.eq_or_lt with g | g
    · linarith [h'.1]
    · linarith [c g, h'.2]

theorem exists_rimLoop {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 150) (z : Circ) :
    ∃ u ∈ Icc c (c + 300), rimLoop u = z := by
  obtain ⟨hr1, hr2⟩ := circle_re_mem z
  obtain ⟨u, hu, e⟩ : ∃ u ∈ Icc (0 : ℝ) 300, rimLoop u = z := by
    rcases le_or_gt (z : ℂ).im 0 with h | h
    · refine ⟨75 + 75 * (z : ℂ).re, ⟨by linarith, by linarith⟩, ?_⟩
      rw [rimLoop, if_pos (by linarith), eq_semiPoint z (b := false) (by simpa using h)]
      ring_nf
      simp [semiPoint_re (circle_re_mem z)]
    · have hlt : (z : ℂ).re < 1 := hr2.lt_of_ne fun e => by
        have := circle_sq_im z
        rw [e] at this
        nlinarith
      refine ⟨225 - 75 * (z : ℂ).re, ⟨by linarith, by linarith⟩, ?_⟩
      rw [rimLoop, if_neg (by linarith), if_pos (by linarith),
        eq_semiPoint z (b := true) (by simpa using h.le)]
      ring_nf
      simp [semiPoint_re (circle_re_mem z)]
  rcases le_or_gt c u with h | h
  · exact ⟨u, ⟨h, by linarith [hu.2, hc.1]⟩, e⟩
  · exact ⟨u + 300, ⟨by linarith [hu.1, hc.2], by linarith⟩,
      (rimLoop_add hu.1 (by linarith [hc.2])).trans e⟩

/-- The middle of a slot on the loop. -/
def slotAt (m : Fin 4) : ℝ := 75 + 2000 * (strandPlace m).1

theorem slotAt_eq : slotAt 0 = 35 ∧ slotAt 1 = 61 ∧ slotAt 2 = 89 ∧ slotAt 3 = 115 := by
  norm_num [slotAt, show strandPlace 0 = (-1 / 50, -3 / 200) from rfl,
    show strandPlace 1 = (-7 / 1000, -3 / 125) from rfl,
    show strandPlace 2 = (7 / 1000, -3 / 125) from rfl,
    show strandPlace 3 = (1 / 50, -3 / 200) from rfl]

theorem slotAt_mem (m : Fin 4) : slotAt m ∈ Icc (8 : ℝ) 142 := by
  obtain ⟨e0, e1, e2, e3⟩ := slotAt_eq
  fin_cases m <;> simp [e0, e1, e2, e3] <;> norm_num

/-- The loop passes the foot of a node at each place across the tube of a slot. -/
theorem nodeChart_rimLoop (S : Finset (Fin 4)) (m : Fin 4) {a : ℝ} (ha : |a| ≤ 1) :
    nodeChart S (rimLoop (slotAt m + 8 * a)) = nodeFoot S m a := by
  obtain ⟨h1, h2⟩ := slotAt_mem m
  obtain ⟨a1, a2⟩ := abs_le.1 ha
  set r := (slotAt m + 8 * a - 75) / 75 with hr
  have hrm : r ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  obtain ⟨e1, e2⟩ := semiPoint_re hrm false
  obtain ⟨-, e3⟩ := nodeChart_extent S (abs_le.2 hrm)
  have hx : 3 / 80 * r = (strandPlace m).1 + tubeRadius * a := by
    simp only [hr, slotAt, tubeRadius]; ring
  rw [rimLoop, if_pos (by linarith), ← hr, nodeFoot, nodeChart, e1, e2, hx]
  rw [hx] at e3
  refine Prod.ext rfl ?_
  simp only [cond_false, neg_one_mul]
  rw [max_eq_right (neg_nonpos.2 (Real.sqrt_nonneg _)),
    min_eq_left (neg_nonpos.2 (Real.sqrt_nonneg _)), e3]
  ring

/-- The reversal about `c` that turns the stretch from `A` to `B` round in itself. -/
def rimSwap (c A B u : ℝ) : ℝ :=
  if u ≤ c + 8 then 2 * c + 300 - u
  else if u ≤ A then B + (A - u) * ((c + 292 - B) / (A - (c + 8)))
  else if u ≤ B then A + B - u
  else if u ≤ c + 292 then c + 8 + (c + 292 - u) * ((A - (c + 8)) / (c + 292 - B))
  else 2 * c + 300 - u

variable {c A B : ℝ}

theorem continuous_rimSwap (h1 : c + 8 < A) (h2 : A ≤ B) (h3 : B < c + 292) :
    Continuous (rimSwap c A B) := by
  have d1 : A - (c + 8) ≠ 0 := by linarith
  have d2 : c + 292 - B ≠ 0 := by linarith
  refine Continuous.if_le (by fun_prop) (Continuous.if_le (by fun_prop) (Continuous.if_le
    (by fun_prop) (Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_)
      continuous_id continuous_const ?_) continuous_id continuous_const ?_)
    continuous_id continuous_const ?_ <;> intro u hu
  · rw [show u = c + 292 from hu]; simp; ring
  · rw [show u = B from hu, if_pos h3.le]; field_simp; ring
  · rw [show u = A from hu]
    rw [if_pos h2]; simp
  · rw [show u = c + 8 from hu, if_pos h1.le]; field_simp; ring

theorem rimSwap_eq (h1 : c + 8 < A) (h2 : A < B) (h3 : B < c + 292) {u : ℝ} :
    (u ≤ c + 8 → rimSwap c A B u = 2 * c + 300 - u) ∧
    (u ∈ Icc A B → rimSwap c A B u = A + B - u) ∧
    (c + 292 ≤ u → rimSwap c A B u = 2 * c + 300 - u) ∧
    (u ∈ Icc (c + 8) A → rimSwap c A B u ∈ Icc B (c + 292)) ∧
    (u ∈ Icc B (c + 292) → rimSwap c A B u ∈ Icc (c + 8) A) := by
  have d1 : 0 < A - (c + 8) := by linarith
  have d2 : 0 < c + 292 - B := by linarith
  refine ⟨fun h => if_pos h, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rcases h.1.eq_or_lt with rfl | h'
    · rw [rimSwap, if_neg (by linarith), if_pos le_rfl]; ring
    · rw [rimSwap, if_neg (by linarith), if_neg (by linarith), if_pos h.2]
  · rcases h.eq_or_lt with rfl | h'
    · rw [rimSwap, if_neg (by linarith), if_neg (by linarith), if_neg (by linarith), if_pos le_rfl]
      ring
    · rw [rimSwap, if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
        if_neg (by linarith)]
  · have key : B + (A - u) * ((c + 292 - B) / (A - (c + 8))) ∈ Icc B (c + 292) := by
      refine ⟨by nlinarith [mul_nonneg (sub_nonneg.2 h.2) (div_nonneg d2.le d1.le)], ?_⟩
      rw [mul_div_assoc', ← le_sub_iff_add_le', div_le_iff₀ d1]
      nlinarith [h.1]
    rcases h.1.eq_or_lt with rfl | h'
    · rw [rimSwap, if_pos le_rfl]; constructor <;> linarith
    · rwa [rimSwap, if_neg (by linarith), if_pos h.2]
  · have key : c + 8 + (c + 292 - u) * ((A - (c + 8)) / (c + 292 - B)) ∈ Icc (c + 8) A := by
      refine ⟨by nlinarith [mul_nonneg (sub_nonneg.2 h.2) (div_nonneg d1.le d2.le)], ?_⟩
      rw [mul_div_assoc', ← le_sub_iff_add_le', div_le_iff₀ d2]
      nlinarith [h.1]
    rcases h.1.eq_or_lt with rfl | h'
    · rw [rimSwap, if_neg (by linarith), if_neg (by linarith), if_pos le_rfl]
      constructor <;> linarith
    · rwa [rimSwap, if_neg (by linarith), if_neg (by linarith), if_neg (by linarith), if_pos h.2]

theorem rimSwap_mem (h1 : c + 8 < A) (h2 : A < B) (h3 : B < c + 292) {u : ℝ}
    (hu : u ∈ Icc c (c + 300)) :
    rimSwap c A B u ∈ Icc c (c + 300) ∧ rimSwap c A B (rimSwap c A B u) = u := by
  have d1 : A - (c + 8) ≠ 0 := by linarith
  have d2 : c + 292 - B ≠ 0 := by linarith
  obtain ⟨e1, e2, e3, e4, e5⟩ := rimSwap_eq h1 h2 h3 (u := u)
  set v := rimSwap c A B u with hv
  obtain ⟨f1, f2, f3, -, -⟩ := rimSwap_eq h1 h2 h3 (u := v)
  rcases le_or_gt u (c + 8) with a | a
  · have := e1 a
    exact ⟨⟨by linarith [hu.1], by linarith [hu.1]⟩, by rw [f3 (by linarith), this]; ring⟩
  rcases le_or_gt u A with b | b
  · have hm := e4 ⟨a.le, b⟩
    refine ⟨⟨by linarith [hm.1], by linarith [hm.2]⟩, ?_⟩
    have e : v = B + (A - u) * ((c + 292 - B) / (A - (c + 8))) := by
      rw [hv, rimSwap, if_neg a.not_ge, if_pos b]
    rcases hm.1.eq_or_lt with g | g
    · rw [f2 ⟨by linarith, g.ge⟩, ← g]
      rw [← g, left_eq_add, mul_eq_zero] at e
      rcases e with e | e
      · linarith
      · exact absurd e (div_ne_zero d2 d1)
    · rw [rimSwap, if_neg (by linarith), if_neg (by linarith), if_neg g.not_ge, if_pos hm.2, e]
      field_simp
      ring
  rcases le_or_gt u B with d | d
  · have := e2 ⟨b.le, d⟩
    exact ⟨⟨by linarith, by linarith⟩, by rw [f2 ⟨by linarith, by linarith⟩, this]; ring⟩
  rcases le_or_gt u (c + 292) with g | g
  · have hm := e5 ⟨d.le, g⟩
    refine ⟨⟨by linarith [hm.1], by linarith [hm.2]⟩, ?_⟩
    have e : v = c + 8 + (c + 292 - u) * ((A - (c + 8)) / (c + 292 - B)) := by
      rw [hv, rimSwap, if_neg a.not_ge, if_neg b.not_ge, if_neg d.not_ge, if_pos g]
    rcases hm.1.eq_or_lt with k | k
    · rw [f1 k.ge, ← k]
      rw [← k, left_eq_add, mul_eq_zero] at e
      rcases e with e | e
      · linarith
      · exact absurd e (div_ne_zero d1 d2)
    · rw [rimSwap, if_neg k.not_ge, if_pos hm.2, e]
      field_simp
      ring
  · have := e3 g.le
    exact ⟨⟨by linarith [hu.2], by linarith [hu.2]⟩, by rw [f1 (by linarith [hu.2]), this]; ring⟩

/-- **The reversal of the circle.** -/
theorem exists_rimReversal (hc : c ∈ Icc (0 : ℝ) 150) (h1 : c + 8 < A) (h2 : A < B)
    (h3 : B < c + 292) :
    ∃ G : Circ ≃ₜ Circ, (∀ z, G (G z) = z) ∧
      ∀ u ∈ Icc c (c + 300), G (rimLoop u) = rimLoop (rimSwap c A B u) := by
  let q : Icc c (c + 300) → Circ := fun u => rimLoop u
  have hqc : Continuous q := continuous_rimLoop.comp continuous_subtype_val
  have hqs : Surjective q := fun z =>
    (exists_rimLoop hc z).elim fun u hu => ⟨⟨u, hu.1⟩, hu.2⟩
  have hends : rimLoop (c + 300) = rimLoop c := rimLoop_add hc.1 hc.2
  have hcompat : ∀ u v : Icc c (c + 300), q u = q v →
      rimLoop (rimSwap c A B u) = rimLoop (rimSwap c A B v) := by
    suffices key : ∀ u v : Icc c (c + 300), (u : ℝ) < v → q u = q v →
        rimLoop (rimSwap c A B u) = rimLoop (rimSwap c A B v) from fun u v e => by
      rcases lt_trichotomy (u : ℝ) v with h | h | h
      exacts [key u v h e, by rw [h], (key v u h e.symm).symm]
    intro u v huv e
    have hv := rimLoop_injective (hc.1.trans u.2.1) huv (v.2.2.trans (by linarith [hc.2])) e
    have hu : (u : ℝ) = c := le_antisymm (by linarith [v.2.2]) u.2.1
    rw [hv, hu, (rimSwap_eq h1 h2 h3).1 (by linarith),
      (rimSwap_eq h1 h2 h3).2.2.1 (by linarith)]
    rw [show 2 * c + 300 - c = c + 300 by ring, show 2 * c + 300 - (c + 300) = c by ring, hends]
  set g : Circ → Circ := fun z => rimLoop (rimSwap c A B (surjInv hqs z : Icc c (c + 300)))
  have hg : ∀ u : Icc c (c + 300), g (q u) = rimLoop (rimSwap c A B u) := fun u =>
    hcompat _ _ (surjInv_eq hqs (q u))
  have hgg : ∀ z, g (g z) = z := fun z => by
    obtain ⟨u, rfl⟩ := hqs z
    obtain ⟨hm, hi⟩ := rimSwap_mem h1 h2 h3 u.2
    rw [hg, show rimLoop (rimSwap c A B u) = q ⟨_, hm⟩ from rfl, hg, hi]
  have hgc : Continuous g := by
    refine (IsClosedMap.isQuotientMap hqc.isClosedMap hqc hqs).continuous_iff.2 ?_
    exact ((continuous_rimLoop.comp (continuous_rimSwap h1 h2.le h3)).comp
      continuous_subtype_val).congr fun u => (hg u).symm
  exact ⟨⟨⟨g, g, hgg, hgg⟩, hgc, hgc⟩, hgg, fun u hu => hg ⟨u, hu⟩⟩

/-- A stretch of the loop off the columns of two slots, on the two sides of their middles that
multiply to the sign of `k`, or over the top. -/
def InGap (k : ℝ) (m n : Fin 4) (l h : ℝ) : Prop :=
  0 ≤ l ∧ h ≤ 450 ∧ ∀ u ∈ Icc l h, (u ≤ 150 → 0 < k * ((u - slotAt m) * (u - slotAt n))) ∧
    (300 ≤ u → 0 < k * ((u - 300 - slotAt m) * (u - 300 - slotAt n))) ∧
    (u ∈ Ioo 150 300 → 0 < k)

/-- **The gaps of a cross.** -/
theorem exists_crossGaps (high d : Bool) :
    ∃ (r : Fin 4) (t k k' : ℝ), r ∈ threeSlots d ∧
      Equiv.swap (crossColumn high d).castSucc (crossColumn high d).succ r = r ∧
      (crossColumn high d).castSucc ∈ threeSlots d ∧ (crossColumn high d).succ ∈ threeSlots d ∧
      (∀ m ∈ threeSlots d,
        m = r ∨ m = (crossColumn high d).castSucc ∨ m = (crossColumn high d).succ) ∧
      (t = 0 ∨ t = 300) ∧ slotAt r + 8 < slotAt (crossColumn high d).castSucc - 8 + t ∧
      slotAt (crossColumn high d).succ + 8 + t < slotAt r + 292 ∧
      InGap k r (crossColumn high d).castSucc (slotAt r + 8)
        (slotAt (crossColumn high d).castSucc - 8 + t) ∧
      InGap k' r (crossColumn high d).succ (slotAt (crossColumn high d).succ + 8 + t)
        (slotAt r + 292) ∧
      InGap (-1) (crossColumn high d).castSucc (crossColumn high d).succ
        (slotAt (crossColumn high d).castSucc + 8 + t)
        (slotAt (crossColumn high d).succ - 8 + t) := by
  cases high <;> cases d
  on_goal 1 => refine ⟨2, 300, 1, -1, by decide, by decide, by decide, by decide, by decide, ?_⟩
  on_goal 2 => refine ⟨3, 300, 1, -1, by decide, by decide, by decide, by decide, by decide, ?_⟩
  on_goal 3 => refine ⟨0, 0, -1, 1, by decide, by decide, by decide, by decide, by decide, ?_⟩
  on_goal 4 => refine ⟨1, 0, -1, 1, by decide, by decide, by decide, by decide, by decide, ?_⟩
  all_goals
    obtain ⟨e0, e1, e2, e3⟩ := slotAt_eq
    norm_num [crossColumn, InGap, e0, e1, e2, e3,
      show (0 : Fin 3).castSucc = (0 : Fin 4) from rfl,
      show (0 : Fin 3).succ = (1 : Fin 4) from rfl,
      show (1 : Fin 3).castSucc = (1 : Fin 4) from rfl,
      show (1 : Fin 3).succ = (2 : Fin 4) from rfl,
      show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl,
      show (2 : Fin 3).succ = (3 : Fin 4) from rfl]
    repeat' apply And.intro
    all_goals
      intros
      repeat' apply And.intro
      all_goals intros
      all_goals nlinarith

theorem slotCentre_re (m : Fin 4) : (slotCentre m).re = (slotAt m - 75) / 2 := by
  simp [slotCentre, slotAt]; ring

/-- **The signs in the plane** of the bottom, where the apex is at infinity. -/
theorem InGap.signs {k : ℝ} {m n : Fin 4} {l h u : ℝ} (hg : InGap k m n l h)
    (hu : u ∈ Icc l h) (S : Finset (Fin 4)) (b : Bool) :
    (∀ w, planeCone w = nodeShellPoint S b (rimLoop u) →
      0 < k * ((w - slotCentre m).re * (w - slotCentre n).re)) ∧
    (nodeShellPoint S b (rimLoop u) = coneTip → 0 < k) := by
  obtain ⟨g1, g2, g3⟩ := hg.2.2 u hu
  set z : ℂ := (rimLoop u : ℂ)
  set p := nodeChart S z with hp
  have hmem : p ∈ nodePatch S :=
    (bijOn_nodeChart S).mapsTo (mem_closedBall_zero_iff.2
      (mem_sphere_zero_iff_norm.1 (rimLoop u).2).le)
  have hp1 : p.1 = 3 / 80 * z.re := rfl
  have hbase : ∀ w, planeCone w = nodeShellPoint S b z →
      (planeCone w).2 = 16 * (max (383 / 16) p.2 - 24) ∧ (planeCone w).1.re = 40 / 3 * p.1 := fun w e => by
    rw [e]; exact ⟨rfl, rfl⟩
  have hwre : ∀ w, planeCone w = nodeShellPoint S b z →
      w.re = 75 * ((-2 * (16 * (max (383 / 16) p.2 - 24)) - 1)⁻¹) ^ 2 * (40 / 3 * p.1) :=
    fun w e => by
    obtain ⟨e1, e2⟩ := hbase w e
    conv_lhs => rw [← coneCoord_planeCone w]
    rw [coneCoord, Complex.smul_re, e1, e2, smul_eq_mul]
  -- the bottom
  have hlow : z.im ≤ 0 → nodeShellPoint S b z ≠ coneTip ∧
      ∀ w, planeCone w = nodeShellPoint S b z → w.re = 75 / 2 * z.re := fun hz => by
    have hy : p.2 ≤ 383 / 16 := by
      rw [hp, nodeChart]
      simp only [max_eq_right hz, min_eq_left hz]
      nlinarith [(slotShare_mem S (3 / 80 * z.re)).1]
    refine ⟨fun e => ?_, fun w e => ?_⟩
    · have := congrArg Prod.snd e
      simp only [nodeShellPoint, usedNodeCoord, ← hp, max_eq_left hy, coneTip] at this
      norm_num at this
    · rw [hwre w e, max_eq_left hy, hp1]
      norm_num
      ring
  have hab : ∀ j : Fin 4, |(slotCentre j).re| ≤ 34 := fun j => by
    rw [slotCentre_re, abs_le]
    constructor <;> linarith [(slotAt_mem j).1, (slotAt_mem j).2]
  have hsub : ∀ w, (w - slotCentre m).re * (w - slotCentre n).re =
      (w.re - (slotAt m - 75) / 2) * (w.re - (slotAt n - 75) / 2) := fun w => by
    simp [slotCentre_re]
  rcases rimLoop_cases u ⟨hg.1.trans hu.1, hu.2.trans hg.2.1⟩ with
    ⟨a, e, f⟩ | ⟨a, e, f, f'⟩ | ⟨a, e, f⟩
  · refine ⟨fun w hw => ?_, fun hw => absurd hw (hlow f).1⟩
    rw [hsub, (hlow f).2 w hw, show z.re = _ from e]
    nlinarith [g1 a]
  swap
  · refine ⟨fun w hw => ?_, fun hw => absurd hw (hlow f).1⟩
    rw [hsub, (hlow f).2 w hw, show z.re = _ from e]
    nlinarith [g2 a.le]
  rcases a.2.eq_or_lt with a' | a'
  · have hz : z.im ≤ 0 := by
      have h2 := circle_sq_im (rimLoop u)
      rw [show (rimLoop u : ℂ).re = -1 by
        rw [show (rimLoop u : ℂ).re = _ from e, a']; norm_num] at h2
      exact le_of_eq (pow_eq_zero_iff two_ne_zero |>.1 (by
        rw [show z.im = (rimLoop u : ℂ).im from rfl, h2]; norm_num))
    refine ⟨fun w hw => ?_, fun hw => absurd hw (hlow hz).1⟩
    rw [hsub, (hlow hz).2 w hw, show z.re = _ from e, a']
    have := g2 a'.ge
    rw [a'] at this
    nlinarith
  refine ⟨fun w hw => ?_, fun _ => g3 ⟨a.1, a'⟩⟩
  -- the top
  have hk := g3 ⟨a.1, a'⟩
  have him : 0 < z.im := f' a'
  have hr : |z.re| ≤ 1 := abs_le.2 (circle_re_mem _)
  obtain ⟨e1, -⟩ := nodeChart_extent S hr
  have hy : p.2 = 383 / 16 + 5 / 6 * (3 / 80 - |p.1|) := by
    rw [hp1, e1, hp, nodeChart, max_eq_left him.le, min_eq_right him.le,
      circle_abs_im (rimLoop u), abs_of_pos him]
    ring
  have hx : |p.1| ≤ 3 / 80 := (mem_nodePatch_iff.1 hmem).1
  have hH : -2 * (16 * (max (383 / 16) p.2 - 24)) - 1 = 80 / 3 * |p.1| := by
    rw [max_eq_right (by rw [hy]; linarith), hy]; ring
  have hpos : p.1 ≠ 0 := fun h0 => by
    have h1 := planeCone_snd_lt w
    rw [(hbase w hw).1, hy, h0, abs_zero] at h1
    norm_num at h1
  have hw' : 36 ≤ |w.re| := by
    have hp0 : 0 < |p.1| := abs_pos.2 hpos
    have e' : w.re = 45 / 32 * (p.1 / |p.1| ^ 2) := by
      rw [hwre w hw, hH]
      field_simp
      ring
    have e2 : |p.1 / (|p.1|) ^ 2| = (|p.1|)⁻¹ := by
      rw [abs_div, abs_of_pos (pow_pos hp0 2), sq, div_mul_cancel_left₀ hp0.ne']
    rw [e', abs_mul, e2, abs_of_pos (by norm_num : (0 : ℝ) < 45 / 32), ← div_eq_mul_inv,
      le_div_iff₀ hp0]
    linarith
  rw [Complex.sub_re, Complex.sub_re]
  refine mul_pos hk ?_
  rcases le_abs.1 hw' with h' | h' <;> nlinarith [abs_le.1 (hab m), abs_le.1 (hab n)]

end Canon.CraneYetter

end
