/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookClear
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookGerm

/-!
# The curves beside the windows of a book

In the band of heights of a window the curves of the other flips are on the strands of the
triangles that the flip leaves alone, one curve along each, and the slots are along the centres.
These stand still there.  So each passes the band once, upright, and in the room of a slack they
are beside the legs of the window.

## Main results

* `Cell.IsFaceOf.eq_of_window`: one face along a triangle in a window.
* `Cell.BookScene.exists_besideWindow`: the curves are beside every window.
-/

open Set Filter Function Topology RibbonGraphB
open scoped ContDiff Topology
open DefectTQFT.SurgeryHQFT.BendTransfer (across)
open DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (Ordered Flip Schedule bookFlips bookWord bookSchedule)

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

open DualModel (leg isUpper)
open Coordinates (screen screenTime straightScale columnScreen)

/-! ### Faces along a triangle -/

section Faces

variable {n N : ℕ} {W : List (Fin (n - 1) × Bool)} {T : Fin N → Ordered (Vertex n)}
  {l : List (Flip (Vertex n) N)} (hr : Schedule W T l) {ε : ℝ}

include hr in
/-- **One face is along a triangle in a window**: two faces along one triangle end between the
windows. -/
theorem IsFaceOf.eq_of_window {k : Fin l.length} {i : Fin N} {a a' : Fin l.length × Fin 4}
    (h : IsFaceOf l k.1 i a) (h' : IsFaceOf l k.1 i a') {s s' : ℝ}
    (hs : s ∈ laneTimes l ε a) (hs' : s' ∈ laneTimes l ε a')
    (hks : |(l.length : ℝ) * s - (k.1 + 1 / 2)| ≤ 1 / 10)
    (hks' : |(l.length : ℝ) * s' - (k.1 + 1 / 2)| ≤ 1 / 10) : a = a' := by
  obtain ⟨m, j⟩ := a
  obtain ⟨m', j'⟩ := a'
  obtain ⟨b, hb, hc⟩ := h
  obtain ⟨b', hb', hc'⟩ := h'
  have join : ∀ {p q : Fin l.length} {c c' : Bool} {u : ℝ}, p.1 < k.1 → k.1 ≤ q.1 →
      l[p.1].pair c = i → l[q.1].pair c' = i →
      (∀ x (hx : x < l.length) y, p.1 < x → x < k.1 → l[x].pair y ≠ i) →
      (∀ x (hx : x < l.length) y, k.1 ≤ x → x < q.1 → l[x].pair y ≠ i) →
      u ∈ laneTimes l ε (p, upperFace l[p.1].order c) →
      |(l.length : ℝ) * u - (k.1 + 1 / 2)| ≤ 1 / 10 → False := by
    intro p q c c' u hp hq hpi hqi h₀ h₁ hu hku
    have hn : IsNext l p q c c' := ⟨hp.trans_le hq, hqi.trans hpi.symm, fun x hx y hpx hxq => by
      rw [hpi]
      rcases lt_or_ge x k.1 with hxk | hxk
      · exact h₀ x hx y hpx hxk
      · exact h₁ x hx y hxk hxq⟩
    have hup := (mem_laneTimes_upper.1 hu).2
    rw [(hn.faceLevel_eq (valid_flip hr) ε).1, le_div_iff₀ (Nat.cast_pos.2 k.pos)] at hup
    have : (p.1 : ℝ) + 1 ≤ k.1 := by exact_mod_cast hp
    linarith [(abs_le.1 hku).1]
  rcases hc with ⟨e, hm, hkeep⟩ | ⟨e, hm, hkeep⟩ <;>
    rcases hc' with ⟨e', hm', hkeep'⟩ | ⟨e', hm', hkeep'⟩ <;>
    dsimp only at e e' hm hm' hkeep hkeep' hb hb' hs hs'
  · rcases lt_trichotomy m.1 m'.1 with hlt | heq | hlt
    · exact absurd hb (hkeep' m.1 m.isLt b hm hlt)
    · obtain rfl := Fin.ext heq
      rw [e, e', pair_inj (valid_flip hr) m (hb.trans hb'.symm)]
    · exact absurd hb' (hkeep m'.1 m'.isLt b' hm' hlt)
  · exact (join hm' hm hb' hb hkeep' hkeep (by rw [← e']; exact hs') hks').elim
  · exact (join hm hm' hb hb' hkeep hkeep' (by rw [← e]; exact hs) hks).elim
  · rcases lt_trichotomy m.1 m'.1 with hlt | heq | hlt
    · exact absurd hb' (hkeep m'.1 m'.isLt b' hlt hm')
    · obtain rfl := Fin.ext heq
      rw [e, e', pair_inj (valid_flip hr) m (hb.trans hb'.symm)]
    · exact absurd hb (hkeep' m.1 m.isLt b hlt hm)

/-- A level is outside the windows. -/
theorem faceLevel_not_window (hε : ε ≤ 1 / (4 * l.length))
    (a : Fin l.length × Fin 4) (k : Fin l.length) :
    1 / 10 < |(l.length : ℝ) * faceLevel l ε a - (k.1 + 1 / 2)| := by
  have hF : (0 : ℝ) < l.length := Nat.cast_pos.2 k.pos
  have hεF : ε * (4 * l.length) ≤ 1 := (le_div_iff₀ (by positivity)).1 hε
  have hk : (k.1 : ℝ) + 1 ≤ l.length := by exact_mod_cast k.isLt
  have hk0 : (0 : ℝ) ≤ k.1 := Nat.cast_nonneg _
  rw [lt_abs, faceLevel]
  rcases partner l a with - | a'
  · simp only [Option.elim]
    split
    · right; linarith
    · left; linarith
  · simp only [Option.elim]
    rw [mul_div_cancel₀ _ hF.ne']
    rcases lt_or_ge k.1 (min a.1.1 a'.1.1 + 1) with h | h
    · have : (k.1 : ℝ) + 1 ≤ ((min a.1.1 a'.1.1 : ℕ) : ℝ) + 1 := by exact_mod_cast h
      left; linarith
    · have : ((min a.1.1 a'.1.1 : ℕ) : ℝ) + 1 ≤ k.1 := by exact_mod_cast h
      right; linarith

end Faces

/-! ### Times and places on the screen -/

/-- Across, a point of the straight picture is seen by `across` of its place on the page. -/
theorem screen_across_sub (n : ℕ) (ε : ℝ) (z z' : ℂ) (t t' : ℝ) :
    (screen n ε (toSpace z t)).2.1 - (screen n ε (toSpace z' t')).2.1 =
      4 / 3 * straightScale n * (across z - across z') := by
  show 4 / 3 * ((Coordinates.slant (Coordinates.straightPos n z)).re - mid n) + 1 / 2 -
    (4 / 3 * ((Coordinates.slant (Coordinates.straightPos n z')).re - mid n) + 1 / 2) = _
  rw [Coordinates.slant_straightPos_re, Coordinates.slant_straightPos_re, across_eq_slant,
    across_eq_slant]
  ring

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {s : BookShears w} {slack : ℝ}

/-- A moved middle is seen over the mean of the ends of its legs. -/
theorem BookChoices.windowCentre_fst (C : BookChoices s slack) (k : Fin (bookFlips w).length)
    (ε : ℝ) : (windowCentre n ε (C.move k)).1 =
      (screen n ε (toSpace (windowMean w k) (C.move k).origin.2.2)).2.1 := by
  have hB := C.isWindowMove k
  rw [Coordinates.screen_eq_add n ε (C.move k).origin (toSpace (windowMean w k) _)]
  simp only [windowCentre, hB.shift_eq, windowShift, hB.origin_eq, windowMean]
  rfl

/-- **The band of a window is within its times.** -/
theorem BookChoices.band_time (C : BookChoices s slack) (k : Fin (bookFlips w).length) {ε : ℝ}
    (hε : 0 < 1 - 2 * ε) {z : ℝ} (hz : z ∈ windowBand n ε (C.move k) (C.edge k)) :
    |((bookFlips w).length : ℝ) * screenTime ε (axisPoint z) - (k.1 + 1 / 2)| ≤ 1 / 50 := by
  have hB := C.isWindowMove k
  have hF : (0 : ℝ) < (bookFlips w).length := Nat.cast_pos.2 k.pos
  have ht₀ : ((bookFlips w).length : ℝ) * (C.move k).origin.2.2 = k.1 + 1 / 2 := by
    rw [hB.origin_eq]
    simp only [toSpace, windowTime, Prod.snd_zero]
    field_simp
    ring
  have hKξ : ((bookFlips w).length : ℝ) * (C.edge k * C.range) ≤ 1 / 50 := by
    have h₁ : (2 * C.edge k + 8) * C.range <
        C.corner * (MoveBall.rate / (12 * (bookFlips w).length)) := C.flat k
    have h₂ := mul_le_mul_of_nonneg_right C.corner_le
      (show (0 : ℝ) ≤ MoveBall.rate / (12 * (bookFlips w).length) from
        div_nonneg (by norm_num [MoveBall.rate]) (by positivity))
    have h₃ : ((bookFlips w).length : ℝ) * (MoveBall.rate / (12 * (bookFlips w).length)) =
        MoveBall.rate / 12 := by
      field_simp
    have h₄ := mul_lt_mul_of_pos_left (h₁.trans_le h₂) hF
    have hr : MoveBall.rate / 12 ≤ 1 / 25 := by norm_num [MoveBall.rate]
    have hpos := mul_pos hF C.range_pos
    linarith
  have hstep : screenTime ε (axisPoint z) - (C.move k).origin.2.2 =
      -(1 - 2 * ε) * (z - (windowCentre n ε (C.move k)).2) := by
    simp only [screenTime, axisPoint, windowCentre]
    rw [mul_sub]
    show _ = -(1 - 2 * ε) * z - -(1 - 2 * ε) * ((1 - ε - _) / (1 - 2 * ε))
    rw [neg_mul (1 - 2 * ε) ((1 - ε - _) / _), mul_div_cancel₀ _ hε.ne']
    ring
  have hband : |z - (windowCentre n ε (C.move k)).2| ≤
      1 / (1 - 2 * ε) * (C.edge k * C.range) := by
    have h := hz
    simp only [windowBand, windowScale, mem_Icc] at h
    rw [abs_le]
    rw [show (C.move k).range = C.range from rfl] at h
    constructor <;> linarith [h.1, h.2]
  rw [← ht₀, ← mul_sub, hstep, abs_mul, abs_mul, abs_neg, abs_of_pos hF, abs_of_pos hε]
  refine le_trans (le_of_le_of_eq (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hband hε.le) hF.le) ?_) hKξ
  rw [← mul_assoc (1 - 2 * ε), mul_one_div, div_self hε.ne', one_mul]

namespace BookScene

variable {C : BookChoices s slack} (E : BookScene C) (k : Fin (bookFlips w).length)

/-- **A curve of another flip at the time of a window** is on the strand of a triangle that the
flip leaves alone, not moved. -/
theorem face_near_window {a : Fin (bookFlips w).length × Fin 4} (ha : a.1 ≠ k) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1)
    (hnear : |((bookFlips w).length : ℝ) * screenTime E.margin (E.curve (.inl a) u) -
      (k.1 + 1 / 2)| ≤ 1 / 10) :
    legCut (C.depth a.1) < u ∧
      ∃ i, IsBystander w k (.inl i) ∧ IsFaceOf (bookFlips w) k.1 i a ∧
        screenTime E.margin (E.curve (.inl a) u) ∈ laneTimes (bookFlips w) E.margin a ∧
        windowPlace w k (.inl i) =
          centroid (centres (bookWord w) ((bookSchedule w).depth (k.1 + 1)))
            ((bookFlips w)[a.1.1].vertex ∘ a.2.succAbove, true) ∧
        E.curve (.inl a) u = C.correct E.margin E.seamTime E.seamRoom E.saturation
          (screen n E.margin (toSpace (windowPlace w k (.inl i))
            (screenTime E.margin (E.curve (.inl a) u)))) := by
  have h := E.isShownBook
  set hr := bookSchedule w
  set q := legCurve (centres (bookWord w) ∘ hr.time) (bookFlips w) C.straighten C.depth E.margin
    a u with hqdef
  have htime : screenTime E.margin (E.curve (.inl a) u) = (E.moves q).2.2 :=
    h.screenTime_shown _
  rw [htime] at hnear ⊢
  rcases legCurve_cases hr C.straightening E.margin_le a hu with
    ⟨t', ht', e, -⟩ | ⟨hcut, t, ht, -, e⟩
  · obtain ⟨-, hw⟩ := spider_mem_window hr C.straightening a.1
      (MoveBall.leg_mem_solid a.2 (Ico_subset_Icc_self ht'))
    rw [← e] at hw
    refine absurd (Fin.ext ?_) ha
    rcases h.rest_or_window (legCurve_mem_straightSupport C.straightening E.margin_pos.le
      E.margin_le a hu) with hid | ⟨i, -, hi, hi'⟩
    · rw [show E.moves q = q from hid.self_of_nhds] at hnear
      exact window_unique (by norm_num) hnear hw
    · exact (window_unique (by norm_num) hi.le hw).trans
        (window_unique (by norm_num) hnear hi'.le)
  have hMt : (E.moves q).2.2 = t := by
    rw [hqdef, e]
    exact E.moved_lane_time ht
  rw [hMt] at hnear ⊢
  obtain ⟨i, hne, hface⟩ := exists_spectator_of_mem hr E.margin_pos.le ht hnear ha
  have hpl : windowPlace w k (.inl i) =
      centroid (centres (bookWord w) (hr.depth (k.1 + 1)))
        ((bookFlips w)[a.1.1].vertex ∘ a.2.succAbove, true) :=
    hface.centroid_eq hr k.isLt.le _
  have hq : q = toSpace (windowPlace w k (.inl i)) t := by
    rw [hqdef, e, hpl, centres_time_of_window hr k hnear]
  refine ⟨hcut, i, fun b e' => hne b (Sum.inl_injective e').symm, hface, ht, hpl, ?_⟩
  show C.correct _ _ _ _ (screen n E.margin (E.moves q)) = _
  have hM := (h.isClear_of_window k hne hnear).2.self_of_nhds
  rw [stagePlace_of_window k (.inl i) hnear] at hM
  rw [hq, show E.moves (toSpace (windowPlace w k (.inl i)) t) = _ from hM, id_eq]

/-- Near a window what is seen across does not depend on the time. -/
theorem correct_across {z : ℂ} {t : ℝ}
    (ht : |((bookFlips w).length : ℝ) * t - (k.1 + 1 / 2)| ≤ 1 / 10) :
    (C.correct E.margin E.seamTime E.seamRoom E.saturation
      (screen n E.margin (toSpace z t))).2.1 = (screen n E.margin (toSpace z 0)).2.1 := by
  refine (congrArg (fun x : ℝ × ℝ × ℝ => x.2.1) (Coordinates.flatScreen_of_still n E.margin
    _ _ _ _ _ _ _ _ _ _ E.seamRoom_pos E.seamTime_pos E.seamTime_le_quarter (Or.inl ?_))).trans rfl
  rw [Coordinates.screenTime_screen n E.one_sub_pos.ne']
  have hF : (0 : ℝ) < (bookFlips w).length := Nat.cast_pos.2 k.pos
  have hε := E.seamTime_le
  rw [le_div_iff₀ (by positivity)] at hε
  obtain ⟨h₀, h₁⟩ := abs_le.1 ht
  have hk : (k.1 : ℝ) + 1 ≤ (bookFlips w).length := by exact_mod_cast k.isLt
  show t ∈ _
  refine ⟨le_of_mul_le_mul_left ?_ hF, le_of_mul_le_mul_left ?_ hF⟩ <;>
    linarith [(Nat.cast_nonneg k.1 : (0 : ℝ) ≤ k.1)]

/-- **A curve of another flip passes the band of a window once**, with the sense of its face. -/
theorem face_passesBand {a : Fin (bookFlips w).length × Fin 4} (ha : a.1 ≠ k) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1)
    (hband : (E.curve (.inl a) u).2.2 ∈ windowBand n E.margin (C.move k) (C.edge k)) :
    PassesBand (E.curve (.inl a)) (windowBand n E.margin (C.move k) (C.edge k))
      (screen n E.margin (toSpace (centroid (centres (bookWord w)
        ((bookSchedule w).depth (k.1 + 1)))
        ((bookFlips w)[a.1.1].vertex ∘ a.2.succAbove, true)) 0)).2.1 := by
  set hr := bookSchedule w
  set σ := sense (bookFlips w)[a.1.1] a.2
  set L := faceLevel (bookFlips w) E.margin a
  set cut := legCut (C.depth a.1)
  set θ := branchTime (bookFlips w)[a.1.1] (C.straighten a.1) (bookFlips w).length a.1.1 a.2
    (C.depth a.1) L
  have hF : (0 : ℝ) < (bookFlips w).length := Nat.cast_pos.2 k.pos
  have hε := E.one_sub_pos
  have hW := E.isShownWindow a.1
  have hS := C.straightening a.1
  obtain ⟨hcut₀, hcut₁⟩ := hW.cut_mem
  have hgap := hW.gap a.2
  have hheight : ∀ x ∈ Icc cut 1,
      screenTime E.margin (E.curve (.inl a) x) = θ x := fun x hx => by
    have e := hW.lane_height a.2 x hx
    show 1 - E.margin - (1 - 2 * E.margin) * (E.curve (.inl a) x).2.2 = _
    rw [e, mul_div_cancel₀ _ hε.ne', sub_sub_cancel]
  have hnear : ∀ {x}, (E.curve (.inl a) x).2.2 ∈ windowBand n E.margin (C.move k) (C.edge k) →
      |((bookFlips w).length : ℝ) * screenTime E.margin (E.curve (.inl a) x) - (k.1 + 1 / 2)| ≤
        1 / 50 := fun hx => C.band_time k hε hx
  have hfacts : ∀ x ∈ Icc (0 : ℝ) 1,
      (E.curve (.inl a) x).2.2 ∈ windowBand n E.margin (C.move k) (C.edge k) →
      cut < x ∧ (E.curve (.inl a) x).2.1 = (screen n E.margin (toSpace (centroid
        (centres (bookWord w) (hr.depth (k.1 + 1)))
        ((bookFlips w)[a.1.1].vertex ∘ a.2.succAbove, true)) 0)).2.1 := fun x hx hxb => by
    have h10 := (hnear hxb).trans (show (1 : ℝ) / 50 ≤ 1 / 10 by norm_num)
    obtain ⟨hc, i, -, -, -, hpl, e⟩ := E.face_near_window k ha hx h10
    refine ⟨hc, ?_⟩
    rw [← hpl, e]
    exact E.correct_across k h10
  obtain ⟨hcu, -⟩ := hfacts u hu hband
  have hanti := strictAntiOn_branchTime hr C.straightening E.margin_le a
  have hσ : |σ| = 1 := abs_sense _ _
  have hθu := hheight u ⟨hcu.le, hu.2⟩
  -- the ends are outside the window
  have hend₁ : 1 / 10 < |((bookFlips w).length : ℝ) * θ 1 - (k.1 + 1 / 2)| := by
    rw [show θ 1 = L from branchTime_one hS.pos]
    exact faceLevel_not_window E.margin_le a k
  have hend₀ : 1 / 10 < |((bookFlips w).length : ℝ) * θ cut - (k.1 + 1 / 2)| := by
    by_contra hle
    rw [not_lt] at hle
    have hx : cut ∈ Icc (0 : ℝ) 1 := ⟨le_trans (by norm_num) hcut₀, hcut₁.le⟩
    rw [← hheight cut ⟨le_rfl, hcut₁.le⟩] at hle
    exact (E.face_near_window k ha hx hle).1.false
  -- every time of the band is between the ends
  have hbetween : ∀ z ∈ windowBand n E.margin (C.move k) (C.edge k),
      σ * θ 1 < σ * screenTime E.margin (axisPoint z) ∧
        σ * screenTime E.margin (axisPoint z) < σ * θ cut := fun z hz => by
    have hz' := C.band_time k hε hz
    have hu' := hnear hband
    rw [hθu] at hu'
    have h₁ : σ * θ 1 ≤ σ * θ u :=
      hanti.antitoneOn ⟨hcu.le, hu.2⟩ ⟨hcut₁.le, le_rfl⟩ hu.2
    have h₀ : σ * θ u ≤ σ * θ cut :=
      hanti.antitoneOn ⟨le_rfl, hcut₁.le⟩ ⟨hcu.le, hu.2⟩ hcu.le
    have key : ∀ {y : ℝ}, |y - (k.1 + 1 / 2)| ≤ 1 / 50 →
        |σ * y - σ * (k.1 + 1 / 2)| ≤ 1 / 50 := fun {y} hy => by
      rwa [← mul_sub, abs_mul, hσ, one_mul]
    have key' : ∀ {y : ℝ}, 1 / 10 < |y - (k.1 + 1 / 2)| →
        1 / 10 < |σ * y - σ * (k.1 + 1 / 2)| := fun {y} hy => by
      rwa [← mul_sub, abs_mul, hσ, one_mul]
    obtain ⟨z₀, z₁⟩ := abs_le.1 (key hz')
    obtain ⟨u₀, u₁⟩ := abs_le.1 (key hu')
    have h₁' := mul_le_mul_of_nonneg_left h₁ hF.le
    have h₀' := mul_le_mul_of_nonneg_left h₀ hF.le
    constructor <;> refine lt_of_mul_lt_mul_left ?_ hF.le
    · rcases lt_abs.1 (key' hend₁) with h | h <;> linarith
    · rcases lt_abs.1 (key' hend₀) with h | h <;> linarith
  refine ⟨cut, 1, le_trans (by norm_num) hcut₀, hcut₁, le_rfl,
    !isUpper ((bookFlips w)[a.1.1].order.symm a.2), fun x hx => ?_, fun z hz => ?_,
    fun x hx hxb => ⟨⟨(hfacts x hx hxb).1.le, hx.2⟩, (hfacts x hx hxb).2⟩⟩
  · have e : (fun y => (E.curve (.inl a) y).2.2) =ᶠ[𝓝 x] fun y =>
        (1 - E.margin - θ y) / (1 - 2 * E.margin) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact hW.lane_height a.2 y (Ioo_subset_Icc_self hy)
    rw [e.deriv_eq, deriv_div_const, deriv_const_sub, ← mul_div_assoc, mul_neg]
    exact div_pos (neg_pos.2 (deriv_branchTime_neg hS a.1.pos hgap (Ioo_subset_Icc_self hx))) hε
  · obtain ⟨b₁, b₀⟩ := hbetween z hz
    have e₁ := hW.lane_height a.2 1 ⟨hcut₁.le, le_rfl⟩
    have e₀ := hW.lane_height a.2 cut ⟨le_rfl, hcut₁.le⟩
    change (E.curve (.inl a) 1).2.2 = (1 - E.margin - θ 1) / (1 - 2 * E.margin) at e₁
    change (E.curve (.inl a) cut).2.2 = (1 - E.margin - θ cut) / (1 - 2 * E.margin) at e₀
    have hz' : z = (1 - E.margin - screenTime E.margin (axisPoint z)) / (1 - 2 * E.margin) := by
      simp only [screenTime, axisPoint, sub_sub_cancel, mul_div_cancel_left₀ _ hε.ne']
    have hσ' : σ = outward (!isUpper ((bookFlips w)[a.1.1].order.symm a.2)) := rfl
    cases hup : !isUpper ((bookFlips w)[a.1.1].order.symm a.2)
    · rw [hσ', hup] at b₁ b₀
      simp only [outward, Bool.false_eq_true, if_false, neg_one_mul, neg_lt_neg_iff]
        at b₁ b₀ ⊢
      rw [e₁, e₀, hz', div_lt_div_iff_of_pos_right hε, div_lt_div_iff_of_pos_right hε]
      constructor <;> linarith
    · rw [hσ', hup] at b₁ b₀
      simp only [outward, if_true, one_mul] at b₁ b₀ ⊢
      rw [e₁, e₀, hz', div_lt_div_iff_of_pos_right hε, div_lt_div_iff_of_pos_right hε]
      constructor <;> linarith

/-- **A slot passes the band of a window once**, upwards. -/
theorem slot_passesBand (x : Fin n) :
    PassesBand (E.curve (.inr x)) (windowBand n E.margin (C.move k) (C.edge k))
      (screen n E.margin (toSpace (windowPlace w k (.inr x)) 0)).2.1 := by
  have h := E.isShownBook
  have hε := E.one_sub_pos
  have hF : (0 : ℝ) < (bookFlips w).length := Nat.cast_pos.2 k.pos
  have hk : (k.1 : ℝ) + 1 ≤ (bookFlips w).length := by exact_mod_cast k.isLt
  have hk0 : (0 : ℝ) ≤ k.1 := Nat.cast_nonneg _
  have hεF : E.margin * (4 * (bookFlips w).length) ≤ 1 :=
    (le_div_iff₀ (by positivity)).1 E.margin_le
  have hz : ∀ z, (E.curve (.inr x) z).2.2 = z := fun z => by
    show (E.slot x z).2.2 = z
    rw [E.slot_eq_stagePath, h.stagePath_height]
  refine ⟨0, 1, le_rfl, one_pos, le_rfl, true, fun t _ => ?_, fun z hb => ?_, fun t ht hb =>
    ⟨ht, ?_⟩⟩
  · simp [hz, outward]
  · obtain ⟨b₀, b₁⟩ := abs_le.1 (C.band_time k hε hb)
    simp only [if_true, hz]
    simp only [screenTime, axisPoint] at b₀ b₁
    constructor <;>
      refine lt_of_mul_lt_mul_left ?_ (mul_pos hF hε).le <;> linarith
  · rw [hz] at hb
    have hb' := (C.band_time k hε hb).trans (show (1 : ℝ) / 50 ≤ 1 / 10 by norm_num)
    show (E.slot x t).2.1 = _
    rw [E.slot_eq_stagePath, stagePath,
      show stagePlace (bookSchedule w) 0 (.inr x) _ = windowPlace w k (.inr x) from
        stagePlace_of_window k (.inr x) hb']
    exact E.correct_across k hb'

/-- **In the room of a slack the other curves are beside a window**: each passes its band once, at
a place of its own, further from the middle than the legs. -/
theorem exists_besideWindow {δ : ℝ} (hslack : slack ≤ δ)
    (hroom : ∀ k x, IsBystander w k x →
      3 * δ < |across (windowPlace w k x) - across (windowMean w k)|) :
    ∃ place, IsBesideWindow n E.margin (C.move k) (C.edge k)
      (windowReach (bookFlips w)[k.1].order (C.move k) (C.edge k) C.inner) E.curve
      (fun j => .inl (k, j)) place := by
  have hε := E.one_sub_pos
  set point : (Fin (bookFlips w).length × Fin 4) ⊕ Fin n → ℂ :=
    Sum.elim (fun a => centroid (centres (bookWord w) ((bookSchedule w).depth (k.1 + 1)))
      ((bookFlips w)[a.1.1].vertex ∘ a.2.succAbove, true))
      (centres (bookWord w) ((bookSchedule w).depth (k.1 + 1))) with hpoint
  set leg' : Fin 4 → (Fin (bookFlips w).length × Fin 4) ⊕ Fin n := fun j => .inl (k, j)
  have key : ∀ p ∉ range leg', ∀ u ∈ Icc (0 : ℝ) 1,
      (E.curve p u).2.2 ∈ windowBand n E.margin (C.move k) (C.edge k) →
      ∃ x, IsBystander w k x ∧ windowPlace w k x = point p ∧
        PassesBand (E.curve p) (windowBand n E.margin (C.move k) (C.edge k))
          (screen n E.margin (toSpace (point p) 0)).2.1 ∧
        Sum.elim (fun a => ∃ i t, x = .inl i ∧ IsFaceOf (bookFlips w) k.1 i a ∧
          t ∈ laneTimes (bookFlips w) E.margin a ∧
          |((bookFlips w).length : ℝ) * t - (k.1 + 1 / 2)| ≤ 1 / 10)
          (fun y => x = .inr y) p := by
    rintro (⟨m, j⟩ | y) hp u hu hb
    · have hm : m ≠ k := fun e => hp ⟨j, by rw [e]⟩
      have h10 := (C.band_time k hε hb).trans (show (1 : ℝ) / 50 ≤ 1 / 10 by norm_num)
      obtain ⟨-, i, hi, hface, hlane, hpl, -⟩ := E.face_near_window k (a := (m, j)) hm hu h10
      exact ⟨.inl i, hi, hpl, E.face_passesBand k (a := (m, j)) hm hu hb, i, _, rfl, hface, hlane,
        h10⟩
    · exact ⟨.inr y, fun _ => Sum.inr_ne_inl, rfl, E.slot_passesBand k y, rfl⟩
  refine ⟨fun p => (screen n E.margin (toSpace (point p) 0)).2.1,
    { contDiff := ?_, passes := ?_, apart := ?_ }⟩
  · rintro (a | x)
    · exact E.contDiff_map.comp (E.isShownBook.contDiff_legCurve a)
    · exact contDiff_seamSlot (hr := bookSchedule w) C.duration_pos C.duration_lt x
  · intro p hp u hu hb
    obtain ⟨x, hx, hpl, hpass, -⟩ := key p hp u hu hb
    refine ⟨hpass, ?_⟩
    rw [C.windowCentre_fst k, screen_across_sub, abs_mul,
      show (windowScale n E.margin).1 = 4 / 3 * straightScale n from rfl, ← hpl,
      abs_of_pos (mul_pos (show (0 : ℝ) < 4 / 3 by norm_num) (Coordinates.straightScale_pos n))]
    refine mul_lt_mul_of_pos_left ?_
      (mul_pos (show (0 : ℝ) < 4 / 3 by norm_num) (Coordinates.straightScale_pos n))
    linarith [C.windowReach_lt k, hroom k x hx, C.inner_lt_slack, C.inner_pos]
  · intro p hp p' hp' u hu u' hu' hb hb' e
    obtain ⟨x, hx, hpl, -, hs⟩ := key p hp u hu hb
    obtain ⟨x', hx', hpl', -, hs'⟩ := key p' hp' u' hu' hb'
    have hacross : across (point p) = across (point p') := by
      have := screen_across_sub n E.margin (point p) (point p') 0 0
      rw [sub_eq_zero.2 e] at this
      exact sub_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left
        (mul_pos (show (0 : ℝ) < 4 / 3 by norm_num) (Coordinates.straightScale_pos n)).ne')
    obtain rfl := (across_bystander hx).2 x' hx' (by rw [hpl, hpl', hacross])
    rcases p with a | y <;> rcases p' with a' | y'
    · obtain ⟨i, t, rfl, hf, ht, hn⟩ := hs
      obtain ⟨i', t', e', hf', ht', hn'⟩ := hs'
      obtain rfl := Sum.inl_injective e'
      rw [hf.eq_of_window (bookSchedule w) hf' ht ht' hn hn']
    · obtain ⟨i, t, rfl, -⟩ := hs
      exact absurd hs' Sum.inl_ne_inr
    · obtain ⟨i', t', rfl, -⟩ := hs'
      exact absurd hs Sum.inl_ne_inr
    · rw [hs] at hs'
      rw [Sum.inr_injective hs']

end BookScene

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
