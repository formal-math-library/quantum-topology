/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.TiltRows

/-!
# Which of two named branches is on the left

In the band of a coupon two branches of its cell are compared by their offsets, and a branch of
another cell is a vertical there; away from the bands of both cells two verticals are compared.
Below or beyond the share of a sample of a loop a branch is short of or beyond that part of the
offset of its face.

## Main results

* `DefectTQFT.MoveBall.PatternPlan.IsLeftOn.of_offset`,
  `DefectTQFT.MoveBall.PatternPlan.IsLeftOn.of_vertical_right`,
  `DefectTQFT.MoveBall.PatternPlan.IsLeftOn.of_verticals`: the three comparisons.
* `DefectTQFT.MoveBall.PatternPlan.isLeftOn_pair`, `DefectTQFT.MoveBall.PatternPlan.isLeftOn_self`:
  two legs in one direction and the two branches of a turned leg.
* `DefectTQFT.MoveBall.PatternPlan.offset_lt_first`,
  `DefectTQFT.MoveBall.PatternPlan.offset_lt_second`,
  `DefectTQFT.MoveBall.PatternPlan.lt_offset_first`: branches and shares.
-/

open Set RibbonGraphB
open DefectTQFT.MoveBall (Bands)

noncomputable section

namespace DefectTQFT.MoveBall.PatternPlan

open DualModel (leg)

variable {plan : PatternPlan} {ht : plan.IsTurning} {I : Set ℝ} {x y : Fin 5 × Fin 4 × Bool}

/-- The offset of a named point is the form of its place less the middle. -/
theorem planForm_keyPlane (x : Fin 5 × Fin 4 × Bool) (u : ℝ) :
    planForm (plan.across (plan.places.symm x.1))
      (plan.keyPlane x u - place (plan.places.symm x.1) 0) = plan.legOffset x.1 x.2.1 u :=
  (legOffset_eq u).symm

/-- A loop is the height away from the face. -/
theorem loopHeight_eq_neg_keyHeight (x : Fin 5 × Fin 4 × Bool) (u : ℝ) :
    plan.loopHeight x.1 x.2.1 u = -plan.keyHeight x (plan.legZ x.1 x.2.1 u) := by
  rw [loopHeight, keyHeight, neg_mul]

/-- **Two branches of one cell in its band** compare by their offsets. -/
theorem IsLeftOn.of_offset (hxy : x.1 = y.1)
    (hI : ∀ z ∈ I, |z - middleLevel (plan.places.symm x.1)| ≤ 1 / 25)
    (h : ∀ u ∈ plan.keyTimes x, ∀ u' ∈ plan.keyTimes y, plan.legZ x.1 x.2.1 u ∈ I →
      plan.legZ x.1 x.2.1 u = plan.legZ y.1 y.2.1 u' →
        plan.legOffset x.1 x.2.1 u < plan.legOffset y.1 y.2.1 u') :
    plan.IsLeftOn ht I x y := by
  intro u hu u' hu' hz he
  have := h u hu u' hu' hz he
  rw [← planForm_keyPlane, ← planForm_keyPlane, ← hxy] at this
  rw [along_sub, along_sub_band ht (hI _ hz), along_sub_band ht (hI _ hz)]
  linarith

/-- Two branches of one cell apart by a bound, the first strictly. -/
theorem IsLeftOn.of_lt_le (hxy : x.1 = y.1)
    (hI : ∀ z ∈ I, |z - middleLevel (plan.places.symm x.1)| ≤ 1 / 25) {T : ℝ}
    (hx : ∀ u ∈ plan.keyTimes x, plan.legZ x.1 x.2.1 u ∈ I → plan.legOffset x.1 x.2.1 u < T)
    (hy : ∀ u ∈ plan.keyTimes y, plan.legZ y.1 y.2.1 u ∈ I → T ≤ plan.legOffset y.1 y.2.1 u) :
    plan.IsLeftOn ht I x y :=
  .of_offset hxy hI fun u hu u' hu' hz he => (hx u hu hz).trans_le (hy u' hu' (he ▸ hz))

/-- Two branches of one cell apart by a bound, the second strictly. -/
theorem IsLeftOn.of_le_lt (hxy : x.1 = y.1)
    (hI : ∀ z ∈ I, |z - middleLevel (plan.places.symm x.1)| ≤ 1 / 25) {T : ℝ}
    (hx : ∀ u ∈ plan.keyTimes x, plan.legZ x.1 x.2.1 u ∈ I → plan.legOffset x.1 x.2.1 u ≤ T)
    (hy : ∀ u ∈ plan.keyTimes y, plan.legZ y.1 y.2.1 u ∈ I → T < plan.legOffset y.1 y.2.1 u) :
    plan.IsLeftOn ht I x y :=
  .of_offset hxy hI fun u hu u' hu' hz he => (hx u hu hz).trans_lt (hy u' hu' (he ▸ hz))

/-- **A branch in its band left of a vertical.** -/
theorem IsLeftOn.of_vertical_right (hc : plan.IsCoreTilt) (hs : plan.IsSlow)
    (hI : ∀ z ∈ I, |z - middleLevel (plan.places.symm x.1)| ≤ 1 / 25)
    (hfar : ∀ z ∈ I, 1 / 100 < |z - middleLevel (plan.places.symm y.1)|)
    (h : ∀ u ∈ plan.keyTimes x, plan.legZ x.1 x.2.1 u ∈ I → plan.legOffset x.1 x.2.1 u <
      planForm (plan.across (plan.places.symm x.1))
        (plan.faceSpot y.1 y.2.1 - place (plan.places.symm x.1) 0)) :
    plan.IsLeftOn ht I x y := by
  intro u hu u' hu' hz he
  have := h u hu hz
  rw [← planForm_keyPlane] at this
  have e : plan.keyPlane y u' = plan.faceSpot y.1 y.2.1 :=
    plane_eq_faceSpot hc hs hu'.1 (he ▸ hfar _ hz)
  rw [along_sub, along_sub_band ht (hI _ hz), along_sub_band ht (hI _ hz), e]
  linarith

/-- **A vertical left of a branch in its band.** -/
theorem IsLeftOn.of_vertical_left (hc : plan.IsCoreTilt) (hs : plan.IsSlow)
    (hI : ∀ z ∈ I, |z - middleLevel (plan.places.symm y.1)| ≤ 1 / 25)
    (hfar : ∀ z ∈ I, 1 / 100 < |z - middleLevel (plan.places.symm x.1)|)
    (h : ∀ u ∈ plan.keyTimes y, plan.legZ y.1 y.2.1 u ∈ I →
      planForm (plan.across (plan.places.symm y.1))
        (plan.faceSpot x.1 x.2.1 - place (plan.places.symm y.1) 0) <
          plan.legOffset y.1 y.2.1 u) :
    plan.IsLeftOn ht I x y := by
  intro u hu u' hu' hz he
  have := h u' hu' (he ▸ hz)
  rw [← planForm_keyPlane] at this
  have e : plan.keyPlane x u = plan.faceSpot x.1 x.2.1 :=
    plane_eq_faceSpot hc hs hu.1 (hfar _ hz)
  rw [along_sub, along_sub_band ht (hI _ hz), along_sub_band ht (hI _ hz), e]
  linarith

/-- **Two verticals.** -/
theorem IsLeftOn.of_verticals (hc : plan.IsCoreTilt) (hs : plan.IsSlow)
    (hx : ∀ z ∈ I, 1 / 100 < |z - middleLevel (plan.places.symm x.1)|)
    (hy : ∀ z ∈ I, 1 / 100 < |z - middleLevel (plan.places.symm y.1)|)
    (h : ∀ z ∈ I, (bands ht).along z (plan.faceSpot x.1 x.2.1 - plan.faceSpot y.1 y.2.1) < 0) :
    plan.IsLeftOn ht I x y := by
  intro u hu u' hu' hz he
  rw [show plan.keyPlane x u = plan.faceSpot x.1 x.2.1 from plane_eq_faceSpot hc hs hu.1 (hx _ hz),
    show plan.keyPlane y u' = plan.faceSpot y.1 y.2.1 from
      plane_eq_faceSpot hc hs hu'.1 (he ▸ hy _ hz)]
  exact h _ hz

/-- Branches that are left or right of each other are not seen at one place. -/
theorem IsLeftOn.along_ne (h : plan.IsLeftOn ht I x y ∨ plan.IsLeftOn ht I y x) {u u' : ℝ}
    (hu : u ∈ plan.keyTimes x) (hu' : u' ∈ plan.keyTimes y) (hz : plan.legZ x.1 x.2.1 u ∈ I)
    (he : plan.legZ x.1 x.2.1 u = plan.legZ y.1 y.2.1 u') :
    (bands ht).along (plan.legZ x.1 x.2.1 u) (plan.keyPlane x u - plan.keyPlane y u') ≠ 0 := by
  rcases h with h | h
  · exact (h u hu u' hu' hz he).ne
  · have := h u' hu' u hu (he ▸ hz) he.symm
    rw [← he] at this
    simp only [along_sub] at this ⊢
    linarith

variable {k : Fin 5} {j : Fin 4}

/-- **Two legs that leave in one direction.** -/
theorem isLeftOn_pair (hc : plan.IsCoreTilt) (hs : plan.IsSteep) (hord : plan.IsOrdered)
    (b b' : Bool) (hI : ∀ z ∈ I, |z - middleLevel (plan.places.symm k)| ≤ 1 / 25) :
    (DualModel.side j = 1 → plan.IsLeftOn ht I (k, j + 2, b) (k, j, b')) ∧
      (DualModel.side j = -1 → plan.IsLeftOn ht I (k, j, b) (k, j + 2, b')) := by
  refine ⟨fun hj => .of_offset rfl hI fun u hu u' hu' _ he => ?_,
    fun hj => .of_offset rfl hI fun u hu u' hu' _ he => ?_⟩
  · have := legOffset_lt hc hs hord hu.1 hu'.1 he
    rw [hj, one_mul] at this
    exact sub_pos.1 this
  · have := legOffset_lt hc hs hord hu'.1 hu.1 he.symm
    rw [hj] at this
    linarith

/-- **The two branches of a leg that turns**, short of the peak. -/
theorem isLeftOn_self (hc : plan.IsCoreTilt) (hs : plan.IsSteep) (hord : plan.IsOrdered)
    (hn : plan.IsTurned k j) {p : ℝ} (hp : p ≤ plan.loopHeight k j (plan.turnTime k j))
    (hI : ∀ z ∈ I, |z - middleLevel (plan.places.symm k)| ≤ 1 / 25 ∧
      -plan.keyHeight (k, j, true) z < p) :
    (DualModel.side j = 1 → plan.IsLeftOn ht I (k, j, true) (k, j, false)) ∧
      (DualModel.side j = -1 → plan.IsLeftOn ht I (k, j, false) (k, j, true)) := by
  have key : ∀ u ∈ plan.keyTimes (k, j, true), ∀ u' ∈ plan.keyTimes (k, j, false),
      plan.legZ k j u ∈ I → plan.legZ k j u = plan.legZ k j u' →
      0 < DualModel.side j * (plan.legOffset k j u' - plan.legOffset k j u) := by
    intro u hu u' hu' hz he
    refine legOffset_lt_self hc hs hord hn ⟨hu.1.1, hu.2⟩ ⟨hu'.2, hu'.1.2⟩ (fun e => ?_) he
    have hlow := (hI _ hz).2
    rw [← loopHeight_eq_neg_keyHeight (k, j, true) u] at hlow
    have hu2 : u ≤ plan.turnTime k j := hu.2
    have hu2' : plan.turnTime k j ≤ u' := hu'.2
    rw [le_antisymm hu2 (e ▸ hu2')] at hlow
    linarith
  refine ⟨fun hj => .of_offset rfl (fun z hz => (hI z hz).1) fun u hu u' hu' hz he => ?_,
    fun hj => .of_offset rfl (fun z hz => (hI z hz).1) fun u hu u' hu' hz he => ?_⟩
  · have := key u hu u' hu' hz he
    rw [hj, one_mul] at this
    exact sub_pos.1 this
  · have := key u' hu' u hu (he ▸ hz) he.symm
    rw [hj] at this
    linarith

/-- A branch after its turn, back within `1 / 500`, is over the middle of its face. -/
theorem keyPlane_second (hc : plan.IsCoreTilt) (hs : plan.IsSteep) (hn : plan.IsTurned k j)
    {u : ℝ} (hu : u ∈ plan.keyTimes (k, j, false))
    (h : -(1 / 500) ≤ plan.keyHeight (k, j, false) (plan.legZ k j u)) :
    plan.keyPlane (k, j, false) u = plan.faceSpot k j :=
  over_face_of_loopHeight_le hc hs hn ⟨hu.2, hu.1.2⟩
    (by rw [loopHeight_eq_neg_keyHeight (k, j, false)]; linarith)

/-- A branch after its turn, back within `1 / 500`, has the offset of its face. -/
theorem offset_second (hc : plan.IsCoreTilt) (hs : plan.IsSteep) (hn : plan.IsTurned k j)
    {u : ℝ} (hu : u ∈ plan.keyTimes (k, j, false))
    (h : -(1 / 500) ≤ plan.keyHeight (k, j, false) (plan.legZ k j u)) :
    plan.legOffset k j u = plan.faceOffset k j := by
  rw [← planForm_keyPlane (k, j, false), keyPlane_second hc hs hn hu h, faceSpot,
    add_sub_cancel_left]
  rfl

/-- **Short of a share before the turn.** -/
theorem offset_lt_first (hc : plan.IsCoreTilt) (hs : plan.IsSteep) (hn : plan.IsTurned k j)
    {M T c : ℝ} (hM : ∀ a, |plan.faceOffset k a| ≤ M) (hT : 3 / 50 * M < T)
    (hF : T = c * plan.faceOffset k j) (hm : c ∈ Icc (18 / 1000 : ℝ) (199 / 200))
    (hlt : c < 199 / 200) {u : ℝ} (hu : u ∈ plan.keyTimes (k, j, true))
    (h : -plan.keyHeight (k, j, true) (plan.legZ k j u) < plan.turnProfile k c) :
    plan.legOffset k j u < T := by
  obtain ⟨v, hv, e, hh⟩ := exists_sample hc hn hm
  refine offset_lt_of_lt_share hc hs.slow hM hT hF hlt hu.1.1 ?_ hv e
  refine lt_sample_of_loopHeight_lt hc hs hn ⟨hu.1.1, hu.2⟩ ?_ (by linarith [hv.1])
  rwa [loopHeight_eq_neg_keyHeight (k, j, true), hh]

/-- **Short of a share beyond the turn.** -/
theorem offset_lt_second (hc : plan.IsCoreTilt) (hs : plan.IsSteep) (hn : plan.IsTurned k j)
    {M T c c' : ℝ} (hM : ∀ a, |plan.faceOffset k a| ≤ M) (hT : 3 / 50 * M < T)
    (hF : T = c * plan.faceOffset k j) (hcc : c' ≤ c) (hc' : 18 / 1000 ≤ c')
    (hlt : c < 199 / 200) (hprof : plan.turnProfile k c < plan.turnProfile k c') {u : ℝ}
    (hu : u ∈ plan.keyTimes (k, j, false))
    (h : plan.turnProfile k c < -plan.keyHeight (k, j, false) (plan.legZ k j u)) :
    plan.legOffset k j u < T := by
  obtain ⟨v, hv, e, hh⟩ := exists_sample hc hn (c := c) ⟨hc'.trans hcc, hlt.le⟩
  refine offset_lt_of_lt_share hc hs.slow hM hT hF hlt hu.1.1 ?_ hv e
  have hvt := turn_lt_sample hc hs hn hcc hc' hlt.le hprof (u := v)
    ⟨by linarith [hv.1], hv.2⟩ e
  by_contra hle
  have := (strictAntiOn_loopHeight hc hs hn).antitoneOn ⟨hvt.le, hv.2⟩ ⟨hu.2, hu.1.2⟩
    (not_lt.1 hle)
  rw [hh, loopHeight_eq_neg_keyHeight (k, j, false)] at this
  linarith

/-- **Beyond a share before the turn.** -/
theorem lt_offset_first (hc : plan.IsCoreTilt) (hs : plan.IsSteep) (hn : plan.IsTurned k j)
    {T c c' : ℝ} (hT : 0 < T) (hF : T = c * plan.faceOffset k j) (hcc : c ≤ c')
    (hc₀ : 18 / 1000 ≤ c) (hc' : c' ≤ 199 / 200)
    (hprof : plan.turnProfile k c < plan.turnProfile k c') {u : ℝ}
    (hu : u ∈ plan.keyTimes (k, j, true))
    (h : plan.turnProfile k c < -plan.keyHeight (k, j, true) (plan.legZ k j u)) :
    T < plan.legOffset k j u := by
  obtain ⟨v, hv, e, hh⟩ := exists_sample hc hn (c := c) ⟨hc₀, hcc.trans hc'⟩
  have hvt := lt_turn_sample hc hs hn hcc ⟨hc₀.trans hcc, hc'⟩ hprof (u := v)
    ⟨by linarith [hv.1], hv.2⟩ e
  refine lt_offset_of_share_lt hT hF (by linarith) (by linarith [hv.1]) ?_ hu.1.2 e
  by_contra hle
  have := (strictMonoOn_loopHeight hc hs hn).monotoneOn ⟨hu.1.1, hu.2⟩
    ⟨by linarith [hv.1], hvt.le⟩ (not_lt.1 hle)
  rw [hh, loopHeight_eq_neg_keyHeight (k, j, true)] at this
  linarith

end DefectTQFT.MoveBall.PatternPlan

end
