/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.WindowLegs
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Fibres
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.BendRows

/-!
# The legs of a window beside the bend

Outside the band of the shears a moved leg of a window keeps over the page to its segment from
the middle to the end of the leg, translated by the profile of the bend times the shift of the
middle.  Its share of the segment is that of the height, except next to the end, where the
straightening changes it a little; there both are nearly one.  The lanes at the ends of the legs
are not moved.  So these are paths of a band beside a bend.

## Main definitions

* `Cell.windowShare`: the share of the half window at a time.

## Main results

* `Cell.exists_straighten_end`: the straightened end of a leg is in the plane of leg and slope.
* `Cell.apply_one_toSpace`: the move where the shears are the identity.
* `Cell.exists_bendPath_leg`, `Cell.apply_one_lane`: the legs and their lanes.
-/

open Set Function RibbonGraphB
open RibbonGraphB.ScreenShear (staged stage)
open DefectTQFT.SurgeryHQFT.BendTransfer (bendPath)
open DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (Ordered Flip Schedule)

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

open DualModel (bary leg isUpper)
open MoveBall (squeezeTo rateTo radiusSq squeezeOuterSq solid slide rise)
open Coordinates (screenFrame screenUnframe)

/-! ### The share of the half window -/

/-- **The share of the half window at a time**: its distance from the middle of the flip `k` in
units of the end of the bend, at most one. -/
def windowShare (F k : ℕ) (t : ℝ) : ℝ :=
  min 1 (12 / MoveBall.rate * |(F : ℝ) * t - (k + 1 / 2)|)

theorem windowShare_windowTime {F : ℕ} (hF : 0 < F) (k : ℕ) (v : ℝ × ℝ × ℝ) :
    windowShare F k (windowTime F k v) = min 1 |3 * v.2.2| := by
  rw [windowShare, windowTime, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hF.ne'), add_sub_cancel_left,
    ← abs_of_pos (show (0 : ℝ) < 12 / MoveBall.rate by norm_num [MoveBall.rate]), ← abs_mul]
  congr 2
  norm_num [MoveBall.rate]
  ring

theorem bendProfile_eq_min {κ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1 / 6) (s : ℝ) :
    Real.bendProfile κ s = Real.bendProfile κ (min 1 |s|) := by
  rcases le_total |s| 1 with h | h
  · rw [min_eq_right h, Real.bendProfile.abs]
  · rw [min_eq_left h, Real.bendProfile.of_one_le hκ hκ' h,
      Real.bendProfile.of_one_le hκ hκ' (le_abs_self 1)]

/-! ### The straightened end of a leg -/

variable {r : Ratios} {S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {η : ℝ}

/-- The vertical coordinate of a slide is at least a sixth. -/
theorem sixth_le_abs_slide (r : Ratios) (i : Fin 4) : 1 / 6 ≤ |(slide (slope r) i).2.2| := by
  have h₀ := r.pos i
  have h₁ : r.coeff i ≤ 1 := by
    have := r.sum₀
    have := r.sum₁
    fin_cases i <;> simp at * <;> linarith [r.pos 0, r.pos 1, r.pos 2, r.pos 3]
  have h₂ : 1 / 2 ≤ 1 / (2 * r.coeff i) := one_div_le_one_div_of_le (by positivity) (by linarith)
  rw [slide, Prod.snd_add, Prod.snd_add, rise_slope, DualModel.leg_snd_snd, DualModel.height,
    le_abs]
  cases isUpper i <;> simp [outward] at h₂ ⊢
  · left; linarith
  · right; linarith

/-- **The straightened end of a leg** is in the plane of the leg and the slope: along the leg its
share grows, and it differs from that of the leg by at most six times the distance of the
straightening from the identity. -/
theorem exists_straighten_end (hS : ContDiff ℝ (⊤ : ℕ∞) S)
    (hbd : ∀ w ∈ solid, ∀ i, bary w i = 0 → S w = w) (hnear : ∀ w ∈ solid, ‖S w - w‖ ≤ η)
    (i : Fin 4) (hslope : ∀ σ ∈ Icc (4 / 5 : ℝ) 1, ∃ a ∈ Icc (-η) 1,
      fderiv ℝ S (σ • leg i 1) (leg i 1) =
        (1 - a) • leg i 1 - (a * rise (slope r) i) • ((slope r).1, (slope r).2, (1 : ℝ)))
    {s : ℝ} (hs : s ∈ Icc (4 / 5 : ℝ) 1) :
    ∃ A ρ : ℝ, A ≤ 1 ∧ |A - s| ≤ 6 * η ∧
      S (s • leg i 1) = A • leg i 1 + ρ • ((slope r).1, (slope r).2, (1 : ℝ)) := by
  set u := leg i 1 with hu
  set d := slide (slope r) i with hd
  have hz := sixth_le_abs_slide r i
  rw [← hd] at hz
  have hz0 : d.2.2 ≠ 0 := fun h => by rw [h, abs_zero] at hz; norm_num at hz
  set g : ℝ → ℝ × ℝ × ℝ := fun x => S (x • u) - x • u
  set G : ℝ → ℝ := fun x => (g x).2.2 / d.2.2
  have hS' : Differentiable ℝ S := hS.differentiable (by simp)
  have key : ∀ x ∈ Icc (4 / 5 : ℝ) 1, ∃ a ≤ (1 : ℝ),
      HasDerivAt g ((-a) • d) x ∧ HasDerivAt G (-a) x := fun x hx => by
    obtain ⟨a, ⟨-, ha⟩, e⟩ := hslope x hx
    have hg : HasDerivAt g ((-a) • d) x := by
      have hl : HasDerivAt (fun y : ℝ => y • u) u x := by
        simpa using (hasDerivAt_id x).smul_const u
      refine (((hS' _).hasFDerivAt.comp_hasDerivAt x hl).sub hl).congr_deriv ?_
      rw [e, hd, slide, ← hu]
      module
    refine ⟨a, ha, hg, ?_⟩
    have := ((hasFDerivAt_snd.comp_hasDerivAt x
      (hasFDerivAt_snd.comp_hasDerivAt x hg)).div_const d.2.2)
    refine this.congr_deriv ?_
    simp [hz0, neg_div]
  have hu1 : S u = u := hbd u (MoveBall.leg_mem_solid i ⟨zero_le_one, le_rfl⟩) i (by
    rw [hu, TetraSystem.bary_leg_one, Fin.insertNth_apply_same])
  have h1 : g 1 = 0 ∧ G 1 = 0 := by simp [g, G, hu1]
  have hfun : g s = G s • d := by
    have h := constant_of_has_deriv_right_zero (f := fun x => g x - G x • d) (a := 4 / 5) (b := 1)
      (fun x hx => by
        obtain ⟨a, -, e₁, e₂⟩ := key x hx
        exact (e₁.sub (e₂.smul_const d)).continuousAt.continuousWithinAt)
      (fun x hx => by
        obtain ⟨a, -, e₁, e₂⟩ := key x (Ico_subset_Icc_self hx)
        exact ((e₁.sub (e₂.smul_const d)).congr_deriv (sub_self _)).hasDerivWithinAt)
    have a := h s hs
    have b := h 1 (right_mem_Icc.2 (by norm_num))
    rw [← b, h1.1, h1.2] at a
    simpa [sub_eq_zero] using a
  have hmono : MonotoneOn (fun x => x + G x) (Icc (4 / 5) 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (fun x hx => ?_)
      (f' := fun x => deriv (fun y => y + G y) x) (fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨a, -, -, e⟩ := key x hx
      exact ((hasDerivAt_id x).add e).continuousAt.continuousWithinAt
    · obtain ⟨a, -, -, e⟩ := key x (interior_subset hx)
      exact ((hasDerivAt_id x).add e).differentiableAt.hasDerivAt.hasDerivWithinAt
    · obtain ⟨a, ha, -, e⟩ := key x (interior_subset hx)
      rw [show deriv (fun y => y + G y) x = 1 + -a from ((hasDerivAt_id x).add e).deriv]
      linarith
  refine ⟨s + G s, G s * rise (slope r) i, ?_, ?_, ?_⟩
  · have := hmono hs (right_mem_Icc.2 (by norm_num)) hs.2
    simpa [h1.2] using this
  · have hn := hnear _ (MoveBall.smul_leg_one_mem i ⟨by linarith [hs.1], hs.2⟩)
    rw [← hu] at hn
    change ‖g s‖ ≤ η at hn
    have := ((norm_snd_le _).trans (norm_snd_le _)).trans hn
    rw [hfun, Prod.smul_snd, Prod.smul_snd, smul_eq_mul, norm_mul, Real.norm_eq_abs,
      Real.norm_eq_abs] at this
    rw [add_sub_cancel_left]
    nlinarith [abs_nonneg (G s)]
  · rw [sub_eq_iff_eq_add.1 hfun, hd, slide, ← hu]
    module

/-! ### The move beyond the shears -/

variable {n N : ℕ} {W : List (Fin (n - 1) × Bool)} {T : Fin N → Ordered (Vertex n)}
  {l : List (Flip (Vertex n) N)} {hr : Schedule W T l} {k : Fin l.length} {μ : Fin 4 → ℝ}
  {B : Coordinates.SpiderMove} (hB : IsWindowMove hr k μ B)

/-- A point on the segment from the middle to the end of a leg, moved along the fibres. -/
theorem place_ray (j : Fin 4) (A ρ : ℝ) :
    place (quadCorner hr k) (A • leg (l[k.1].order.symm j) 1 +
        ρ • ((slope (hr.ratios k)).1, (slope (hr.ratios k)).2, (1 : ℝ))) =
      place (quadCorner hr k) 0 +
        A • (legEnd hr k j - place (quadCorner hr k) 0) := by
  rw [place_add_smul_slope (isCut_quadCorner hr k), ← zero_add (A • _), place_add_smul,
    legEnd, slot_leg_one, place_eq_add _ (leg _ _), add_sub_cancel_left]

include hB

/-- The height of a moved point is that of the sheared point. -/
theorem apply_one_height (w : ℝ × ℝ × ℝ) :
    (B.apply 1 (toSpace (place (quadCorner hr k) w) (windowTime l.length k w))).2.2 =
      windowTime l.length k 0 -
        (staged B.forms B.ratio B.range 1 (B.frame (squeezeTo B.factor 1 w))).2.2 := by
  rw [Coordinates.SpiderMove.apply, hB.frame_apply, Coordinates.SpiderMove.inFrame,
    B.frame.symm_apply_apply, screenUnframe, hB.origin_eq]
  simp [Coordinates.SpiderMove.bend, Coordinates.SpiderMove.shiftVec, toSpace]

/-- **Where the shears are the identity** the move translates the squeezed point over the page by
the profile of the bend times the shift of the middle. -/
theorem apply_one_toSpace {w v : ℝ × ℝ × ℝ} (hv : squeezeTo B.factor 1 w = v)
    (hst : staged B.forms B.ratio B.range 1 (B.frame v) = B.frame v) :
    B.apply 1 (toSpace (place (quadCorner hr k) w) (windowTime l.length k w)) =
      toSpace (place (quadCorner hr k) v +
        Real.bendProfile B.corner (windowShare l.length k (windowTime l.length k v)) •
          ((∑ j, μ j • legEnd hr k j) - place (quadCorner hr k) 0))
        (windowTime l.length k v) := by
  have hF : (0 : ℝ) < l.length := Nat.cast_pos.2 k.pos
  rw [Coordinates.SpiderMove.apply, hB.frame_apply, Coordinates.SpiderMove.inFrame,
    B.frame.symm_apply_apply, hv, hst, Coordinates.SpiderMove.bend, one_mul,
    windowShare_windowTime k.pos, ← bendProfile_eq_min hB.corner_pos hB.corner_le,
    show (B.frame v).2.2 / B.height = -(3 * v.2.2) by
      rw [frame_snd_snd hB, hB.height_eq]
      norm_num [MoveBall.rate]
      field_simp
      ring,
    Real.bendProfile.neg, ← hB.frame_apply, Coordinates.SpiderMove.shiftVec, hB.shift_eq,
    hB.origin_eq, windowShift]
  generalize Real.bendProfile B.corner (3 * v.2.2) = q
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [screenFrame, screenUnframe, toSpace] <;> ring

/-- The shears are the identity at a point far from the middle in depth. -/
theorem staged_eq_self {x : ℝ × ℝ × ℝ} (h : 2 * B.range ≤ |x.1|) :
    staged B.forms B.ratio B.range 1 x = x :=
  ScreenShear.staged_of_reach (zero_lt_one.trans_le hB.one_le_ratio) hB.range_pos (fun _ _ =>
    (mul_le_mul_of_nonneg_left (div_le_self hB.range_pos.le (one_le_pow₀ hB.one_le_ratio))
      zero_le_two).trans h) 1

variable (hS : ContDiff ℝ (⊤ : ℕ∞) S) (hbd : ∀ w ∈ solid, ∀ i, bary w i = 0 → S w = w)
  (hnear : ∀ w ∈ solid, ‖S w - w‖ ≤ η) (hid : ∀ w, (∀ i, η ≤ bary w i) → S w = w)
  (hη : η ≤ 1 / 400)

include hS hbd hnear hid hη in

/-- **A moved leg outside the band of the shears** is on the path of the bend, with the share
of its height except within `10 η` of the end. -/
theorem exists_bendPath_leg (j : Fin 4)
    (hslope : ∀ σ ∈ Icc (4 / 5 : ℝ) 1, ∃ a ∈ Icc (-η) 1,
      fderiv ℝ S (σ • leg (l[k.1].order.symm j) 1) (leg (l[k.1].order.symm j) 1) =
        (1 - a) • leg (l[k.1].order.symm j) 1 -
          (a * rise (slope (hr.ratios k)) (l[k.1].order.symm j)) •
            ((slope (hr.ratios k)).1, (slope (hr.ratios k)).2, (1 : ℝ)))
    (hfar : ∀ v, ‖v - leg (l[k.1].order.symm j) 1‖ ≤ 3 * η → 2 * B.range < |(B.frame v).1|)
    {margin low high : ℝ} {turn : ℕ → ℝ}
    (hpass : ScreenShear.IsPass B.forms B.ratio B.range (B.frame (leg (l[k.1].order.symm j) 1))
      margin low high turn)
    {t : ℝ} (ht : t ∈ Icc (12 / 17 : ℝ) 1) {p : ℝ × ℝ × ℝ}
    (hp : p = spider (centres W (hr.depth (k.1 + 1))) l[k.1] S l.length k (leg j t))
    (hout : high * B.range ≤ |(B.apply 1 p).2.2 - windowTime l.length k 0|) :
    ∃ τ ∈ Ioc (0 : ℝ) 1,
      (τ = windowShare l.length k (B.apply 1 p).2.2 ∨
        1 - 10 * η ≤ τ ∧ 1 - 10 * η ≤ windowShare l.length k (B.apply 1 p).2.2) ∧
      |Real.bendProfile B.corner (windowShare l.length k (B.apply 1 p).2.2) - (1 - τ)| ≤
        4 * B.corner + 10 * η ∧
      B.apply 1 p = toSpace (bendPath (place (quadCorner hr k) 0) (∑ i, μ i • legEnd hr k i)
          (legEnd hr k j) τ
          (Real.bendProfile B.corner (windowShare l.length k (B.apply 1 p).2.2)))
        (B.apply 1 p).2.2 := by
  set i := l[k.1].order.symm j with hi
  set u := leg i 1 with hu
  have hη0 : 0 ≤ η :=
    (norm_nonneg _).trans (hnear u (MoveBall.leg_mem_solid i ⟨zero_le_one, le_rfl⟩))
  have huz : |3 * u.2.2| = 1 := by
    rw [hu, DualModel.leg_snd_snd, abs_mul, DualModel.abs_height zero_le_one]
    norm_num
  have hs := legShare_mem (t := t) ⟨le_trans (by norm_num) ht.1, ht.2⟩
  have hs0 : 3 / 4 ≤ legShare t := by simp only [legShare]; linarith [ht.1]
  set w := S (slot l[k.1].order (leg j t)) with hw
  have hp' : p = toSpace (place (quadCorner hr k) w) (windowTime l.length k w) := hp
  -- it suffices to find the share and the point that the squeeze gives
  suffices h : ∃ A ρ : ℝ, A ∈ Ioc (0 : ℝ) 1 ∧
      squeezeTo B.factor 1 w =
        A • u + ρ • ((slope (hr.ratios k)).1, (slope (hr.ratios k)).2, (1 : ℝ)) ∧
      staged B.forms B.ratio B.range 1 (B.frame (squeezeTo B.factor 1 w)) =
        B.frame (squeezeTo B.factor 1 w) ∧
      (A = min 1 |3 * (squeezeTo B.factor 1 w).2.2| ∨
        1 - 10 * η ≤ A ∧ 1 - 9 * η ≤ min 1 |3 * (squeezeTo B.factor 1 w).2.2|) by
    obtain ⟨A, ρ, hA, hv, hst, hcase⟩ := h
    have e := apply_one_toSpace hB rfl hst
    rw [← hp'] at e
    have htime := congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) e
    simp only [toSpace] at htime
    rw [htime, windowShare_windowTime k.pos, e, windowShare_windowTime k.pos]
    set σ := min 1 |3 * (squeezeTo B.factor 1 w).2.2|
    have hσ : σ ∈ Icc (0 : ℝ) 1 := ⟨le_min zero_le_one (abs_nonneg _), min_le_left _ _⟩
    refine ⟨A, hA, hcase.imp_right fun h => ⟨h.1, by linarith [h.2]⟩, ?_, ?_⟩
    · have hb := Real.bendProfile.abs_sub_le hB.corner_pos hB.corner_le σ
      rw [abs_of_nonneg hσ.1, max_eq_right (by linarith [hσ.2]), abs_le] at hb
      rw [abs_le]
      rcases hcase with h | ⟨h₁, h₂⟩ <;>
        constructor <;> linarith [hA.2, hσ.2]
    · rw [hv, place_ray]
      rfl
  rcases le_or_gt (legShare t) (1 - 4 * η) with hc | hc
  · -- on the straight stretch
    have hwe : w = slot l[k.1].order (leg j t) := hid _ fun a => by
      rw [slot_leg _ j ht.1, MoveBall.bary_smul_leg_one]
      split <;> linarith
    set A := squeezedShare B.factor t with hA
    have hv : squeezeTo B.factor 1 w = A • u := by rw [hwe, squeezeTo_slot_leg _ j _ ht.1]
    have hA' : A ∈ Ioc (0 : ℝ) 1 := by
      obtain ⟨h₀, h₁⟩ := MoveBall.rateTo_mem hB.factor_mem ⟨zero_le_one, le_rfl⟩
        (legShare t ^ 2 * (2 / 9))
      rw [hA, squeezedShare]
      exact ⟨mul_pos (hB.factor_mem.1.trans_le h₀) (by linarith),
        mul_le_one₀ h₁ hs.1 hs.2⟩
    refine ⟨A, 0, hA', by rw [hv, zero_smul, add_zero], ?_, Or.inl ?_⟩
    · rw [hv, map_smul]
      rw [hp', apply_one_height hB, hv, map_smul, sub_sub_cancel_left, abs_neg] at hout
      have hline := hpass.row_top A hA'.1 hout
      refine hpass.line_top A hA'.1 (hout.trans_eq ?_)
      rw [← hline]
      rfl
    · rw [hv, Prod.smul_snd, Prod.smul_snd, smul_eq_mul, mul_left_comm, abs_mul, huz,
        abs_of_pos hA'.1, mul_one, min_eq_right hA'.2]
  · -- next to the end
    obtain ⟨hnr, hsq⟩ := straighten_leg_near_end l[k.1].order j hnear hη ht hc.le
    rw [← hw, ← hi, ← hu] at hnr
    rw [← hw] at hsq
    obtain ⟨A, ρ, hA1, hAs, e⟩ := exists_straighten_end hS hbd hnear i hslope
      (s := legShare t) ⟨by linarith, hs.2⟩
    rw [← slot_leg l[k.1].order j ht.1, ← hw] at e
    have hA2 := (abs_le.1 hAs).1
    refine ⟨A, ρ, ⟨by linarith, hA1⟩, ?_, ?_, Or.inr ⟨by linarith, le_min (by linarith) ?_⟩⟩
    · rw [MoveBall.squeezeTo_eq_self _ _ hsq.le, e]
    · rw [MoveBall.squeezeTo_eq_self _ _ hsq.le]
      exact staged_eq_self hB (hfar _ hnr).le
    · rw [MoveBall.squeezeTo_eq_self _ _ hsq.le]
      have h := ((norm_snd_le _).trans (norm_snd_le _)).trans hnr
      rw [Prod.snd_sub, Prod.snd_sub, Real.norm_eq_abs] at h
      have := abs_sub_abs_le_abs_sub (3 * u.2.2) (3 * w.2.2)
      rw [huz, ← mul_sub, abs_mul 3 (_ - _), abs_sub_comm,
        abs_of_pos (by norm_num : (0 : ℝ) < 3)] at this
      linarith

/-- **The lane at the end of a leg is not moved**: outside the squeeze, beyond all shears and
above the bend; its share is one. -/
theorem apply_one_lane (j : Fin 4)
    (hu : 2 * B.range < |(B.frame (leg (l[k.1].order.symm j) 1)).1|) {t : ℝ}
    (ht : MoveBall.rate / 12 ≤ outward (isUpper (l[k.1].order.symm j)) *
      ((l.length : ℝ) * t - (k.1 + 1 / 2))) :
    windowShare l.length k t = 1 ∧
      B.apply 1 (toSpace (legEnd hr k j) t) = toSpace (legEnd hr k j) t := by
  set i := l[k.1].order.symm j with hi
  set u := leg i 1 with hu'
  set e := slope (hr.ratios k)
  set z := 4 * ((l.length : ℝ) * t - (k.1 + 1 / 2)) / MoveBall.rate with hz
  set w := (1 : ℝ) • u + (z - u.2.2) • (e.1, e.2, (1 : ℝ)) with hw
  have hF : (0 : ℝ) < l.length := Nat.cast_pos.2 k.pos
  have hwz : w.2.2 = z := by simp [hw]
  have hside : 1 / 3 ≤ outward (isUpper i) * z := by
    rw [hz, ← mul_div_assoc, le_div_iff₀ (by norm_num [MoveBall.rate])]
    norm_num [MoveBall.rate] at ht ⊢
    linarith
  have htime : windowTime l.length k w = t := by
    rw [windowTime, hwz, hz, div_eq_iff hF.ne']
    norm_num [MoveBall.rate]
    ring
  have hplace : place (quadCorner hr k) w = legEnd hr k j := by
    rw [hw, place_ray, one_smul, add_sub_cancel]
  have hbary : bary w i ≤ 0 := by
    rw [hw, MoveBall.bary_add_smul, baryRate_slope, MoveBall.bary_smul_leg_one, if_pos rfl]
    have hpos := (hr.ratios k).pos i
    rw [hu', DualModel.leg_snd_snd, DualModel.height]
    cases h : isUpper i <;> simp [h, outward] at hside ⊢ <;> nlinarith
  have hsq : squeezeOuterSq ≤ radiusSq w := by
    simp only [squeezeOuterSq, MoveBall.outerRadiusSq, radiusSq]
    rw [← hwz] at hside
    generalize w = x at hbary hside
    clear_value i
    fin_cases i <;> simp [bary, DualModel.isUpper, outward] at hbary hside <;>
      nlinarith [sq_nonneg (x.1 - 1 / 3), sq_nonneg (x.1 + 1 / 3), sq_nonneg (x.2.1 - 1 / 3),
        sq_nonneg (x.2.1 + 1 / 3), sq_nonneg (x.2.2 - 1 / 3), sq_nonneg (x.2.2 + 1 / 3),
        sq_nonneg x.1, sq_nonneg x.2.1]
  have hshare : windowShare l.length k t = 1 := by
    rw [← htime, windowShare_windowTime k.pos, hwz, min_eq_left]
    cases h : isUpper i <;> simp [h, outward] at hside <;> rw [le_abs] <;>
      first
        | (left; linarith)
        | (right; linarith)
  have hdepth : (B.frame w).1 = (B.frame u).1 := by
    have hu0 : place (quadCorner hr k) u = legEnd hr k j := by rw [hu', legEnd, slot_leg_one]
    rw [← hB.frame_apply w, ← hB.frame_apply u, screenFrame, screenFrame, toSpace, toSpace,
      hplace, hu0]
  refine ⟨hshare, ?_⟩
  have h := apply_one_toSpace hB (MoveBall.squeezeTo_eq_self B.factor 1 hsq)
    (staged_eq_self hB (hdepth.symm ▸ hu.le))
  rw [htime, hplace, hshare, Real.bendProfile.of_one_le hB.corner_pos hB.corner_le
    (le_abs_self 1), zero_smul, add_zero] at h
  exact h

omit hB

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
