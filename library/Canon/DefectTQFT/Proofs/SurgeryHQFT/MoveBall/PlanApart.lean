/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.FiveSystem
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.LegEnds
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.Plans

/-!
# A leg is seen over a coupon of its side at its port alone

Of two positions on one side, where a leg of one passes the middle level of the other it stands
over the middle of its face, which is outside the coupon there.  Over its own coupon a leg is at
the height of the coupon only at its port or far outside, back from its turn.

## Main definitions

* `DefectTQFT.MoveBall.PatternPlan.IsClear`: the middles of faces clear of the other coupons.

## Main results

* `DefectTQFT.MoveBall.PatternPlan.eq_of_read_square_eq`: a leg seen at a point of a coupon.
* `DefectTQFT.MoveBall.isClear_oneFourPlan` and its fellows.
-/

open Set RibbonGraphB

noncomputable section

namespace DefectTQFT.MoveBall

open DualModel (bary vertex leg)

namespace PatternPlan

variable (plan : PatternPlan)

/-- **A plan keeps its coupons apart**: where the way of a leg from its middle level to the level
of its face passes the middle level of another position of its side, the middle of the face is
outside the coupon there. -/
structure IsClear : Prop where
  clear : ∀ l l' a, layerSide l = layerSide l' → l ≠ l' →
    0 < outward (DualModel.isUpper a) * (middleLevel l' - middleLevel l) →
    outward (DualModel.isUpper a) * (middleLevel l' - faceLevel l a) ≤ 1 / 1000 →
    ∀ i, 3 / 50 * |plan.faceOffset (plan.places l') i| <
      |planForm (plan.across l') (place l (leg a 1) - place l' 0)|

variable {plan} {k : Fin 5} {j : Fin 4}

variable (ht : plan.IsTurning)

/-- Two points seen at one place next to a middle level have one height and one offset. -/
theorem planForm_eq_of_read_eq {l : Fin 5} {x y : ℝ × ℝ × ℝ}
    (e : ((bands ht).shape.read x).2 = ((bands ht).shape.read y).2)
    (h : |y.2.2 - middleLevel l| ≤ 1 / 25) :
    x.2.2 = y.2.2 ∧ planForm (plan.across l) ((x.1, x.2.1) - place l 0) =
      planForm (plan.across l) ((y.1, y.2.1) - place l 0) := by
  obtain ⟨es, el⟩ := Prod.ext_iff.1 e
  have hz : x.2.2 = y.2.2 := (bands ht).shape.strictMono_level.injective el
  change (bands ht).shape.sidePlace x = (bands ht).shape.sidePlace y at es
  have hd : (bands ht).dirAt y.2.2 = plan.across l := by
    rw [(bands ht).dirAt_band (k := bandPos.symm l) (by rwa [bandHeight_symm])]
    simp [bands]
  refine ⟨hz, ?_⟩
  rw [Bands.sidePlace_shape, Bands.sidePlace_shape, hz] at es
  simp only [Bands.port, Bands.along, hd, planForm, Prod.fst_sub, Prod.snd_sub] at es ⊢
  linarith

variable {P : Finset (Fin 5)} (hP : ∀ m, plan.places m ∈ P ↔ layerSide m = false)
include hP

omit ht in
/-- Two cells of one side have their positions on one side. -/
theorem layerSide_eq_of_mem_sideSet {i : Bool} {k k' : Fin 5} (hk : k ∈ sideSet P i)
    (hk' : k' ∈ sideSet P i) :
    layerSide (plan.places.symm k) = layerSide (plan.places.symm k') := by
  have h₁ := hP (plan.places.symm k)
  have h₂ := hP (plan.places.symm k')
  rw [Equiv.apply_symm_apply] at h₁ h₂
  cases i <;> simp only [sideSet, cond_true, cond_false, Finset.mem_compl] at hk hk' <;>
    cases h : layerSide (plan.places.symm k) <;>
      cases h' : layerSide (plan.places.symm k') <;> simp_all

/-- **A leg is seen over a coupon of its side at its port alone.** -/
theorem eq_of_read_square_eq (hc : plan.IsCoreTilt) (hs : plan.IsSteep) (ho : plan.IsOrdered)
    (ha : plan.IsClear) {i : Bool} {k k' : Fin 5} (hk : k ∈ sideSet P i)
    (hk' : k' ∈ sideSet P i) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (e : ((bands ht).shape.read (plan.cellSpace k (leg j u))).2 =
      ((bands ht).shape.read (plan.cellSpace k' (DualModel.square q))).2) :
    k = k' ∧ u = 0 := by
  set w := DualModel.square q with hwdef
  obtain ⟨hw, hr, -⟩ := square_core hq
  rw [plan.cellSpace_core k' hc hs.slow hw hr] at e
  set r := plan.couponRate (plan.places.symm k') with hrdef
  have hwz : |w.2.2| ≤ 1 / 20 := by
    simp only [hwdef, DualModel.square]
    exact abs_le.2 ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
  have hr0 : 0 < |r| := by linarith [hs.fast (plan.places.symm k')]
  have hrw : |r * w.2.2 / 50| ≤ |r| / 1000 := by
    rw [abs_div, abs_mul, abs_of_pos (show (0 : ℝ) < 50 by norm_num)]
    linarith [mul_le_mul_of_nonneg_left hwz (abs_nonneg r)]
  obtain ⟨hz, hp⟩ := planForm_eq_of_read_eq ht (l := plan.places.symm k') e (by
    simp only [add_sub_cancel_left, hrdef] at hrw ⊢
    linarith [hs.slow (plan.places.symm k')])
  change plan.legZ k j u = _ at hz
  have hzm : |plan.legZ k j u - middleLevel (plan.places.symm k')| ≤ |r| / 1000 := by
    rwa [hz, add_sub_cancel_left]
  have hp' : planForm (plan.across (plan.places.symm k'))
      (((plan.cellSpace k (leg j u)).1, (plan.cellSpace k (leg j u)).2.1) -
        place (plan.places.symm k') 0) = plan.modelOffset k' w / 50 := by
    rw [hp]
    simp only [modelOffset, planForm, Prod.fst_sub, Prod.snd_sub]
    ring
  obtain ⟨a, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4))
    (fun a => |plan.faceOffset k' a|) Finset.univ_nonempty
  have hwide : |planForm (plan.across (plan.places.symm k'))
      (((plan.cellSpace k (leg j u)).1, (plan.cellSpace k (leg j u)).2.1) -
        place (plan.places.symm k') 0)| ≤ 3 / 50 * |plan.faceOffset k' a| := by
    rw [hp', abs_div, abs_of_pos (show (0 : ℝ) < 50 by norm_num)]
    have := abs_modelOffset_le (plan := plan) (k := k') hw fun b => hmax b (Finset.mem_univ b)
    linarith
  rcases eq_or_ne k k' with rfl | hne
  · refine ⟨rfl, ?_⟩
    rcases lt_or_ge u (15 / 17) with hlt | hge
    · rw [legZ_core hc hs.slow ⟨hu.1, hlt⟩, add_sub_cancel_left, abs_div, abs_mul,
        DualModel.abs_height hu.1, abs_of_pos (show (0 : ℝ) < 50 by norm_num)] at hzm
      have h17 : 1 / 20 + 17 / 60 * u ≤ 1 / 20 := le_of_mul_le_mul_left (by linarith) hr0
      linarith [hu.1]
    exfalso
    obtain ⟨z₀, z₁⟩ := abs_le.1 hzm
    have hco : |r * outward (DualModel.isUpper j) * plan.slotSign k j| = |r| := abs_coreSign
    by_cases hn : plan.IsTurned k j
    · rw [abs_of_neg (show _ < (0 : ℝ) from hn)] at hco
      rcases lt_or_ge (shareAt u) (3 / 4) with hsh | hsh
      · have h := core_height_lt hc hs hn (u := 0) ⟨le_rfl, by norm_num⟩ ⟨hge, hu.2⟩ hsh
        rw [legZ_core hc hs.slow ⟨le_rfl, by norm_num⟩, DualModel.height_add_two,
          DualModel.height] at h
        rcases (abs_eq zero_le_one).1 (plan.abs_slotSign k j) with he | he <;>
          rw [he] at h hco <;> nlinarith
      · have hu' : u ∈ Icc (4 / 5 : ℝ) 1 := ⟨by linarith, hu.2⟩
        rw [show planForm _ _ = plan.legOffset k j u from rfl, legOffset_ray hu'] at hwide
        have hout := ho.outside k j hn a
        have hT : 0 ≤ DualModel.side j * plan.faceOffset k j := by
          linarith [abs_nonneg (plan.faceOffset k a)]
        have hshare := hsh.trans (shareAt_le_rayShare (shareAt_pos_mem hu').2)
        have habs : |rayShare (shareAt u) * plan.faceOffset k j| =
            rayShare (shareAt u) * (DualModel.side j * plan.faceOffset k j) := by
          rw [← one_mul |_|, ← DualModel.abs_side j, ← abs_mul, abs_of_nonneg
            (by nlinarith [mul_nonneg (show 0 ≤ rayShare (shareAt u) by linarith) hT])]
          ring
        rw [habs] at hwide
        nlinarith [mul_le_mul_of_nonneg_right hshare hT]
    · rw [abs_of_nonneg (not_lt.1 hn)] at hco
      have h : plan.slotSign k j * plan.legZ k j (1 / 2) < plan.slotSign k j * plan.legZ k j u :=
        strictMonoOn_legZ hc hs hn ⟨by norm_num, by norm_num⟩ hu (by linarith)
      rw [legZ_core hc hs.slow ⟨by norm_num, by norm_num⟩, DualModel.height] at h
      rcases (abs_eq zero_le_one).1 (plan.abs_slotSign k j) with he | he <;>
        rw [he] at h hco <;> nlinarith
  -- a coupon of another position
  exfalso
  have hll : plan.places.symm k ≠ plan.places.symm k' := fun h =>
    hne (plan.places.symm.injective h)
  have hgap : ∀ l l' : Fin 5, l ≠ l' → 1 / 2 ≤ |middleLevel l - middleLevel l'| := by
    intro l l' h
    fin_cases l <;> fin_cases l' <;>
      first
        | exact absurd rfl h
        | norm_num [middleLevel]
  have hfar : 1 / 100 < |plan.legZ k j u - middleLevel (plan.places.symm k)| := by
    have h₁ := hgap _ _ hll
    have h₂ := abs_sub_le (middleLevel (plan.places.symm k)) (plan.legZ k j u)
      (middleLevel (plan.places.symm k'))
    rw [abs_sub_comm (middleLevel _) (plan.legZ k j u)] at h₂
    linarith [hs.slow (plan.places.symm k')]
  obtain ⟨h₀, h₁⟩ := slotSign_mul_legZ_mem (k := k) (j := j) hc hs.slow hu
  have hfar' : 1 / 100 < |plan.slotSign k j *
      (plan.legZ k j u - middleLevel (plan.places.symm k))| := by
    rw [abs_mul, plan.abs_slotSign k j, one_mul]
    exact hfar
  rw [lt_abs] at hfar'
  have h₂ : 1 / 100 < plan.slotSign k j *
      (plan.legZ k j u - middleLevel (plan.places.symm k)) :=
    hfar'.resolve_right fun h => by linarith
  have h₃ : plan.slotSign k j * plan.legZ k j u ≤ plan.slotSign k j *
      faceLevel (plan.places.symm k) (faceSlot plan.places k j) :=
    (le_max_iff.1 h₁).resolve_left fun h => by linarith
  have hclose : |plan.slotSign k j *
      (plan.legZ k j u - middleLevel (plan.places.symm k'))| ≤ 1 / 8000 := by
    rw [abs_mul, plan.abs_slotSign, one_mul]
    linarith [hs.slow (plan.places.symm k')]
  obtain ⟨c₀, c₁⟩ := abs_le.1 hclose
  have hclear := ha.clear (plan.places.symm k) (plan.places.symm k') (faceSlot plan.places k j)
    (layerSide_eq_of_mem_sideSet hP hk hk') hll
    (show 0 < plan.slotSign k j * _ by linarith) (show plan.slotSign k j * _ ≤ _ by linarith) a
  rw [Equiv.apply_symm_apply] at hclear
  rw [plan.cellSpace_leg_vertical k hc hs.slow j hu hfar, plan.add_faceShift] at hwide
  linarith

end PatternPlan

/-! ### The three plans -/

theorem isClear_oneFourPlan : oneFourPlan.IsClear := by
  refine ⟨fun l l' a hside hne h₀ h₁ i => lt_of_le_of_lt
    (show _ ≤ (48 / 100 : ℝ) from ?_) ?_⟩
  · rw [PatternPlan.faceOffset, hasSlots_oneFourPlan.faceShift_eq]
    have h : |planForm (oneFourPlan.across l') (shadowMiddle l' (oneFourSlots l' i) -
        quadMiddle l')| ≤ 8 := by
      rw [abs_le]
      fin_cases l' <;> fin_cases i <;>
        simp [oneFourPlan, oneFourSlots, shadowMiddle, quadMiddle, planForm] <;> norm_num
    simp only [oneFourPlan, Equiv.refl_apply, Equiv.refl_symm] at h ⊢
    linarith
  · rw [faceLevel_eq_table] at h₁
    rw [place_leg_one_eq, place_zero_eq, lt_abs]
    fin_cases l <;> fin_cases l' <;>
      first
        | exact absurd rfl hne
        | exact absurd hside (by decide)
        | (fin_cases a <;> revert h₀ h₁ <;>
            simp [oneFourPlan, shadowMiddle, shadowLevel, quadMiddle, middleLevel, planForm,
              DualModel.isUpper, outward] <;> norm_num)

theorem isClear_zeroOnePlan : zeroOnePlan.IsClear := by
  refine ⟨fun l l' a hside hne h₀ h₁ i => lt_of_le_of_lt
    (show _ ≤ (48 / 100 : ℝ) from ?_) ?_⟩
  · rw [PatternPlan.faceOffset, hasSlots_zeroOnePlan.faceShift_eq]
    refine le_trans (mul_le_mul_of_nonneg_left (abs_zeroOneFaceOffset_le _ i) (by norm_num)) ?_
    generalize zeroOnePlan.places l' = k
    fin_cases k <;> norm_num
  · rw [faceLevel_eq_table] at h₁
    rw [place_leg_one_eq, place_zero_eq, lt_abs]
    fin_cases l <;> fin_cases l' <;>
      first
        | exact absurd rfl hne
        | exact absurd hside (by decide)
        | (fin_cases a <;> revert h₀ h₁ <;>
            simp [zeroOnePlan, shadowMiddle, shadowLevel, quadMiddle, middleLevel, planForm,
              DualModel.isUpper, outward] <;> norm_num)

theorem isClear_threeFourPlan : threeFourPlan.IsClear := by
  refine ⟨fun l l' a hside hne h₀ h₁ i => lt_of_le_of_lt
    (show _ ≤ (48 / 100 : ℝ) from ?_) ?_⟩
  · rw [PatternPlan.faceOffset, hasSlots_threeFourPlan.faceShift_eq]
    linarith [abs_threeFourFaceOffset_le (threeFourPlan.places l') i]
  · rw [faceLevel_eq_table] at h₁
    rw [place_leg_one_eq, place_zero_eq, lt_abs]
    fin_cases l <;> fin_cases l' <;>
      first
        | exact absurd rfl hne
        | exact absurd hside (by decide)
        | (fin_cases a <;> revert h₀ h₁ <;>
            simp [threeFourPlan, shadowMiddle, shadowLevel, quadMiddle, middleLevel, planForm,
              DualModel.isUpper, outward] <;> norm_num)

end DefectTQFT.MoveBall

end
