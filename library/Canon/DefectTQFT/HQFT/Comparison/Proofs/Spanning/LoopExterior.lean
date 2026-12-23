/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.FatSweep
import Canon.Lemmas.FurtherProofs.Exterior.GraphBody
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Spanning.LoopHandlebody

/-!
# The exterior of the boxes of the loops is a closed collar

Read in space, the union of the closed boxes of the coupon and of the loops is a plane region
times the middle half of the height.  Every fibre of the sweep onto the circles and the segment
enters this region once and then stays in it, so the fibres cut at their entries sweep the plane
onto the region, and the handlebody less the interior of the boxes is the surface times a closed
interval.

## Main definitions

* `FieldTheoryResults.SurgeryHQFT.boxPlan`: the plane region under the boxes.
* `FieldTheoryResults.SurgeryHQFT.boxPlanInner`: its open part off the rims.

## Main results

* `FieldTheoryResults.SurgeryHQFT.exists_fatSweep_boxPlan`: the fibres onto the region.
* `FieldTheoryResults.SurgeryHQFT.mem_graphBody_modelLoops_iff`: the boxes, read in space.
* `FieldTheoryResults.SurgeryHQFT.exists_modelLoops_exterior`: the product structure of the exterior.
-/

open Set Function RibbonGraphB SkeinStructure.GraphBasis HQFTExterior
open scoped Topology unitInterval

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

variable {g : ℕ}

/-- The bands about the circles of the loops and the sector of the coupon, in the plane. -/
def boxPlan (g : ℕ) : Set (ℝ × ℝ) :=
  {q | (∃ i < g, |‖planeCoord q‖ - loopRadius i| ≤ 1 / 40) ∨
    (‖planeCoord q‖ ∈ Icc innerRadius (outerRadius g) ∧
      √2 / 2 * ‖planeCoord q‖ ≤ -(planeCoord q).re)}

/-- The bands and the sector without their rims. -/
def boxPlanInner (g : ℕ) : Set (ℝ × ℝ) :=
  {q | (∃ i < g, |‖planeCoord q‖ - loopRadius i| < 1 / 40) ∨
    (‖planeCoord q‖ ∈ Ioo innerRadius (outerRadius g) ∧
      √2 / 2 * ‖planeCoord q‖ < -(planeCoord q).re)}

/-- The open part is in the region. -/
theorem boxPlanInner_subset : boxPlanInner g ⊆ boxPlan g := by
  rintro q (⟨i, hi, h⟩ | ⟨h, h'⟩)
  · exact Or.inl ⟨i, hi, h.le⟩
  · exact Or.inr ⟨Ioo_subset_Icc_self h, h'.le⟩

/-- The region is closed. -/
theorem isClosed_boxPlan (g : ℕ) : IsClosed (boxPlan g) := by
  have hn : Continuous fun q : ℝ × ℝ => ‖planeCoord q‖ := continuous_planeCoord.norm
  have hre : Continuous fun q : ℝ × ℝ => -(planeCoord q).re :=
    (Complex.continuous_re.comp continuous_planeCoord).neg
  have : boxPlan g = (⋃ i : Fin g, {q | |‖planeCoord q‖ - loopRadius i| ≤ 1 / 40}) ∪
      ({q | ‖planeCoord q‖ ∈ Icc innerRadius (outerRadius g)} ∩
        {q | √2 / 2 * ‖planeCoord q‖ ≤ -(planeCoord q).re}) := by
    ext q
    simp [boxPlan, Fin.exists_iff]
  rw [this]
  exact (isClosed_iUnion_of_finite fun _ => isClosed_le (hn.sub continuous_const).abs
    continuous_const).union ((isClosed_Icc.preimage hn).inter
      (isClosed_le (continuous_const.mul hn) hre))

/-- The open part is open. -/
theorem isOpen_boxPlanInner (g : ℕ) : IsOpen (boxPlanInner g) := by
  have hn : Continuous fun q : ℝ × ℝ => ‖planeCoord q‖ := continuous_planeCoord.norm
  have hre : Continuous fun q : ℝ × ℝ => -(planeCoord q).re :=
    (Complex.continuous_re.comp continuous_planeCoord).neg
  have : boxPlanInner g = (⋃ i : Fin g, {q | |‖planeCoord q‖ - loopRadius i| < 1 / 40}) ∪
      ({q | ‖planeCoord q‖ ∈ Ioo innerRadius (outerRadius g)} ∩
        {q | √2 / 2 * ‖planeCoord q‖ < -(planeCoord q).re}) := by
    ext q
    simp [boxPlanInner, Fin.exists_iff]
  rw [this]
  exact (isOpen_iUnion fun _ => isOpen_lt (hn.sub continuous_const).abs
    continuous_const).union ((isOpen_Ioo.preimage hn).inter
      (isOpen_lt (continuous_const.mul hn) hre))

/-- The angles of the sector. -/
theorem sector_polar_iff {r φ : ℝ} (hr : 0 < r) (hφ : |φ| ≤ Real.pi) :
    (√2 / 2 * r ≤ -(r * Real.cos φ) ↔ 3 * Real.pi / 4 ≤ |φ|) ∧
      (√2 / 2 * r < -(r * Real.cos φ) ↔ 3 * Real.pi / 4 < |φ|) := by
  have hc : Real.cos (3 * Real.pi / 4) = -(√2 / 2) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_four]
  have hm : |φ| ∈ Icc 0 Real.pi := ⟨abs_nonneg _, hφ⟩
  have hq : 3 * Real.pi / 4 ∈ Icc 0 Real.pi :=
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  constructor
  · rw [← Real.strictAntiOn_cos.le_iff_ge hm hq, hc, Real.cos_abs]
    constructor <;> intro h <;> nlinarith
  · rw [← Real.strictAntiOn_cos.lt_iff_gt hm hq, hc, Real.cos_abs]
    constructor <;> intro h <;> nlinarith

/-- The region in polar coordinates. -/
theorem polarPoint_mem_boxPlan_iff {r φ : ℝ} (hr : 0 < r) (hφ : |φ| ≤ Real.pi) :
    (polarPoint r φ ∈ boxPlan g ↔ (∃ i < g, |r - loopRadius i| ≤ 1 / 40) ∨
      (r ∈ Icc innerRadius (outerRadius g) ∧ 3 * Real.pi / 4 ≤ |φ|)) ∧
    (polarPoint r φ ∈ boxPlanInner g ↔ (∃ i < g, |r - loopRadius i| < 1 / 40) ∨
      (r ∈ Ioo innerRadius (outerRadius g) ∧ 3 * Real.pi / 4 < |φ|)) := by
  simp only [boxPlan, boxPlanInner, Set.mem_ofPred_eq, norm_planeCoord_polarPoint hr.le]
  rw [planeCoord_polarPoint, re_polar, (sector_polar_iff hr hφ).1, (sector_polar_iff hr hφ).2]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- The region lies over the flat part. -/
theorem boxPlan_subset_flat : boxPlan g ⊆ Model.flat g := by
  rintro q (⟨i, hi, h⟩ | ⟨⟨h₀, h₁⟩, h⟩)
  · rw [← planePoint_planeCoord q]
    exact planePoint_mem_flat_of_near hi (h.trans (by norm_num))
  · rw [← planePoint_planeCoord q]
    refine planePoint_mem_flat_of_re_nonpos ?_ ?_ (by linarith)
    · have : 0 ≤ √2 / 2 * ‖planeCoord q‖ := by positivity
      linarith
    · simp only [innerRadius] at h₀
      linarith

/-- The core of the loops is in the region. -/
theorem loopCore_subset_boxPlan : loopCore g ⊆ boxPlan g := by
  rintro q (⟨i, hi, h⟩ | ⟨hr, ha⟩)
  · exact Or.inl ⟨i, hi, by rw [h, sub_self, abs_zero]; norm_num⟩
  · refine Or.inr ⟨hr, ?_⟩
    obtain ⟨hre, him⟩ := Complex.arg_eq_zero_iff.1 ha
    simp only [Complex.neg_re, Complex.neg_im, neg_eq_zero] at hre him
    rw [← Complex.abs_re_eq_norm.2 him, abs_of_nonpos (by linarith)]
    exact mul_le_of_le_one_left hre (by linarith [Real.sqrt_two_lt_three_halves])

/-! ### The entries of the fibres -/

/-- A fibre of the innermost part in the region moves into its open part. -/
theorem innerFlow_mem_boxPlanInner (hg : 0 < g) {z : Circle} {s s' : I}
    (h : innerFlow g z s ∈ boxPlan g) (hlt : (s : ℝ) < s') :
    innerFlow g z s' ∈ boxPlanInner g := by
  obtain ⟨hρ, -, -, -⟩ := innerRad_mem g z s
  obtain ⟨hρ', hle', -, -⟩ := innerRad_mem g z s'
  obtain ⟨⟨hL, hR⟩, -⟩ := innerEnd_mem (Complex.abs_arg_le_pi (z : ℂ))
  obtain ⟨hρ₁, hρ₂⟩ := holeRadius_mem g
  have hr : innerRad g z s < innerRad g z s' := by
    simp only [innerRad, innerRadius] at hL ⊢
    nlinarith
  have hlast := (loopRadius_mem (i := 0) hg).2
  rw [innerFlow, (polarPoint_mem_boxPlan_iff (by linarith) (abs_innerAngle_le g z s).1).1] at h
  rw [innerFlow, (polarPoint_mem_boxPlan_iff (by linarith) (abs_innerAngle_le g z s').1).2]
  rcases h with ⟨i, hi, h⟩ | ⟨⟨h₀, -⟩, h⟩
  · refine Or.inl ⟨i, hi, ?_⟩
    have hi' : loopRadius 0 ≤ loopRadius i := by simp [loopRadius]
    obtain ⟨ha, -⟩ := abs_le.1 h
    rw [abs_lt]
    constructor <;> linarith
  · refine Or.inr ⟨⟨by linarith, by linarith⟩, h.trans_lt ?_⟩
    have hLpos : (0 : ℝ) < innerRadius := by norm_num [innerRadius]
    have hfac : innerFactor g z s < innerFactor g z s' := by
      rw [innerFactor, innerFactor, max_eq_left h₀, max_eq_left (h₀.trans hr.le)]
      exact div_lt_div_of_pos_right hr hLpos
    have hf : 0 ≤ innerFactor g z s := div_nonneg (le_max_of_le_right hLpos.le) hLpos.le
    rw [abs_mul, abs_mul, abs_of_nonneg hf, abs_of_nonneg (hf.trans hfac.le)]
    refine mul_lt_mul_of_pos_left hfac (abs_pos.2 fun h0 => ?_)
    rw [h0, zero_mul, abs_zero] at h
    linarith [Real.pi_pos]

/-- A fibre of the outermost part in the region moves into its open part. -/
theorem outerFlow_mem_boxPlanInner (hg : 0 < g) {z : Circle} {s s' : I}
    (h : outerFlow g z s ∈ boxPlan g) (hlt : (s : ℝ) < s') :
    outerFlow g z s' ∈ boxPlanInner g := by
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  obtain ⟨hE, hER, hEr, -, -, -⟩ := outerRad_mem hg z s
  obtain ⟨-, -, hEr', -, -, -⟩ := outerRad_mem hg z s'
  have hrim := hER.trans_lt (rimRadius_spec hg z).1
  have hr : outerRad g z s' < outerRad g z s := by
    simp only [outerRad]
    nlinarith
  rw [outerFlow, (polarPoint_mem_boxPlan_iff (by linarith) (outerAngle_mem hg z s).1).1] at h
  rw [outerFlow, (polarPoint_mem_boxPlan_iff (by linarith) (outerAngle_mem hg z s').1).2]
  rcases h with ⟨i, hi, h⟩ | ⟨⟨-, h₁⟩, h⟩
  · refine Or.inl ⟨i, hi, ?_⟩
    have hi' : (i : ℝ) + 1 ≤ g := by exact_mod_cast hi
    obtain ⟨-, hb⟩ := abs_le.1 h
    simp only [loopRadius] at hb ⊢
    rw [abs_lt]
    constructor <;> linarith
  · refine Or.inr ⟨⟨by simp only [innerRadius]; linarith, by linarith⟩, h.trans_lt ?_⟩
    have hR : 0 < outerRadius g := by simp only [outerRadius]; linarith
    have hfac : outerFactor g z s < outerFactor g z s' := by
      rw [outerFactor, outerFactor, min_eq_left h₁, min_eq_left (hr.le.trans h₁)]
      exact div_lt_div_of_pos_left hR (by linarith) hr
    have hf := zero_le_one.trans (abs_outerAngle_le hg z s).1
    rw [abs_mul, abs_mul, abs_of_nonneg hf, abs_of_nonneg (hf.trans hfac.le)]
    refine mul_lt_mul_of_pos_left hfac (abs_pos.2 fun h0 => ?_)
    rw [h0, zero_mul, abs_zero] at h
    linarith [Real.pi_pos]

/-- A fibre of a middle part in the region moves into its open part. -/
theorem middleFlow_mem_boxPlanInner {j : ℕ} (hj : 0 < j) (hjg : j < g) {z : Circle} {s s' : I}
    (h : middleFlow g j z s ∈ boxPlan g) (hlt : (s : ℝ) < s') :
    middleFlow g j z s' ∈ boxPlanInner g := by
  obtain ⟨-, -, -, hN, hN'⟩ := rim_spec (g := g) hj z
  obtain ⟨ht, -, -, -⟩ := middleScale_mem (g := g) hj z s
  obtain ⟨hu, hφ, -, -⟩ := abs_middle_le (g := g) hj z s
  obtain ⟨hu', hφ', -, -⟩ := abs_middle_le (g := g) hj z s'
  have hts : middleScale g j z s < middleScale g j z s' := by
    have h1 : 1 < 1 / rimShare g j z := (one_lt_div hN).2 hN'
    have e : ∀ r : I, middleScale g j z r = 1 + (r : ℝ) * (1 / rimShare g j z - 1) := fun r => by
      rw [middleScale]; ring
    rw [e, e]
    nlinarith
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hjg' : (j : ℝ) + 1 ≤ g := by exact_mod_cast hjg
  set t := middleScale g j z s
  set t' := middleScale g j z s'
  set u := rimOffset g j z
  set φ := rimAngle g j z
  obtain ⟨hu₀, hu₁⟩ := abs_le.1 hu
  obtain ⟨hu₀', hu₁'⟩ := abs_le.1 hu'
  rw [middleFlow, (polarPoint_mem_boxPlan_iff (by linarith) hφ).1] at h
  rw [middleFlow, (polarPoint_mem_boxPlan_iff (by linarith) hφ').2]
  rcases h with ⟨i, hi, h⟩ | ⟨-, h⟩
  · refine Or.inl ⟨i, hi, ?_⟩
    obtain ⟨ha, hb⟩ := abs_le.1 h
    simp only [loopRadius] at ha hb ⊢
    rw [abs_lt]
    rcases lt_or_ge i j with hij | hij
    · have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
      have hneg : u < 0 := by
        by_contra hh
        nlinarith
      have := mul_lt_mul_of_neg_right hts hneg
      constructor <;> linarith
    · have hij' : (j : ℝ) ≤ i := by exact_mod_cast hij
      have hpos : 0 < u := by
        by_contra hh
        nlinarith
      have := mul_lt_mul_of_pos_right hts hpos
      constructor <;> linarith
  · refine Or.inr ⟨⟨by simp only [innerRadius]; linarith,
      by simp only [outerRadius]; linarith⟩, h.trans_lt ?_⟩
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ t), abs_of_nonneg (by linarith : 0 ≤ t')]
    refine mul_lt_mul_of_pos_right hts (abs_pos.2 fun h0 => ?_)
    rw [h0, mul_zero, abs_zero] at h
    linarith [Real.pi_pos]

/-- **A fibre in the region moves into its open part.** -/
theorem loopFlow_mem_boxPlanInner (hg : 0 < g) {b : Fin (g + 1) × Circle} {s s' : I}
    (h : loopFlow g b s ∈ boxPlan g) (hlt : (s : ℝ) < s') :
    loopFlow g b s' ∈ boxPlanInner g := by
  obtain ⟨⟨j, hj⟩, z⟩ := b
  unfold loopFlow at h ⊢
  split_ifs at h ⊢ with h0 hgj
  · exact innerFlow_mem_boxPlanInner hg h hlt
  · exact outerFlow_mem_boxPlanInner hg h hlt
  · exact middleFlow_mem_boxPlanInner (Nat.pos_of_ne_zero h0)
      (lt_of_le_of_ne (Nat.lt_succ_iff.1 hj) hgj) h hlt

/-- An end on the rim is the inner or the outer end of the segment, reached from one side only. -/
theorem loopFlow_one_eq_end (hg : 0 < g) {b : Fin (g + 1) × Circle}
    (h : loopFlow g b 1 ∉ boxPlanInner g) :
    ((b.1 : ℕ) = 0 ∧ ‖planeCoord (loopFlow g b 1)‖ = innerRadius ∨
      (b.1 : ℕ) = g ∧ ‖planeCoord (loopFlow g b 1)‖ = outerRadius g) ∧
      Complex.arg (b.2 : ℂ) = Real.pi := by
  obtain ⟨⟨j, hj⟩, z⟩ := b
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hq := (loopFlow_spec hg (⟨j, hj⟩, z) 1).2.2.2.1.2 (by simp)
  have hseg : ‖planeCoord (loopFlow g (⟨j, hj⟩, z) 1)‖ = innerRadius ∨
      ‖planeCoord (loopFlow g (⟨j, hj⟩, z) 1)‖ = outerRadius g := by
    rcases hq with ⟨i, hi, e⟩ | ⟨⟨h₀, h₁⟩, ha⟩
    · exact absurd (Or.inl ⟨i, hi, by rw [e, sub_self, abs_zero]; norm_num⟩) h
    · rcases h₀.eq_or_lt with e | e
      · exact Or.inl e.symm
      rcases h₁.eq_or_lt with e' | e'
      · exact Or.inr e'
      refine absurd (Or.inr ⟨⟨e, e'⟩, ?_⟩) h
      obtain ⟨hre, him⟩ := Complex.arg_eq_zero_iff.1 ha
      simp only [Complex.neg_re, Complex.neg_im, neg_eq_zero] at hre him
      simp only [innerRadius] at e
      rw [← Complex.abs_re_eq_norm.2 him, abs_of_nonpos (by linarith)] at e ⊢
      nlinarith [Real.sqrt_two_lt_three_halves]
  unfold loopFlow at hseg ⊢
  split_ifs at hseg ⊢ with h0 hgj
  · obtain ⟨⟨hL, hR⟩, hθ⟩ := innerEnd_mem (Complex.abs_arg_le_pi (z : ℂ))
    obtain ⟨hρ, -, hiff, -⟩ := innerRad_mem g z 1
    have hρ1 := (holeRadius_mem g).1
    rw [innerFlow, norm_planeCoord_polarPoint (by linarith), hiff.2 (by simp)] at hseg ⊢
    have hlast := (loopRadius_mem (i := 0) hg).2
    have he : innerEnd (Complex.arg (z : ℂ)) = innerRadius :=
      hseg.resolve_right (by linarith)
    refine ⟨Or.inl ⟨h0, he⟩, ?_⟩
    have hπ : |Complex.arg (z : ℂ)| = Real.pi := by
      refine le_antisymm (Complex.abs_arg_le_pi _) ?_
      have hden : 0 < max |Complex.arg (z : ℂ)| (innerRadius * Real.pi / loopRadius 0) :=
        lt_max_of_lt_right (by simp only [innerRadius, loopRadius]; positivity)
      rw [innerEnd, div_eq_iff hden.ne'] at he
      have := mul_left_cancel₀ (by norm_num [innerRadius] : innerRadius ≠ 0) he
      rcases max_choice |Complex.arg (z : ℂ)| (innerRadius * Real.pi / loopRadius 0) with e | e
      · rw [this, e]
      · rw [e, eq_div_iff (by norm_num [loopRadius]), mul_comm innerRadius] at this
        have := mul_left_cancel₀ Real.pi_ne_zero this
        norm_num [loopRadius, innerRadius] at this
    rcases abs_choice (Complex.arg (z : ℂ)) with e | e <;> rw [e] at hπ
    · exact hπ
    · exact absurd (Complex.neg_pi_lt_arg (z : ℂ)) (by linarith)
  · obtain ⟨hE, hER, hEr, -, hiff, -⟩ := outerRad_mem hg z 1
    rw [outerFlow, norm_planeCoord_polarPoint (by linarith), hiff.2 (by simp)] at hseg ⊢
    have he : outerEnd g (Complex.arg (z : ℂ)) = outerRadius g :=
      hseg.resolve_left (by simp only [innerRadius]; linarith)
    refine ⟨Or.inr ⟨hgj, he⟩, ?_⟩
    have hR : 0 < outerRadius g := by simp only [outerRadius]; linarith
    have hπ : |Complex.arg (z : ℂ)| = Real.pi := by
      rcases max_choice (3 * (g : ℝ) - 3 / 2)
        (outerRadius g * |Complex.arg (z : ℂ)| / Real.pi) with e | e <;>
        rw [outerEnd, e] at he
      · simp only [outerRadius] at he
        linarith
      · rw [div_eq_iff Real.pi_ne_zero] at he
        exact mul_left_cancel₀ hR.ne' he
    rcases abs_choice (Complex.arg (z : ℂ)) with e | e <;> rw [e] at hπ
    · exact hπ
    · exact absurd (Complex.neg_pi_lt_arg (z : ℂ)) (by linarith)
  · have hj0 : 0 < j := Nat.pos_of_ne_zero h0
    have hjg : (j : ℝ) + 1 ≤ g := by
      simp only at hgj
      exact_mod_cast (by omega : j + 1 ≤ g)
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj0
    obtain ⟨hu, -⟩ := middleFlow_spec (g := g) hj0 (by simp only at hgj; omega) z 1
    obtain ⟨ha, hb⟩ := abs_le.1 hu
    simp only [innerRadius, outerRadius] at hseg
    rcases hseg with e | e <;> rw [e] at ha hb <;> linarith

/-- **The fibres cut at their entries sweep the plane onto the region.** -/
theorem exists_fatSweep_boxPlan (hg : 0 < g) :
    Nonempty (FatSweep (Fin (g + 1) × Circle) (sheetProfile g) (boxPlan g) (sheetHeight g)) := by
  have hc : Continuous (uncurry (loopFlow g)) := continuous_loopFlow hg
  have hcb : ∀ b, Continuous (loopFlow g b) := fun b =>
    hc.comp (continuous_const.prodMk continuous_id)
  have hH := sheetHeight_pos g
  have hne : ∀ b, ∀ s : I, (s : ℝ) = 0 → loopFlow g b s ∉ boxPlan g := fun b s hs h => by
    have h0 := (loopFlow_spec hg b s).1 hs
    rw [sheetProfile_of_mem_flat g (boxPlan_subset_flat h)] at h0
    exact (pow_pos hH 2).ne' h0
  have hone : ∀ b, loopFlow g b 1 ∈ boxPlan g := fun b =>
    loopCore_subset_boxPlan ((loopFlow_spec hg b 1).2.2.2.1.2 (by simp))
  choose e he using fun b =>
    (((isClosed_boxPlan g).preimage (hcb b)).isCompact).exists_isLeast ⟨1, hone b⟩
  have hepos : ∀ b, 0 < (e b : ℝ) := fun b =>
    (e b).2.1.lt_of_ne fun h => hne b _ h.symm (he b).1
  have hin : ∀ b s, loopFlow g b s ∈ boxPlan g ↔ e b ≤ s := fun b s => by
    refine ⟨fun h => (he b).2 h, fun h => ?_⟩
    rcases h.eq_or_lt with h | h
    · exact h ▸ (he b).1
    · exact boxPlanInner_subset (loopFlow_mem_boxPlanInner hg (he b).1 h)
  have hrim : ∀ b, loopFlow g b (e b) ∉ boxPlanInner g := fun b h => by
    have : (𝓝[<] e b).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hepos b⟩
    obtain ⟨s, hs, hlt⟩ := Filter.nonempty_of_mem (Filter.inter_mem
      (nhdsWithin_le_nhds (((isOpen_boxPlanInner g).preimage (hcb b)).mem_nhds h))
      (self_mem_nhdsWithin (a := e b) (s := Iio (e b))))
    exact hlt.not_ge ((hin b s).1 (boxPlanInner_subset hs))
  have hgraph : ∀ b s, loopFlow g b s ∈ boxPlan g \ boxPlanInner g ↔ s = e b := fun b s => by
    refine ⟨fun h => ?_, fun h => h ▸ ⟨(he b).1, hrim b⟩⟩
    by_contra hne
    exact h.2 (loopFlow_mem_boxPlanInner hg (he b).1
      (Subtype.coe_lt_coe.2 (lt_of_le_of_ne ((hin b s).1 h.1) (Ne.symm hne))))
  have hcont : Continuous e := continuous_iff_isClosed.2 fun C hC => by
    have hK : IsCompact (uncurry (loopFlow g) ⁻¹' (boxPlan g \ boxPlanInner g) ∩
        Prod.snd ⁻¹' C) :=
      ((((isClosed_boxPlan g).sdiff (isOpen_boxPlanInner g)).preimage hc).inter
        (hC.preimage continuous_snd)).isCompact
    convert (hK.image continuous_fst).isClosed using 1
    ext b
    constructor
    · exact fun h => ⟨(b, e b), ⟨(hgraph b _).2 rfl, h⟩, rfl⟩
    · rintro ⟨⟨b', s⟩, ⟨h₁, h₂⟩, rfl⟩
      exact (hgraph b' s).1 h₁ ▸ h₂
  refine ⟨{
    flow := fun b s => loopFlow g b (s * e b)
    continuous_flow := hc.comp (continuous_fst.prodMk
      (continuous_snd.mul (hcont.comp continuous_fst)))
    continuous_profile := continuous_sheetProfile g
    isCompact_base := ?_
    height_pos := hH
    profile_eq := fun q hq => sheetProfile_of_mem_flat g (boxPlan_subset_flat hq)
    profile_zero := fun b => (loopFlow_spec hg b _).1 (by simp)
    profile_pos := fun b s hs => (loopFlow_spec hg b _).2.1
      (by simp only [Icc.coe_mul]; exact (mul_pos hs (hepos b)).ne')
    mem_iff := fun b s => ?_
    inj := fun b b' s s' h => ?_
    cover := fun q hq => ?_ }⟩
  · refine ((isCompact_range hc).inter_right (isClosed_boxPlan g)).of_isClosed_subset
      (isClosed_boxPlan g) fun q hq => ⟨?_, hq⟩
    exact (loopSweep hg).range_flow.symm.subset (show 0 ≤ sheetProfile g q by
      rw [sheetProfile_of_mem_flat g (boxPlan_subset_flat hq)]; positivity)
  · rw [hin]
    refine ⟨fun h => le_antisymm s.2.2 ?_, fun h => (show (e b : ℝ) ≤ _ by simp [h])⟩
    have h' : (e b : ℝ) ≤ (s : ℝ) * e b := h
    nlinarith [hepos b]
  · suffices hb : b = b' ∧ s * e b = s' * e b' by
      obtain ⟨rfl, hs⟩ := hb
      exact ⟨rfl, Subtype.ext (mul_right_cancel₀ (hepos b).ne' (congrArg Subtype.val hs))⟩
    rcases (s * e b).2.2.lt_or_eq with hlt | heq
    · exact (loopSweep hg).flow_inj b b' _ _ hlt h
    · have h1 : s * e b = 1 := Subtype.ext heq
      have h1' : s' * e b' = 1 := Subtype.ext ((loopFlow_spec hg b' _).2.2.2.1.1
        (h ▸ (loopFlow_spec hg b _).2.2.2.1.2 heq))
      refine ⟨?_, h1.trans h1'.symm⟩
      simp only [h1, h1'] at h
      have he1 : ∀ {b : Fin (g + 1) × Circle} {s : I}, s * e b = 1 → e b = 1 := fun {b s} hh =>
        Subtype.ext (le_antisymm (e b).2.2 (by
          have : (s : ℝ) * e b = 1 := congrArg Subtype.val hh
          simp only [Icc.coe_one]
          nlinarith [s.2.2, (e b).2.1]))
      obtain ⟨hk, hz⟩ := loopFlow_one_eq_end hg (he1 h1 ▸ hrim b)
      obtain ⟨hk', hz'⟩ := loopFlow_one_eq_end hg (he1 h1' ▸ hrim b')
      have hdiff : innerRadius ≠ outerRadius g := by
        have : (1 : ℝ) ≤ g := by exact_mod_cast hg
        simp only [innerRadius, outerRadius]
        linarith
      rw [h] at hk
      refine Prod.ext (Fin.ext ?_) (Circle.injective_arg (hz.trans hz'.symm))
      rcases hk with ⟨a, c⟩ | ⟨a, c⟩ <;> rcases hk' with ⟨a', c'⟩ | ⟨a', c'⟩
      · exact a.trans a'.symm
      · exact absurd (c.symm.trans c') hdiff
      · exact absurd (c'.symm.trans c) hdiff
      · exact a.trans a'.symm
  · obtain ⟨⟨b, t⟩, rfl⟩ := (loopSweep hg).range_flow.symm.subset hq
    by_cases hP : loopFlow g b t ∈ boxPlan g
    · exact Or.inl hP
    have hlt : (t : ℝ) < e b := not_le.1 fun h => hP ((hin b t).2 h)
    refine Or.inr ⟨b, ⟨t / e b, div_nonneg t.2.1 (hepos b).le, (div_le_one (hepos b)).2 hlt.le⟩,
      ?_⟩
    exact congrArg (loopFlow g b) (Subtype.ext (div_mul_cancel₀ _ (hepos b).ne'))

/-! ### The exterior -/

variable (hg : 0 < g) (p₀ : (Model.surface g).carrier)

/-- A box read in space. -/
theorem loopBox_eq_polarPoint {a b c d : ℝ} (q : ℝ × ℝ × ℝ) :
    loopBox g a b c d q =
      ((polarPoint (loopScale g (a + b * q.1)) (c + d * q.2.1)).1,
        (polarPoint (loopScale g (a + b * q.1)) (c + d * q.2.1)).2,
        sheetHeight g / 2 * q.2.2) := by
  simp [loopBox, polarPoint, planePoint, Complex.exp_re, Complex.exp_im]

include hg in
/-- **Read in space the boxes are the region times the middle half of the height.** -/
theorem mem_graphBody_modelLoops_iff (w : (Model.bordism g).carrier) :
    w ∈ graphBody (modelLoops hg p₀) ↔
      ((Model.toSpace g w).1, (Model.toSpace g w).2.1) ∈ boxPlan g ∧
        |(Model.toSpace g w).2.2| ≤ sheetHeight g / 2 := by
  have hH := sheetHeight_pos g
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hpi := Real.pi_pos
  have hz : ∀ {z : ℝ}, z ∈ Icc (-1 : ℝ) 1 → |sheetHeight g / 2 * z| ≤ sheetHeight g / 2 :=
    fun {z} h => by
      rw [abs_mul, abs_of_pos (half_pos hH)]
      exact mul_le_of_le_one_right (half_pos hH).le (abs_le.2 h)
  constructor
  · rintro (h | h) <;> obtain ⟨c, ⟨u, t, z⟩, ⟨hu, ht, hz'⟩, rfl⟩ := mem_iUnion.1 h
    · suffices hs : ∀ p, p = couponSpace g (u, t, z) →
          (p.1, p.2.1) ∈ boxPlan g ∧ |p.2.2| ≤ sheetHeight g / 2 from
        hs _ (toSpace_comp_ofSpace (couponSpace_mem hg ⟨hu, ht, hz'⟩))
      rintro p rfl
      rw [couponSpace, loopBox_eq_polarPoint]
      refine ⟨Or.inr ⟨?_, ?_⟩, hz hz'⟩
      · rw [norm_planeCoord_polarPoint (couponBox_flat hg hu ht).1.le]
        exact loopScale_mem hg ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
      · rw [norm_planeCoord_polarPoint (couponBox_flat hg hu ht).1.le, planeCoord_polarPoint,
          re_polar, show 3 * Real.pi / 4 + Real.pi / 2 * t =
            (Real.pi / 2 * t - Real.pi / 4) + Real.pi by ring, Real.cos_add_pi, mul_neg, neg_neg,
          mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (couponBox_flat hg hu ht).1.le
        rw [← Real.cos_pi_div_four, ← Real.cos_abs (Real.pi / 2 * t - Real.pi / 4)]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
          (abs_le.2 ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩)
    · let i : Fin g := c.2
      suffices hs : ∀ p, p = arcSpace g i (u, t, z) →
          (p.1, p.2.1) ∈ boxPlan g ∧ |p.2.2| ≤ sheetHeight g / 2 from
        hs _ (toSpace_comp_ofSpace (f := arcSpace g i) (arcSpace_mem i.2 ⟨hu, ht, hz'⟩))
      rintro p rfl
      rw [arcSpace, loopBox_eq_polarPoint]
      refine ⟨Or.inl ⟨i, i.2, ?_⟩, hz hz'⟩
      rw [norm_planeCoord_polarPoint (arcBox_flat i.2 hu 0).1.le, loopScale_arc i.2 hu, abs_le]
      constructor <;> linarith [hu.1, hu.2]
  · obtain ⟨⟨x, y, z⟩, hp⟩ : ∃ p, Model.toSpace g w = p := ⟨_, rfl⟩
    rw [hp]
    rintro ⟨hq, hzle⟩
    have hmem : 2 * z / sheetHeight g ∈ Icc (-1 : ℝ) 1 := by
      obtain ⟨h₁, h₂⟩ := abs_le.1 hzle
      constructor
      · rw [le_div_iff₀ hH]; linarith
      · rw [div_le_one hH]; linarith
    have hzz : sheetHeight g / 2 * (2 * z / sheetHeight g) = z := by field_simp
    set v := planeCoord (x, y) with hv
    have hpol : polarPoint ‖v‖ (Complex.arg v) = (x, y) := polarPoint_arg _
    have hcoupon : ∀ φ, ‖v‖ ∈ Icc innerRadius (outerRadius g) →
        φ ∈ Icc (3 * Real.pi / 4) (5 * Real.pi / 4) → polarPoint ‖v‖ φ = (x, y) →
        w ∈ graphBody (modelLoops hg p₀) := fun φ hr hφ he => by
      obtain ⟨⟨u, t, z'⟩, ⟨hu, ht, -⟩, hq⟩ := exists_couponSpace_eq hg hr hφ
      refine Or.inl (mem_iUnion.2 ⟨(0 : Fin 1), (u, t, 2 * z / sheetHeight g), ⟨hu, ht, hmem⟩,
        Model.injective_toSpace g ((toSpace_comp_ofSpace
          (couponSpace_mem hg (q := (u, t, 2 * z / sheetHeight g)) ⟨hu, ht, hmem⟩)).trans
            (Eq.trans ?_ hp.symm))⟩)
      rw [couponSpace, loopBox_eq_polarPoint] at hq ⊢
      simp only [Prod.mk.injEq] at hq ⊢
      rw [he] at hq
      exact ⟨hq.1, hq.2.1, hzz⟩
    have hfar : ‖v‖ ∈ Icc innerRadius (outerRadius g) → 3 * Real.pi / 4 ≤ |Complex.arg v| →
        w ∈ graphBody (modelLoops hg p₀) := fun hr ha => by
      obtain ⟨a₁, a₂⟩ := Complex.arg_mem_Ioc v
      rcases le_abs.1 ha with h' | h'
      · exact hcoupon _ hr ⟨h', by linarith⟩ hpol
      · refine hcoupon (Complex.arg v + 2 * Real.pi) hr ⟨by linarith, by linarith⟩
          (Eq.trans ?_ hpol)
        rw [polarPoint, polarPoint, Complex.ofReal_add, add_mul, Complex.exp_add]
        push_cast
        rw [Complex.exp_two_pi_mul_I, mul_one]
    rcases hq with ⟨i, hi, hr⟩ | ⟨hr, hre⟩
    · obtain ⟨hr₀, hr₁⟩ := abs_le.1 hr
      rcases le_or_gt (3 * Real.pi / 4) |Complex.arg v| with ha | ha
      · refine hfar ?_ ha
        have hi' : (i : ℝ) + 1 ≤ g := by exact_mod_cast hi
        simp only [loopRadius] at hr₀ hr₁
        constructor <;> simp only [innerRadius, outerRadius, hv] <;>
          linarith [Nat.cast_nonneg (α := ℝ) i]
      · obtain ⟨a₁, a₂⟩ := abs_lt.1 ha
        have hu : (‖v‖ - loopRadius i) * 20 + 1 / 2 ∈ Icc (0 : ℝ) 1 :=
          ⟨by linarith, by linarith⟩
        have ht : (Complex.arg v + 3 * Real.pi / 4) / (3 * Real.pi / 2) ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith) (by positivity), (div_le_one (by positivity)).2 (by linarith)⟩
        refine Or.inr (mem_iUnion.2 ⟨⟨(0 : Fin 1), ⟨i, hi⟩⟩, (_, _, 2 * z / sheetHeight g),
          ⟨hu, ht, hmem⟩, Model.injective_toSpace g ((toSpace_comp_ofSpace (f := arcSpace g i)
            (arcSpace_mem hi ⟨hu, ht, hmem⟩)).trans (Eq.trans ?_ hp.symm))⟩)
        rw [arcSpace, loopBox_eq_polarPoint]
        simp only
        rw [loopScale_arc hi hu, mul_div_cancel₀ _ (by positivity), hzz,
          show loopRadius i + ((‖v‖ - loopRadius i) * 20 + 1 / 2 - 1 / 2) / 20 = ‖v‖ by ring,
          show -(3 * Real.pi / 4) + (Complex.arg v + 3 * Real.pi / 4) = Complex.arg v by ring,
          hpol]
    · refine hfar hr ((sector_polar_iff (r := ‖v‖) ?_ (Complex.abs_arg_le_pi v)).1.1 ?_)
      · have h₀ := hr.1
        simp only [innerRadius] at h₀
        rw [← hv] at h₀
        linarith
      · have : v.re = ‖v‖ * Real.cos (Complex.arg v) := (Complex.norm_mul_cos_arg v).symm
        rwa [← this]

include hg in
/-- **The exterior of the boxes of the loops is the surface times a closed interval**, the
surface at `0` and the frontier of the boxes at `1`. -/
theorem exists_modelLoops_exterior :
    ∃ h : (Model.surface g).carrier × I ≃ₜ
        ↥(interior (graphBody (modelLoops hg p₀)))ᶜ,
      (∀ m, (h (m, 0)).1 = (modelBare g p₀).incl₁ m) ∧
        ∀ m (s : I), (h (m, s)).1 ∈ frontier (graphBody (modelLoops hg p₀)) ↔ (s : ℝ) = 1 := by
  obtain ⟨S⟩ := exists_fatSweep_boxPlan hg
  obtain ⟨e, he, he'⟩ := S.exists_homeomorph
  let assoc : ℝ × ℝ × ℝ ≃ₜ (ℝ × ℝ) × ℝ := (Homeomorph.prodAssoc ℝ ℝ ℝ).symm
  let D : Set (ℝ × ℝ) := {q | 0 ≤ sheetProfile g q}
  have hsurf : ∀ p, p ∈ surfaceInSpace g ↔
      assoc p ∈ PlanarSweep.solidSurface (sheetProfile g) D :=
    fun p => ⟨fun h => ⟨(sq_nonneg p.2.2).trans_eq h, h⟩, fun h => h.2⟩
  have hsolid : ∀ p, p ∈ Model.solid g ↔ assoc p ∈ PlanarSweep.solid (sheetProfile g) D :=
    fun p => (mem_solid_iff g).trans
      ⟨fun h => ⟨(sq_nonneg p.2.2).trans h, h⟩, fun h => h.2⟩
  let τ : (Model.bordism g).carrier ≃ₜ Model.solid g :=
    (Model.isEmbedding_toSpace g).toHomeomorph.trans
      (Homeomorph.setCongr (Model.range_toSpace g))
  let ρ := τ.trans (assoc.subtype hsolid)
  have hT : ∀ w, w ∈ graphBody (modelLoops hg p₀) ↔ (ρ w).1 ∈ S.thickening := fun w =>
    (mem_graphBody_modelLoops_iff hg p₀ w).trans (and_congr_right' abs_le)
  have hopen : S.thickening ⊆ assoc '' Model.openSolid g := fun p ⟨h₁, h₂⟩ =>
    ⟨assoc.symm p, mem_openSolid_of_flat (boxPlan_subset_flat h₁)
      ((abs_le.2 h₂).trans_lt (half_lt_self (sheetHeight_pos g))), assoc.apply_symm_apply p⟩
  have hint : ∀ w, w ∈ interior (graphBody (modelLoops hg p₀)) ↔
      (ρ w).1 ∈ interior S.thickening := fun w => by
    refine Iff.trans (Set.ext_iff.1
      ((congrArg interior (Set.ext (b := ρ ⁻¹' (Subtype.val ⁻¹' S.thickening)) hT)).trans
        (ρ.preimage_interior _).symm) w) ?_
    constructor
    · intro h
      obtain ⟨U, hU, hUo, hwU⟩ := mem_interior.1 h
      obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.1 hUo
      refine mem_interior.2 ⟨V ∩ assoc '' Model.openSolid g, fun p ⟨hpV, q, hq, hqp⟩ => ?_,
        hVo.inter (assoc.isOpenMap _ (Model.isOpen_openSolid g)),
        hwU, hopen (hU hwU)⟩
      exact hU (show (⟨p, hqp ▸ (hsolid q).1 (Model.openSolid_subset_solid g hq)⟩ :
        PlanarSweep.solid (sheetProfile g) D) ∈ Subtype.val ⁻¹' V from hpV)
    · exact fun h => preimage_interior_subset_interior_preimage continuous_subtype_val h
  let a : ↥(interior (graphBody (modelLoops hg p₀)))ᶜ ≃ₜ S.exterior :=
    { toFun := fun w => ⟨(ρ w.1).1, (ρ w.1).2, fun h => w.2 ((hint _).2 h)⟩
      invFun := fun p => ⟨ρ.symm ⟨p.1, p.2.1⟩, fun h => p.2.2 (by
        have := (hint _).1 h
        rwa [ρ.apply_symm_apply] at this)⟩
      left_inv := fun w => Subtype.ext (ρ.symm_apply_apply w.1)
      right_inv := fun p => Subtype.ext (show (ρ (ρ.symm ⟨p.1, p.2.1⟩)).1 = p.1 by
        rw [ρ.apply_symm_apply])
      continuous_toFun :=
        (continuous_subtype_val.comp (ρ.continuous.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun :=
        (ρ.symm.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _ }
  refine ⟨(((surfaceHomeomorph g).trans (assoc.subtype hsurf)).prodCongr
    (Homeomorph.refl I)).trans (e.trans a.symm), fun m => ?_, fun m s => ?_⟩
  rotate_left
  · rw [(isCompact_graphBody _).isClosed.frontier_eq, mem_sdiff]
    refine (and_iff_left (a.symm _).2).trans ((hT _).trans ?_)
    refine Iff.trans (iff_of_eq (congrArg (· ∈ S.thickening) ?_))
      (he' (assoc.subtype hsurf (surfaceHomeomorph g m)) s)
    exact congrArg Subtype.val
      (a.apply_symm_apply (e (assoc.subtype hsurf (surfaceHomeomorph g m), s)))
  apply ρ.injective
  apply Subtype.ext
  have h := congrArg Subtype.val
    (a.apply_symm_apply (e (assoc.subtype hsurf (surfaceHomeomorph g m), 0)))
  exact h.trans (he _)

end FieldTheoryResults.SurgeryHQFT

end
