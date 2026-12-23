/-
A column to which all columns with the standard beginning are deformed.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.ColumnRead

/-!
# The target column

For every beginning along a standard column there is a column with this beginning whose profile
rises strictly afterwards and whose framing then leans properly to its side.

## Main results

* `DefectTQFT.FRS.exists_targetColumn`: this column.
-/

open Set
open DGGPR.Spanning (unsquash)
open Real (smoothTransition)
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS

variable {R m Λ : ℝ}

theorem contDiff_columnHeight (R m : ℝ) : ContDiff ℝ ∞ (columnHeight R m) :=
  (contDiff_const.mul (contDiff_const.sub
    (smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)))).add
    (contDiff_const.mul
      ((expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)).div_const _))

theorem columnHeight_of_one_le {s : ℝ} (hs : 1 ≤ s) : columnHeight R m s = 0 := by
  rw [columnHeight, smoothTransition.one_of_one_le (by linarith),
    expNegInvGlue.zero_of_nonpos (by linarith)]
  simp

theorem startCoord_of_one_le {s : ℝ} (hs : 1 ≤ s) : startCoord R m Λ s = 0 := by
  simp [startCoord, columnHeight_of_one_le hs, unsquash]

theorem startCoord_one : startCoord R m Λ 1 = 0 :=
  startCoord_of_one_le le_rfl

/-- After its start the standard coordinate is smooth. -/
theorem contDiffAt_startCoord (hm : 0 < m) (hmR : m ≤ R) {s : ℝ} (hs : 0 < s) :
    ContDiffAt ℝ ∞ (startCoord R m Λ) s := by
  refine ((DGGPR.Spanning.contDiffAt_unsquash ?_).comp s
    ((contDiff_columnHeight R m).div_const R).contDiffAt).div_const Λ
  rcases lt_or_ge s 1 with h | h
  · have hr := startRatio_mem hm hmR (s := s) ⟨hs, h⟩
    exact abs_lt.2 ⟨by linarith [hr.1], hr.2⟩
  · simp [columnHeight_of_one_le h]

theorem startCoord_pos (hm : 0 < m) (hmR : m ≤ R) (hΛ : 0 < Λ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    0 < startCoord R m Λ s :=
  div_pos (unsquash_pos (startRatio_mem hm hmR hs)) hΛ

theorem startCoord_nonneg (hm : 0 < m) (hmR : m ≤ R) (hΛ : 0 < Λ) {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) : 0 ≤ startCoord R m Λ s := by
  rcases hs.2.eq_or_lt with rfl | h
  · exact startCoord_one.ge
  · exact (startCoord_pos hm hmR hΛ ⟨hs.1, h⟩).le

theorem startCoord_le (hm : 0 < m) (hmR : m ≤ R) (hΛ : 0 < Λ) {s t : ℝ} (hs : 0 < s)
    (hst : s ≤ t) (ht : t ≤ 1) : startCoord R m Λ t ≤ startCoord R m Λ s := by
  rcases hst.eq_or_lt with rfl | hlt
  · exact le_rfl
  rcases ht.eq_or_lt with rfl | h1
  · exact startCoord_one.le.trans (startCoord_nonneg hm hmR hΛ ⟨hs, hst⟩)
  · exact (startCoord_lt hm hmR hΛ hs hlt h1).le

/-- The end of the standard coordinate is flat. -/
theorem hasDerivAt_startCoord_one (hm : 0 < m) (hmR : m ≤ R) :
    HasDerivAt (startCoord R m Λ) 0 1 := by
  have hd := (contDiffAt_startCoord (Λ := Λ) hm hmR one_pos).differentiableAt (by simp)
  refine hd.hasDerivAt.congr_deriv ?_
  exact (uniqueDiffOn_Ici (1 : ℝ) 1 self_mem_Ici).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt
    ((hasDerivWithinAt_const (1 : ℝ) (Ici 1) (0 : ℝ)).congr (fun s hs =>
      startCoord_of_one_le hs) startCoord_one)

/-- **The target column.** -/
theorem exists_targetColumn {s₀ s₁ : ℝ} (a : ℝ) (above : Bool) (hm : 0 < m) (hmR : m ≤ R)
    (hΛ : 0 < Λ) (hs₀ : s₀ ∈ Ioo 0 s₁) (hs₁ : s₁ < 1) (h4 : startCoord R m Λ s₀ = 1 / 4)
    (hlow : startCoord R m Λ s₁ ≤ 1 / 16) :
    ∃ η g n, IsTargetColumn (frameAngle a) above ((s₁ - s₀) / (1 - s₀)) η g n ∧
      ∀ u ∈ Icc 0 ((s₁ - s₀) / (1 - s₀)),
        η u = columnSide above * startCoord R m Λ (s₀ + (1 - s₀) * u) := by
  have h10 : 0 < 1 - s₀ := by linarith [hs₀.2]
  set u₁ := (s₁ - s₀) / (1 - s₀) with hu₁
  have hu₁0 : 0 < u₁ := div_pos (by linarith [hs₀.2]) h10
  have hu₁1 : u₁ < 1 := (div_lt_one h10).2 (by linarith)
  have hu₁' : s₀ + (1 - s₀) * u₁ = s₁ := by rw [mul_div_cancel₀ _ h10.ne']; ring
  set σ := columnSide above with hσdef
  have hσ : σ * σ = 1 := columnSide_mul_self above
  set φ : ℝ → ℝ := fun u => s₀ + (1 - s₀) * u with hφ
  have hφmem : ∀ u ∈ Icc (0 : ℝ) 1, φ u ∈ Icc s₀ 1 := fun u hu => by
    constructor <;> simp only [hφ] <;> nlinarith [hu.1, hu.2]
  have hφlt : ∀ {u v : ℝ}, u < v → φ u < φ v := fun {u v} h => by simp only [hφ]; nlinarith
  -- the height
  set χ : ℝ → ℝ := fun u => smoothTransition ((φ u - s₀ / 2) / (s₀ / 2)) with hχ
  have hχ1 : ∀ u, s₀ ≤ φ u → χ u = 1 := fun u h =>
    smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith [hs₀.1])]; linarith)
  set η : ℝ → ℝ := fun u => σ * (χ u * startCoord R m Λ (φ u)) with hη
  have hηeq : ∀ u, 0 ≤ u → η u = σ * startCoord R m Λ (φ u) := fun u hu => by
    simp only [hη]
    rw [hχ1 u (by simp only [hφ]; nlinarith), one_mul]
  have hφc : ContDiff ℝ ∞ φ := by fun_prop
  have hηc : ContDiff ℝ ∞ η := by
    have hχc : ContDiff ℝ ∞ χ :=
      smoothTransition.contDiff.comp ((hφc.sub contDiff_const).div_const _)
    refine contDiff_const.mul (contDiff_iff_contDiffAt.2 fun u => ?_)
    rcases lt_or_ge 0 (φ u) with h | h
    · exact hχc.contDiffAt.mul ((contDiffAt_startCoord hm hmR h).comp u hφc.contDiffAt)
    · refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [hφc.continuous.continuousAt.eventually
        (gt_mem_nhds (show φ u < s₀ / 2 by linarith [hs₀.1]))] with v hv
      simp only [hχ]
      rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
        (by linarith [hs₀.1])), zero_mul]
  have hdφ : ∀ u, HasDerivAt φ (1 - s₀) u := fun u =>
    (((hasDerivAt_id u).const_mul (1 - s₀)).const_add s₀).congr_deriv (mul_one _)
  have hηd : ∀ {u d : ℝ}, 0 ≤ u → HasDerivAt (startCoord R m Λ) d (φ u) →
      deriv η u = σ * (d * (1 - s₀)) := fun {u d} hu h =>
    (uniqueDiffOn_Ici (0 : ℝ) u hu).eq_deriv _
      (hηc.differentiable (by simp) u).hasDerivAt.hasDerivWithinAt
      (((h.comp u (hdφ u)).const_mul σ).hasDerivWithinAt.congr hηeq (hηeq u hu))
  have hdown : ∀ u, 0 ≤ u → u < 1 → σ * deriv η u < 0 := fun u hu h1 => by
    obtain ⟨d, hd, hdd⟩ := exists_hasDerivAt_startCoord hm hmR hΛ
      (s := φ u) ⟨hs₀.1.trans_le (hφmem u ⟨hu, h1.le⟩).1, (hφlt h1).trans_eq (by simp [hφ])⟩
    rw [hηd hu hdd, ← mul_assoc, hσ, one_mul]
    exact mul_neg_of_neg_of_pos hd h10
  -- the profile
  set g : ℝ → ℝ := fun u => expNegInvGlue (u - u₁) / expNegInvGlue (1 - u₁) with hg
  have hgc : ContDiff ℝ ∞ g :=
    (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).div_const _
  have hg0 : ∀ u ≤ u₁, g u = 0 := fun u hu => by
    simp [hg, expNegInvGlue.zero_of_nonpos (show u - u₁ ≤ 0 by linarith)]
  have hgpos : ∀ u, u₁ < u → 0 < g u := fun u hu => div_pos
    (expNegInvGlue.pos_of_pos (sub_pos.2 hu)) (expNegInvGlue.pos_of_pos (sub_pos.2 hu₁1))
  have hrise : ∀ u, u₁ < u → 0 < deriv g u := fun u hu => by
    have hx : 0 < u - u₁ := sub_pos.2 hu
    have hE : HasDerivAt expNegInvGlue (Real.exp (-(u - u₁)⁻¹) * (-(-((u - u₁) ^ 2)⁻¹)))
        (u - u₁) := by
      refine ((Real.hasDerivAt_exp _).comp (u - u₁)
        (hasDerivAt_inv hx.ne').neg).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hx] with y hy
      simp [expNegInvGlue, not_le.2 (mem_Ioi.1 hy)]
    rw [((hE.comp u ((hasDerivAt_id u).sub_const u₁)).div_const _ : HasDerivAt g _ u).deriv,
      neg_neg, mul_one]
    exact div_pos (mul_pos (Real.exp_pos _) (inv_pos.2 (pow_pos hx 2)))
      (expNegInvGlue.pos_of_pos (sub_pos.2 hu₁1))
  have hgd0 : ∀ u ≤ u₁, deriv g u = 0 := fun u hu =>
    (uniqueDiffOn_Iic u₁ u hu).eq_deriv _
      (hgc.differentiable (by simp) u).hasDerivAt.hasDerivWithinAt
      ((hasDerivWithinAt_const u (Iic u₁) (0 : ℝ)).congr hg0 (hg0 u hu))
  have hgmono : StrictMonoOn g (Ici u₁) := strictMonoOn_of_deriv_pos (convex_Ici u₁)
    hgc.continuous.continuousOn fun u hu => hrise u (by rwa [interior_Ici] at hu)
  have hmono : Monotone g := fun x y hxy =>
    div_le_div_of_nonneg_right (expNegInvGlue.monotone (by linarith))
      (expNegInvGlue.nonneg _)
  -- the framing
  set r := 1 / Real.sqrt (1 + a ^ 2) with hr
  have hr0 : 0 < r := one_div_pos.2 (Real.sqrt_pos.2 (by positivity))
  set wt : ℝ → ℝ := fun u => smoothTransition (2 * u / u₁ - 1) with hw
  have hwc : ContDiff ℝ ∞ wt := smoothTransition.contDiff.comp (by fun_prop)
  have hw0 : ∀ u ≤ u₁ / 2, wt u = 0 := fun u hu => smoothTransition.zero_of_nonpos (by
    rw [sub_nonpos, div_le_one hu₁0]; linarith)
  have hw1 : ∀ u, u₁ ≤ u → wt u = 1 := fun u hu => smoothTransition.one_of_one_le (by
    rw [le_sub_iff_add_le, le_div_iff₀ hu₁0]; linarith)
  set n : ℝ → ℝ × ℝ × ℝ := fun u =>
    (1, σ * ((1 - wt u) * r + wt u * (1 - u)), σ * (a * r * (1 - wt u))) with hn
  have hnc : ContDiff ℝ ∞ n := contDiff_const.prodMk
    ((contDiff_const.mul (((contDiff_const.sub hwc).mul contDiff_const).add
      (hwc.mul (contDiff_const.sub contDiff_id)))).prodMk
      (contDiff_const.mul (contDiff_const.mul (contDiff_const.sub hwc))))
  have hside : ∀ u, u < 1 → 0 < σ * (n u).2.1 := fun u hu => by
    show 0 < σ * (σ * ((1 - wt u) * r + wt u * (1 - u)))
    rw [← mul_assoc, hσ, one_mul]
    rcases (smoothTransition.nonneg (2 * u / u₁ - 1)).eq_or_lt with h | h
    · simp only [hw, ← h]
      linarith
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 (smoothTransition.le_one _)) hr0.le)
        (mul_pos h (sub_pos.2 hu))
  have hn1 : ∀ u, u₁ ≤ u → n u = (1, σ * (1 - u), 0) := fun u hu => by
    simp [hn, hw1 u hu]
  have hlean : ∀ u ∈ Ico u₁ 1, 0 < sideLean above (n u) := fun u hu => by
    rw [sideLean, hn1 u hu.1]
    show 0 < σ * (σ * (1 - u) - columnSlot above * 0)
    rw [mul_zero, sub_zero, ← mul_assoc, hσ, one_mul]
    linarith [hu.2]
  have hdP := fun u => hasDerivAt_columnPath (above := above) hηc hgc u
  have hsc : ∀ u ∈ Ioo (0 : ℝ) 1, φ u ∈ Ioo s₀ 1 := fun u hu =>
    ⟨by simpa [hφ] using hφlt hu.1, by simpa [hφ] using hφlt hu.2⟩
  refine ⟨η, g, n, ⟨⟨hηc, hgc, hnc, ?_, fun u hu => ⟨hg0 u hu.2, hdown u hu.1 (hu.2.trans_lt hu₁1)⟩,
    fun u hu => ?_, fun u hu => ?_, hmono.monotoneOn _, ?_, ?_, ?_, hrise 1 hu₁1, fun u hu => ?_,
    fun x hx y hy e => ?_, ?_, ?_, fun u hu => ?_, fun u hu => ?_⟩, fun u hu => hrise u hu.1,
    fun u hu => hlean u ⟨hu.1.le, hu.2⟩, fun u hu => hside u hu.2⟩,
    fun u hu => hηeq u hu.1⟩
  · rw [hηeq 0 le_rfl]
    simp [hφ, h4]
    ring
  · rw [hηeq u hu.1.le, ← mul_assoc, hσ, one_mul]
    exact ⟨startCoord_pos hm hmR hΛ ⟨hs₀.1.trans (hsc u hu).1, (hsc u hu).2⟩,
      h4 ▸ startCoord_lt hm hmR hΛ hs₀.1 (hsc u hu).1 (hsc u hu).2⟩
  · have h0 : 0 ≤ u := hu₁0.le.trans hu.1
    have hge : s₁ ≤ φ u := by
      rw [← hu₁']
      simp only [hφ]
      nlinarith [hu.1]
    rw [hηeq u h0, abs_mul, hσdef, abs_columnSide, one_mul,
      abs_of_nonneg (startCoord_nonneg hm hmR hΛ
        ⟨hs₀.1.trans (hs₀.2.trans_le hge), (hφmem u ⟨h0, hu.2⟩).2⟩)]
    exact (startCoord_le hm hmR hΛ (hs₀.1.trans hs₀.2) hge (hφmem u ⟨h0, hu.2⟩).2).trans hlow
  · exact div_self (expNegInvGlue.pos_of_pos (sub_pos.2 hu₁1)).ne'
  · rw [hηeq 1 zero_le_one, show φ 1 = 1 by simp [hφ], startCoord_one, mul_zero]
  · rw [hηd zero_le_one (d := 0) (by
      rw [show φ 1 = 1 by simp [hφ]]; exact hasDerivAt_startCoord_one hm hmR), zero_mul, mul_zero]
  · rcases le_or_gt u u₁ with h | h
    · exact Or.inl (right_ne_zero_of_mul (hdown u hu.1 (h.trans_lt hu₁1)).ne)
    · exact Or.inr (hrise u h).ne'
  · have e1 : g x = g y := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
    have e2 : η x = η y := congrArg Prod.fst e
    rcases le_or_gt x u₁ with h | h <;> rcases le_or_gt y u₁ with h' | h'
    · rw [hηeq x hx.1, hηeq y hy.1] at e2
      have e3 := mul_left_cancel₀ (show σ ≠ 0 from fun h0 => by simp [h0] at hσ) e2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact (startCoord_lt hm hmR hΛ (hs₀.1.trans_le (hφmem x hx).1) (hφlt hlt)
          ((hφlt (h'.trans_lt hu₁1)).trans_eq (by simp [hφ]))).ne' e3
      · exact (startCoord_lt hm hmR hΛ (hs₀.1.trans_le (hφmem y hy).1) (hφlt hlt)
          ((hφlt (h.trans_lt hu₁1)).trans_eq (by simp [hφ]))).ne e3
    · exact absurd ((hg0 x h).symm.trans e1) (hgpos y h').ne
    · exact absurd ((hg0 y h').symm.trans e1.symm) (hgpos x h).ne
    · exact hgmono.injOn h.le h'.le e1
  · have hev : ∀ᶠ u in 𝓝[Icc 0 1] (0 : ℝ), 1 / 8 < σ * η u ∧ u ≤ u₁ / 2 :=
      mem_nhdsWithin_of_mem_nhds (Filter.inter_mem
        (((hηc.continuous.const_smul σ).continuousAt).eventually (lt_mem_nhds (by
          show 1 / 8 < σ • η 0
          rw [hηeq 0 le_rfl, smul_eq_mul, ← mul_assoc, hσ, one_mul]
          simp [hφ, h4]
          norm_num)))
        (Iic_mem_nhds (by linarith)))
    filter_upwards [hev] with u hu
    rw [viewerVec_frameAngle a hu.1]
    simp only [hn, hw0 u hu.2, hr, hσdef]
    ext <;> simp <;> ring
  · simp [hn1 1 hu₁1.le]
  · rw [(hdP u).deriv]
    rcases le_or_gt u u₁ with h | h
    · rw [hgd0 u h, mul_zero]
      exact linearIndependent_vertical
        (right_ne_zero_of_mul (hdown u hu.1 (h.trans_lt hu₁1)).ne)
        (right_ne_zero_of_mul (hside u (h.trans_lt hu₁1)).ne')
    · rcases hu.2.eq_or_lt with rfl | h1
      · rw [hn1 1 hu₁1.le, LinearIndependent.pair_iff]
        intro x y e
        have e0 := congrArg Prod.fst e
        have e2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
        simp at e0 e2
        have hx0 : x = 0 := e2.resolve_right (hrise 1 h).ne'
        exact ⟨hx0, by simpa [hx0] using e0⟩
      · exact linearIndependent_of_sideLean (Or.inr (hrise u h).ne') (hlean u ⟨h.le, h1⟩).ne'
  · refine ⟨fun _ => hside u hu.2, fun hne => ?_⟩
    rcases le_or_gt u u₁ with h | h
    · exact absurd (hg0 u h) hne
    · exact (hlean u ⟨h.le, hu.2⟩).le

end DefectTQFT.FRS

end
