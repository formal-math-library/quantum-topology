/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.MullerBasisProof.Corners.Recognition.Model
import Canon.Lemmas.Jordan.ConvexCell
import Canon.Lemmas.Jordan.Ladder
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarRegion

/-!
# The ring over a disc with a rim in two arcs

The ring between the small half-disc and the parabola is a disc whose rim is the parabola and a
path made of the two pieces of the axis and the small half-circle.  So a disc of a space, whose
rim is cut into two arcs with common ends, is an image of the ring, the two arcs being
parametrised as prescribed.

## Main statements

* `Skein.MullerBasisProof.exists_ringMap`: the map of the ring.
-/

open Set Metric Jordan Canon

noncomputable section

namespace Skein.MullerBasisProof

/-- The parameter of a point of the three sides of the ring rectangle other than the upper one. -/
private def rimParam (w : ℂ) : ℝ := 2 / Real.pi * w.re * (1 + 2 * w.im)

/-- The point with a given parameter on the three sides. -/
private def rimPoint (u : ℝ) : ℂ := ⟨Real.pi / 2 * (u / max 1 |u|), max 0 ((|u| - 1) / 2)⟩

/-- The three sides of the ring rectangle other than the upper one. -/
private def lowerRim : Set ℂ := ringRect ∩ {w | w.im = 0 ∨ |w.re| = Real.pi / 2}

/-- The upper side of the ring rectangle. -/
private def upperRim : Set ℂ := ringRect ∩ {w | w.im = 1}

private theorem rimPoint_rimParam {w : ℂ} (hw : w ∈ lowerRim) : rimPoint (rimParam w) = w := by
  obtain ⟨⟨hθ, hs⟩, hr⟩ := hw
  have hpi := Real.pi_pos
  have ha : |w.re| ≤ Real.pi / 2 := abs_le.2 hθ
  have hau : |rimParam w| = 2 / Real.pi * |w.re| * (1 + 2 * w.im) := by
    rw [rimParam, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 / Real.pi),
      abs_of_nonneg (by linarith [hs.1] : 0 ≤ 1 + 2 * w.im)]
  rcases hr with h | h
  · have h1 : |rimParam w| ≤ 1 := by
      rw [hau, h]
      simp only [mul_zero, add_zero, mul_one]
      rw [div_mul_eq_mul_div, div_le_one hpi]
      linarith
    refine Complex.ext ?_ ?_
    · simp only [rimPoint, max_eq_left h1, div_one]
      rw [rimParam, h]
      field_simp
      ring
    · simp only [rimPoint]
      rw [max_eq_left (by linarith), h]
  · have h1 : |rimParam w| = 1 + 2 * w.im := by
      rw [hau, h]
      field_simp
    refine Complex.ext ?_ ?_
    · simp only [rimPoint, h1, max_eq_right (show (1 : ℝ) ≤ 1 + 2 * w.im by linarith [hs.1])]
      have : (1 + 2 * w.im) ≠ 0 := by linarith [hs.1]
      rw [rimParam]
      field_simp
    · simp only [rimPoint, h1]
      rw [max_eq_right (by linarith [hs.1])]
      ring

private theorem rimPoint_mem {u : ℝ} (hu : u ∈ Icc (-3 : ℝ) 3) :
    rimPoint u ∈ lowerRim ∧ rimParam (rimPoint u) = u := by
  have hpi := Real.pi_pos
  have h3 : |u| ≤ 3 := abs_le.2 hu
  have hm : 0 < max 1 |u| := lt_max_of_lt_left one_pos
  have hq : abs (u / max 1 |u|) ≤ 1 := by
    rw [abs_div, abs_of_pos hm, div_le_one hm]
    exact le_max_right _ _
  have hre : |(rimPoint u).re| ≤ Real.pi / 2 := by
    show |Real.pi / 2 * (u / max 1 |u|)| ≤ _
    rw [abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 2)]
    exact mul_le_of_le_one_right (by positivity) hq
  refine ⟨⟨⟨abs_le.1 hre, le_max_left _ _, max_le zero_le_one (by linarith)⟩, ?_⟩, ?_⟩
  · rcases le_total |u| 1 with h | h
    · exact Or.inl (max_eq_left (by linarith))
    · refine Or.inr ?_
      show |Real.pi / 2 * (u / max 1 |u|)| = _
      rw [max_eq_right h, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 2), abs_div, abs_abs,
        div_self (by linarith : |u| ≠ 0), mul_one]
  · show 2 / Real.pi * (Real.pi / 2 * (u / max 1 |u|)) * (1 + 2 * max 0 ((|u| - 1) / 2)) = u
    rcases le_total |u| 1 with h | h
    · rw [max_eq_left h, max_eq_left (by linarith : (|u| - 1) / 2 ≤ 0)]
      field_simp
      ring
    · rw [max_eq_right h, max_eq_right (by linarith : 0 ≤ (|u| - 1) / 2)]
      have : |u| ≠ 0 := by linarith
      field_simp
      ring

private theorem rimParam_mem {w : ℂ} (hw : w ∈ lowerRim) :
    rimParam w ∈ Icc (-3 : ℝ) 3 ∧ (1 ≤ |rimParam w| ↔ |w.re| = Real.pi / 2) := by
  obtain ⟨⟨hθ, hs⟩, hr⟩ := hw
  have hpi := Real.pi_pos
  have ha : |w.re| ≤ Real.pi / 2 := abs_le.2 hθ
  have hau : |rimParam w| = 2 / Real.pi * |w.re| * (1 + 2 * w.im) := by
    rw [rimParam, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 / Real.pi),
      abs_of_nonneg (by linarith [hs.1] : 0 ≤ 1 + 2 * w.im)]
  have h1 : 2 / Real.pi * |w.re| ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one hpi]
    linarith
  refine ⟨abs_le.1 (hau.trans_le ?_), fun h => ?_, fun h => ?_⟩
  · calc 2 / Real.pi * |w.re| * (1 + 2 * w.im) ≤ 1 * (1 + 2 * w.im) :=
          mul_le_mul_of_nonneg_right h1 (by linarith [hs.1])
      _ ≤ 3 := by linarith [hs.2]
  · rcases hr with e | e
    · rw [hau, e, mul_zero, add_zero, mul_one, div_mul_eq_mul_div, le_div_iff₀ hpi] at h
      linarith
    · exact e
  · rw [hau, h]
    field_simp
    linarith [hs.1]

private theorem upperRim_spec {w : ℂ} (hw : w ∈ upperRim) :
    ringPoint w ∈ rectParabola ∧ ((ringPoint w).re = 0 ↔ |(ringPoint w).im| = 1) ∧
      (|w.re| = Real.pi / 2 → (ringPoint w).im = rimParam w / 3) := by
  obtain ⟨hw, h1⟩ := hw
  have hp := (ringPoint_sides hw).2.1.2 h1
  refine ⟨hp, ?_, fun h => ?_⟩
  · obtain ⟨e, hle⟩ := hp
    constructor
    · intro h0
      rw [h0, mul_zero] at e
      nlinarith [sq_abs (ringPoint w).im, abs_nonneg (ringPoint w).im]
    · intro h0
      rw [← sq_abs (ringPoint w).im, h0] at e
      linarith
  · have h1' : w.im = 1 := h1
    have hpi := Real.pi_pos
    rcases abs_choice w.re with e | e <;> rw [e] at h
    · rw [ringPoint, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, parabolaRadius,
        rimParam, h1', h, Real.sin_pi_div_two, Real.cos_pi_div_two]
      norm_num
    · rw [ringPoint, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, parabolaRadius,
        rimParam, h1',
        show w.re = -(Real.pi / 2) by linarith, Real.sin_neg, Real.cos_neg, Real.sin_pi_div_two,
        Real.cos_pi_div_two]
      norm_num

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- **The ring over a disc.**  Let the rim of the disc `G` be the union of two simple arcs, `p` on
`[-1, 1]` and `q` on `[-3, 3]`, which meet at the common ends `p (±1) = q (±3)` only.  Let the open
disc miss the set `B`, which has the ends of `p` and the points `q t`, `1 ≤ |t|`, and no other
points of the two arcs.  Then the ring goes one to one onto the disc, the parabola along `p`, the
small half-circle along the middle of `q`, and exactly its points on the axis into `B`. -/
theorem exists_ringMap {G : ℂ → X} (hG : IsDiscMap G) {p q : ℝ → X}
    (hp : ContinuousOn p (Icc (-1) 1)) (hpi : InjOn p (Icc (-1) 1))
    (hq : ContinuousOn q (Icc (-3) 3)) (hqi : InjOn q (Icc (-3) 3))
    (h₀ : p (-1) = q (-3)) (h₁ : p 1 = q 3)
    (hmeet : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-3 : ℝ) 3, p s = q t → |s| = 1)
    (hrim : G '' sphere 0 1 = p '' Icc (-1) 1 ∪ q '' Icc (-3) 3) {B : Set X}
    (hball : ∀ z ∈ ball (0 : ℂ) 1, G z ∉ B) (hpB : ∀ s ∈ Icc (-1 : ℝ) 1, (p s ∈ B ↔ |s| = 1))
    (hqB : ∀ t ∈ Icc (-3 : ℝ) 3, (q t ∈ B ↔ 1 ≤ |t|)) :
    ∃ f : ℂ → X, ContinuousOn f ringPiece ∧ InjOn f ringPiece ∧
      f '' ringPiece = G '' closedBall 0 1 ∧ (∀ z ∈ rectParabola, f z = p z.im) ∧
      (∀ θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2),
        f ((1 / 8 : ℝ) * Complex.exp (θ * Complex.I)) = q (2 / Real.pi * θ)) ∧
      ∀ z ∈ ringPiece, (f z ∈ B ↔ z.re = 0) := by
  have hpi' := Real.pi_pos
  set M := ringRect with hMdef
  have hMc : Convex ℝ M :=
    ((convex_Icc (-(Real.pi / 2)) (Real.pi / 2)).linear_preimage Complex.reLm).inter
      ((convex_Icc (0 : ℝ) 1).linear_preimage Complex.imLm)
  have hMk : IsCompact M := isCompact_Icc.reProdIm isCompact_Icc
  have hMi : interior M = Ioo (-(Real.pi / 2)) (Real.pi / 2) ×ℂ Ioo (0 : ℝ) 1 := by
    rw [hMdef, ringRect, Complex.interior_reProdIm, interior_Icc, interior_Icc]
  have hMne : (interior M).Nonempty :=
    ⟨⟨0, 1 / 2⟩, by rw [hMi]; exact ⟨⟨by linarith, by linarith⟩, by norm_num⟩⟩
  have hMJ := isJordanCurve_frontier_of_convex hMc hMk hMne
  have hfr : frontier M = lowerRim ∪ upperRim := by
    rw [hMk.isClosed.frontier_eq, hMi]
    ext w
    constructor
    · rintro ⟨hw, h⟩
      by_cases h1 : w.im = 1
      · exact Or.inr ⟨hw, h1⟩
      by_cases h0 : w.im = 0
      · exact Or.inl ⟨hw, Or.inl h0⟩
      refine Or.inl ⟨hw, Or.inr (le_antisymm (abs_le.2 hw.1) (not_lt.1 fun hlt => h ?_))⟩
      exact ⟨abs_lt.1 hlt, lt_of_le_of_ne hw.2.1 (Ne.symm h0), lt_of_le_of_ne hw.2.2 h1⟩
    · rintro (⟨hw, h | h⟩ | ⟨hw, h⟩) <;> refine ⟨hw, fun hi => ?_⟩
      · exact hi.2.1.ne' h
      · exact (abs_lt.2 hi.1).ne h
      · exact hi.2.2.ne h
  have hcl : IsClosed lowerRim ∧ IsClosed upperRim := by
    refine ⟨hMk.isClosed.inter ?_, hMk.isClosed.inter ?_⟩
    · exact (isClosed_eq Complex.continuous_im continuous_const).union
        (isClosed_eq Complex.continuous_re.abs continuous_const)
    · exact isClosed_eq Complex.continuous_im continuous_const
  set y : ℂ → ℝ := fun w => (ringPoint w).im
  have hy : ∀ w ∈ upperRim, y w ∈ Icc (-1 : ℝ) 1 := fun w hw => abs_le.1 (upperRim_spec hw).1.2
  have hsurj : y '' upperRim = Icc (-1 : ℝ) 1 := by
    refine Subset.antisymm (image_subset_iff.2 hy) fun t ht => ?_
    set z : ℂ := ⟨(1 - t ^ 2) / 4, t⟩
    have hzp : z ∈ rectParabola := ⟨by simp only [z]; ring, abs_le.2 ht⟩
    have hz0 : 0 ≤ z.re := by simp only [z]; nlinarith [ht.1, ht.2]
    have hzr : z ∈ ringPiece := ⟨hz0, le_trans (by norm_num) (quarter_le_norm hz0 hzp.1.ge),
      hzp.1.le⟩
    rw [← image_ringPoint] at hzr
    obtain ⟨w, hw, hwz⟩ := hzr
    exact ⟨w, ⟨hw, (ringPoint_sides hw).2.1.1 (hwz ▸ hzp)⟩, congrArg Complex.im hwz⟩
  have hqsurj : rimParam '' lowerRim = Icc (-3 : ℝ) 3 :=
    Subset.antisymm (image_subset_iff.2 fun w hw => (rimParam_mem hw).1) fun u hu =>
      ⟨_, (rimPoint_mem hu).1, (rimPoint_mem hu).2⟩
  set k₁ : ℂ → X := fun w => q (rimParam w)
  set k₂ : ℂ → X := fun w => p (y w)
  have hk₁c : ContinuousOn k₁ lowerRim :=
    hq.comp (by unfold rimParam; fun_prop) fun w hw => (rimParam_mem hw).1
  have hk₂c : ContinuousOn k₂ upperRim :=
    hp.comp (Complex.continuous_im.comp_continuousOn (continuousOn_ringPoint.mono fun w hw => hw.1))
      hy
  have hk₁i : InjOn k₁ lowerRim := fun v hv w hw e => by
    rw [← rimPoint_rimParam hv, ← rimPoint_rimParam hw,
      hqi (rimParam_mem hv).1 (rimParam_mem hw).1 e]
  have hk₂i : InjOn k₂ upperRim := fun v hv w hw e => by
    have e' : (ringPoint v).im = (ringPoint w).im := hpi (hy v hv) (hy w hw) e
    refine injOn_ringPoint hv.1 hw.1 (Complex.ext ?_ e')
    have a := (upperRim_spec hv).1.1
    have b := (upperRim_spec hw).1.1
    rw [e'] at a
    linarith
  have hcorner : ∀ w ∈ upperRim, |w.re| = Real.pi / 2 → k₁ w = k₂ w := by
    intro w hw h
    have e := (upperRim_spec hw).2.2 h
    have hl : w ∈ lowerRim := ⟨hw.1, Or.inr h⟩
    have h3 : |rimParam w| = 3 := by
      rw [rimParam, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 / Real.pi), h,
        show w.im = 1 from hw.2]
      norm_num
    show q (rimParam w) = p (ringPoint w).im
    rw [e]
    rcases abs_choice (rimParam w) with e' | e' <;> rw [e'] at h3
    · rw [h3]; norm_num [h₁]
    · rw [show rimParam w = -3 by linarith]; norm_num [h₀]
  have hint : ∀ w, w ∈ lowerRim → w ∈ upperRim → |w.re| = Real.pi / 2 := by
    rintro w ⟨-, h | h⟩ ⟨-, h'⟩
    · have h'' : w.im = 1 := h'
      rw [h] at h''
      exact absurd h'' zero_ne_one
    · exact h
  obtain ⟨k, hkc, hki, hk₁, hk₂⟩ := exists_glue_of_isClosed hcl.1 hcl.2 hk₁c hk₂c hk₁i hk₂i
    (fun w hw => hcorner w hw.2 (hint w hw.1 hw.2)) (by
      rintro _ ⟨⟨v, hv, rfl⟩, w, hw, e⟩
      have h1 := hmeet _ (hy w hw) _ (rimParam_mem hv).1 e
      have hθ : |w.re| = Real.pi / 2 :=
        (ringPoint_sides hw.1).2.2.1 ((upperRim_spec hw).2.1.2 h1)
      exact ⟨w, ⟨⟨hw.1, Or.inr hθ⟩, hw⟩, (hcorner w hw hθ).trans e⟩)
  rw [← hfr] at hkc hki
  have hkimg : k '' frontier M = G '' sphere 0 1 := by
    rw [hfr, image_union, hk₁.image_eq, hk₂.image_eq, hrim, ← hsurj, ← hqsurj, image_image,
      image_image, union_comm]
  -- back into the round disc
  have hGs : ContinuousOn G (sphere 0 1) := hG.continuousOn.mono sphere_subset_closedBall
  have hGsi : InjOn G (sphere 0 1) := hG.injOn.mono sphere_subset_closedBall
  set g := Function.invFunOn G (sphere (0 : ℂ) 1)
  have hkmem : MapsTo k (frontier M) (G '' sphere 0 1) := fun w hw => by
    rw [← hkimg]
    exact mem_image_of_mem k hw
  have hgk : ∀ w ∈ frontier M, G (g (k w)) = k w := fun w hw => Function.invFunOn_eq (hkmem hw)
  have hgc : ContinuousOn (g ∘ k) (frontier M) :=
    (Jordan.continuousOn_invFunOn (isCompact_sphere 0 1) hGs hGsi).comp hkc hkmem
  have hgi : InjOn (g ∘ k) (frontier M) := fun v hv w hw e => hki hv hw (by
    rw [← hgk v hv, ← hgk w hw, show g (k v) = g (k w) from e])
  have hgimg : (g ∘ k) '' frontier M = sphere 0 1 := by
    rw [image_comp, hkimg]
    refine Subset.antisymm ?_ fun z hz =>
      ⟨G z, mem_image_of_mem G hz, hGsi.leftInvOn_invFunOn hz⟩
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact Function.invFunOn_mem ⟨z, hz, rfl⟩
  obtain ⟨H, hHc, hHi, hHimg, hHeq⟩ :=
    exists_homeomorph_cell hMJ (isJordanCurve_sphere one_pos) hgc hgi hgimg
  rw [cell_frontier_of_convex hMc hMk hMne] at hHc hHi hHimg
  rw [cell, inside_sphere one_pos, ball_union_sphere] at hHimg
  have hHball : ∀ w ∈ M, w ∉ frontier M → H w ∈ ball (0 : ℂ) 1 := by
    intro w hw hwf
    have hm : H w ∈ closedBall (0 : ℂ) 1 := hHimg ▸ mem_image_of_mem H hw
    refine mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hm) fun e => hwf ?_)
    obtain ⟨v, hv, hv'⟩ := (hgimg ▸ mem_sphere_zero_iff_norm.2 e : H w ∈ (g ∘ k) '' frontier M)
    rw [← hHeq hv] at hv'
    exact hHi hw (hMk.isClosed.frontier_subset hv) hv'.symm ▸ hv
  have hGH : ∀ w ∈ frontier M, G (H w) = k w := fun w hw => by rw [hHeq hw]; exact hgk w hw
  set inv := Function.invFunOn ringPoint M
  have hinv : ∀ z ∈ ringPiece, inv z ∈ M ∧ ringPoint (inv z) = z := fun z hz => by
    rw [← image_ringPoint] at hz
    exact ⟨Function.invFunOn_mem hz, Function.invFunOn_eq hz⟩
  have hinv' : ∀ w ∈ M, inv (ringPoint w) = w := fun w hw =>
    injOn_ringPoint.leftInvOn_invFunOn hw
  have hinvimg : inv '' ringPiece = M :=
    Subset.antisymm (image_subset_iff.2 fun z hz => (hinv z hz).1) fun w hw =>
      ⟨_, ringPoint_mem hw, hinv' w hw⟩
  have hinvc : ContinuousOn inv ringPiece := by
    rw [← image_ringPoint]
    exact Jordan.continuousOn_invFunOn hMk continuousOn_ringPoint injOn_ringPoint
  have hHmaps : MapsTo H M (closedBall (0 : ℂ) 1) := fun w hw => hHimg ▸ mem_image_of_mem H hw
  refine ⟨G ∘ H ∘ inv, (hG.continuousOn.comp hHc hHmaps).comp hinvc fun z hz => (hinv z hz).1,
    fun z hz z' hz' e => ?_, ?_, fun z hz => ?_, fun θ hθ => ?_, fun z hz => ?_⟩
  · obtain ⟨a, a'⟩ := hinv z hz
    obtain ⟨b, b'⟩ := hinv z' hz'
    rw [← a', ← b', hHi a b (hG.injOn (hHmaps a) (hHmaps b) e)]
  · rw [image_comp, image_comp, hinvimg, hHimg]
  · have hz0 : 0 ≤ z.re := by nlinarith [hz.1, sq_abs z.im, abs_nonneg z.im, hz.2]
    have hzr : z ∈ ringPiece :=
      ⟨hz0, le_trans (by norm_num) (quarter_le_norm hz0 hz.1.ge), hz.1.le⟩
    obtain ⟨hw, hwz⟩ := hinv z hzr
    have hwu : inv z ∈ upperRim := ⟨hw, (ringPoint_sides hw).2.1.1 (hwz.symm ▸ hz)⟩
    show G (H (inv z)) = _
    rw [hGH _ (hfr ▸ Or.inr hwu), hk₂ hwu]
    exact congrArg p (congrArg Complex.im hwz)
  · set w : ℂ := ⟨θ, 0⟩
    have hw : w ∈ M := ⟨hθ, le_rfl, zero_le_one⟩
    have hwz : ringPoint w = (1 / 8 : ℝ) * Complex.exp (θ * Complex.I) := by
      simp [ringPoint, w]
    have hwl : w ∈ lowerRim := ⟨hw, Or.inl rfl⟩
    show G (H (inv _)) = _
    rw [← hwz, hinv' w hw, hGH _ (hfr ▸ Or.inl hwl), hk₁ hwl]
    show q (rimParam w) = _
    simp [rimParam, w]
  · obtain ⟨hw, hwz⟩ := hinv z hz
    conv_rhs => rw [← hwz, (ringPoint_sides hw).2.2]
    show G (H (inv z)) ∈ B ↔ _
    by_cases hwf : inv z ∈ frontier M
    · rw [hGH _ hwf]
      rw [hfr] at hwf
      rcases hwf with hl | hu
      · rw [hk₁ hl]
        exact (hqB _ (rimParam_mem hl).1).trans (rimParam_mem hl).2
      · rw [hk₂ hu]
        exact (hpB _ (hy _ hu)).trans ((upperRim_spec hu).2.1.symm.trans
          (ringPoint_sides hw).2.2)
    · refine iff_of_false (hball _ (hHball _ hw hwf)) fun h => hwf ?_
      rw [hfr]
      exact Or.inl ⟨hw, Or.inr h⟩

end Skein.MullerBasisProof
