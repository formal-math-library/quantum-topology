import Canon.Lemmas.RibbonGraph.RowSqueeze
import Canon.Lemmas.RibbonGraph.SpaceDrawing

/-!
# Motions of two strands

Two supported motions of space act on the column about two vertical strands: one changes the heights
near the strands, the other slides the strands to the right above some height.

## Main definitions

* `FieldTheoryResults.DGGPR.guideRoom`: the column.
* `FieldTheoryResults.DGGPR.slideShare`: how far the strands have slid at a height.

## Main results

* `FieldTheoryResults.DGGPR.exists_guideLift`, `FieldTheoryResults.DGGPR.exists_guideSlide`: the two motions.
-/

open scoped Manifold ContDiff Topology
open RibbonGraphB Set Filter Function

noncomputable section

namespace FieldTheoryResults.DGGPR

/-- **A supported motion along parallel lines**, between the identity and a change of the
parameter of the lines. -/
theorem exists_diffeomorph_reparam {A : ℝ × ℝ × ℝ → ℝ} (hA : ContDiff ℝ ∞ A)
    (hA1 : ∀ p, A p ∈ Icc (0 : ℝ) 1) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf' : ∀ t, 0 < deriv f t)
    (l : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) (e : ℝ × ℝ × ℝ) (he : l e = 1)
    (hAe : ∀ p (t : ℝ), A (p + t • e) = A p) {N : Set (ℝ × ℝ × ℝ)} (hN : IsCompact N)
    (h0 : ∀ p ∉ N, A p * (f (l p) - l p) = 0) :
    ∃ φ : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ),
      (∀ p, φ p = p + (A p * (f (l p) - l p)) • e) ∧
        spaceManifoldOrientation.Preserves spaceManifoldOrientation φ := by
  set c : ℝ × ℝ × ℝ → ℝ := fun p => A p * (f (l p) - l p) with hcdef
  have hc : ContDiff ℝ ∞ c := hA.mul ((hf.comp l.contDiff).sub l.contDiff)
  have hcd : Differentiable ℝ c := hc.differentiable (by simp)
  have hline : ∀ (p : ℝ × ℝ × ℝ) (t : ℝ), HasDerivAt (fun t : ℝ => p + t • e) e t := fun p t => by
    simpa using ((hasDerivAt_id t).smul_const e).const_add p
  have hd : ∀ p, -1 < fderiv ℝ c p e := fun p => by
    have h1 := (hcd (p + (0 : ℝ) • e)).hasFDerivAt.comp_hasDerivAt 0 (hline p 0)
    rw [zero_smul, add_zero] at h1
    have h2 : HasDerivAt (fun t : ℝ => l p + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add _
    have h3 : HasDerivAt (fun t => A p * (f (l p + t) - (l p + t)))
        (A p * (deriv f (l p + 0) * 1 - 1)) 0 :=
      (((hf.differentiable (by simp) _).hasDerivAt.comp (0 : ℝ) h2).sub h2).const_mul (A p)
    rw [h1.unique (h3.congr_of_eventuallyEq (Eventually.of_forall fun t => by
      simp [hcdef, hAe, he]))]
    rcases (hA1 p).1.eq_or_lt with h | h
    · rw [← h]
      norm_num
    · nlinarith [mul_pos h (hf' (l p + 0)), (hA1 p).2]
  have hF : ContDiff ℝ ∞ fun p => p + c p • e := contDiff_id.add (hc.smul contDiff_const)
  have hD : ∀ p v, fderiv ℝ (fun p => p + c p • e) p v = v + fderiv ℝ c p v • e := fun p v => by
    have h : HasFDerivAt (fun p => p + c p • e) _ p :=
      (hasFDerivAt_id p).add ((hcd p).hasFDerivAt.smul_const e)
    rw [h.fderiv]
    rfl
  have hdet : ∀ p, 0 < det3 (fderiv ℝ (fun p => p + c p • e) p (1, 0, 0))
      (fderiv ℝ (fun p => p + c p • e) p (0, 1, 0))
      (fderiv ℝ (fun p => p + c p • e) p (0, 0, 1)) := fun p => by
    have h1 := hd p
    have h2 : fderiv ℝ c p e = e.1 * fderiv ℝ c p (1, 0, 0) + e.2.1 * fderiv ℝ c p (0, 1, 0) +
        e.2.2 * fderiv ℝ c p (0, 0, 1) := by
      have : e = e.1 • ((1, 0, 0) : ℝ × ℝ × ℝ) + e.2.1 • ((0, 1, 0) : ℝ × ℝ × ℝ) +
          e.2.2 • ((0, 0, 1) : ℝ × ℝ × ℝ) := by
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
      conv_lhs => rw [this]
      simp only [map_add, map_smul, smul_eq_mul]
    simp only [hD, det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linarith
  have hinj : Injective fun p => p + c p • e := fun p q h => by
    have hq : q = p + (c p - c q) • e := by
      have h' : p + c p • e = q + c q • e := h
      rw [sub_smul, ← add_sub_assoc, h', add_sub_cancel_right]
    have hm : StrictMono fun t => t + c (p + t • e) := strictMono_of_deriv_pos fun t => by
      have h2 : HasDerivAt (fun t => t + c (p + t • e)) (1 + fderiv ℝ c (p + t • e) e) t :=
        (hasDerivAt_id t).add ((hcd _).hasFDerivAt.comp_hasDerivAt t (hline p t))
      rw [h2.deriv]
      linarith [hd (p + t • e)]
    have h2 : c p - c q = 0 := hm.injective (by
      show c p - c q + c (p + (c p - c q) • e) = 0 + c (p + (0 : ℝ) • e)
      rw [← hq, zero_smul, add_zero]
      ring)
    rw [h2, zero_smul, add_zero] at hq
    exact hq.symm
  obtain ⟨φ, hφ⟩ := exists_diffeomorph_of_det3_pos hF hinj hdet hN fun p hp => by
    rw [show c p = 0 from h0 p hp, zero_smul, add_zero]
  exact ⟨φ, fun p => congrFun hφ p, fun p => preservesAt_space_of_det3_pos (hφ ▸ hdet p)⟩

/-- The inside of the column of two strands up to the height `h`. -/
def guideRoom (h : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Ioo (0 : ℝ) 1 ×ˢ Ioo (1 / 4 : ℝ) 1 ×ˢ Ioo (-18) h

/-- **The lift of the heights** in the column of two strands. -/
theorem exists_guideLift {h r : ℝ} (hh : 0 < h) (hr : 0 < r) {K : ℝ → ℝ} (hK : ContDiff ℝ ∞ K)
    (hK' : ∀ u, deriv K u < 0) (hK1 : K 1 = -18) (hK0 : ∀ u, K u < 0) :
    ∃ (V : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ))
      (N : Set (ℝ × ℝ × ℝ)) (ξ : ℝ → ℝ),
      (IsCompact N ∧ N ⊆ guideRoom (h + r) ∧ ∀ x ∉ N, V x = x) ∧
      spaceManifoldOrientation.Preserves spaceManifoldOrientation V ∧
      (ContDiff ℝ ∞ ξ ∧ (∀ t, 0 < deriv ξ t) ∧ ξ (-18) = -18 ∧
        ∀ t ∈ Icc (h + r / 2 - r / 120) (h + 7 / 10 * r),
          ξ t = K (29 / 30 - (t - (h + r / 2)) * (2 / r))) ∧
      ∀ p : ℝ × ℝ × ℝ, p.1 ∈ Icc (3 / 8 : ℝ) (5 / 8) → p.2.1 ∈ Icc (9 / 25 : ℝ) (77 / 100) →
        V p = (p.1, p.2.1, ξ p.2.2) := by
  have hKd : Differentiable ℝ K := hK.differentiable (by simp)
  have hKa : StrictAnti K := strictAnti_of_deriv_neg hK'
  have hf : ContDiff ℝ ∞ fun t => K (29 / 30 - (t - (h + r / 2)) * (2 / r)) :=
    hK.comp (contDiff_const.sub ((contDiff_id.sub contDiff_const).mul contDiff_const))
  have hf' : ∀ t, 0 < deriv (fun t => K (29 / 30 - (t - (h + r / 2)) * (2 / r))) t := fun t => by
    have h1 : HasDerivAt (fun t => 29 / 30 - (t - (h + r / 2)) * (2 / r)) (-(1 * (2 / r))) t :=
      ((((hasDerivAt_id t).sub_const _).mul_const _).const_sub _)
    have h2 : HasDerivAt (fun t => K (29 / 30 - (t - (h + r / 2)) * (2 / r))) _ t :=
      (hKd _).hasDerivAt.comp t h1
    rw [h2.deriv]
    exact mul_pos_of_neg_of_neg (hK' _) (by have := div_pos two_pos hr; linarith)
  have hid : ∀ t : ℝ, 0 < deriv (fun t => t) t := fun t => by simp
  have hr2 : r * (2 / r) = 2 := mul_div_cancel₀ _ hr.ne'
  set b := h + r / 2 - r / 120 with hb
  have hb0 : 0 < b := by rw [hb]; linarith
  have hKb : K (29 / 30 - (b - (h + r / 2)) * (2 / r)) = K (59 / 60) := by
    congr 1
    rw [hb]
    linarith
  have hKb' : -18 < K (59 / 60) := hK1 ▸ hKa (by norm_num)
  obtain ⟨ξ₁, hs₁, hd₁, hl₁, hr₁⟩ := exists_smooth_increasing_glue contDiff_id hf hid hf'
    (a := (-18 + K (59 / 60)) / 2) (b := b) (by linarith [hK0 (59 / 60)])
    (by rw [hKb]; simp only [id]; linarith)
  have h7 : b < h + 7 / 10 * r := by rw [hb]; linarith
  obtain ⟨ξ, hs, hd, hl, hr'⟩ := exists_smooth_increasing_glue hs₁ contDiff_id hd₁ hid
    (a := h + 7 / 10 * r) (b := h + 9 / 10 * r) (by linarith)
    (by rw [hr₁ _ h7.le]; exact (hK0 _).trans (by simp only [id]; positivity))
  have hlow : ∀ t, t ≤ (-18 + K (59 / 60)) / 2 → ξ t = t := fun t ht => by
    rw [hl t (by linarith [hK0 (59 / 60)]), hl₁ t ht]
    rfl
  set A : ℝ × ℝ × ℝ → ℝ := fun p => plateau (1 / 8) (3 / 8) (5 / 8) p.1 *
    plateau (3 / 50) (9 / 25) (77 / 100) p.2.1 with hA
  set N : Set (ℝ × ℝ × ℝ) := Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Icc (3 / 10 : ℝ) (9 / 10) ×ˢ
    Icc ((-18 + K (59 / 60)) / 2) (h + 9 / 10 * r) with hN
  have hNc : IsCompact N := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have h0 : ∀ p ∉ N, A p * (ξ p.2.2 - p.2.2) = 0 := fun p hp => by
    simp only [hA]
    by_cases h1 : p.1 ≤ 3 / 8 - 1 / 8 ∨ 5 / 8 + 1 / 8 ≤ p.1
    · rw [plateau_eq_zero (by norm_num) h1, zero_mul, zero_mul]
    by_cases h2 : p.2.1 ≤ 9 / 25 - 3 / 50 ∨ 77 / 100 + 3 / 50 ≤ p.2.1
    · rw [plateau_eq_zero (by norm_num) h2, mul_zero, zero_mul]
    push Not at h1 h2
    rcases lt_or_ge p.2.2 ((-18 + K (59 / 60)) / 2) with h3 | h3
    · rw [hlow _ h3.le, sub_self, mul_zero]
    · rw [hr' _ (not_lt.1 fun h4 => hp ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩,
        ⟨by linarith [h2.1], by linarith [h2.2]⟩, h3, h4.le⟩)]
      simp
  obtain ⟨V, hV, hVo⟩ := exists_diffeomorph_reparam
    (((contDiff_plateau _ _ _).comp contDiff_fst).mul
      ((contDiff_plateau _ _ _).comp contDiff_snd.fst))
    (fun p => ⟨mul_nonneg (plateau_nonneg _ _ _ _) (plateau_nonneg _ _ _ _),
      mul_le_one₀ (plateau_le_one _ _ _ _) (plateau_nonneg _ _ _ _) (plateau_le_one _ _ _ _)⟩) hs hd
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (0, 0, 1) rfl
    (fun p t => by simp) hNc h0
  have hVe : ∀ p, V p = (p.1, p.2.1, p.2.2 + A p * (ξ p.2.2 - p.2.2)) := fun p => by
    rw [hV]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [hA]
  refine ⟨V, N, ξ, ⟨hNc, ?_, fun x hx => ?_⟩, hVo, ⟨hs, hd, ?_, fun t ht => ?_⟩, fun p h1 h2 => ?_⟩
  · rintro p ⟨h1, h2, h3⟩
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩,
      by linarith [h3.1], by linarith [h3.2]⟩
  · rw [hVe, h0 x hx, add_zero]
  · exact hlow _ (by linarith)
  · rw [hl t ht.2, hr₁ t ht.1]
  · rw [hVe]
    simp only [hA]
    rw [plateau_eq_one (by norm_num) h1.1 h1.2, plateau_eq_one (by norm_num) h2.1 h2.2]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp

/-- The share of the slide of two strands at a height. -/
def slideShare (h r t : ℝ) : ℝ :=
  smoothStep (1 / 3) (2 / 3) (2 / r * (t - h)) * (1 - smoothStep (h + 4 / 5 * r) (h + 9 / 10 * r) t)

variable {h r : ℝ}

theorem contDiff_slideShare : ContDiff ℝ ∞ (slideShare h r) :=
  ((contDiff_smoothStep _ _).comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
    (contDiff_const.sub (contDiff_smoothStep _ _))

theorem slideShare_eq (hr : 0 < r) {t : ℝ} (ht : t ≤ h + 4 / 5 * r) :
    slideShare h r t = smoothStep (1 / 3) (2 / 3) (2 / r * (t - h)) := by
  rw [slideShare, smoothStep_of_le (by linarith) ht, sub_zero, mul_one]

/-- **The slide of two strands** to the right. -/
theorem exists_guideSlide (hh : 0 < h) (hr : 0 < r) :
    ∃ (H : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ))
      (N : Set (ℝ × ℝ × ℝ)),
      (IsCompact N ∧ N ⊆ guideRoom (h + r) ∧ ∀ x ∉ N, H x = x) ∧
      spaceManifoldOrientation.Preserves spaceManifoldOrientation H ∧
      ∀ p : ℝ × ℝ × ℝ, p.1 ∈ Icc (3 / 8 : ℝ) (5 / 8) → p.2.1 ∈ Icc (9 / 25 : ℝ) (77 / 100) →
        H p = (p.1, p.2.1 + slideShare h r p.2.2 * (3 / 8 - p.2.1 / 3), p.2.2) := by
  have hf : ContDiff ℝ ∞ fun y : ℝ => 2 / 3 * y + 3 / 8 :=
    (contDiff_const.mul contDiff_id).add contDiff_const
  have hf' : ∀ y, 0 < deriv (fun y : ℝ => 2 / 3 * y + 3 / 8) y := fun y => by
    have h1 : HasDerivAt (fun y : ℝ => 2 / 3 * y + 3 / 8) (2 / 3 * 1) y :=
      ((hasDerivAt_id y).const_mul _).add_const _
    rw [h1.deriv]
    norm_num
  have hid : ∀ t : ℝ, 0 < deriv (fun t => t) t := fun t => by simp
  obtain ⟨w₁, hs₁, hd₁, hl₁, hr₁⟩ := exists_smooth_increasing_glue contDiff_id hf hid hf'
    (a := 3 / 10) (b := 9 / 25) (by norm_num) (by norm_num)
  obtain ⟨w, hs, hd, hl, hr'⟩ := exists_smooth_increasing_glue hs₁ contDiff_id hd₁ hid
    (a := 77 / 100) (b := 19 / 20) (by norm_num) (by rw [hr₁ _ (by norm_num)]; norm_num)
  set A : ℝ × ℝ × ℝ → ℝ := fun p => plateau (1 / 8) (3 / 8) (5 / 8) p.1 *
    slideShare h r p.2.2 with hA
  have hshare : ∀ t, slideShare h r t ∈ Icc (0 : ℝ) 1 := fun t => by
    have h1 := smoothStep_le_one (h + 4 / 5 * r) (h + 9 / 10 * r) t
    have h2 := smoothStep_nonneg (h + 4 / 5 * r) (h + 9 / 10 * r) t
    exact ⟨mul_nonneg (smoothStep_nonneg _ _ _) (by linarith),
      mul_le_one₀ (smoothStep_le_one _ _ _) (by linarith) (by linarith)⟩
  set N : Set (ℝ × ℝ × ℝ) := Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Icc (3 / 10 : ℝ) (19 / 20) ×ˢ
    Icc h (h + 9 / 10 * r) with hN
  have hNc : IsCompact N := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have h0 : ∀ p ∉ N, A p * (w p.2.1 - p.2.1) = 0 := fun p hp => by
    simp only [hA]
    by_cases h1 : p.1 ≤ 3 / 8 - 1 / 8 ∨ 5 / 8 + 1 / 8 ≤ p.1
    · rw [plateau_eq_zero (by norm_num) h1, zero_mul, zero_mul]
    push Not at h1
    by_cases h2 : p.2.2 ∈ Icc h (h + 9 / 10 * r)
    · rcases lt_or_ge p.2.1 (3 / 10) with h3 | h3
      · rw [hl _ (by linarith), hl₁ _ h3.le]
        simp
      · rw [hr' _ (not_lt.1 fun h4 => hp ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩,
          ⟨h3, h4.le⟩, h2⟩)]
        simp
    · have : slideShare h r p.2.2 = 0 := by
        rw [slideShare]
        rcases lt_or_ge p.2.2 h with h3 | h3
        · rw [smoothStep_of_le (by norm_num) (by nlinarith [div_pos two_pos hr]), zero_mul]
        · rw [smoothStep_of_ge (a := h + 4 / 5 * r) (by linarith)
            (not_lt.1 fun h4 => h2 ⟨h3, h4.le⟩), sub_self, mul_zero]
      rw [this, mul_zero, zero_mul]
  obtain ⟨H, hH, hHo⟩ := exists_diffeomorph_reparam
    (((contDiff_plateau _ _ _).comp contDiff_fst).mul (contDiff_slideShare.comp contDiff_snd.snd))
    (fun p => ⟨mul_nonneg (plateau_nonneg _ _ _ _) (hshare _).1,
      mul_le_one₀ (plateau_le_one _ _ _ _) (hshare _).1 (hshare _).2⟩) hs hd
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (0, 1, 0) rfl
    (fun p t => by simp) hNc h0
  have hHe : ∀ p, H p = (p.1, p.2.1 + A p * (w p.2.1 - p.2.1), p.2.2) := fun p => by
    rw [hH]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [hA]
  refine ⟨H, N, ⟨hNc, ?_, fun x hx => ?_⟩, hHo, fun p h1 h2 => ?_⟩
  · rintro p ⟨h1, h2, h3⟩
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩,
      by linarith [h3.1], by linarith [h3.2]⟩
  · rw [hHe, h0 x hx, add_zero]
  · rw [hHe, hl _ h2.2, hr₁ _ h2.1]
    simp only [hA]
    rw [plateau_eq_one (by norm_num) h1.1 h1.2]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    simp only [one_mul]
    ring

end FieldTheoryResults.DGGPR

end
