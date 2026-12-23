/-
Bands of two twice crossing graphs with the corner at angle zero prescribed.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandPair

/-!
# The corner of two twice crossing graphs

In positive bands two graphs whose difference rises through zero at `a` are, in other positive
bands, the cores and the graphs of `sin / 4`, with the crossing at `a` as the corner at angle zero.
So they form a band pair of which that corner is known.

## Main results

* `FloerAnalysis.Isotopy.IsTwoCrossing.deriv_left_pos`: the difference rises at its first zero.
* `FloerAnalysis.Isotopy.IsTwoCrossing.const_mul`: a positive multiple crosses twice at the same
  zeros.
* `FloerAnalysis.Isotopy.exists_isBandPair_corner`: the band pair with the corner at `a`.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function HeegaardFloer

noncomputable section

namespace FloerAnalysis.Isotopy

/-- A twice crossing function rises at its first zero. -/
theorem IsTwoCrossing.deriv_left_pos {φ : ℝ → ℝ} {a b : ℝ} (h : IsTwoCrossing φ a b) :
    0 < deriv φ a := by
  refine lt_of_le_of_ne (not_lt.1 fun hneg => ?_) h.deriv_left.symm
  have hd := ((h.contDiff.differentiable (by simp)) a).hasDerivAt
  have h1 := ((hasDerivAt_iff_tendsto_slope.1 hd).eventually (gt_mem_nhds hneg)).filter_mono
    (nhdsGT_le_nhdsNE a)
  obtain ⟨s, hs, hsI⟩ := (h1.and (Ioo_mem_nhdsGT h.lt)).exists
  rw [slope_def_field, h.eq_zero_left, sub_zero] at hs
  exact absurd hs (not_lt.2 (div_pos (h.pos s hsI) (sub_pos.2 hsI.1)).le)

/-- A positive multiple of a twice crossing function is one again. -/
theorem IsTwoCrossing.const_mul {φ : ℝ → ℝ} {a b c : ℝ} (h : IsTwoCrossing φ a b) (hc : 0 < c) :
    IsTwoCrossing (fun θ => c * φ θ) a b where
  contDiff := contDiff_const.mul h.contDiff
  periodic θ := congrArg (c * ·) (h.periodic θ)
  lt := h.lt
  lt_add := h.lt_add
  eq_zero_left := by simp [h.eq_zero_left]
  eq_zero_right := by simp [h.eq_zero_right]
  deriv_left := by
    rw [deriv_const_mul _ (h.contDiff.differentiable (by simp) _)]
    exact mul_ne_zero hc.ne' h.deriv_left
  deriv_right := by
    rw [deriv_const_mul _ (h.contDiff.differentiable (by simp) _)]
    exact mul_ne_zero hc.ne' h.deriv_right
  pos θ hθ := mul_pos hc (h.pos θ hθ)
  neg θ hθ := mul_neg_of_pos_of_neg hc (h.neg θ hθ)

variable {D : PointedDiagram} {G : Fin D.d → ℝ × ℝ → D.Surface}

/-- **Two graphs form a band pair with a known corner**: in positive bands off the basepoints, the
crossing where their difference rises is the corner at angle zero. -/
theorem exists_isBandPair_corner (hG : IsBandFamily (range D.w) G)
    (hpos : ∀ i, IsPositiveAt (G i) 0) {f g : Fin D.d → ℝ → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) (hfp : ∀ i, Periodic (f i) (2 * π))
    (hgp : ∀ i, Periodic (g i) (2 * π)) (hfb : ∀ i s, |f i s| < 1) (hgb : ∀ i s, |g i s| < 1)
    {a b : Fin D.d → ℝ} (hab : ∀ i, IsTwoCrossing (fun s => g i s - f i s) (a i) (b i))
    (hl : ∀ i, range (D.lower i) = range fun s => G i (s, f i s))
    (hu : ∀ i, range (D.upper i) = range fun s => G i (s, g i s)) :
    ∃ G', IsBandPair D G' ∧ ∀ i, G' i (0, 0) = G i (a i, f i (a i)) := by
  choose Φ A hΦ _ hsurj hΦd _ hΦ0 _ hA _ hAb hAp hAi _ hAd hA0 hAr using fun i =>
    exists_sineCoordinates (hf i) (hg i) (hfp i) (hgp i) (hfb i) (hgb i) (hab i)
      (c := 1 / 4) (by norm_num)
  have hband : ∀ i, IsBand (G i ∘ A i) := fun i =>
    (hG.isBand i).comp (hA i) (hAb i) (hAp i) (hAi i) (hAd i)
  have hdet : ∀ i, 0 < (fderiv ℝ (A i) (0, 0) (1, 0)).1 * (fderiv ℝ (A i) (0, 0) (0, 1)).2 -
      (fderiv ℝ (A i) (0, 0) (1, 0)).2 * (fderiv ℝ (A i) (0, 0) (0, 1)).1 := fun i => by
    set L := fderiv ℝ (A i) (0, 0)
    have hL : HasFDerivAt (A i) L (0, 0) :=
      ((hA i).differentiable (by simp)).differentiableAt.hasFDerivAt
    have hd : HasDerivAt (Φ i) (deriv (Φ i) 0) 0 :=
      (((hΦ i).differentiable (by simp)) 0).hasDerivAt
    have hcurve : ∀ {k h : ℝ → ℝ} {k' : ℝ}, k 0 = 0 → HasDerivAt k k' 0 → ContDiff ℝ ∞ h →
        (∀ u, A i (u, k u) = (Φ i u, h (Φ i u))) →
        L (1, k') = (deriv (Φ i) 0, deriv h (a i) * deriv (Φ i) 0) :=
      fun {k h k'} hk0 hk hh he => by
        have h1 := hL.comp_hasDerivAt_of_eq (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).prodMk hk)
          (by simp [hk0])
        have h2 : HasDerivAt (fun u => (Φ i u, h (Φ i u)))
            (deriv (Φ i) 0, deriv h (a i) * deriv (Φ i) 0) 0 :=
          hd.prodMk ((((hh.differentiable (by simp)) (a i)).hasDerivAt).comp_of_eq 0 hd
            (hΦ0 i).symm)
        exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun u => (he u).symm)).unique h2
    have e0 := hcurve (k := fun _ => 0) rfl (hasDerivAt_const 0 0) (hf i) (hA0 i)
    have e1 := hcurve (k := fun u => 1 / 4 * Real.sin u) (by simp)
      ((Real.hasDerivAt_sin 0).const_mul (1 / 4)) (hg i) (hAr i)
    rw [Real.cos_zero, mul_one] at e1
    have e2 : L (0, 1) = (4 : ℝ) • (L (1, 1 / 4) - L (1, 0)) := by
      rw [← map_sub, ← map_smul]
      norm_num
    have hrise : 0 < deriv (g i) (a i) - deriv (f i) (a i) := by
      rw [← deriv_fun_sub ((hg i).differentiable (by simp) _) ((hf i).differentiable (by simp) _)]
      exact (hab i).deriv_left_pos
    rw [e2, e0, e1]
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul, sub_self,
      mul_zero, sub_zero, ← sub_mul]
    have := hΦd i 0
    positivity
  refine ⟨fun i => G i ∘ A i,
    ⟨⟨hband, fun i j p q _ _ h => hG.eq_of_apply_eq i j _ _ (hAb i p) (hAb j q) h,
      fun i p _ => hG.notMem i _ (hAb i p)⟩,
    fun i => ((hG.isBand i).isPositiveAt_comp ((hA i).differentiable (by simp)).differentiableAt
      (hAb i _) (hdet i)).2 (hpos i), fun i => ?_, fun i => ?_⟩, fun i => ?_⟩
  · rw [hl]
    simp only [comp_apply, hA0]
    exact ((hsurj i).range_comp fun s => G i (s, f i s)).symm
  · rw [hu]
    simp only [comp_apply, lensHeight, show ∀ u : ℝ, Real.sin u / 4 = 1 / 4 * Real.sin u from
      fun u => by ring, hAr]
    exact ((hsurj i).range_comp fun s => G i (s, g i s)).symm
  · simp [hA0, hΦ0]

end FloerAnalysis.Isotopy

end
