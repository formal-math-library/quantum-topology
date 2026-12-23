/-
A function on the whole manifold with regular zeros that cuts out a given surface.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Minimal.Exterior
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.EndLevel
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.ProductNeighbourhood
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Regular

/-!
# A global function with regular zeros through a surface

To move a surface into general position with the core of a tube it is written as an open part of
the zero set of a smooth function on the whole closed manifold all of whose zeros are regular: in
a product neighbourhood this function vanishes also on a parallel level at a regular height, and
away from it it is one.

## Main results

* `Manifold3.CyclicSurgery.exists_function_regular_zeros`
-/

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped Manifold ContDiff

namespace Manifold3.CyclicSurgery

open Canon

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W]
  [IsManifold (𝓡 3) ∞ W] [CompactSpace W] [T2Space W]

/-- A smooth two-sided surface of a closed manifold is, in an open set, the zero set of a smooth
function on the manifold with regular zeros only. -/
theorem exists_function_regular_zeros {A : Set W}
    (hA : letI := spaceHalfCharts W; haveI := isManifold_spaceHalfCharts W
      IsSmoothTwoSidedSurface A) :
    ∃ (h : W → ℝ) (O : Set W), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h ∧
      (∀ y, h y = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h y ≠ 0) ∧ IsOpen O ∧
      A = {x ∈ O | h x = 0} := by
  obtain ⟨hAc, U, f, hU, hf, hAU, hreg⟩ := isSmoothTwoSidedSurface_spaceHalfCharts_iff.1 hA
  let := spaceHalfCharts W
  have := isManifold_spaceHalfCharts W
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) W
  have hbd : (𝓡∂ 3).boundary W = ∅ := boundary_halfSpaceChartedSpace (𝓡 3) _
  have hint : (𝓡∂ 3).interior W = univ := by
    rw [← (𝓡∂ 3).compl_boundary, hbd, compl_empty]
  obtain ⟨ε, r, c, hε, hc, hcU, hAc', -, hfc, hc₀, -⟩ :=
    IsSmoothTwoSidedSurface.exists_productNeighbourhood_of_isCompact hA.1.isCompact hU
      (contMDiffOn_spaceHalfCharts hf) hAU fun x hx => by
        obtain ⟨v, hv⟩ := hreg x hx
        exact ⟨_, fun hb => absurd hb (hbd ▸ notMem_empty x),
          fun h0 => hv ((mfderiv_spaceHalfCharts_apply hU hf (hAU.le hx).1
            v).trans h0)⟩
  -- a height that is no critical value
  have hnull := volume_image_critical_interior_eq_zero hU (contMDiffOn_spaceHalfCharts hf)
  obtain ⟨a, ⟨ha1, ha2⟩, hacrit⟩ : ∃ a ∈ Ioo (1 / 8 : ℝ) (1 / 4),
      -(ε * a) ∉ f '' {x ∈ U | x ∈ (𝓡∂ 3).interior W ∧ mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f x = 0} := by
    by_contra! hall
    have hsub : Ioo (-(ε * (1 / 4))) (-(ε * (1 / 8))) ⊆
        f '' {x ∈ U | x ∈ (𝓡∂ 3).interior W ∧ mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f x = 0} := fun y hy => by
      have h := hall (-(y / ε))
        ⟨by rw [← neg_div, lt_div_iff₀ hε]; linarith [hy.2],
          by rw [← neg_div, div_lt_iff₀ hε]; linarith [hy.1]⟩
      rwa [mul_neg, neg_neg, mul_div_cancel₀ _ hε.ne'] at h
    have h0 := le_antisymm ((measure_mono hsub).trans hnull.le) bot_le
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h0
    linarith
  obtain ⟨σ, hσ, hσid, hσ1, -, -, -, hσ0⟩ := exists_signProfile
  set q : ℝ → ℝ := fun t => 8 * (t * (t + a))
  set ψ : ℝ → ℝ := fun t => σ (q t)
  have hψ : ContDiff ℝ ∞ ψ :=
    hσ.comp (contDiff_const.mul (contDiff_id.mul (contDiff_id.add contDiff_const)))
  have hψ1 : ∀ t : ℝ, 1 / 2 ≤ |t| → ψ t = 1 := fun t ht => hσ1 _ (by
    rcases le_abs'.1 ht with h | h <;> simp only [q] <;> nlinarith)
  have hψ0 : ∀ t, ψ t = 0 ↔ t = 0 ∨ t = -a := fun t => by
    simp [ψ, q, hσ0, eq_neg_iff_add_eq_zero]
  have hψd : ∀ t, ψ t = 0 → deriv ψ t ≠ 0 := fun t ht => by
    have hev : ψ =ᶠ[𝓝 t] q := by
      have hq0 : q t = 0 := (hσ0 _).1 ht
      have : ∀ᶠ s in 𝓝 t, |q s| < 1 / 2 :=
        ((show Continuous fun s => |q s| by fun_prop).tendsto t).eventually_lt_const
          (by simp [hq0])
      exact this.mono fun s hs => hσid _ hs.le
    have hd : HasDerivAt q (8 * (2 * t + a)) t := by
      have := ((hasDerivAt_id t).mul ((hasDerivAt_id t).add_const a)).const_mul (8 : ℝ)
      refine this.congr_deriv ?_
      simp only [id]
      ring
    rw [hev.deriv_eq, hd.deriv]
    rcases (hψ0 t).1 ht with rfl | rfl <;> intro h <;> linarith
  -- the function is one away from the middle half of the product
  set K := c '' (univ ×ˢ {t : Ioo (-1 : ℝ) 1 | |(t : ℝ)| ≤ 1 / 2})
  have hK : IsClosed K := by
    have : CompactSpace A := isCompact_iff_compactSpace.1 hA.1.isCompact
    refine ((isCompact_univ.prod ?_).image hc.continuous).isClosed
    refine IsEmbedding.subtypeVal.isCompact_iff.2 ?_
    convert isCompact_Icc (a := -(1 / 2 : ℝ)) (b := 1 / 2)
    ext t
    simp only [mem_image, mem_ofPred_eq, mem_Icc]
    exact ⟨fun ⟨s, hs, hst⟩ => hst ▸ abs_le.1 hs,
      fun ht => ⟨⟨t, by linarith [ht.1], by linarith [ht.2]⟩, abs_le.2 ht, rfl⟩⟩
  classical
  set h : W → ℝ := fun y => if y ∈ range c then ψ (f y / ε) else 1
  have hh : ∀ s t, h (c (s, t)) = ψ t := fun s t => by
    simp only [h, if_pos (mem_range_self (s, t)), (hfc s t).2, mul_div_cancel_left₀ _ hε.ne']
  have hout : ∀ y ∉ K, h y = 1 := fun y hy => by
    by_cases hyc : y ∈ range c
    · obtain ⟨⟨s, t⟩, rfl⟩ := hyc
      rw [hh]
      exact hψ1 _ (le_of_not_ge fun ht => hy ⟨(s, t), ⟨mem_univ _, ht⟩, rfl⟩)
    · exact if_neg hyc
  have hin : ∀ y ∈ range c, h =ᶠ[𝓝 y] ψ ∘ fun x => f x / ε := fun y hy =>
    eventually_of_mem (hc.isOpen_range.mem_nhds hy) fun x hx => if_pos hx
  have hfd : ∀ y ∈ range c, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun x => f x / ε) y := fun y hy => by
    simp only [div_eq_mul_inv]
    exact (hf.contMDiffAt (hU.mem_nhds (hcU hy))).mul contMDiffAt_const
  set O := c '' (univ ×ˢ {t : Ioo (-1 : ℝ) 1 | -a < (t : ℝ)})
  refine ⟨h, O, fun y => ?_, fun y hy hd0 => ?_,
    hc.isOpenMap _ (isOpen_univ.prod (isOpen_lt continuous_const continuous_subtype_val)), ?_⟩
  · by_cases hy : y ∈ range c
    · exact ((hψ.contMDiff (f := ψ) _).comp y (hfd y hy)).congr_of_eventuallyEq (hin y hy)
    · exact contMDiffAt_const.congr_of_eventuallyEq (eventually_of_mem
        (hK.isOpen_compl.mem_nhds fun hyK => hy (image_subset_range _ _ hyK)) hout)
  · obtain ⟨⟨s, t⟩, rfl⟩ : y ∈ range c := by_contra fun hyc => by
      simp only [h, if_neg hyc] at hy
      exact one_ne_zero hy
    rw [hh] at hy
    have hyU : c (s, t) ∈ U := hcU (mem_range_self _)
    have hfne : mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (c (s, t)) ≠ 0 := fun h0 => by
      rcases (hψ0 _).1 hy with ht | ht
      · have hys : c (s, t) ∈ A := hAU.ge ⟨hyU, by rw [(hfc s t).2, ht, mul_zero]⟩
        obtain ⟨v, hv⟩ := hreg _ hys
        refine hv ((mfderiv_spaceHalfCharts_apply hU hf hyU v).trans ?_)
        rw [h0]
        rfl
      · refine hacrit ⟨c (s, t), ⟨hyU, hint ▸ mem_univ _, h0⟩, ?_⟩
        rw [(hfc s t).2, ht]
        ring
    refine hfne (ContinuousLinearMap.ext fun v => ?_)
    obtain ⟨u, rfl⟩ := ((isLocalDiffeomorph_id_spaceHalfCharts W).mfderivToContinuousLinearEquiv
      (by simp) (c (s, t))).surjective v
    have hcomp := mfderiv_comp (c (s, t)) ((hψ.contMDiff (f := ψ) _).mdifferentiableAt (by simp))
      ((hfd _ (mem_range_self _)).mdifferentiableAt (by simp))
    rw [← (hin _ (mem_range_self _)).mfderiv_eq, hd0, mfderiv_eq_fderiv] at hcomp
    have h1 := (DFunLike.congr_fun hcomp u).symm
    have h2 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun x => f x / ε) (c (s, t))
        (ε⁻¹ • mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (c (s, t))) := by
      have := ((hf.contMDiffAt (hU.mem_nhds hyU)).mdifferentiableAt
        (by simp)).hasMFDerivAt.const_smul ε⁻¹
      exact this.congr_of_eventuallyEq
        (Eventually.of_forall fun x => by simp [div_eq_inv_mul])
    rw [h2.mfderiv] at h1
    have h3 : deriv ψ (f (c (s, t)) / ε) ≠ 0 := hψd _ (by
      rw [(hfc s t).2, mul_div_cancel_left₀ _ hε.ne']
      exact hy)
    rw [show (fderiv ℝ ψ (f (c (s, t)) / ε)) = ContinuousLinearMap.toSpanSingleton ℝ
      (deriv ψ (f (c (s, t)) / ε)) from toSpanSingleton_deriv.symm] at h1
    refine (mfderiv_spaceHalfCharts_apply hU hf hyU u).symm.trans ?_
    have h4 : (ε⁻¹ * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (c (s, t)) u)) *
        deriv ψ (f (c (s, t)) / ε) = 0 := h1
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h4).resolve_right h3)).resolve_left (inv_ne_zero hε.ne')
  · ext x
    constructor
    · intro hx
      obtain ⟨⟨s, t⟩, rfl⟩ := hAc' hx
      have ht : (t : ℝ) = 0 := by
        have := (hAU.le hx).2
        rw [(hfc s t).2] at this
        exact (mul_eq_zero.1 this).resolve_left hε.ne'
      exact ⟨⟨(s, t), ⟨mem_univ _, show -a < (t : ℝ) by rw [ht]; linarith⟩, rfl⟩,
        by rw [hh]; exact (hψ0 _).2 (Or.inl ht)⟩
    · rintro ⟨⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩, h0⟩
      rw [hh] at h0
      have ht0 : (t : ℝ) = 0 := ((hψ0 _).1 h0).resolve_right (ne_of_gt ht)
      exact hAU.ge ⟨hcU (mem_range_self _), by rw [(hfc s t).2, ht0, mul_zero]⟩

end Manifold3.CyclicSurgery

end
