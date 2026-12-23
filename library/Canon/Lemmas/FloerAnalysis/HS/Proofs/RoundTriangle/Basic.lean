/-
First lemmas: the triangle at a round circle.
-/
import Canon.Lemmas.FloerAnalysis.HS.Proofs.StrandTriangle
import Canon.Lemmas.FloerAnalysis.HS.RoundBand

/-!
# The triangle at a round circle: first lemmas

## Main results

* `FloerAnalysis.HS.isPositive_flip_roundBand`: the turned band is positive.
-/

open Set Filter Topology Function Metric Complex
open FloerAnalysis.Isotopy HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.HS

variable {k p q p' q' R δ c : ℝ}

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {ψ : ℂ → S}
  {O : Set ℂ}

/-- **Turned shifted round coordinates are positive.**  The height is shifted by a periodic
function of the angle that is stationary at the angle zero. -/
theorem isPositive_flip_roundPoint_add (h : BP.IsDisc ψ O) (hR : 0 < R) (hδ : 0 < δ) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hgp : Periodic g (2 * π)) (hg0 : HasDerivAt g 0 0)
    (hO : ∀ θ y, |y| ≤ 2 → roundPoint k R δ (θ, y + g θ) ∈ O) :
    IsPositiveAt (flipBand fun p : ℝ × ℝ =>
      ψ (roundPoint k R δ (p.1, heightClamp p.2 + g p.1))) 0 := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real _
  have hband := isBand_roundPoint_add h hR hδ hg hgp hO
  rw [hband.isPositive_flipBand, IsPositiveAt, bandArea, not_lt]
  set Γ : ℝ × ℝ → ℂ := fun r => roundPoint k R δ (r.1, heightClamp r.2 + g r.1)
  set z := Γ (0, 0) with hz
  have hzO : z ∈ O := hO 0 _ (abs_heightClamp_le _)
  have hpos := h.det_pos z hzO
  have hd := (h.mdifferentiableAt hzO).hasMFDerivAt.2
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, modelWithCornersSelf_coe,
    range_id, PartialEquiv.refl_coe, PartialEquiv.refl_symm, comp_id] at hd
  obtain ⟨A, hA, hd1⟩ : ∃ A : ℂ →L[ℝ] ℂ, 0 < A.det ∧ HasFDerivAt (chartAt ℂ (ψ z) ∘ ψ) A z :=
    ⟨_, hpos, hd.hasFDerivAt Filter.univ_mem⟩
  set c := g 0
  have hroot : 0 < √(R ^ 2 + (δ * c) ^ 2) := Real.sqrt_pos.2 (by positivity)
  set e := δ + δ * (δ * c) / √(R ^ 2 + (δ * c) ^ 2) with he
  have hρ : HasDerivAt (fun y : ℝ => roundRadius R δ y) e c := by
    have h1 : HasDerivAt (fun y : ℝ => δ * y) δ c := by
      simpa using (hasDerivAt_id c).const_mul δ
    have h2 := (((h1.pow 2).const_add (R ^ 2)).sqrt
      (show R ^ 2 + (δ * c) ^ 2 ≠ 0 from
          (add_pos_of_pos_of_nonneg (pow_pos hR 2) (sq_nonneg (δ * c))).ne'))
    refine (h1.add h2).congr_deriv ?_
    rw [he]
    simp
    field_simp
  have he0 : 0 < e := by
    have hlt : |δ * c| < √(R ^ 2 + (δ * c) ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_left _ (pow_pos hR 2))
    rw [he, show δ + δ * (δ * c) / √(R ^ 2 + (δ * c) ^ 2) =
      δ * (√(R ^ 2 + (δ * c) ^ 2) + δ * c) / √(R ^ 2 + (δ * c) ^ 2) by field_simp]
    exact div_pos (mul_pos hδ (neg_lt_iff_pos_add.1 ((neg_le.2 (neg_abs_le (δ * c))).trans_lt hlt)))
        hroot
  have hΓ : HasFDerivAt Γ (fderiv ℝ Γ (0, 0)) (0, 0) :=
    (((contDiff_roundPoint hR).comp (contDiff_fst.prodMk
      ((contDiff_heightClamp.comp contDiff_snd).add (hg.comp contDiff_fst)))).differentiable
        (by simp) _).hasFDerivAt
  have hu : fderiv ℝ Γ (0, 0) (1, 0) = (roundRadius R δ c : ℂ) * I := by
    have h1 : HasDerivAt (fun t : ℝ => Γ (t, 0)) ((roundRadius R δ c : ℂ) * I) 0 := by
      have h := ((hρ.comp (0 : ℝ) hg0).ofReal_comp.mul
        ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const I).cexp).const_add (k : ℂ)
      simpa [Γ, roundPoint, heightClamp, c, Function.comp_def] using h
    have hl : HasDerivAt (fun t : ℝ => (t, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    exact (hΓ.comp_hasDerivAt_of_eq (0 : ℝ) hl rfl).unique h1
  have hv : fderiv ℝ Γ (0, 0) (0, 1) = (e : ℂ) := by
    have h1 : HasDerivAt (fun t : ℝ => Γ (0, t)) (e : ℂ) 0 := by
      have hsum : HasDerivAt (fun t : ℝ => t + c) 1 0 := (hasDerivAt_id (0 : ℝ)).add_const c
      have h := ((HasDerivAt.comp (0 : ℝ) (by simpa using hρ) hsum).ofReal_comp).const_add (k : ℂ)
      refine (h.congr_deriv (by simp)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with t ht
      simp [Γ, roundPoint, c, heightClamp_of_abs_le (abs_le.2 ⟨ht.1.le, ht.2.le⟩)]
    have hl : HasDerivAt (fun t : ℝ => ((0 : ℝ), t)) ((0 : ℝ), (1 : ℝ)) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ))
    exact (hΓ.comp_hasDerivAt_of_eq (0 : ℝ) hl rfl).unique h1
  have hcomp := (HasFDerivAt.comp ((0, 0) : ℝ × ℝ) (g := chartAt ℂ (ψ z) ∘ ψ)
    (by rwa [← hz]) hΓ).fderiv
  rw [show (fun r : ℝ × ℝ => chartAt ℂ
      (ψ (roundPoint k R δ (((0 : ℝ), (0 : ℝ)).1, heightClamp ((0 : ℝ), (0 : ℝ)).2 + c)))
      (ψ (roundPoint k R δ (r.1, heightClamp r.2 + g r.1)))) = (chartAt ℂ (ψ z) ∘ ψ) ∘ Γ from
    rfl, hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hu, hv,
    ← Complex.real_smul, map_smul, show (e : ℂ) = e • (1 : ℂ) by simp, map_smul]
  rw [det_eq_signedArea] at hA
  simp only [signedArea, Complex.smul_re, Complex.smul_im, smul_eq_mul] at hA ⊢
  nlinarith [mul_pos (mul_pos (roundRadius_pos (δ := δ) hR c) he0) hA]

/-- **The turned band about a round circle is positive.** -/
theorem isPositive_flip_roundBand (h : BP.IsDisc ψ O) (hR : 0 < R) (hδ : 0 < δ)
    (hO : ∀ θ y, |y| ≤ 2 → roundPoint k R δ (θ, y) ∈ O) :
    IsPositiveAt (flipBand (roundBand ψ k R δ)) 0 := by
  have := isPositive_flip_roundPoint_add h hR hδ (g := fun _ => 0) contDiff_const (fun _ => rfl)
    (hasDerivAt_const 0 0) fun θ y hy => by simpa using hO θ y hy
  simp only [add_zero] at this
  exact this

end FloerAnalysis.HS

end
