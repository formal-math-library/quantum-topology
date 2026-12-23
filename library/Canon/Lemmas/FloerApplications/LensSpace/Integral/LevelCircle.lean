/-
Lemmas only: circles in regular level sets of functions on a surface.
-/
import Canon.Lemmas.FloerAnalysis.SURG.AxesChart
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Surface.CircleReparam

/-!
# Circles on which a function is zero

An embedded circle of a surface on which a smooth function is zero with nonzero differential has a
smooth parametrisation, and a smooth circle along which the function changes crosses it
transversally.

## Main results

* `FarFloer.LensSpace.exists_isSmoothEmbedding_of_level`: the parametrisation.
* `FarFloer.LensSpace.im_conj_velocity_ne_zero_of_level`: transversality.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.LensSpace

open HeegaardFloer (velocity)
open FloerAnalysis

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {h : S → ℝ}

omit [RiemannSurface S] in
/-- A function that changes along a curve has nonzero differential. -/
theorem mfderiv_ne_zero_of_deriv_comp {γ : ℝ → S} {r : ℝ}
    (hh : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ) h (γ r))
    (hγ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) γ r) (hd : deriv (fun x => h (γ x)) r ≠ 0) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ) h (γ r) ≠ 0 := fun h0 => hd <| by
  have e := mfderiv_comp r hh hγ
  rw [h0, ContinuousLinearMap.zero_comp, mfderiv_eq_fderiv] at e
  rw [← fderiv_apply_one_eq_deriv]
  exact congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) e

/-- **A circle in a regular level set is smoothly parametrised.** -/
theorem exists_isSmoothEmbedding_of_level {a : Circle → S} (ha : IsEmbedding a)
    (hh : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ h) (h0 : ∀ u, h (a u) = 0)
    (hd : ∀ u, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ) h (a u) ≠ 0) :
    ∃ b : Circle → S, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ b ∧ range b = range a := by
  obtain ⟨b, hb, hbr, -⟩ := Surface.exists_isSmoothEmbedding_range_eq ha fun z => by
    set c := chartAt ℂ (a z) with hc
    have hcm : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S := IsManifold.chart_mem_maximalAtlas _
    have hza : a z ∈ c.source := mem_chart_source ℂ _
    set f : ℂ → ℝ := fun x => h (c.symm x) with hf
    have hfs : ContDiffOn ℝ ∞ f c.target :=
      (hh.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hcm)).contDiffOn
    set L := fderiv ℝ f (c (a z)) with hL
    have hL0 : L ≠ 0 := fun e => hd z <| by
      have hev : h =ᶠ[𝓝 (a z)] f ∘ c := by
        filter_upwards [c.open_source.mem_nhds hza] with x hx
        simp [hf, c.left_inv hx]
      rw [hev.mfderiv_eq, mfderiv_comp (a z)
        ((hfs.contDiffAt (c.open_target.mem_nhds (c.map_source hza))).differentiableAt
          (by simp)).hasFDerivAt.hasMFDerivAt.mdifferentiableAt
        (mdifferentiableAt_atlas (chart_mem_atlas ℂ _) hza), mfderiv_eq_fderiv, ← hL, e]
      exact ContinuousLinearMap.zero_comp _
    -- the function as the imaginary coordinate
    set w : ℂ := ⟨L 1, L Complex.I⟩ with hw
    set ℓ : ℂ →L[ℝ] ℝ :=
      Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ ((starRingEnd ℂ) w))
    set F : ℂ → ℂ := fun x => (ℓ x : ℂ) + (f x : ℂ) * Complex.I with hF
    have hLw : ∀ v : ℂ, L v = w.re * v.re + w.im * v.im := fun v => by
      conv_lhs => rw [show v = v.re • (1 : ℂ) + v.im • Complex.I by simp [Complex.real_smul]]
      rw [map_add, map_smul, map_smul]
      simp only [smul_eq_mul, hw]
      ring
    have hFs : ContDiffOn ℝ ∞ F c.target :=
      (Complex.ofRealCLM.contDiff.comp_contDiffOn ℓ.contDiff.contDiffOn).add
        ((Complex.ofRealCLM.contDiff.comp_contDiffOn hfs).mul contDiffOn_const)
    have hFd : HasFDerivAt F (Complex.ofRealCLM.comp ℓ +
        Complex.I • Complex.ofRealCLM.comp L) (c (a z)) := by
      have h1 := (Complex.ofRealCLM.hasFDerivAt.comp (c (a z))
        ((hfs.contDiffAt (c.open_target.mem_nhds (c.map_source hza))).differentiableAt
          (by simp)).hasFDerivAt).mul_const Complex.I
      exact (Complex.ofRealCLM.comp ℓ).hasFDerivAt.add h1
    have hbij : Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F (c (a z))) := by
      rw [mfderiv_eq_fderiv, hFd.fderiv]
      have hi : Injective (Complex.ofRealCLM.comp ℓ +
          Complex.I • Complex.ofRealCLM.comp L) := by
        refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
        have hre := congrArg Complex.re hv
        have him := congrArg Complex.im hv
        simp [ℓ, hLw] at hre him
        have hn : w.re ^ 2 + w.im ^ 2 ≠ 0 := fun e => hL0 <| by
          have e1 : w.re = 0 := by nlinarith
          have e2 : w.im = 0 := by nlinarith
          exact ContinuousLinearMap.ext fun u => by simp [hLw, e1, e2]
        apply Complex.ext
        · refine (mul_eq_zero.1 (show (w.re ^ 2 + w.im ^ 2) * v.re = 0 from ?_)).resolve_left hn
          linear_combination (-w.im) * hre + w.re * him
        · refine (mul_eq_zero.1 (show (w.re ^ 2 + w.im ^ 2) * v.im = 0 from ?_)).resolve_left hn
          linear_combination w.re * hre + w.im * him
      exact ⟨hi, LinearMap.surjective_of_injective (f := (Complex.ofRealCLM.comp ℓ +
        Complex.I • Complex.ofRealCLM.comp L : ℂ →L[ℝ] ℂ).toLinearMap) hi⟩
    obtain ⟨Φ, hΦ, hΦF⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
      BoundarylessManifold.isInteriorPoint
      (eventually_of_mem (c.open_target.mem_nhds (c.map_source hza)) fun x hx =>
        hFs.contMDiffOn.contMDiffAt (c.open_target.mem_nhds hx)) hbij
    let ψ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) S ℂ ∞ :=
      { toPartialEquiv := c.toPartialEquiv
        open_source := c.open_source
        open_target := c.open_target
        contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas hcm
        contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas hcm }
    refine ⟨ψ.trans Φ, ⟨hza, hΦ⟩, ?_⟩
    filter_upwards [ha.continuous.continuousAt.preimage_mem_nhds ((c.isOpen_inter_preimage
      Φ.open_source).mem_nhds ⟨hza, hΦ⟩)] with u hu
    show (Φ (c (a u))).im = 0
    rw [← hΦF hu.2]
    simp [hF, hf, c.left_inv hu.1, h0]
  exact ⟨b, hb, hbr⟩

/-- **A circle along which the function changes crosses the level circle transversally.** -/
theorem im_conj_velocity_ne_zero_of_level {a b : Circle → S}
    (ha : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ a)
    (hb : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ b) (hh : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ h)
    (h0 : ∀ u, h (a u) = 0) {u : Circle} {r : ℝ} (e : a u = b (Circle.exp r))
    (hd : deriv (fun x => h (b (Circle.exp x))) r ≠ 0) :
    ((starRingEnd ℂ) (velocity a u) * velocity b (Circle.exp r)).im ≠ 0 := by
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  set c := chartAt ℂ (a (Circle.exp s)) with hc
  set f : ℂ → ℝ := fun x => h (c.symm x) with hf
  have hcm : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S := IsManifold.chart_mem_maximalAtlas _
  have hfs : ContDiffOn ℝ ∞ f c.target :=
    (hh.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hcm)).contDiffOn
  have key : ∀ k : Circle → S, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ k → ∀ t,
      k (Circle.exp t) = a (Circle.exp s) → HasDerivAt (fun x => h (k (Circle.exp x)))
        (fderiv ℝ f (c (a (Circle.exp s))) (velocity k (Circle.exp t))) t := fun k hk t ht => by
    have hv := HeegaardFloer.CurveFamily.hasDerivAt_velocity
      ((hk.contMDiff.comp contMDiff_circleExp).of_le (by simp)) t
    rw [ht, ← hc] at hv
    refine (((hfs.contDiffAt (c.open_target.mem_nhds (c.map_source (mem_chart_source ℂ _)))
      ).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq t hv
        (by rw [ht])).congr_of_eventuallyEq ?_
    filter_upwards [(hk.contMDiff.continuous.comp Circle.exp.continuous).continuousAt
      |>.preimage_mem_nhds (c.open_source.mem_nhds (show k (Circle.exp t) ∈ c.source from
        ht ▸ mem_chart_source ℂ _))] with x hx
    show h (k (Circle.exp x)) = h (c.symm (c (k (Circle.exp x))))
    rw [c.left_inv (show k (Circle.exp x) ∈ c.source from hx)]
  have hva : velocity a (Circle.exp s) ≠ 0 :=
    ((HeegaardFloer.SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp
      (ι := id) (a := a) Topology.IsEmbedding.id contMDiff_id (fun x => by
        rw [mfderiv_id]; exact injective_id) (fun _ => rfl) ha).2 _)
  have hz : fderiv ℝ f (c (a (Circle.exp s))) (velocity a (Circle.exp s)) = 0 :=
    ((key a ha s rfl).unique (by simpa [h0] using hasDerivAt_const s (0 : ℝ)))
  intro him
  obtain ⟨q, hq⟩ := Surgery.exists_eq_smul_of_im_eq_zero hva
    (v := velocity b (Circle.exp r)) (by
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at him ⊢
      linarith)
  exact hd (by rw [(key b hb r e.symm).deriv, hq, map_smul, hz, smul_zero])

end FarFloer.LensSpace

end
