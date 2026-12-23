/-
Holomorphic functions as coordinates of a surface with boundary.
-/
import Canon.Lemmas.Analysis.Complex.RealLineReflection
import Canon.Lemmas.BareCurves.Double
import Canon.Lemmas.BareCurves.EquationCharts
import Canon.Lemmas.BareCurves.Nodes
import Canon.Lemmas.BareCurves.NonnegForms
import Canon.Lemmas.FurtherProofs.OoguriVafa.HolomorphicFunction
import Canon.Lemmas.RiemannSurface.HalfPlaneCharts

/-!
# Holomorphic functions as coordinates

A holomorphic function on a Riemann surface with boundary is a coordinate near an interior point
where its derivative is not zero.  If it is real on the boundary, it is a coordinate near a boundary
point where its derivative along the boundary is positive.

## Main definitions

* `BareCurves.IsHolomorphicFunctionOn`: functions that are holomorphic on a part of a surface.

## Main results

* `BareCurves.exists_isEdgeDisc`, `BareCurves.exists_isOpenEmbedding_ball`: the coordinates.
* `BareCurves.differentiableOn_comp_coordinate`: other holomorphic functions in these coordinates.
-/

open EuclideanHalfSpace Filter Manifold Metric Set Topology
open FurtherProofs.OoguriVafa (partialDeriv)
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {S : Type} [TopologicalSpace S] {c : OpenPartialHomeomorph S (EuclideanHalfSpace 2)}
  {Θ : OpenPartialHomeomorph ℂ ℂ} {r : ℝ} {Ω : Set ℂ}

/-- The part of a surface with the coordinate `Θ`, a function of the coordinate of a chart. -/
theorem isOpenEmbedding_symm_symm (hr : ball 0 r ⊆ Θ.target)
    (hΩ : ∀ a, a ∈ Ω ↔ ‖a‖ < r ∧ 0 ≤ (Θ.symm a).im)
    (hc : ∀ a ∈ Ω, ofComplex (Θ.symm a) ∈ c.target) :
    IsOpenEmbedding fun a : Ω => c.symm (ofComplex (Θ.symm a)) := by
  let R : Set S := c.source ∩ c ⁻¹' (toComplex ⁻¹' (Θ.source ∩ Θ ⁻¹' ball 0 r))
  have hR : IsOpen R := c.isOpen_inter_preimage
    ((Θ.isOpen_inter_preimage isOpen_ball).preimage continuous_toComplex)
  have hT {a : ℂ} (ha : a ∈ Ω) : a ∈ Θ.target := hr (mem_ball_zero_iff.2 ((hΩ a).1 ha).1)
  have h1 {a : ℂ} (ha : a ∈ Ω) :
      toComplex (c (c.symm (ofComplex (Θ.symm a)))) = Θ.symm a := by
    rw [c.right_inv (hc a ha), toComplex_ofComplex ((hΩ a).1 ha).2]
  have h2 {q : S} (hq : q ∈ R) : Θ.symm (Θ (toComplex (c q))) = toComplex (c q) :=
    Θ.left_inv hq.2.1
  let e : Ω ≃ₜ R :=
    { toFun := fun a => ⟨c.symm (ofComplex (Θ.symm a)), c.map_target (hc a a.2), by
        rw [mem_preimage, mem_preimage, h1 a.2]
        exact ⟨Θ.map_target (hT a.2), by
          rw [mem_preimage, Θ.right_inv (hT a.2)]
          exact mem_ball_zero_iff.2 ((hΩ a).1 a.2).1⟩⟩
      invFun := fun q => ⟨Θ (toComplex (c q)), (hΩ _).2 ⟨mem_ball_zero_iff.1 q.2.2.2, by
        rw [h2 q.2]
        exact (c q).2⟩⟩
      left_inv := fun a => Subtype.ext (by
        show Θ (toComplex (c (c.symm (ofComplex (Θ.symm a))))) = a
        rw [h1 a.2, Θ.right_inv (hT a.2)])
      right_inv := fun q => Subtype.ext (by
        show c.symm (ofComplex (Θ.symm (Θ (toComplex (c q))))) = q
        rw [h2 q.2, ofComplex_toComplex, c.left_inv q.2.1])
      continuous_toFun := by
        have h3 : ContinuousOn (fun a => c.symm (ofComplex (Θ.symm a))) Ω :=
          c.continuousOn_symm.comp (continuous_ofComplex.comp_continuousOn
            (Θ.continuousOn_symm.mono fun a ha => hT ha)) hc
        exact (continuousOn_iff_continuous_domRestrict.1 h3).subtype_mk _
      continuous_invFun := by
        have h3 : ContinuousOn (fun q => Θ (toComplex (c q))) R :=
          Θ.continuousOn.comp (continuous_toComplex.comp_continuousOn
            (c.continuousOn.mono inter_subset_left)) fun q hq => hq.2.1
        exact (continuousOn_iff_continuous_domRestrict.1 h3).subtype_mk _ }
  exact hR.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

variable [ChartedSpace (EuclideanHalfSpace 2) S]

/-- This part is smoothly parametrised. -/
theorem contMDiffOn_symm_symm
    (hc : c ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ S) (hΘ : ContDiffOn ℝ ∞ Θ.symm Θ.target)
    (hr : ball 0 r ⊆ Θ.target) (hΩ : ∀ a, a ∈ Ω ↔ ‖a‖ < r ∧ 0 ≤ (Θ.symm a).im)
    (hc' : ∀ a ∈ Ω, ofComplex (Θ.symm a) ∈ c.target) :
    ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (fun a => c.symm (ofComplex (Θ.symm a))) Ω := by
  let q : ℂ →L[ℝ] ℝ × ℝ := Complex.imCLM.prod (-Complex.reCLM)
  have hq (ζ : ℂ) : (⟨-(q ζ).2, (q ζ).1⟩ : ℂ) = ζ := by
    apply Complex.ext <;> simp [q]
  have h1 : ContDiffOn ℝ ∞ (fun a => q (Θ.symm a)) Ω :=
    q.contDiff.comp_contDiffOn (hΘ.mono fun a ha => hr (mem_ball_zero_iff.2 ((hΩ a).1 ha).1))
  refine ((contMDiffOn_edgePoint hc).comp h1.contMDiffOn fun a ha => ?_).congr fun a ha => ?_
  · refine ⟨((hΩ a).1 ha).2, ?_⟩
    rw [hq]
    exact hc' a ha
  · rw [Function.comp_apply, edgePoint, hq]

/-- The function `f` is smooth and holomorphic on `N`. -/
def IsHolomorphicFunctionOn (f : S → ℂ) (N : Set S) : Prop :=
  ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ f N ∧ ∀ q ∈ N, partialDeriv f 0 q = Complex.I * partialDeriv f 1 q

variable [BorderedRiemannSurface S] {N : Set S} {f : S → ℂ}

/-- A holomorphic function in a chart. -/
theorem IsHolomorphicFunctionOn.differentiableAt_symm (hf : IsHolomorphicFunctionOn f N)
    (hN : IsOpen N) (hc : c ∈ atlas (EuclideanHalfSpace 2) S) {ζ : ℂ} (h0 : 0 < ζ.im)
    (hζ : ofComplex ζ ∈ c.target) (hζN : c.symm (ofComplex ζ) ∈ N) :
    DifferentiableAt ℂ (fun ζ => f (c.symm (ofComplex ζ))) ζ :=
  FurtherProofs.OoguriVafa.differentiableAt_comp_symm hc h0 hζ
    ((hf.1.contMDiffAt (hN.mem_nhds hζN)).mdifferentiableAt (by simp)) (hf.2 _ hζN)

omit [BorderedRiemannSurface S] in
/-- The derivative of the coordinate at a point. -/
theorem exists_hasMFDerivAt_toComplex [IsManifold (𝓡∂ 2) ∞ S] (p : S) :
    ∃ T : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ, T (EuclideanSpace.single 1 1) = 1 ∧
      HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℂ)
        (fun q => toComplex (chartAt (EuclideanHalfSpace 2) p q)) p T := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := (EuclideanSpace.proj 1).smulRight (1 : ℂ) +
    (EuclideanSpace.proj 0).smulRight Complex.I
  have : IsManifold (𝓡∂ 2) 1 S := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have h1 : (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (extChartAt (𝓡∂ 2) p) p :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) = ContinuousLinearMap.id ℝ _ :=
    ContinuousLinearMap.ext fun v => by
      rw [← TangentBundle.continuousLinearMapAt_trivializationAt
        (mem_chart_source (EuclideanHalfSpace 2) p),
        TangentBundle.continuousLinearMapAt_trivializationAt_eq_core
          (mem_chart_source (EuclideanHalfSpace 2) p)]
      exact (tangentBundleCore (𝓡∂ 2) S).coordChange_self (achart (EuclideanHalfSpace 2) p) p
        (mem_chart_source (EuclideanHalfSpace 2) p) v
  have h2 := L.hasMFDerivAt.comp p
    (mdifferentiableAt_extChartAt (I := 𝓡∂ 2) (mem_chart_source _ p)).hasMFDerivAt
  refine ⟨_, ?_, h2.congr_of_eventuallyEq (.of_forall fun q => ?_)⟩
  · refine (congrArg L (DFunLike.congr_fun h1 (EuclideanSpace.single 1 1))).trans ?_
    change L (EuclideanSpace.single 1 1) = 1
    simp [L]
  · apply Complex.ext <;> simp [L, toComplex, extChartAt]

omit [BorderedRiemannSurface S] in
/-- The derivative of a function is that of its expression in the chart. -/
theorem deriv_eq_partialDeriv [IsManifold (𝓡∂ 2) ∞ S] {F : ℂ → ℂ} {p : S}
    (hF : DifferentiableAt ℂ F (toComplex (chartAt (EuclideanHalfSpace 2) p p)))
    (h : ∀ᶠ q in 𝓝 p, F (toComplex (chartAt (EuclideanHalfSpace 2) p q)) = f q) :
    deriv F (toComplex (chartAt (EuclideanHalfSpace 2) p p)) = partialDeriv f 1 p := by
  obtain ⟨T, hT, hT'⟩ := exists_hasMFDerivAt_toComplex p
  have h1 := ((hF.hasFDerivAt.restrictScalars ℝ).hasMFDerivAt.comp p hT').congr_of_eventuallyEq
    (f₁ := f) (h.mono fun q hq => hq.symm)
  rw [partialDeriv, h1.mfderiv]
  change _ = fderiv ℂ F _ (T (EuclideanSpace.single 1 1))
  rw [hT, fderiv_apply_one_eq_deriv]

/-- The real derivative of a holomorphic function. -/
theorem fderiv_apply_eq_deriv_mul {F : ℂ → ℂ} {x : ℂ} (h : DifferentiableAt ℂ F x) (v : ℂ) :
    fderiv ℝ F x v = deriv F x * v := by
  rw [h.fderiv_restrictScalars ℝ, ContinuousLinearMap.coe_restrictScalars',
    ← fderiv_apply_one_eq_deriv, mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

/-- A holomorphic function that is real on the boundary, as a coordinate at a boundary point. -/
theorem exists_isEdgeDisc (hN : IsOpen N)
    (hf : IsHolomorphicFunctionOn f N)
    (hfb : ∀ q ∈ N, q ∈ (𝓡∂ 2).boundary S → (f q).im = 0) {p : S} (hp : p ∈ N)
    (hpb : p ∈ (𝓡∂ 2).boundary S) (hp0 : f p = 0)
    (hp1 : 0 < (partialDeriv f 1 p).re) :
    ∃ r > 0, ∃ G : ℂ → S, IsEdgeDisc r G ∧ G 0 = p ∧ ∀ a ∈ halfDisc r, G a ∈ N ∧ f (G a) = a := by
  set c := chartAt (EuclideanHalfSpace 2) p with hc
  have hca : c ∈ atlas (EuclideanHalfSpace 2) S := chart_mem_atlas _ p
  have hpc : p ∈ c.source := mem_chart_source _ p
  -- the function of the coordinate, continued by reflection
  let V : Set ℂ := Double.up ⁻¹' (c.target ∩ c.symm ⁻¹' N)
  have hV : IsOpen V := (c.isOpen_inter_preimage_symm hN).preimage Double.continuous_up
  have hVu {z : ℂ} (hz : z ∈ V) (h0 : 0 ≤ z.im) :
      ofComplex z ∈ c.target ∧ c.symm (ofComplex z) ∈ N := by
    rw [← Double.up_of_nonneg h0]
    exact hz
  have hVb {z : ℂ} (hz : z ∈ V) (h0 : z.im = 0) :
      c.symm (ofComplex z) ∈ (𝓡∂ 2).boundary S := by
    have h1 := hVu hz h0.ge
    rw [← Double.im_toComplex_eq_zero hca (c.map_target h1.1), c.right_inv h1.1,
      toComplex_ofComplex h0.ge, h0]
  obtain ⟨F, hF, hFf, -⟩ := RealLineReflection.exists_symmetric_extension
    (f := fun z => f (c.symm (ofComplex z))) hV (fun z hz => by
      rw [mem_preimage, Double.up_conj]
      exact hz) (hf.1.continuousOn.comp (c.continuousOn_symm.comp continuous_ofComplex.continuousOn
        fun z hz => (hVu hz.1 hz.2).1) fun z hz => (hVu hz.1 hz.2).2)
    (fun z hz h0 => hf.differentiableAt_symm hN hca h0 (hVu hz h0.le).1 (hVu hz h0.le).2)
    fun z hz h0 => hfb _ (hVu hz h0.ge).2 (hVb hz h0)
  have hFr : ∀ z ∈ V, z.im = 0 → (F z).im = 0 := fun z hz h0 => by
    rw [hFf ⟨hz, h0.ge⟩]
    exact hfb _ (hVu hz h0.ge).2 (hVb hz h0)
  set x := toComplex (c p)
  have hxV {q : S} (hq : q ∈ c.source) (hqN : q ∈ N) : toComplex (c q) ∈ V := by
    rw [mem_preimage, Double.up_toComplex]
    exact ⟨c.map_source hq, by rwa [mem_preimage, c.left_inv hq]⟩
  have hx0 : x.im = 0 := (Double.im_toComplex_eq_zero hca hpc).2 hpb
  have hFq {q : S} (hq : q ∈ c.source) (hqN : q ∈ N) : F (toComplex (c q)) = f q := by
    refine (hFf ⟨hxV hq hqN, (c q).2⟩).trans (congrArg f ?_)
    rw [ofComplex_toComplex, c.left_inv hq]
  have hFd : DifferentiableAt ℂ F x := hF.differentiableAt (hV.mem_nhds (hxV hpc hp))
  have hF1 := deriv_eq_partialDeriv hFd (f := f) (by
    filter_upwards [c.open_source.mem_nhds hpc, hN.mem_nhds hp] with q hq hqN using hFq hq hqN)
  rw [← hF1] at hp1
  have hF0 : deriv F x ≠ 0 := fun h => by
    rw [h] at hp1
    exact hp1.false
  obtain ⟨Θ, hΘx, hΘV, hΘF, hΘi, -, hΘs⟩ := Complex.exists_openPartialHomeomorph_halfPlane hV
    (hxV hpc hp) ((hF.contDiffOn hV).restrict_scalars ℝ) (fun v w hvw => by
      rw [fderiv_apply_eq_deriv_mul hFd, fderiv_apply_eq_deriv_mul hFd] at hvw
      exact mul_left_cancel₀ hF0 hvw) hFr hx0 (by
      rw [fderiv_apply_eq_deriv_mul hFd]
      simpa using hp1)
  have hΘ0 : Θ x = 0 := by rw [hΘF hΘx, hFq hpc hp, hp0]
  obtain ⟨r, hr, hrΘ⟩ := Metric.isOpen_iff.1 Θ.open_target 0 (hΘ0 ▸ Θ.map_source hΘx)
  have hT {a : ℂ} (ha : a ∈ halfDisc r) : a ∈ Θ.target := hrΘ (mem_ball_zero_iff.2 ha.2)
  have hΩ (a : ℂ) : a ∈ halfDisc r ↔ ‖a‖ < r ∧ 0 ≤ (Θ.symm a).im := by
    refine ⟨fun ha => ⟨ha.2, ?_⟩, fun ha => ⟨?_, ha.1⟩⟩
    · rw [← hΘi _ (Θ.map_target (hT ha)), Θ.right_inv (hT ha)]
      exact ha.1
    · have h1 : a ∈ Θ.target := hrΘ (mem_ball_zero_iff.2 ha.1)
      rw [← Θ.right_inv h1, hΘi _ (Θ.map_target h1)]
      exact ha.2
  have hΘc {a : ℂ} (ha : a ∈ halfDisc r) := hVu (hΘV (Θ.map_target (hT ha))) ((hΩ a).1 ha).2
  have hGc {a : ℂ} (ha : a ∈ halfDisc r) :
      toComplex (c (c.symm (ofComplex (Θ.symm a)))) = Θ.symm a := by
    rw [c.right_inv (hΘc ha).1, toComplex_ofComplex ((hΩ a).1 ha).2]
  have hΘp {z : ℂ} (hz : z ∈ Θ.source) (h0 : 0 < z.im) : 0 < (Θ z).im := by
    have h1 := interior_maximal (s := {w : ℂ | 0 ≤ w.im})
      (t := Θ '' (Θ.source ∩ {z | 0 < z.im})) (by
        rintro _ ⟨z, hz, rfl⟩
        exact (hΘi z hz.1).2 hz.2.le) (Θ.isOpen_image_of_subset_source
          (Θ.open_source.inter (isOpen_lt continuous_const Complex.continuous_im))
            inter_subset_left)
    rw [Complex.interior_setOfPred_le_im] at h1
    exact h1 ⟨z, ⟨hz, h0⟩, rfl⟩
  refine ⟨r, hr, fun a => c.symm (ofComplex (Θ.symm a)),
    ⟨isOpenEmbedding_symm_symm hrΘ hΩ fun a ha => (hΘc ha).1,
      contMDiffOn_symm_symm (IsManifold.subset_maximalAtlas hca) hΘs hrΘ hΩ
        fun a ha => (hΘc ha).1, fun a ha => ?_⟩, ?_, fun a ha => ⟨(hΘc ha).2, ?_⟩⟩
  · rw [← Double.im_toComplex_eq_zero hca (c.map_target (hΘc ha).1), hGc ha]
    have h1 := Θ.map_target (hT ha)
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · rw [← Θ.right_inv (hT ha), hΘF h1]
      exact hFr _ (hΘV h1) h0
    · by_contra h2
      refine (hΘp h1 (lt_of_le_of_ne ((hΩ a).1 ha).2 (Ne.symm h2))).ne' ?_
      rw [Θ.right_inv (hT ha), h0]
  · simp only [← hΘ0, Θ.left_inv hΘx, x, ofComplex_toComplex, c.left_inv hpc]
  · refine (hFf ⟨hΘV (Θ.map_target (hT ha)), ((hΩ a).1 ha).2⟩).symm.trans ?_
    rw [← hΘF (Θ.map_target (hT ha)), Θ.right_inv (hT ha)]

/-- A holomorphic function as a coordinate at an interior point. -/
theorem exists_isOpenEmbedding_ball (hN : IsOpen N)
    (hf : IsHolomorphicFunctionOn f N)
    {p : S} (hp : p ∈ N) (hpi : p ∈ (𝓡∂ 2).interior S) (hp0 : f p = 0)
    (hp1 : partialDeriv f 1 p ≠ 0) :
    ∃ r > 0, ∃ G : ℂ → S, IsOpenEmbedding (fun a : ball (0 : ℂ) r => G a) ∧
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ G (ball 0 r) ∧ (∀ a ∈ ball 0 r, G a ∈ (𝓡∂ 2).interior S) ∧
        G 0 = p ∧ ∀ a ∈ ball 0 r, G a ∈ N ∧ f (G a) = a := by
  set c := chartAt (EuclideanHalfSpace 2) p with hc
  have hca : c ∈ atlas (EuclideanHalfSpace 2) S := chart_mem_atlas _ p
  have hpc : p ∈ c.source := mem_chart_source _ p
  let V : Set ℂ := {z | 0 < z.im} ∩ ofComplex ⁻¹' (c.target ∩ c.symm ⁻¹' N)
  have hV : IsOpen V := (isOpen_lt continuous_const Complex.continuous_im).inter
    ((c.isOpen_inter_preimage_symm hN).preimage continuous_ofComplex)
  set F : ℂ → ℂ := fun z => f (c.symm (ofComplex z)) with hFdef
  have hF : DifferentiableOn ℂ F V := fun z hz =>
    (hf.differentiableAt_symm hN hca hz.1 hz.2.1 hz.2.2).differentiableWithinAt
  set x := toComplex (c p)
  have hxV : x ∈ V := by
    refine ⟨BorderedRiemannSurface.isInteriorPoint_iff hca hpc |>.1 hpi, ?_⟩
    rw [mem_preimage, ofComplex_toComplex]
    exact ⟨c.map_source hpc, by rwa [mem_preimage, c.left_inv hpc]⟩
  have hFq {q : S} (hq : q ∈ c.source) : F (toComplex (c q)) = f q := by
    rw [hFdef]
    simp only [ofComplex_toComplex, c.left_inv hq]
  have hFd : DifferentiableAt ℂ F x := hF.differentiableAt (hV.mem_nhds hxV)
  have hF1 := deriv_eq_partialDeriv hFd (f := f) (by
    filter_upwards [c.open_source.mem_nhds hpc] with q hq using hFq hq)
  rw [← hF1] at hp1
  obtain ⟨Θ, hΘx, hΘV, hΘF, -, hΘs⟩ := Complex.exists_openPartialHomeomorph_of_injective_fderiv hV
    hxV ((hF.contDiffOn hV).restrict_scalars ℝ) (fun v w hvw => by
      rw [fderiv_apply_eq_deriv_mul hFd, fderiv_apply_eq_deriv_mul hFd] at hvw
      exact mul_left_cancel₀ hp1 hvw)
  have hΘ0 : Θ x = 0 := by rw [hΘF hΘx, hFq hpc, hp0]
  obtain ⟨r, hr, hrΘ⟩ := Metric.isOpen_iff.1 Θ.open_target 0 (hΘ0 ▸ Θ.map_source hΘx)
  have hΘc {a : ℂ} (ha : a ∈ ball 0 r) := hΘV (Θ.map_target (hrΘ ha))
  have hΩ (a : ℂ) : a ∈ ball 0 r ↔ ‖a‖ < r ∧ 0 ≤ (Θ.symm a).im :=
    ⟨fun ha => ⟨mem_ball_zero_iff.1 ha, (hΘc ha).1.le⟩, fun ha => mem_ball_zero_iff.2 ha.1⟩
  refine ⟨r, hr, fun a => c.symm (ofComplex (Θ.symm a)),
    isOpenEmbedding_symm_symm hrΘ hΩ fun a ha => (hΘc ha).2.1,
      contMDiffOn_symm_symm (IsManifold.subset_maximalAtlas hca) hΘs hrΘ hΩ
        fun a ha => (hΘc ha).2.1, fun a ha => ?_, ?_, fun a ha => ⟨(hΘc ha).2.2, ?_⟩⟩
  · refine (BorderedRiemannSurface.isInteriorPoint_iff hca (c.map_target (hΘc ha).2.1)).2 ?_
    rw [c.right_inv (hΘc ha).2.1, toComplex_ofComplex (hΘc ha).1.le]
    exact (hΘc ha).1
  · simp only [← hΘ0, Θ.left_inv hΘx, x, ofComplex_toComplex, c.left_inv hpc]
  · exact (hΘF (Θ.map_target (hrΘ ha))).symm.trans (Θ.right_inv (hrΘ ha))

omit [BorderedRiemannSurface S] in
/-- Holomorphic functions are holomorphic functions of each other. -/
theorem differentiableOn_comp_coordinate (hN : IsOpen N)
    (hf : IsHolomorphicFunctionOn f N)
    {g : S → ℂ} (hg : IsHolomorphicFunctionOn g N)
    {G : ℂ → S} {W : Set ℂ} (hW : IsOpen W) (hG : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ G W)
    (hGf : ∀ a ∈ W, G a ∈ N ∧ f (G a) = a) : DifferentiableOn ℂ (fun a => g (G a)) W := by
  intro a ha
  obtain ⟨D, hD⟩ : ∃ D : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2),
      HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡∂ 2) G a D :=
    ⟨_, ((hG.contMDiffAt (hW.mem_nhds ha)).mdifferentiableAt (by simp)).hasMFDerivAt⟩
  have hd {f : S → ℂ} (hf : IsHolomorphicFunctionOn f N) :
      ∃ d : ℂ, ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (fun a => f (G a)) L a ∧
        ∀ w, L w = d * (D w 0 * Complex.I + D w 1) := by
    obtain ⟨D', hD', h0⟩ : ∃ D' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ,
        HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℂ) f (G a) D' ∧
          D' (EuclideanSpace.single 0 1) = Complex.I * D' (EuclideanSpace.single 1 1) :=
      ⟨_, ((hf.1.contMDiffAt (hN.mem_nhds (hGf a ha).1)).mdifferentiableAt (by simp)).hasMFDerivAt,
        hf.2 _ (hGf a ha).1⟩
    refine ⟨D' (EuclideanSpace.single 1 1), D'.comp D, (hD'.comp a hD).hasFDerivAt, fun w => ?_⟩
    have h1 : D w = D w 0 • EuclideanSpace.single 0 1 + D w 1 • EuclideanSpace.single 1 1 := by
      ext k
      fin_cases k <;> simp
    rw [ContinuousLinearMap.comp_apply]
    nth_rw 1 [h1]
    rw [map_add, map_smul, map_smul, h0, Complex.real_smul, Complex.real_smul]
    ring
  obtain ⟨d, L, hL, hLd⟩ := hd hf
  obtain ⟨d', L', hL', hLd'⟩ := hd hg
  have h1 (w : ℂ) : L w = w := by
    have h2 : (fun a => f (G a)) =ᶠ[𝓝 a] id := by
      filter_upwards [hW.mem_nhds ha] with b hb using (hGf b hb).2
    rw [hL.unique ((hasFDerivAt_id a).congr_of_eventuallyEq h2), ContinuousLinearMap.id_apply]
  have h2 : d ≠ 0 := fun h => by
    have h3 := hLd 1
    rw [h1, h, zero_mul] at h3
    exact one_ne_zero h3
  refine (hasFDerivAt_of_restrictScalars ℝ hL' (f' := (ContinuousLinearMap.id ℂ ℂ).smulRight
    (d' / d)) (ContinuousLinearMap.ext fun w => ?_)).differentiableAt.differentiableWithinAt
  rw [hLd']
  change w * (d' / d) = _
  have h3 := hLd w
  rw [h1] at h3
  nth_rw 1 [h3]
  field_simp

end BareCurves
