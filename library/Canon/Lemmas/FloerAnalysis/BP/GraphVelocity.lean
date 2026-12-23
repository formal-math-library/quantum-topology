/-
The velocity of a circle that is a graph in a disc, or that runs in another circle.
-/
import Canon.Lemmas.FloerAnalysis.BP.GenericShear
import Canon.Lemmas.HeegaardFloer.CurveFamily

/-!
# Velocities of graphs

A circle that is in a disc the graph of a function of the imaginary part has the image of the
direction of the graph as velocity, up to a non-zero factor.  A circle that runs near a point in
another circle has the velocity of the other one there, up to such a factor.

## Main definitions

* `FloerAnalysis.BP.discDeriv`: the derivative of a disc as an endomorphism of the plane.

## Main results

* `FloerAnalysis.BP.exists_velocity_eq_mul`: two circles with one image near a point.
* `FloerAnalysis.BP.IsDisc.exists_velocity_eq_graph`: a graph in a disc.
-/

noncomputable section

namespace FloerAnalysis.BP

open Set Filter Topology Function Asymptotics HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff ComplexConjugate

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- The derivative of a disc at a point, in the chart at its image. -/
def discDeriv (Φ : ℂ → S) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ z

/-- **One image, one direction.**  A circle that near a point runs in an embedded circle has a
real multiple of its velocity there. -/
theorem exists_velocity_eq_mul {c c' : Circle → S}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ))
    (hc' : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c' (Circle.exp θ)) (hinj : Injective c')
    {s t : Circle} (hst : c s = c' t) (hnear : ∀ᶠ u in 𝓝 s, c u ∈ range c')
    (hv : velocity c s ≠ 0) (hv' : velocity c' t ≠ 0) :
    ∃ a : ℝ, a ≠ 0 ∧ velocity c s = (a : ℂ) * velocity c' t := by
  obtain ⟨θ₀, rfl⟩ := Circle.exp_surjective s
  obtain ⟨φ₀, rfl⟩ := Circle.exp_surjective t
  have hcont : Continuous c' := isQuotientMap_exp.continuous_iff.2 hc'.continuous
  have hemb := (hcont.isClosedEmbedding hinj).isEmbedding
  set u : ℝ → Circle := fun θ => invFun c' (c (Circle.exp θ)) with hu
  have hcu : ∀ᶠ θ in 𝓝 θ₀, c' (u θ) = c (Circle.exp θ) := by
    filter_upwards [Circle.exp.continuous.continuousAt.eventually hnear] with θ hθ
    exact invFun_eq hθ
  have hu₀ : u θ₀ = Circle.exp φ₀ := hinj (hcu.self_of_nhds.trans hst)
  have hut : Tendsto u (𝓝 θ₀) (𝓝 (Circle.exp φ₀)) := by
    rw [hemb.tendsto_nhds_iff, ← hst]
    exact (hc.continuous.tendsto θ₀).congr' (hcu.mono fun θ h => h.symm)
  set τ : ℝ → ℝ := fun θ => φ₀ + Complex.arg ((u θ / Circle.exp φ₀ : Circle) : ℂ) with hτ
  have hτe : ∀ θ, Circle.exp (τ θ) = u θ := fun θ => by
    rw [hτ, Circle.exp_add, Circle.exp_arg, mul_div_cancel]
  have hτt : Tendsto τ (𝓝 θ₀) (𝓝 φ₀) := by
    have h1 : Tendsto (fun θ => ((u θ / Circle.exp φ₀ : Circle) : ℂ)) (𝓝 θ₀) (𝓝 1) := by
      have h := (continuous_subtype_val.tendsto _).comp
        (hut.div' (tendsto_const_nhds (x := Circle.exp φ₀)))
      rwa [div_self', Circle.coe_one] at h
    have h2 := (Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp h1
    rw [Complex.arg_one] at h2
    simpa [hτ] using (tendsto_const_nhds (x := φ₀)).add h2
  set χ := chartAt ℂ (c (Circle.exp θ₀))
  set v := velocity c (Circle.exp θ₀)
  set v' := velocity c' (Circle.exp φ₀)
  have hQ : HasDerivAt (fun θ => χ (c (Circle.exp θ))) v θ₀ := hasDerivAt_velocity hc θ₀
  have hQ' : HasDerivAt (fun φ => χ (c' (Circle.exp φ))) v' φ₀ := by
    have := hasDerivAt_velocity hc' φ₀
    rwa [← hst] at this
  have heq : ∀ᶠ θ in 𝓝 θ₀, χ (c' (Circle.exp (τ θ))) = χ (c (Circle.exp θ)) :=
    hcu.mono fun θ h => by rw [hτe, h]
  -- the parameter moves no faster than the angle
  have hO : (fun θ => τ θ - φ₀) =O[𝓝 θ₀] fun θ => θ - θ₀ := by
    have h1 : (fun θ => τ θ - φ₀) =O[𝓝 θ₀]
        fun θ => χ (c' (Circle.exp (τ θ))) - χ (c' (Circle.exp φ₀)) :=
      (hQ'.isTheta_sub hv').symm.isBigO.comp_tendsto (hτt.prodMk tendsto_const_pure)
    refine h1.trans ?_
    refine (hQ.hasFDerivAt.isBigO_sub).congr' ?_ EventuallyEq.rfl
    filter_upwards [heq] with θ h
    rw [h, hst]
  set L : ℂ →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ (conj v')) with hL
  have hLv' : L v' = 0 := by simp [hL, mul_comm]
  have hLv : L v = 0 := by
    have h1 : HasDerivAt (fun φ => L (χ (c' (Circle.exp φ)))) 0 φ₀ :=
      hLv' ▸ L.hasFDerivAt.comp_hasDerivAt φ₀ hQ'
    have h2 : (fun φ => L (χ (c' (Circle.exp φ))) - L (χ (c' (Circle.exp φ₀)))) =o[𝓝 φ₀]
        fun φ => φ - φ₀ := by
      simpa [hasDerivAt_iff_isLittleO] using h1
    have h3 : HasDerivAt (fun θ => L (χ (c (Circle.exp θ)))) 0 θ₀ := by
      rw [hasDerivAt_iff_isLittleO]
      simp only [smul_zero, sub_zero]
      refine (((h2.comp_tendsto hτt).trans_isBigO hO)).congr' ?_ EventuallyEq.rfl
      filter_upwards [heq] with θ h
      simp only [comp_apply, h, hst]
    exact (L.hasFDerivAt.comp_hasDerivAt θ₀ hQ).unique h3
  have him : (conj v' * v).im = 0 := hLv
  refine ⟨(conj v' * v).re / Complex.normSq v', ?_, ?_⟩
  · refine div_ne_zero (fun h0 => ?_) (Complex.normSq_pos.2 hv').ne'
    have : conj v' * v = 0 := Complex.ext h0 him
    simp [hv, hv'] at this
  · have hr : (((conj v' * v).re : ℝ) : ℂ) = conj v' * v := Complex.ext rfl (by simp [him])
    rw [Complex.ofReal_div, hr, Complex.normSq_eq_conj_mul_self, div_mul_eq_mul_div]
    field_simp [(map_ne_zero (starRingEnd ℂ)).2 hv']

/-- **A graph in a disc.**  The velocity of a circle along a graph over the imaginary axis of a
disc is a non-zero multiple of the image of the direction of the graph. -/
theorem IsDisc.exists_velocity_eq_graph {Φ : ℂ → S} {O : Set ℂ} (hΦ : IsDisc Φ O)
    {c : Circle → S} (hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) {s : Circle} {z : ℂ} (hz : z ∈ O)
    (hs : c s = Φ z) (hv : velocity c s ≠ 0) {G : ℝ → ℝ} {g : ℝ} (hG : HasDerivAt G g z.im)
    (hgraph : ∀ᶠ w in 𝓝 z, Φ w ∈ range c → w.re = G w.im) :
    ∃ a : ℝ, a ≠ 0 ∧ velocity c s =
      (a : ℂ) * discDeriv Φ z ((g : ℂ) + Complex.I) := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
  obtain ⟨q, hqd, hqe, -⟩ := hΦ.exists_lift hc
  have hθ : c (Circle.exp θ) ∈ Φ '' O := ⟨z, hz, hs.symm⟩
  have hq₀ : q θ = z := hqe θ z hz hs
  have hexp : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c (Circle.exp θ) :=
    hc.comp contMDiff_circleExp
  have hev : ∀ᶠ t in 𝓝 θ, q t ∈ O ∧ Φ (q t) = c (Circle.exp t) := by
    filter_upwards [((hΦ.isOpen_image hΦ.isOpen subset_rfl).preimage hexp.continuous).mem_nhds hθ]
      with t ht
    obtain ⟨w, hw, hwt⟩ := ht
    obtain rfl := hqe t w hw hwt.symm
    exact ⟨hw, hwt⟩
  have hd : HasDerivAt q (deriv q θ) θ :=
    ((hqd θ hθ).differentiableAt (by simp)).hasDerivAt
  have hvel : velocity c (Circle.exp θ) = discDeriv Φ z (deriv q θ) := by
    rw [← RegionIndex.curveVelocity_comp_exp (hexp.of_le (by simp)),
      curveVelocity_congr (hev.mono fun t ht => ht.2.symm)]
    exact (curveVelocity_comp (hq₀ ▸ hΦ.mdifferentiableAt hz) hd).trans (by rw [hq₀]; rfl)
  have him : HasDerivAt (fun t => (q t).im) (deriv q θ).im θ :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ hd
  have hre : (deriv q θ).re = g * (deriv q θ).im := by
    have h1 : HasDerivAt (fun t => (q t).re) (deriv q θ).re θ :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ hd
    refine h1.unique ((hG.comp_of_eq θ him (by rw [hq₀])).congr_of_eventuallyEq ?_)
    filter_upwards [hev, (hd.continuousAt.tendsto).eventually (hq₀.symm ▸ hgraph)] with t ht hgt
    exact hgt ⟨_, ht.2.symm⟩
  have hq' : deriv q θ = (deriv q θ).im • ((g : ℂ) + Complex.I) := by
    apply Complex.ext <;> simp [hre, mul_comm]
  refine ⟨(deriv q θ).im, fun h0 => hv ?_, ?_⟩
  · rw [hvel, hq', h0, zero_smul, map_zero]
  · rw [hvel]
    conv_lhs => rw [hq', map_smul]
    exact Complex.real_smul

end FloerAnalysis.BP
