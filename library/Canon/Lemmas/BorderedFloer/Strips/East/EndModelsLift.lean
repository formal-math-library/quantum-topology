/-
From the equation in a reading chart to the equation on the source.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.ValueFactor
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.ModelChange
import Canon.Lemmas.BorderedFloer.Strips.Source.Structure

/-!
# Lifting the equation of a reading

In a chart of the cover of a model a map of the source is a function of the coordinate followed
by the inverse of a chart of the surface.  If that function is smooth and solves the equation of a
curve over the model of the deformed projection, then in the charts of the source the map is
smooth and solves the equation over the deformed projection.

## Main results

* `BorderedFloer.Strips.CurveModel.equation_param_of_reading`: the equation in an atlas chart.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer StripCover FloerAnalysis EuclideanHalfSpace
open StableMappingClass.Moduli BorderedRiemannSurface DiscBranchedCover

noncomputable section

namespace BorderedFloer.Strips.CurveModel

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ) {Q : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface}
  {c : OpenPartialHomeomorph H.Surface ℂ} {U : ℝ × ℝ → ℂ} {f : X → H.Surface}

/-- **The lifted equation.** -/
theorem equation_param_of_reading (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface)
    {e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) X) {z : ℂ} (hz : 0 < z.im)
    (ht : ofComplex z ∈ e.target) {i : Fin M.cover.size}
    (hq : param e z ∈ (M.cover.chart i).source) (b : M.data.Parameter)
    (hf : ∀ᶠ q in 𝓝 (param e z),
      f q = c.symm (U (Complex.equivRealProdCLM ((M.cover.chart i).toFun q))))
    (hU : ContDiffAt ℝ ∞ U (Complex.equivRealProdCLM ((M.cover.chart i).toFun (param e z))))
    (hmem : U (Complex.equivRealProdCLM ((M.cover.chart i).toFun (param e z))) ∈ c.target)
    (heq : let x := Complex.equivRealProdCLM ((M.cover.chart i).toFun (param e z))
      let F := chartModel M.data M.disc M.scale i b
      ∀ w : ℂ, fderiv ℝ U x (Complex.equivRealProdCLM (pulledStructure F (toC x) w)) =
        chartCoeff c (fun _ => Q (F (toC x)).re) (0, U x)
          (fderiv ℝ U x (Complex.equivRealProdCLM w))) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (f ∘ param e) z ∧ ∀ w : ℂ,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (f ∘ param e) z
          (pulledStructure (fun a => M.data.deform b (param e a)) z w) =
        Q (M.data.deform b (param e z)).re (f (param e z))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (f ∘ param e) z w) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  set C := M.cover.chart i with hC
  set ψ : ℂ → ℂ := fun a => C.toFun (param e a)
  set T : Set ℂ := {a | 0 < a.im ∧ ofComplex a ∈ e.target} ∩ param e ⁻¹' C.source
  have hTo : IsOpen T := ((continuousOn_param e).mono fun a ha => ha.2).isOpen_inter_preimage
    ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_preimage_target e))
    C.open_source
  have hTz : z ∈ T := ⟨⟨hz, ht⟩, hq⟩
  have hψd : DifferentiableOn ℂ ψ T := fun a ha =>
    (C.holomorphic e he a ha.1.1 ha.1.2 ha.2).differentiableWithinAt
  have hψ : HasDerivAt ψ (deriv ψ z) z := (hψd.differentiableAt (hTo.mem_nhds hTz)).hasDerivAt
  have hψs : ContDiffAt ℝ ∞ ψ z :=
    ((hψd.contDiffOn hTo).contDiffAt (hTo.mem_nhds hTz)).restrict_scalars ℝ
  set F := chartModel M.data M.disc M.scale i b with hF
  -- the deformed projection
  have hev : (fun a => M.data.deform b (param e a)) =ᶠ[𝓝 z] F ∘ ψ := by
    filter_upwards [hTo.mem_nhds hTz] with a ha
    exact (M.model_coord b ha.2).symm
  have hFd : DifferentiableAt ℝ F (ψ z) :=
    (M.contDiff_chartModel i b).contDiffAt.differentiableAt (by simp)
  have hp : ∀ w, deriv ψ z * pulledStructure (fun a => M.data.deform b (param e a)) z w =
      pulledStructure F (ψ z) (deriv ψ z * w) := fun w => by
    rw [pulledStructure_congr hev]
    rcases eq_or_ne (deriv ψ z) 0 with h0 | h0
    · simp [h0]
    · exact pulledStructure_comp hFd hψ h0 w
  -- the map
  set g : ℂ → ℂ := fun a => U (Complex.equivRealProdCLM (ψ a))
  have hgd : HasFDerivAt g _ z := (hU.differentiableAt (by simp)).hasFDerivAt.comp z
    (Complex.equivRealProdCLM.hasFDerivAt.comp z (hψ.hasFDerivAt.restrictScalars ℝ))
  have hgs : ContDiffAt ℝ ∞ g z :=
    hU.comp z (Complex.equivRealProdCLM.contDiff.contDiffAt.comp z hψs)
  have hfz : (f ∘ param e) =ᶠ[𝓝 z] c.symm ∘ g :=
    (((continuousOn_param e).continuousAt ((isOpen_preimage_target e).mem_nhds ht)).tendsto
      |>.eventually hf).mono fun a ha => ha
  have hcs : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c.symm (g z) :=
    (contMDiffOn_symm_of_mem_maximalAtlas hc).contMDiffAt (c.open_target.mem_nhds hmem)
  refine ⟨(hcs.comp z hgs.contMDiffAt).congr_of_eventuallyEq hfz, fun w => ?_⟩
  rw [hfz.mfderiv_eq, show f (param e z) = c.symm (g z) from hfz.self_of_nhds,
    mfderiv_comp z (hcs.mdifferentiableAt (by simp)) hgd.differentiableAt.mdifferentiableAt,
    mfderiv_eq_fderiv, hgd.fderiv,
    show M.data.deform b (param e z) = F (ψ z) from hev.self_of_nhds]
  have hkey : ∀ a : ℂ, Q (F (ψ z)).re (c.symm (g z)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm (g z) a) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm (g z) (chartCoeff c (fun _ => Q (F (ψ z)).re) (0, g z) a) :=
    fun a => by
      have h := mfderiv_symm_apply_mfderiv hc (c.map_target hmem)
        (Q (F (ψ z)).re (c.symm (g z)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm (g z) a))
      rw [c.right_inv hmem] at h
      exact h.symm
  refine Eq.trans ?_ (hkey _).symm
  refine congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm (g z)) ?_
  show fderiv ℝ U _ (Complex.equivRealProdCLM ((pulledStructure _ z w) • deriv ψ z)) =
    chartCoeff c _ (0, g z) (fderiv ℝ U _ (Complex.equivRealProdCLM (w • deriv ψ z)))
  simp only [smul_eq_mul]
  have h := heq (deriv ψ z * w)
  simp only [ContinuousLinearEquiv.symm_apply_apply] at h
  rw [← hp] at h
  simpa [mul_comm, g, ψ] using h

end BorderedFloer.Strips.CurveModel
