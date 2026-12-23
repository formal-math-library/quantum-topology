/-
The normal planes of a holomorphic curve in charts.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.BoxCriterion
import Canon.Lemmas.EmbeddedContact.Nearby.LineChange
import Canon.Lemmas.FloerApplications.Taubes.Frames.Quotient
import Canon.Lemmas.FloerApplications.Taubes.Frames.SmoothSections
import Canon.Lemmas.FloerApplications.Taubes.Frames.TangentFields
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.EmbeddedContact.Index.GenericZeros
import Canon.Lemmas.Manifold.FormAlongMap

/-!
# Normal planes in charts

In a chart the normal part of a vector field along a holomorphic curve is a smooth function of the
points of the curve and of its derivative in one direction.

## Main definitions

* `EmbeddedContact.chartMetric`, `EmbeddedContact.chartLine`: the metric of the symplectisation and
  its complex lines in a chart.
* `EmbeddedContact.chartNormal`: the part of a vector orthogonal to a complex line.

## Main results

* `EmbeddedContact.normalPart_eq`: the normal part in terms of one tangent vector.
* `EmbeddedContact.isInvertible_coprod_complexLine`: orthogonal complex lines span the tangent
  space.
* `EmbeddedContact.prod_fderiv_curve`: the derivative of a holomorphic curve in coordinates.
-/

universe u

open Complex FarFloer.Taubes Filter Manifold Manifold3 Set
open GaugeAnalysis (curveDeriv_mul_I)
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {x₀ : M}

section

variable (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
  {v : Parametrisation M} {z : v.Domain} (hv : v.IsHolomorphicAt α J z)
include hα hJ hv

theorem curveDeriv_mul (a c : ℂ) : curveDeriv v z (a * c) =
    complexLine α J (v.map z).2 (curveDeriv v z c) a := by
  have h1 : a * c = a.re • c + a.im • (I * c) := by
    rw [real_smul, real_smul, ← mul_assoc, ← add_mul, re_add_im]
  rw [h1, map_add, map_smul, map_smul, curveDeriv_mul_I hα hJ hv]
  rfl

theorem normalPart_eq {c : ℂ} (h0 : curveDeriv v z c ≠ 0) (w : ℝ × Space) :
    let g := metricForm α J (v.map z).2
    let d := curveDeriv v z c
    let d' := complexStructure α J (v.map z).2 d
    normalPart α J v z w = w - (g d w / g d d) • d - (g d' w / g d d) • d' := by
  intro g d d'
  set n := w - (g d w / g d d) • d - (g d' w / g d d) • d'
  have hc : c ≠ 0 := fun h => h0 (by rw [h, map_zero])
  have h1 : curveDeriv v z 1 ≠ 0 := fun h => h0 (by
    rw [← mul_one c, curveDeriv_mul hα hJ hv, h, complexLine_apply]
    simp)
  have hd : g d d ≠ 0 := (metricForm_self_pos hα hJ _ h0).ne'
  have hd' : g d' d' = g d d := metricForm_complexStructure hα hJ _ _ _
  have h2 : g d d' = 0 := metricForm_complexStructure_self hα hJ _ _
  have h3 : g d' d = 0 := (metricForm_comm hα hJ _ _ _).trans h2
  have hn1 : g d n = 0 := by
    simp only [n, map_sub, map_smul, h2, smul_eq_mul, mul_zero, sub_zero]
    field_simp
    ring
  have hn2 : g d' n = 0 := by
    simp only [n, map_sub, map_smul, h3, hd', smul_eq_mul, mul_zero, sub_zero]
    field_simp
    ring
  have hn (a : ℂ) : g (curveDeriv v z a) n = 0 := by
    rw [← div_mul_cancel₀ a hc, curveDeriv_mul hα hJ hv, complexLine_apply]
    rw [metricForm_comm hα hJ, map_add, map_smul, map_smul, metricForm_comm hα hJ, hn1,
      metricForm_comm hα hJ, hn2]
    simp
  have h4 := (normalPart_eq_self_iff hα hJ hv h1).2 hn
  have h5 := normalPart_curveDeriv hα hJ hv h1
  have h6 : normalPart α J v z d' = 0 :=
    (congrArg _ (curveDeriv_mul_I hα hJ hv c).symm).trans (h5 _)
  rw [← h4]
  simp only [n, map_sub, map_smul]
  rw [h5, h6, smul_zero, smul_zero, sub_zero, sub_zero]

end

variable (α J x₀) in
/-- The metric of the symplectisation in the chart at `x₀`. -/
def chartMetric (y : Space) (d w : ℝ × Space) : ℝ :=
  let x := (extChartAt (𝓡 3) x₀).symm y
  metricForm α J x (lineChange x₀ x x d) (lineChange x₀ x x w)

variable (α J x₀) in
/-- The complex multiples of the vector `d` in the chart at `x₀`. -/
def chartLine (y : Space) (d : ℝ × Space) : ℂ →L[ℝ] ℝ × Space :=
  reCLM.smulRight d + imCLM.smulRight (chartStructure (complexStructure α J) x₀ y d)

variable (α J x₀) in
/-- The part of the vector `w` orthogonal to the complex multiples of `d`, in the chart at `x₀`. -/
def chartNormal (y : Space) (d w : ℝ × Space) : ℝ × Space :=
  let d' := chartStructure (complexStructure α J) x₀ y d
  w - (chartMetric α J x₀ y d w / chartMetric α J x₀ y d d) • d -
    (chartMetric α J x₀ y d' w / chartMetric α J x₀ y d d) • d'

section

variable {x : M} (hx : x ∈ (extChartAt (𝓡 3) x₀).source)
include hx

theorem chartStructure_lineChange (X : M → ℝ × Space →L[ℝ] ℝ × Space) (w : ℝ × Space) :
    chartStructure X x₀ (extChartAt (𝓡 3) x₀ x) (lineChange x x₀ x w) =
      lineChange x x₀ x (X x w) := by
  simp only [chartStructure, (extChartAt (𝓡 3) x₀).left_inv hx, ContinuousLinearMap.comp_apply]
  rw [lineChange_lineChange (mem_extChartAt_source x) hx]

theorem chartMetric_lineChange (d w : ℝ × Space) :
    chartMetric α J x₀ (extChartAt (𝓡 3) x₀ x) (lineChange x x₀ x d) (lineChange x x₀ x w) =
      metricForm α J x d w := by
  simp only [chartMetric, (extChartAt (𝓡 3) x₀).left_inv hx]
  rw [lineChange_lineChange (mem_extChartAt_source x) hx,
    lineChange_lineChange (mem_extChartAt_source x) hx]

theorem chartLine_lineChange (d : ℝ × Space) :
    chartLine α J x₀ (extChartAt (𝓡 3) x₀ x) (lineChange x x₀ x d) =
      (lineChange x x₀ x).comp (complexLine α J x d) := by
  refine ContinuousLinearMap.ext fun a => ?_
  rw [ContinuousLinearMap.comp_apply, complexLine_apply, map_add, map_smul, map_smul,
    ← chartStructure_lineChange hx]
  rfl

end

section

variable (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
include hα hJ

theorem isInvertible_coprod_complexLine {x : M} {d n : ℝ × Space} (hd : d ≠ 0) (hn : n ≠ 0)
    (h1 : metricForm α J x d n = 0) (h2 : metricForm α J x (complexStructure α J x d) n = 0) :
    ((complexLine α J x d).coprod (complexLine α J x n)).IsInvertible := by
  have hinj {d : ℝ × Space} (hd : d ≠ 0) {a : ℂ} (h : complexLine α J x d a = 0) : a = 0 := by
    have h3 := quotientMap_complexLine hα hJ x d d a
    rwa [h, map_zero, quotientMap_self hα hJ x hd, mul_one, eq_comm] at h3
  have h3 (a b : ℂ) : metricForm α J x (complexLine α J x d a) (complexLine α J x n b) = 0 := by
    have h4 : metricForm α J x d (complexStructure α J x n) = 0 := by
      rw [metricForm_complexStructure_right hα hJ, h2, neg_zero]
    have h5 : metricForm α J x (complexStructure α J x d) (complexStructure α J x n) = 0 := by
      rw [metricForm_complexStructure hα hJ, h1]
    rw [metricForm_comm hα hJ, complexLine_apply x d, map_add, map_smul, map_smul,
      metricForm_comm hα hJ, metricForm_comm hα hJ x _ (complexStructure α J x d),
      complexLine_apply, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h1, h2, h4, h5]
    simp
  have h4 : Function.Injective ((complexLine α J x d).coprod (complexLine α J x n)) := by
    refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
    rw [ContinuousLinearMap.coprod_apply] at hc
    have h5 : complexLine α J x d c.1 = 0 := by
      by_contra h5
      refine (metricForm_self_pos hα hJ x h5).ne' ?_
      have h6 := congrArg (metricForm α J x (complexLine α J x d c.1)) hc
      rwa [map_add, h3, add_zero, map_zero] at h6
    rw [h5, zero_add] at hc
    exact Prod.ext (hinj hd h5) (hinj hn hc)
  have h5 : Module.finrank ℝ (ℂ × ℂ) = Module.finrank ℝ (ℝ × Space) := by
    simp [Complex.finrank_real_complex]
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq _ h4 h5).toContinuousLinearEquiv, rfl⟩

end

theorem contDiffOn_chartMetric (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) :
    ContDiffOn ℝ ∞ (fun q : Space × (ℝ × Space) × (ℝ × Space) =>
      chartMetric α J x₀ q.1 q.2.1 q.2.2) ((extChartAt (𝓡 3) x₀).target ×ˢ univ) := by
  intro q hq
  have h1 {g : Space × (ℝ × Space) × (ℝ × Space) → Space} (hg : ContDiff ℝ ∞ g) :
      ContMDiffAt 𝓘(ℝ, Space × (ℝ × Space) × (ℝ × Space)) (𝓡 3).tangent ∞
        (fun q => chartVector x₀ q.1 (g q)) q :=
    ContMDiffAt.comp (g := fun q : Space × Space => chartVector x₀ q.1 q.2) q
      ((contMDiffOn_chartVector x₀).contMDiffAt (((isOpen_extChartAt_target x₀).prod
        isOpen_univ).mem_nhds ⟨hq.1, mem_univ _⟩)) (contDiff_fst.prodMk hg).contMDiff.contMDiffAt
  have h2 := h1 (g := fun q => q.2.1.2) (by fun_prop)
  have h3 := h1 (g := fun q => q.2.2.2) (by fun_prop)
  have h4 := IsSmoothEndomorphism.contMDiffAt_along hJ.1 h3
  have hf := (Bundle.contMDiffAt_totalSpace.1 h2).1
  have h5 := hα.1.contMDiffAt_along hf fun _ => h2
  have h6 := hα.1.contMDiffAt_along hf fun _ => h3
  have h7 := hα.1.extDeriv.contMDiffAt_along (v := fun q => ![_, _]) hf fun i => by
    fin_cases i
    exacts [h2, h4]
  have h8 : ContDiffAt ℝ ∞ (fun q : Space × (ℝ × Space) × (ℝ × Space) => q.2.1.1 * q.2.2.1) q := by
    fun_prop
  refine (h8.add ((h5.contDiffAt.mul h6.contDiffAt).add
    h7.contDiffAt)).contDiffWithinAt.congr_of_mem (fun q _ => ?_) hq
  refine (metricForm_apply _ _ _).trans ?_
  rw [contactCovector_apply, contactCovector_apply]
  rfl

theorem chartMetric_self_ne_zero (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    {y : Space} (hy : y ∈ (extChartAt (𝓡 3) x₀).target) {d : ℝ × Space} (hd : d ≠ 0) :
    chartMetric α J x₀ y d d ≠ 0 :=
  (metricForm_self_pos hα hJ _ (lineChange_ne_zero ((extChartAt (𝓡 3) x₀).map_target hy)
    (mem_extChartAt_source _) hd)).ne'

/-- The structure and the metric are smooth in charts. -/
theorem contDiffOn_chartNormal (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) :
    ContDiffOn ℝ ∞ (fun q : Space × (ℝ × Space) × (ℝ × Space) =>
      chartNormal α J x₀ q.1 q.2.1 q.2.2)
        ((extChartAt (𝓡 3) x₀).target ×ˢ ({0}ᶜ ×ˢ univ)) := by
  have h1 : ContDiffOn ℝ ∞ (chartStructure (complexStructure α J) x₀)
      (extChartAt (𝓡 3) x₀).target :=
    (isStableStructure_of_isContactForm hα hJ).contDiffOn_chartStructure x₀
  have h2 := contDiffOn_chartMetric (x₀ := x₀) hα hJ
  set S := (extChartAt (𝓡 3) x₀).target ×ˢ (({0}ᶜ : Set (ℝ × Space)) ×ˢ (univ : Set (ℝ × Space)))
  have h3 : ContDiffOn ℝ ∞ (fun q : Space × (ℝ × Space) × (ℝ × Space) =>
      chartStructure (complexStructure α J) x₀ q.1 q.2.1) S :=
    (h1.comp contDiffOn_fst fun q hq => hq.1).clm_apply (by fun_prop)
  have h4 {f g : Space × (ℝ × Space) × (ℝ × Space) → ℝ × Space} (hf : ContDiffOn ℝ ∞ f S)
      (hg : ContDiffOn ℝ ∞ g S) : ContDiffOn ℝ ∞ (fun q => chartMetric α J x₀ q.1 (f q) (g q)) S :=
    h2.comp (contDiffOn_fst.prodMk (hf.prodMk hg)) fun q hq => ⟨hq.1, mem_univ _⟩
  have h5 : ∀ q ∈ S, chartMetric α J x₀ q.1 q.2.1 q.2.1 ≠ 0 := fun q hq =>
    chartMetric_self_ne_zero hα hJ hq.1 hq.2.1
  have h6 : ContDiffOn ℝ ∞ (fun q : Space × (ℝ × Space) × (ℝ × Space) => q.2.1) S := by fun_prop
  have h7 : ContDiffOn ℝ ∞ (fun q : Space × (ℝ × Space) × (ℝ × Space) => q.2.2) S := by fun_prop
  exact (h7.sub (((h4 h6 h7).div (h4 h6 h6) h5).smul h6)).sub
    (((h4 h3 h7).div (h4 h6 h6) h5).smul h3)

theorem contDiffOn_chartLine (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) :
    ContDiffOn ℝ ∞ (fun q : Space × (ℝ × Space) => chartLine α J x₀ q.1 q.2)
      ((extChartAt (𝓡 3) x₀).target ×ˢ univ) := by
  have h1 : ContDiffOn ℝ ∞ (chartStructure (complexStructure α J) x₀)
      (extChartAt (𝓡 3) x₀).target :=
    (isStableStructure_of_isContactForm hα hJ).contDiffOn_chartStructure x₀
  have h3 : ContDiffOn ℝ ∞ (fun q : Space × (ℝ × Space) =>
      chartStructure (complexStructure α J) x₀ q.1 q.2) ((extChartAt (𝓡 3) x₀).target ×ˢ univ) :=
    (h1.comp contDiffOn_fst fun q hq => hq.1).clm_apply (by fun_prop)
  exact (contDiffOn_const.smulRight contDiffOn_snd).add (contDiffOn_const.smulRight h3)

section

variable (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) {v : Parametrisation M}
  {Y : v.Domain → ℂ} {κ : ℂ → v.Domain} {b : ℂ → ℂ} {Ω : Set ℂ} {ζ : ℂ}
  (hκ : IsCoordinate v Y κ b Ω) (hζ : ζ ∈ Ω)
include hα hJ hκ hζ

/-- The derivative of a holomorphic curve in coordinates. -/
theorem prod_fderiv_curve [T1Space v.Domain]
    (hv : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ v.map v.interior)
    (hJv : v.IsHolomorphicAt α J (κ ζ)) (hx : (v.map (κ ζ)).2 ∈ (extChartAt (𝓡 3) x₀).source) :
    (fderiv ℝ (fun ζ => (v.map (κ ζ)).1) ζ).prod
        (fderiv ℝ (fun ζ => extChartAt (𝓡 3) x₀ (v.map (κ ζ)).2) ζ) =
      (lineChange (v.map (κ ζ)).2 x₀ (v.map (κ ζ)).2).comp (complexLine α J (v.map (κ ζ)).2
        (curveDeriv v (κ ζ) (conj (b ζ) * Y (κ ζ)))) := by
  have h1 := (hκ.contMDiffOn.contMDiffAt (hκ.isOpen.mem_nhds hζ)).mdifferentiableAt (by simp)
  have h2 := hasFDerivAt_curve h1.hasMFDerivAt ((hv.contMDiffAt (isOpen_punctured.mem_nhds
    (hκ.mem_interior hζ))).mdifferentiableAt (by simp)) hx
  have h3 := h2.fst
  have h4 := h2.snd
  rw [h3.fderiv, h4.fderiv]
  refine ContinuousLinearMap.ext fun a => ?_
  exact congrArg (lineChange (v.map (κ ζ)).2 x₀ (v.map (κ ζ)).2)
    ((congrArg (curveDeriv v (κ ζ)) (hκ.mfderiv_apply hζ a)).trans
      (curveDeriv_mul hα hJ hJv a (conj (b ζ) * Y (κ ζ))))

end

end EmbeddedContact
