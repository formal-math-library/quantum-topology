/-
The leading coefficient of the equation of a curve on a deformed source, read in a chart.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.ChartFamilies
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.Extension
import Canon.Lemmas.BorderedFloer.Strips.Source.Structure
import Canon.Lemmas.BorderedFloer.Strips.Transversality.Directions

/-!
# The coefficient of a deformed source

A map `u` of a deformed source follows a path of structures when its differential carries the
structure `S` of the source to the structure `A` of the path, and in a fixed coordinate this is an
equation `∂u/∂s + L ∂u/∂t = 0`.  For the two models of deformed projections, a shift of heights
and an unfolding, the coefficient is smooth in the parameters of the deformation and of a family
of paths, it is that of the path at the zero parameter, and with its derivative in the parameters
it depends continuously on the path.

## Main definitions

* `BorderedFloer.Strips.deformedLead`: the coefficient of two structures.
* `BorderedFloer.Strips.DeformationData.shiftModel`,
  `BorderedFloer.Strips.DeformationData.discModel`: the deformed projections in coordinates.
* `BorderedFloer.Strips.deformedCoeff`: the coefficient in a chart.

## Main results

* `BorderedFloer.Strips.deformed_equation_iff`: the equation.
* `BorderedFloer.Strips.contDiffOn_deformedCoeff`: smoothness.
* `BorderedFloer.Strips.continuousOn_deformedCoeff_jet`: continuity in the path.
* `BorderedFloer.Strips.deformedCoeff_sq`, `BorderedFloer.Strips.deformedCoeff_pos`: where the
  model is holomorphic.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter FloerAnalysis HeegaardFloer StableMappingClass.Moduli BorderedRiemannSurface

noncomputable section

namespace BorderedFloer.Strips

/-- The coefficient of `∂u/∂s + L ∂u/∂t = 0` for maps from the plane with structure `S` to the
plane with structure `A`. -/
def deformedLead (A S : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] ℂ :=
  ((S 1).im / (1 + (S 1).re ^ 2)) • (A + (S 1).re • ContinuousLinearMap.id ℝ ℂ)

/-- **The equation.**  A linear map carries `S` to `A` exactly when it solves the equation. -/
theorem deformed_equation_iff {A S M : ℂ →L[ℝ] ℂ} (hA : ∀ v, A (A v) = -v)
    (hS : ∀ v, S (S v) = -v) (hq : (S 1).im ≠ 0) :
    (∀ v, M (S v) = A (M v)) ↔ M 1 + deformedLead A S (M Complex.I) = 0 := by
  set p := (S 1).re
  set q := (S 1).im
  have hdec : ∀ v : ℂ, v = v.re • (1 : ℂ) + v.im • Complex.I := fun v => by
    simp [Complex.real_smul, Complex.re_add_im]
  have hp : (1 + p ^ 2) ≠ 0 := by positivity
  have hS1 : S 1 = p • (1 : ℂ) + q • Complex.I := hdec _
  have hMS : M (S 1) = p • M 1 + q • M Complex.I := by rw [hS1, map_add, map_smul, map_smul]
  have hkey : M 1 + deformedLead A S (M Complex.I) = (1 + p ^ 2)⁻¹ •
      ((1 + p ^ 2) • M 1 + (q • A (M Complex.I) + (q * p) • M Complex.I)) := by
    rw [smul_add, inv_smul_smul₀ hp]
    simp only [deformedLead, add_apply, smul_apply, ContinuousLinearMap.id_apply, smul_add,
      smul_smul, p, q]
    ring_nf
  rw [hkey, smul_eq_zero_iff_right (inv_ne_zero hp)]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := h 1
    rw [hMS] at h1
    have h2 := congrArg A h1
    rw [hA, map_add, map_smul, map_smul, ← h1] at h2
    linear_combination (norm := module) h2
  · have h1 : A (M 1) = p • M 1 + q • M Complex.I := by
      have h' := congrArg A h
      simp only [map_add, map_smul, map_zero, hA] at h'
      refine (smul_right_injective ℂ hp) ?_
      show (1 + p ^ 2) • A (M 1) = (1 + p ^ 2) • (p • M 1 + q • M Complex.I)
      linear_combination (norm := module) h' - p • h
    have h2 : q • M (S Complex.I) = q • A (M Complex.I) := by
      have hs : p • S 1 + q • S Complex.I = -1 := by
        rw [← map_smul, ← map_smul, ← map_add, ← hS1, hS]
      have hs' := congrArg M hs
      rw [map_add, map_smul, map_smul, map_neg, hMS] at hs'
      have ha := congrArg A h1
      rw [hA, map_add, map_smul, map_smul, h1] at ha
      linear_combination (norm := module) hs' + ha
    intro v
    rw [hdec v]
    simp only [map_add, map_smul, hMS, h1, smul_right_injective ℂ hq h2]

/-- For the standard structure of the source the coefficient is the structure. -/
theorem deformedLead_of_standard (A : ℂ →L[ℝ] ℂ) {S : ℂ →L[ℝ] ℂ} (h : S 1 = Complex.I) :
    deformedLead A S = A := by
  ext u
  simp [deformedLead, h]

/-- The coefficient is affine in the structure of the target. -/
theorem deformedLead_sub (A A' S : ℂ →L[ℝ] ℂ) :
    deformedLead A S - deformedLead A' S =
      ((S 1).im / (1 + (S 1).re ^ 2)) • (A - A') := by
  simp only [deformedLead]
  module

/-- The coefficient is smooth in the two structures. -/
theorem contDiff_deformedLead :
    ContDiff ℝ ∞ fun q : (ℂ →L[ℝ] ℂ) × (ℂ →L[ℝ] ℂ) => deformedLead q.1 q.2 := by
  have h1 : ContDiff ℝ ∞ fun q : (ℂ →L[ℝ] ℂ) × (ℂ →L[ℝ] ℂ) => q.2 1 :=
    contDiff_snd.clm_apply contDiff_const
  have hre := Complex.reCLM.contDiff.comp h1
  exact ((Complex.imCLM.contDiff.comp h1).div (contDiff_const.add (hre.pow 2))
    fun q => (by positivity : (0 : ℝ) < 1 + (q.2 1).re ^ 2).ne').smul
      (contDiff_fst.add (hre.smul contDiff_const))

/-- A pulled back structure squares to minus one and turns `1` upwards where the map is regular or
holomorphic. -/
theorem pulledStructure_facts {f : ℂ → ℂ} {z : ℂ}
    (h : ‖wirtingerBar f z‖ < ‖wirtinger f z‖ ∨ wirtingerBar f z = 0) :
    (∀ v, pulledStructure f z (pulledStructure f z v) = -v) ∧ 0 < (pulledStructure f z 1).im := by
  rcases h with h | h
  · refine ⟨fun v => injective_fderiv_of_norm_lt h ?_, ?_⟩
    · rw [fderiv_pulledStructure (.inl h), fderiv_pulledStructure (.inl h), ← mul_assoc,
        Complex.I_mul_I, map_neg, neg_one_mul]
    · set μ := wirtingerBar f z / wirtinger f z with hμdef
      have hμ : Complex.normSq μ < 1 := by
        rw [hμdef, Complex.normSq_eq_norm_sq, norm_div, div_pow,
          div_lt_one (pow_pos ((norm_nonneg _).trans_lt h) 2)]
        exact pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
      have hval : pulledStructure f z 1 = Complex.I *
          ((1 + Complex.normSq μ + 2 * μ) / ((1 - Complex.normSq μ : ℝ) : ℂ)) := by
        rw [pulledStructure_apply, map_one, ← hμdef]
        push_cast
        ring
      rw [hval, Complex.I_mul_im, Complex.div_ofReal_re]
      refine div_pos ?_ (sub_pos.2 hμ)
      simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re,
        Complex.normSq_apply] at hμ ⊢
      norm_num
      nlinarith [sq_nonneg (μ.re + 1), sq_nonneg μ.im, sq_nonneg (μ.re - 1)]
  · exact ⟨fun v => by simp [pulledStructure_of_wirtingerBar_eq_zero h, ← mul_assoc],
      by simp [pulledStructure_of_wirtingerBar_eq_zero h]⟩

namespace DeformationData

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] {v : X → ℂ}
  {ι κ : Type*} [Fintype κ] (D : DeformationData v ι κ)

/-- The deformed projection in a coordinate that is the projection, off the cores. -/
def shiftModel (b : D.Parameter) : ℂ → ℂ := heightShift D.bump b.2

/-- The deformed projection in the coordinate `1/2 + z / (4 s)` of a disc. -/
def discModel (l : ι) (s : ℝ) (b : D.Parameter) (w : ℂ) : ℂ :=
  D.value l + unfolding (D.cut l) (D.order l) (b.1 l) (4 * s * (w - 1 / 2))

/-- In the coordinate of a disc the deformed projection is the model. -/
theorem discModel_coord {l : ι} {s : ℝ} (hs : s ≠ 0) (b : D.Parameter) {p : X}
    (hp : p ∈ (D.disc l).source) :
    D.discModel l s b (1 / 2 + D.disc l p / (4 * s)) = D.deform b p := by
  have h4 : (4 : ℂ) * s ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.2 hs)
  rw [D.deform_of_mem b hp, discModel, add_sub_cancel_left, mul_div_cancel₀ _ h4]

variable [Fintype ι]

/-- The shift is smooth in the parameter and the point. -/
theorem contDiff_shiftModel : ContDiff ℝ ∞ fun q : D.Parameter × ℂ => D.shiftModel q.1 q.2 :=
  (contDiff_heightShift D.bump).comp (f := fun q : D.Parameter × ℂ => (q.1.2, q.2))
    ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)

/-- The model in a disc is smooth in the parameter and the point. -/
theorem contDiff_discModel (l : ι) (s : ℝ) :
    ContDiff ℝ ∞ fun q : D.Parameter × ℂ => D.discModel l s q.1 q.2 :=
  contDiff_const.add ((contDiff_unfolding (D.cut l) (m := D.order l)).comp
    (f := fun q : D.Parameter × ℂ => (q.1.1 l, 4 * (s : ℂ) * (q.2 - 1 / 2)))
    (((contDiff_pi.1 (contDiff_fst.comp contDiff_fst)) l).prodMk
      (contDiff_const.mul (contDiff_snd.sub contDiff_const))))

omit [Fintype ι] in
/-- A regular shift is regular everywhere. -/
theorem regular_shiftModel {b : D.Parameter} (hb : D.IsRegular b) (w : ℂ) :
    ‖wirtingerBar (D.shiftModel b) w‖ < ‖wirtinger (D.shiftModel b) w‖ := hb.2 w

omit [Fintype ι] in
/-- The shift at the zero parameter is holomorphic. -/
theorem wirtingerBar_shiftModel_zero (w : ℂ) : wirtingerBar (D.shiftModel 0) w = 0 := by
  refine (wirtinger_of_differentiableAt ?_).2
  rw [shiftModel, Prod.snd_zero, heightShift_zero]
  exact differentiableAt_id

omit [Fintype κ] [Fintype ι] in
/-- The model in a disc at the zero parameter is holomorphic. -/
theorem wirtingerBar_discModel_zero (l : ι) (s : ℝ) (w : ℂ) :
    wirtingerBar (D.discModel l s 0) w = 0 := by
  refine (wirtinger_of_differentiableAt ?_).2
  rw [show D.discModel l s 0 = fun w => D.value l + (4 * (s : ℂ) * (w - 1 / 2)) ^ D.order l from
    funext fun w => by simp [discModel]]
  fun_prop

omit [Fintype κ] [Fintype ι] in
/-- The model in a disc is holomorphic over the inner disc. -/
theorem differentiableAt_discModel_inner (l : ι) (s : ℝ) (b : D.Parameter) {w : ℂ}
    (hw : 4 * (s : ℂ) * (w - 1 / 2) ∈ Metric.ball (0 : ℂ) (D.cut l).rIn) :
    DifferentiableAt ℂ (D.discModel l s b) w := by
  exact (((differentiableOn_unfolding (D.cut l) (b.1 l)).differentiableAt
    (Metric.isOpen_ball.mem_nhds hw)).comp w
      (f := fun w : ℂ => 4 * (s : ℂ) * (w - 1 / 2)) (by fun_prop)).const_add _

omit [Fintype ι] in
/-- Off the inner disc a regular model in a disc is regular. -/
theorem norm_wirtingerBar_discModel_lt {l : ι} {s : ℝ} (hs : s ≠ 0) {b : D.Parameter}
    (hb : D.IsRegular b) {w : ℂ}
    (hw : 4 * (s : ℂ) * (w - 1 / 2) ∉ Metric.ball (0 : ℂ) (D.cut l).rIn) :
    ‖wirtingerBar (D.discModel l s b) w‖ < ‖wirtinger (D.discModel l s b) w‖ := by
  set g : ℂ → ℂ := fun w => 4 * (s : ℂ) * (w - 1 / 2) with hg
  have hd : HasDerivAt g (4 * (s : ℂ) * 1) w :=
    ((hasDerivAt_id w).sub_const (1 / 2)).const_mul (4 * (s : ℂ))
  have hu : DifferentiableAt ℝ (unfolding (D.cut l) (D.order l) (b.1 l)) (g w) :=
    ((contDiff_unfolding (D.cut l)).comp ((contDiff_const (c := b.1 l)).prodMk
      contDiff_id)).differentiable (by simp) _
  have h := norm_wirtingerBar_comp_lt hu hd.differentiableAt
    (by rw [hd.deriv, mul_one]; exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.2 hs))
    (hb.1 l _ (le_of_not_gt fun h => hw (mem_ball_zero_iff.2 h)))
  rw [show D.discModel l s b = fun w => D.value l +
    (unfolding (D.cut l) (D.order l) (b.1 l) ∘ g) w from rfl]
  simpa only [wirtinger, wirtingerBar, fderiv_const_add] using h

omit [Fintype ι] in
/-- A regular model in a disc is regular or holomorphic. -/
theorem regular_discModel {l : ι} {s : ℝ} (hs : s ≠ 0) {b : D.Parameter} (hb : D.IsRegular b)
    (w : ℂ) :
    ‖wirtingerBar (D.discModel l s b) w‖ < ‖wirtinger (D.discModel l s b) w‖ ∨
      wirtingerBar (D.discModel l s b) w = 0 := by
  by_cases hw : 4 * (s : ℂ) * (w - 1 / 2) ∈ Metric.ball (0 : ℂ) (D.cut l).rIn
  · exact .inr (wirtinger_of_differentiableAt (D.differentiableAt_discModel_inner l s b hw)).2
  · exact .inl (D.norm_wirtingerBar_discModel_lt hs hb hw)

/-- The structure of a regular shift is smooth. -/
theorem contDiffAt_pulledStructure_shiftModel {b : D.Parameter} (hb : D.IsRegular b) (w : ℂ) :
    ContDiffAt ℝ ∞ (fun q : D.Parameter × ℂ => pulledStructure (D.shiftModel q.1) q.2) (b, w) :=
  contDiffAt_pulledStructure isOpen_univ D.contDiff_shiftModel.contDiffOn (mem_univ w)
    (D.regular_shiftModel hb w)

/-- The structure of a regular model in a disc is smooth. -/
theorem contDiffAt_pulledStructure_discModel {l : ι} {s : ℝ} (hs : s ≠ 0) {b : D.Parameter}
    (hb : D.IsRegular b) (w : ℂ) :
    ContDiffAt ℝ ∞ (fun q : D.Parameter × ℂ => pulledStructure (D.discModel l s q.1) q.2)
      (b, w) := by
  by_cases hw : 4 * (s : ℂ) * (w - 1 / 2) ∈ Metric.ball (0 : ℂ) (D.cut l).rIn
  · refine (contDiffAt_const (c := Complex.I • ContinuousLinearMap.id ℝ ℂ)).congr_of_eventuallyEq ?_
    have hopen : IsOpen {q : D.Parameter × ℂ |
        4 * (s : ℂ) * (q.2 - 1 / 2) ∈ Metric.ball (0 : ℂ) (D.cut l).rIn} :=
      Metric.isOpen_ball.preimage (continuous_const.mul (continuous_snd.sub continuous_const))
    filter_upwards [hopen.mem_nhds (show (b, w) ∈ _ from hw)] with q hq
    ext u
    rw [pulledStructure_of_wirtingerBar_eq_zero
      (wirtinger_of_differentiableAt (D.differentiableAt_discModel_inner l s q.1 hq)).2]
    simp
  · exact contDiffAt_pulledStructure isOpen_univ (D.contDiff_discModel l s).contDiffOn
      (mem_univ w) (D.norm_wirtingerBar_discModel_lt hs hb hw)

omit [Fintype ι] in
/-- Far up and down the shift is the identity. -/
theorem exists_shiftModel_eventuallyEq :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ z : ℂ, R ≤ |z.im| → ∀ b : D.Parameter, D.shiftModel b =ᶠ[𝓝 z] id := by
  have h0 : ∀ l, 0 ≤ |(D.centre l).im| + (D.bump l).rOut := fun l =>
    add_nonneg (abs_nonneg _) (D.bump l).rOut_pos.le
  refine ⟨∑ l, (|(D.centre l).im| + (D.bump l).rOut) + 1,
    add_nonneg (Finset.sum_nonneg fun l _ => h0 l) zero_le_one, fun z hz b => ?_⟩
  have hfar : ∀ l, (D.bump l).rOut < dist z (D.centre l) := fun l => by
    have h1 := Finset.single_le_sum (fun l _ => h0 l) (Finset.mem_univ l)
    have h2 : |z.im - (D.centre l).im| ≤ dist z (D.centre l) := by
      rw [dist_eq_norm, ← Complex.sub_im]
      exact Complex.abs_im_le_norm _
    linarith [abs_sub_abs_le_abs_sub z.im (D.centre l).im]
  filter_upwards [eventually_all.2 fun l => (isOpen_lt continuous_const
    (continuous_id.dist continuous_const)).mem_nhds (hfar l)] with u hu
  exact heightShift_of_forall_le D.bump b.2 fun l => (hu l).le

/-- For small parameters the models are regular and stay over the strip. -/
theorem exists_isOpen_models [BorderedRiemannSurface X] {P Q : Set X}
    (hv : StripCover.IsStripMap v P Q) :
    ∃ U : Set D.Parameter, IsOpen U ∧ 0 ∈ U ∧ ∀ b ∈ U, D.IsRegular b ∧
      (∀ w : ℂ, w.re ∈ Icc (0 : ℝ) 1 → (D.shiftModel b w).re ∈ Icc (0 : ℝ) 1) ∧
      ∀ (l : ι) (s : ℝ) (w : ℂ), 4 * (s : ℂ) * (w - 1 / 2) ∈ (D.disc l).target →
        (D.discModel l s b w).re ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨U, hU, hUo, h0⟩ := eventually_nhds_iff.1
    (D.eventually_regular.and (D.eventually_re_deform_mem hv))
  refine ⟨U, hUo, h0, fun b hb => ⟨(hU b hb).1, fun w hw => ?_, fun l s w hw => ?_⟩⟩
  · simpa [shiftModel] using hw
  · have hp := (D.disc l).map_target hw
    have h := (hU b hb).2 _ fun h => D.inside l _ hp (hv.subset_boundary h)
    rwa [D.deform_of_mem b hp, (D.disc l).right_inv hw] at h

end DeformationData

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {c : OpenPartialHomeomorph H.Surface ℂ} {B : Type*}

/-- The coefficient, in a chart of the surface, of the equation of maps that follow the path `J`
on a source whose projection is `F b` in the coordinate. -/
def deformedCoeff (c : OpenPartialHomeomorph H.Surface ℂ)
    (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) (F : B → ℂ → ℂ) : TR.LeadCoeff 1 B := fun x z =>
  scalarEquiv.symm.toContinuousLinearMap.comp ((deformedLead
    (chartCoeff c (fun _ => J (F z.1 (Complex.equivRealProdCLM.symm x)).re) (0, scalarEquiv z.2))
    (pulledStructure (F z.1) (Complex.equivRealProdCLM.symm x))).comp
      scalarEquiv.toContinuousLinearMap)

/-- Where the projection is holomorphic the coefficient is that of the path. -/
theorem deformedCoeff_of_holomorphic (c : OpenPartialHomeomorph H.Surface ℂ)
    (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) {F : B → ℂ → ℂ} {x : ℝ × ℝ} {b : B}
    (h : wirtingerBar (F b) (Complex.equivRealProdCLM.symm x) = 0) (v : Fin 1 → ℂ) :
    deformedCoeff c J F x (b, v) = scalarEquiv.symm.toContinuousLinearMap.comp
      ((chartCoeff c (fun _ => J (F b (Complex.equivRealProdCLM.symm x)).re)
        (0, scalarEquiv v)).comp scalarEquiv.toContinuousLinearMap) := by
  rw [deformedCoeff, deformedLead_of_standard]
  simp [pulledStructure_of_wirtingerBar_eq_zero h]

/-- There it squares to minus one. -/
theorem deformedCoeff_sq (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface)
    {J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} (hJ : IsAlmostComplexPath 𝓘(ℝ, ℂ) J)
    {F : B → ℂ → ℂ} {x : ℝ × ℝ} {b : B}
    (h : wirtingerBar (F b) (Complex.equivRealProdCLM.symm x) = 0)
    (hre : (F b (Complex.equivRealProdCLM.symm x)).re ∈ Icc (0 : ℝ) 1) {v : Fin 1 → ℂ}
    (hv : scalarEquiv v ∈ c.target) (w : Fin 1 → ℂ) :
    deformedCoeff c J F x (b, v) (deformedCoeff c J F x (b, v) w) = -w := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  rw [deformedCoeff_of_holomorphic c J h]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]
  rw [chartCoeff_sq hc hv (fun e => hJ.1 _ hre _ e), map_neg,
    ContinuousLinearEquiv.symm_apply_apply]

/-- In a chart that keeps the orientation it turns `1` upwards. -/
theorem deformedCoeff_pos (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface) {V : Set H.Surface}
    (J : H.structuresSplitOver V) {F : B → ℂ → ℂ} {x : ℝ × ℝ} {b : B}
    (h : wirtingerBar (F b) (Complex.equivRealProdCLM.symm x) = 0)
    (hre : (F b (Complex.equivRealProdCLM.symm x)).re ∈ Icc (0 : ℝ) 1) {v : Fin 1 → ℂ}
    (hv : scalarEquiv v ∈ c.target)
    (hdet : 0 ≤ CPT.planeDet (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c (c.symm (scalarEquiv v)))) :
    0 < (deformedCoeff c J.1 F x (b, v) (fun _ => 1) 0).im := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  obtain ⟨hQ, hpos⟩ := mem_structuresSplitOver_iff.1 J.2
  set s := (F b (Complex.equivRealProdCLM.symm x)).re
  set A := chartCoeff c (fun _ => J.1 s) (0, scalarEquiv v)
  have hA : ∀ w, A (A w) = -w := fun w => chartCoeff_sq hc hv (fun e => (hQ.2 s hre _ e).1) w
  have h0 : 0 ≤ CurveBootstrap.area 1 (A 1) :=
    CurveBootstrap.chartAlong_pos (P := J.1) (σ := fun _ => s) (q := (0, scalarEquiv v)) hc hv hdet
      (fun w => by
        rcases eq_or_ne w 0 with rfl | hw
        · simp [CurveBootstrap.area]
        · let u : ℂ := J.1 s (c.symm (scalarEquiv v)) w
          have h' : 0 < (conj w * u).im := hpos s hre _ w hw
          rw [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h'
          show 0 ≤ _ - _
          linarith) 1
  have h1 := h0.lt_of_ne' (CurveBootstrap.area_apply_ne_zero hA one_ne_zero)
  rw [deformedCoeff_of_holomorphic c J.1 h]
  show 0 < (scalarEquiv.symm (A (scalarEquiv fun _ => 1)) 0).im
  simp only [scalarEquiv_apply, scalarEquiv_symm_apply]
  simpa [CurveBootstrap.area] using h1

variable [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- **Smoothness.**  For a smooth family of paths the coefficient is smooth where the structure of
the source is and the projection stays over the strip. -/
theorem contDiffOn_deformedCoeff (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : E → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set E}
    (hP : ∀ x₀, ContDiffOn ℝ ∞ (fun b : E × (ℝ × ℂ) => PathCoefficients.coefficients (P b.1) x₀ b.2)
      (U₀ ×ˢ PathSpace.chartDomain ℂ x₀))
    {F : B → ℂ → ℂ} (hF : ContDiff ℝ ∞ fun q : B × ℂ => F q.1 q.2) {W : Set (ℝ × ℝ)} {U : Set B}
    (hS : ∀ b ∈ U, ∀ x ∈ W, ContDiffAt ℝ ∞ (fun q : B × ℂ => pulledStructure (F q.1) q.2)
      (b, Complex.equivRealProdCLM.symm x))
    (hre : ∀ b ∈ U, ∀ x ∈ W, (F b (Complex.equivRealProdCLM.symm x)).re ∈ Icc (0 : ℝ) 1) :
    ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (E × B) × (Fin 1 → ℂ) =>
        deformedCoeff c (P q.2.1.1) F q.1 (q.2.1.2, q.2.2))
      (W ×ˢ (U₀ ×ˢ U) ×ˢ (scalarEquiv ⁻¹' c.target)) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  set L : (ℝ × ℝ) × (E × B) × (Fin 1 → ℂ) → B × ℂ :=
    fun q => (q.2.1.2, Complex.equivRealProdCLM.symm q.1)
  have hL : ContDiff ℝ ∞ L := (contDiff_snd.comp (contDiff_fst.comp contDiff_snd)).prodMk
    (Complex.equivRealProdCLM.symm.contDiff.comp contDiff_fst)
  set τ : (ℝ × ℝ) × (E × B) × (Fin 1 → ℂ) → E × (ℝ × ℂ) :=
    fun q => (q.2.1.1, ((F (L q).1 (L q).2).re, scalarEquiv q.2.2))
  have hτ : ContDiff ℝ ∞ τ := (contDiff_fst.comp (contDiff_fst.comp contDiff_snd)).prodMk
    ((Complex.reCLM.contDiff.comp (hF.comp hL)).prodMk
      (scalarEquiv.contDiff.comp (contDiff_snd.comp contDiff_snd)))
  have hA := (contDiffOn_chartPath_family hP hc).comp hτ.contDiffOn
    (s := W ×ˢ (U₀ ×ˢ U) ×ˢ (scalarEquiv ⁻¹' c.target))
    fun q hq => ⟨hq.2.1.1, hre _ hq.2.1.2 _ hq.1, hq.2.2⟩
  have hB : ContDiffOn ℝ ∞ ((fun q : B × ℂ => pulledStructure (F q.1) q.2) ∘ L)
      (W ×ˢ (U₀ ×ˢ U) ×ˢ (scalarEquiv ⁻¹' c.target)) :=
    fun q hq => (hS _ hq.2.1.2 _ hq.1).comp_contDiffWithinAt q hL.contDiffAt.contDiffWithinAt
  have hD := contDiff_deformedLead.comp_contDiffOn (hA.prodMk hB)
  exact ((contDiffOn_const (c := scalarEquiv.symm.toContinuousLinearMap)).clm_comp
    (hD.clm_comp (contDiffOn_const (c := scalarEquiv.toContinuousLinearMap))))

/-- The derivative, in the parameters and the value, of a smooth function of the structures read
through smooth maps. -/
private theorem hasFDerivAt_read {Q E₁ E₂ E₃ E₄ : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [NormedAddCommGroup E₄] [NormedSpace ℝ E₄]
    {v : E₁ → E₂} {T : Set E₁} {G : E₂ × E₃ → E₄} {σ : (ℝ × ℝ) × Q → E₁}
    {S : (ℝ × ℝ) × Q → E₃} {q : (ℝ × ℝ) × Q} (hv : DifferentiableWithinAt ℝ v T (σ q))
    (hσ : DifferentiableAt ℝ σ q) (hS : DifferentiableAt ℝ S q)
    (hG : DifferentiableAt ℝ G (v (σ q), S q)) {N : Set Q} (hN : N ∈ 𝓝 q.2)
    (hmaps : ∀ z ∈ N, σ (q.1, z) ∈ T) :
    HasFDerivAt (fun z => G (v (σ (q.1, z)), S (q.1, z)))
      ((fderiv ℝ G (v (σ q), S q)).comp
        (((fderivWithin ℝ v T (σ q)).comp
            ((fderiv ℝ σ q).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) Q))).prod
          ((fderiv ℝ S q).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) Q)))) q.2 := by
  obtain ⟨x, z₀⟩ := q
  have h1 : HasFDerivAt (fun z => v (σ (x, z)))
      ((fderivWithin ℝ v T (σ (x, z₀))).comp
        ((fderiv ℝ σ (x, z₀)).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) Q))) z₀ :=
    (hv.hasFDerivWithinAt.comp z₀ ((hσ.hasFDerivAt.comp z₀
      (hasFDerivAt_prodMk_right x z₀)).hasFDerivWithinAt (s := N)) hmaps).hasFDerivAt hN
  exact hG.hasFDerivAt.comp (f := fun z => (v (σ (x, z)), S (x, z))) z₀
    (h1.prodMk (hS.hasFDerivAt.comp z₀ (hasFDerivAt_prodMk_right x z₀)))

/-- A smooth function of the structures read through smooth maps is continuous, with its
derivative in the parameters and the value, if the structures are. -/
private theorem continuousOn_read {ι : Type*} [TopologicalSpace ι] {Q E₁ E₂ E₃ E₄ : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    [NormedAddCommGroup E₄] [NormedSpace ℝ E₄] {v : ι → E₁ → E₂} {T : Set E₁}
    (hv : ContinuousOn (fun a : ι × E₁ => v a.1 a.2) (univ ×ˢ T))
    (hdv : ContinuousOn (fun a : ι × E₁ => fderivWithin ℝ (v a.1) T a.2) (univ ×ˢ T))
    (hd : ∀ i, ∀ y ∈ T, DifferentiableWithinAt ℝ (v i) T y)
    {G : E₂ × E₃ → E₄} (hG : ContDiff ℝ ∞ G) {σ : (ℝ × ℝ) × Q → E₁} (hσ : ContDiff ℝ ∞ σ)
    {W : Set (ℝ × ℝ)} {N : Set Q} (hN : IsOpen N) (hσT : MapsTo σ (W ×ˢ N) T)
    {S : (ℝ × ℝ) × Q → E₃} (hS : ∀ q ∈ W ×ˢ N, ContDiffAt ℝ ∞ S q) :
    ContinuousOn (fun a : ι × (ℝ × ℝ) × Q => G (v a.1 (σ a.2), S a.2)) (univ ×ˢ W ×ˢ N) ∧
      ContinuousOn (fun a : ι × (ℝ × ℝ) × Q =>
          fderiv ℝ (fun z => G (v a.1 (σ (a.2.1, z)), S (a.2.1, z))) a.2.2)
        (univ ×ˢ W ×ˢ N) := by
  have hσc : ContinuousOn (fun a : ι × (ℝ × ℝ) × Q => (a.1, σ a.2)) (univ ×ˢ W ×ˢ N) :=
    continuousOn_fst.prodMk (hσ.continuous.comp continuous_snd).continuousOn
  have hmaps : MapsTo (fun a : ι × (ℝ × ℝ) × Q => (a.1, σ a.2)) (univ ×ˢ W ×ˢ N) (univ ×ˢ T) :=
    fun a ha => ⟨mem_univ _, hσT ha.2⟩
  have hval : ContinuousOn (fun a : ι × (ℝ × ℝ) × Q => (v a.1 (σ a.2), S a.2)) (univ ×ˢ W ×ˢ N) :=
    (hv.comp hσc hmaps).prodMk fun a ha =>
      ((hS _ ha.2).continuousAt.comp continuousAt_snd).continuousWithinAt
  refine ⟨hG.continuous.comp_continuousOn hval, ContinuousOn.congr ?_ fun a ha =>
    (hasFDerivAt_read (hd a.1 _ (hσT ha.2)) (hσ.differentiable (by simp) a.2)
      ((hS _ ha.2).differentiableAt (by simp)) (hG.differentiable (by simp) _) (hN.mem_nhds ha.2.2)
      fun z hz => hσT ⟨ha.2.1, hz⟩).fderiv⟩
  have hσ' : ContinuousOn (fun a : ι × (ℝ × ℝ) × Q =>
      (fderiv ℝ σ a.2).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) Q)) (univ ×ˢ W ×ˢ N) :=
    (((hσ.continuous_fderiv (by simp)).comp continuous_snd).clm_comp continuous_const).continuousOn
  have hS' : ContinuousOn (fun a : ι × (ℝ × ℝ) × Q =>
      (fderiv ℝ S a.2).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) Q)) (univ ×ˢ W ×ˢ N) :=
    fun a ha => (((((hS _ ha.2).fderiv_right (m := 0) (by simp)).continuousAt).comp
      (f := Prod.snd) continuousAt_snd).clm_comp continuousAt_const).continuousWithinAt
  exact ((hG.continuous_fderiv (by simp)).comp_continuousOn hval).clm_comp
    ((ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp_continuousOn
      (((hdv.comp hσc hmaps).clm_comp hσ').prodMk hS'))

/-- **Continuity in the path.**  For a continuous family of smooth paths the coefficient and its
derivative in the parameters and the value are continuous in the index and the point. -/
theorem continuousOn_deformedCoeff_jet (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface)
    {ι : Type*} [TopologicalSpace ι] {P : ι → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface}
    (hP : Continuous P)
    (hsm : ∀ i x₀, ContDiffOn ℝ ∞ (PathCoefficients.coefficients (P i) x₀)
      (PathSpace.chartDomain ℂ x₀))
    {F : B → ℂ → ℂ} (hF : ContDiff ℝ ∞ fun q : B × ℂ => F q.1 q.2) {W : Set (ℝ × ℝ)} {U : Set B}
    (hU : IsOpen U)
    (hS : ∀ b ∈ U, ∀ x ∈ W, ContDiffAt ℝ ∞ (fun q : B × ℂ => pulledStructure (F q.1) q.2)
      (b, Complex.equivRealProdCLM.symm x))
    (hre : ∀ b ∈ U, ∀ x ∈ W, (F b (Complex.equivRealProdCLM.symm x)).re ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun a : ι × (ℝ × ℝ) × B × (Fin 1 → ℂ) => deformedCoeff c (P a.1) F a.2.1 a.2.2)
        (univ ×ˢ W ×ˢ U ×ˢ (scalarEquiv ⁻¹' c.target)) ∧
      ContinuousOn (fun a : ι × (ℝ × ℝ) × B × (Fin 1 → ℂ) =>
          fderiv ℝ (deformedCoeff c (P a.1) F a.2.1) a.2.2)
        (univ ×ˢ W ×ˢ U ×ˢ (scalarEquiv ⁻¹' c.target)) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  set L : (ℝ × ℝ) × B × (Fin 1 → ℂ) → B × ℂ :=
    fun q => (q.2.1, Complex.equivRealProdCLM.symm q.1)
  have hL : ContDiff ℝ ∞ L := (contDiff_fst.comp contDiff_snd).prodMk
    (Complex.equivRealProdCLM.symm.contDiff.comp contDiff_fst)
  set σ : (ℝ × ℝ) × B × (Fin 1 → ℂ) → ℝ × ℂ :=
    fun q => ((F (L q).1 (L q).2).re, scalarEquiv q.2.2)
  have hσ : ContDiff ℝ ∞ σ := (Complex.reCLM.contDiff.comp (hF.comp hL)).prodMk
    (scalarEquiv.contDiff.comp (contDiff_snd.comp contDiff_snd))
  obtain ⟨hv, hdv⟩ := continuousOn_chartPath_jet hP hsm hc
  have hd : ∀ i, ∀ y ∈ Icc (0 : ℝ) 1 ×ˢ c.target, DifferentiableWithinAt ℝ
      (fun q : ℝ × ℂ => chartCoeff c (fun _ => P i q.1) (0, q.2))
      (Icc (0 : ℝ) 1 ×ˢ c.target) y := fun i y hy =>
    ((((contDiffOn_chartPath_family (P := fun _ : ℝ => P i) (U := univ) (fun x₀ =>
      (hsm i x₀).comp contDiffOn_snd fun _ h => h.2) hc).comp
        (contDiff_const.prodMk contDiff_id).contDiffOn fun q hq => ⟨mem_univ (0 : ℝ), hq⟩)
          y hy).differentiableWithinAt (by simp))
  exact continuousOn_read hv hdv hd
    (G := fun p : (ℂ →L[ℝ] ℂ) × (ℂ →L[ℝ] ℂ) => scalarEquiv.symm.toContinuousLinearMap.comp
      ((deformedLead p.1 p.2).comp scalarEquiv.toContinuousLinearMap))
    (contDiff_const.clm_comp (contDiff_deformedLead.clm_comp contDiff_const)) hσ
    (hU.prod (c.open_target.preimage scalarEquiv.continuous))
    (fun q hq => ⟨hre _ hq.2.1 _ hq.1, hq.2.2⟩)
    (S := fun q => pulledStructure (F (L q).1) (L q).2)
    (fun q hq => (hS _ hq.2.1 _ hq.1).comp (f := L) q hL.contDiffAt)

end BorderedFloer.Strips
