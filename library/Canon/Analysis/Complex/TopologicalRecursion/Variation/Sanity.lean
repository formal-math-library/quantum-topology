import Canon.Analysis.Complex.TopologicalRecursion.Variation
import Canon.Geometry.Manifold.RiemannSurface.Differential
import Canon.Lemmas.AdditionalLemmas.UnitCircle
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Complex Filter Set Topology Manifold
open scoped ContDiff Real

noncomputable section

namespace TopologicalRecursion.Sanity

/-- On `ℂ` the identity chart is used. -/
theorem extChartAt_complex (p : ℂ) : extChartAt 𝓘(ℂ) p = PartialEquiv.refl ℂ :=
  extChartAt_model_space_eq_id (𝕜 := ℂ) (E := ℂ) p

/-- `-1` in `WithTop ℤ` is the coercion of `-1 : ℤ`. -/
theorem negOne_withTop : (-1 : WithTop ℤ) = ((-1 : ℤ) : WithTop ℤ) := rfl

/-- On `ℂ` the chart coefficient of `η` is `η`. -/
theorem chartCoeff_complex (η : ℂ → ℂ) (p : ℂ) : chartCoeff η p = η := by
  funext z
  simp only [chartCoeff, extChartAt_complex, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
    id_eq, Function.comp_id, deriv_id, mul_one]

/-- A function analytic on `ℂ` at `p` is meromorphic in the chart at `p`. -/
theorem meromorphicAt_complex {f : ℂ → ℂ} {p : ℂ} (hf : AnalyticAt ℂ f p) :
    MeromorphicAt (f ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) := by
  rw [extChartAt_complex, PartialEquiv.refl_symm, PartialEquiv.refl_coe, Function.comp_id]
  exact hf.meromorphicAt

/-- On `ℂ`, joint holomorphy of a family in the chart is joint holomorphy of `(t, z) ↦ f_t(z)`. -/
theorem analyticAt_chart_complex (f : ℂ → ℂ → ℂ) {p : ℂ}
    (hf : AnalyticAt ℂ (fun w : ℂ × ℂ => f w.1 w.2) (0, p)) :
    AnalyticAt ℂ (fun w : ℂ × ℂ => f w.1 ((extChartAt 𝓘(ℂ) p).symm w.2))
      (0, extChartAt 𝓘(ℂ) p p) := by
  simpa only [extChartAt_complex, PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq] using hf

/-- On `ℂ`, a family with `∂_t f_t(z)|_{t=0} = v(z)` for an analytic `v` has meromorphic `δf|_z`. -/
theorem meromorphicAt_variationAt_complex {f : ℂ → ℂ → ℂ} (v : ℂ → ℂ) {p : ℂ}
    (hf : ∀ z, HasDerivAt (fun t => f t z) (v z) 0) (hv : AnalyticAt ℂ v p) :
    MeromorphicAt (variationAt f ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) := by
  have h : variationAt f = v := funext fun z => (hf z).deriv
  rw [h]
  exact meromorphicAt_complex hv

/-- `x_t(z) = z`, `y_t(z) = z² + t`: the curve `y = x²` shifted in `y`, on `X = ℂ`. The simplest
deformation `E → E + δE` of §5: `δy|_x = 1`, so Eq. (5-1) reads `Ω = -dz`, a first-type form.
See more: eynard-orantin-topological-recursion, §5, unnumbered (Eq. 5-1, 5-2), p. 31. -/
def shiftY : SpectralCurveDeformation ℂ where
  x _ z := z
  y t z := z ^ 2 + t
  meromorphicAt_x _ _ := meromorphicAt_complex (by fun_prop)
  meromorphicAt_y _ _ := meromorphicAt_complex (by fun_prop)
  analyticAt_x := Eventually.of_forall fun _ =>
    analyticAt_chart_complex (fun _ z => z) analyticAt_snd
  analyticAt_y := Eventually.of_forall fun _ => analyticAt_chart_complex (fun t z => z ^ 2 + t)
    ((analyticAt_snd.pow 2).add analyticAt_fst)
  meromorphicAt_variationAt_x _ :=
    meromorphicAt_variationAt_complex (fun _ => 0) (fun z => hasDerivAt_const 0 z) (by fun_prop)
  meromorphicAt_variationAt_y _ := meromorphicAt_variationAt_complex (fun _ => 1)
    (fun z => (hasDerivAt_id 0).const_add (z ^ 2)) (by fun_prop)

/-- `x_t(z) = (1 + t) z`, `y_t(z) = z²`: the curve `y = x²/(1+t)²` in the coordinate `z`. -/
def scaleX : SpectralCurveDeformation ℂ where
  x t z := (1 + t) * z
  y _ z := z ^ 2
  meromorphicAt_x _ _ := meromorphicAt_complex (by fun_prop)
  meromorphicAt_y _ _ := meromorphicAt_complex (by fun_prop)
  analyticAt_x := Eventually.of_forall fun _ =>
    analyticAt_chart_complex (fun t z => (1 + t) * z)
      ((analyticAt_const.add analyticAt_fst).mul analyticAt_snd)
  analyticAt_y := Eventually.of_forall fun _ =>
    analyticAt_chart_complex (fun _ z => z ^ 2) (analyticAt_snd.pow 2)
  meromorphicAt_variationAt_x _ := meromorphicAt_variationAt_complex (fun z => 1 * z)
    (fun z => ((hasDerivAt_id 0).const_add 1).mul_const z) (by fun_prop)
  meromorphicAt_variationAt_y _ :=
    meromorphicAt_variationAt_complex (fun _ => 0) (fun z => hasDerivAt_const 0 (z ^ 2))
      (by fun_prop)

/-- `x_t(z) = z + t`, `y_t(z) = (z + t)²`: the fixed curve `y = x²` in a moving coordinate. -/
def reparam : SpectralCurveDeformation ℂ where
  x t z := z + t
  y t z := (z + t) ^ 2
  meromorphicAt_x _ _ := meromorphicAt_complex (by fun_prop)
  meromorphicAt_y _ _ := meromorphicAt_complex (by fun_prop)
  analyticAt_x := Eventually.of_forall fun _ =>
    analyticAt_chart_complex (fun t z => z + t) (analyticAt_snd.add analyticAt_fst)
  analyticAt_y := Eventually.of_forall fun _ =>
    analyticAt_chart_complex (fun t z => (z + t) ^ 2) ((analyticAt_snd.add analyticAt_fst).pow 2)
  meromorphicAt_variationAt_x _ := meromorphicAt_variationAt_complex (fun _ => 1)
    (fun z => (hasDerivAt_id 0).const_add z) (by fun_prop)
  meromorphicAt_variationAt_y _ := meromorphicAt_variationAt_complex (fun z => 2 * z)
    (fun z => (((hasDerivAt_id (0 : ℂ)).const_add z).pow 2).congr_deriv (by simp)) (by fun_prop)

/-- A deformation may move a pole: `x_t(z) = (z - t)⁻¹`, `y_t(z) = z` is admissible
(`(t, z) ↦ x_t(z)` is not holomorphic at `(0, 0)`, so joint holomorphy is asked only off a discrete
set). -/
theorem exists_deformation_movingPole :
    ∃ D : SpectralCurveDeformation ℂ, D.x = fun t => (· - t) ^ (-1 : ℤ) :=
  ⟨{ x := fun t => (· - t) ^ (-1 : ℤ)
     y := fun _ z => z
     meromorphicAt_x := fun t p => by
       rw [extChartAt_complex, PartialEquiv.refl_symm, PartialEquiv.refl_coe, Function.comp_id]
       exact (MeromorphicAt.id _ |>.sub (MeromorphicAt.const _ _)).zpow _
     meromorphicAt_y := fun _ _ => meromorphicAt_complex (by fun_prop)
     analyticAt_x := by
       filter_upwards [(Set.finite_singleton (0 : ℂ)).compl_mem_codiscrete] with p hp
       exact analyticAt_chart_complex (fun t z => (z - t) ^ (-1 : ℤ))
         ((analyticAt_snd.sub analyticAt_fst).zpow (z := (0, p)) (by
           simpa only [Pi.sub_apply, sub_zero, ne_eq, mem_compl_iff, mem_singleton_iff] using hp))
     analyticAt_y := Eventually.of_forall fun _ => analyticAt_chart_complex (fun _ z => z)
       analyticAt_snd
     meromorphicAt_variationAt_x := fun p => by
       have h : variationAt (fun t => (· - t) ^ (-1 : ℤ)) =
           fun z => -deriv (fun w : ℂ => w ^ (-1 : ℤ)) z := funext fun z => by
         simp only [variationAt, Pi.pow_apply]
         rw [deriv_comp_const_sub (f := fun w : ℂ => w ^ (-1 : ℤ)), sub_zero]
       rw [h, extChartAt_complex, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
         Function.comp_id]
       exact ((MeromorphicAt.id p).zpow (-1)).deriv.neg
     meromorphicAt_variationAt_y := fun _ => meromorphicAt_variationAt_complex (fun _ => 0)
       (fun z => hasDerivAt_const 0 z) (by fun_prop) }, rfl⟩

/-- Shifting `y` by `t` at fixed `x = z` has `Ω = -dz` (`δy|_x dx = dz = -Ω`). -/
theorem variationForm_shiftY (z : ℂ) : shiftY.variationForm z = -1 := by
  have hy : deriv (fun t : ℂ => z ^ 2 + t) 0 = 1 := ((hasDerivAt_id 0).const_add _).deriv
  have hx : deriv (fun w : ℂ => w) z = 1 := (hasDerivAt_id z).deriv
  simp only [SpectralCurveDeformation.variationForm, variationAt, shiftY, extChartAt_complex,
    PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq, Function.comp_id, deriv_const, hy, hx]
  ring

/-- Rescaling `x` (`δx|_z = z`, `δy|_z = 0`) gives `Ω = δx dy = 2z² dz`. -/
theorem variationForm_scaleX (z : ℂ) : scaleX.variationForm z = 2 * z ^ 2 := by
  have hx : deriv (fun t : ℂ => (1 + t) * z) 0 = z := by
    simp only [deriv_mul_const_field', deriv_const_add_id', one_mul]
  have hx0 : deriv (fun w : ℂ => (1 + 0) * w) z = 1 := by
    simp only [add_zero, one_mul, deriv_id'']
  have hy0 : deriv (fun w : ℂ => w ^ 2) z = 2 * z := by
    simp only [differentiableAt_fun_id, deriv_fun_pow, Nat.cast_ofNat, Nat.add_one_sub_one,
      pow_one, deriv_id'', mul_one]
  simp only [SpectralCurveDeformation.variationForm, variationAt, scaleX, extChartAt_complex,
    PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq, Function.comp_id, deriv_const, hx, hx0,
    hy0]
  ring

/-- A reparametrisation `z ↦ z + t` of a fixed curve is no deformation: `Ω = 0`. -/
theorem variationForm_reparam (z : ℂ) : reparam.variationForm z = 0 := by
  have hx : deriv (fun t : ℂ => z + t) 0 = 1 := ((hasDerivAt_id 0).const_add _).deriv
  have hy : deriv (fun t : ℂ => (z + t) ^ 2) 0 = 2 * z := by
    have h := (hasDerivAt_pow 2 (z + 0)).comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_add z)
    rw [show (fun t : ℂ => (z + t) ^ 2) = (fun x => x ^ 2) ∘ HAdd.hAdd z from rfl, h.deriv]
    norm_num
  have hx0 : deriv (fun w : ℂ => w + 0) z = 1 := by simp only [add_zero, deriv_id'']
  have hy0 : deriv (fun w : ℂ => (w + 0) ^ 2) z = 2 * z := by
    simp only [add_zero, differentiableAt_fun_id, deriv_fun_pow, Nat.cast_ofNat,
      Nat.add_one_sub_one, pow_one, deriv_id'', mul_one]
  simp only [SpectralCurveDeformation.variationForm, variationAt, reparam, extChartAt_complex,
    PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq, Function.comp_id, hx, hy, hx0, hy0]
  ring

/-- At fixed `x`, `y = x²/(1+t)²` varies by `δy|_x = -2x² = -2z²`. -/
theorem variationAtFixedX_scaleX (z : ℂ) : scaleX.variationAtFixedX scaleX.y z = -2 * z ^ 2 := by
  have hx : deriv (fun t : ℂ => (1 + t) * z) 0 = z := by
    simp only [deriv_mul_const_field', deriv_const_add_id', one_mul]
  have hx0 : deriv (fun w : ℂ => (1 + 0) * w) z = 1 := by
    simp only [add_zero, one_mul, deriv_id'']
  have hy0 : deriv (fun w : ℂ => w ^ 2) z = 2 * z := by
    simp only [differentiableAt_fun_id, deriv_fun_pow, Nat.cast_ofNat, Nat.add_one_sub_one,
      pow_one, deriv_id'', mul_one]
  simp only [SpectralCurveDeformation.variationAtFixedX, variationAt, scaleX, extChartAt_complex,
    PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq, Function.comp_id, deriv_const, hx, hx0,
    hy0]
  ring

/-- Eq. (5-1) on any `X`: where `dx(p) ≠ 0`, `δy|_x(p) dx(p) = -Ω(p)`. -/
theorem variationAtFixedX_y_mul_dx {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] (D : SpectralCurveDeformation X) (p : X)
    (hx : deriv (D.x 0 ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) ≠ 0) :
    D.variationAtFixedX D.y p * deriv (D.x 0 ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p)
      = -D.variationForm p := by
  unfold SpectralCurveDeformation.variationAtFixedX SpectralCurveDeformation.variationForm
  field_simp

section ChangeOfChart

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- The transition `ζ_x ∘ ζ_{x'}⁻¹` between two charts is complex-differentiable on its domain. -/
theorem differentiableAt_coordChange (x x' : X) {y : ℂ}
    (hy : y ∈ ((extChartAt 𝓘(ℂ) x').symm ≫ extChartAt 𝓘(ℂ) x).source) :
    DifferentiableAt ℂ (extChartAt 𝓘(ℂ) x ∘ (extChartAt 𝓘(ℂ) x').symm) y := by
  have h := contDiffWithinAt_ext_coord_change (I := 𝓘(ℂ)) (n := ω) x x' hy
  rw [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at h
  exact h.differentiableAt (by simp only [ne_eq, WithTop.top_ne_zero, not_false_eq_true])

/-- Change of chart for `chartCoeff`: `f_p(z) = f_q(w(z)) w'(z)` for the transition
`w = ζ_q ∘ ζ_p⁻¹`, i.e. `η = f_p dζ_p = f_q dζ_q` reads the same form in both charts. -/
theorem chartCoeff_change (η : X → ℂ) (p q : X) (z : ℂ)
    (hz : z ∈ (extChartAt 𝓘(ℂ) p).target)
    (hq : (extChartAt 𝓘(ℂ) p).symm z ∈ (extChartAt 𝓘(ℂ) q).source) :
    chartCoeff η p z =
      chartCoeff η q (extChartAt 𝓘(ℂ) q ((extChartAt 𝓘(ℂ) p).symm z)) *
        deriv (extChartAt 𝓘(ℂ) q ∘ (extChartAt 𝓘(ℂ) p).symm) z := by
  set w := (extChartAt 𝓘(ℂ) p).symm z with hwdef
  have hw : (extChartAt 𝓘(ℂ) q).symm (extChartAt 𝓘(ℂ) q w) = w :=
    (extChartAt 𝓘(ℂ) q).left_inv hq
  have h1 : DifferentiableAt ℂ (extChartAt 𝓘(ℂ) w ∘ (extChartAt 𝓘(ℂ) q).symm)
      (extChartAt 𝓘(ℂ) q w) :=
    differentiableAt_coordChange w q
      ⟨(extChartAt 𝓘(ℂ) q).map_source hq, by
        show (extChartAt 𝓘(ℂ) q).symm (extChartAt 𝓘(ℂ) q w) ∈ (extChartAt 𝓘(ℂ) w).source
        rw [hw]; exact mem_extChartAt_source w⟩
  have h2 : DifferentiableAt ℂ (extChartAt 𝓘(ℂ) q ∘ (extChartAt 𝓘(ℂ) p).symm) z :=
    differentiableAt_coordChange q p ⟨hz, hq⟩
  have heq : extChartAt 𝓘(ℂ) w ∘ (extChartAt 𝓘(ℂ) p).symm =ᶠ[𝓝 z]
      (extChartAt 𝓘(ℂ) w ∘ (extChartAt 𝓘(ℂ) q).symm) ∘
        (extChartAt 𝓘(ℂ) q ∘ (extChartAt 𝓘(ℂ) p).symm) := by
    filter_upwards [(continuousAt_extChartAt_symm'' hz).preimage_mem_nhds
      (extChartAt_source_mem_nhds' hq)] with z' hz'
    simp only [Function.comp_apply, (extChartAt 𝓘(ℂ) q).left_inv hz']
  have hc := deriv_comp z h1 h2
  simp only [Function.comp_apply] at hc
  simp only [chartCoeff, hw, ← hwdef, heq.deriv_eq, mul_assoc]
  rw [← hc]

/-- Change of chart for `dF`: where `F` is differentiable in the chart `ζ_p`, the coefficient of
`dF` against `dζ_q` at `q = ζ_p⁻¹(z)`, times `dζ_q/dζ_p`, is `(F ∘ ζ_p⁻¹)'(z)`. -/
theorem deriv_chart_mul_deriv_coordChange (F : X → ℂ) (p : X) {z : ℂ}
    (hz : z ∈ (extChartAt 𝓘(ℂ) p).target)
    (hF : DifferentiableAt ℂ (F ∘ (extChartAt 𝓘(ℂ) p).symm) z) :
    deriv (F ∘ (extChartAt 𝓘(ℂ) ((extChartAt 𝓘(ℂ) p).symm z)).symm)
        (extChartAt 𝓘(ℂ) ((extChartAt 𝓘(ℂ) p).symm z) ((extChartAt 𝓘(ℂ) p).symm z)) *
      deriv (extChartAt 𝓘(ℂ) ((extChartAt 𝓘(ℂ) p).symm z) ∘ (extChartAt 𝓘(ℂ) p).symm) z =
    deriv (F ∘ (extChartAt 𝓘(ℂ) p).symm) z := by
  set q := (extChartAt 𝓘(ℂ) p).symm z with hqdef
  have hq : q ∈ (extChartAt 𝓘(ℂ) q).source := mem_extChartAt_source q
  have hqp : q ∈ (extChartAt 𝓘(ℂ) p).source := (extChartAt 𝓘(ℂ) p).map_target hz
  have hd : DifferentiableAt ℂ (extChartAt 𝓘(ℂ) p ∘ (extChartAt 𝓘(ℂ) q).symm)
      (extChartAt 𝓘(ℂ) q q) :=
    differentiableAt_coordChange p q ⟨(extChartAt 𝓘(ℂ) q).map_source hq, by
      show (extChartAt 𝓘(ℂ) q).symm (extChartAt 𝓘(ℂ) q q) ∈ (extChartAt 𝓘(ℂ) p).source
      rw [extChartAt_to_inv]; exact hqp⟩
  have hdz : (extChartAt 𝓘(ℂ) p ∘ (extChartAt 𝓘(ℂ) q).symm) (extChartAt 𝓘(ℂ) q q) = z := by
    simp only [Function.comp_apply, extChartAt_to_inv, hqdef]
    exact (extChartAt 𝓘(ℂ) p).right_inv hz
  have hc : DifferentiableAt ℂ (extChartAt 𝓘(ℂ) q ∘ (extChartAt 𝓘(ℂ) p).symm) z :=
    differentiableAt_coordChange q p ⟨hz, hq⟩
  have h1 : F ∘ (extChartAt 𝓘(ℂ) q).symm =ᶠ[𝓝 (extChartAt 𝓘(ℂ) q q)]
      (F ∘ (extChartAt 𝓘(ℂ) p).symm) ∘ (extChartAt 𝓘(ℂ) p ∘ (extChartAt 𝓘(ℂ) q).symm) := by
    have hmem : (extChartAt 𝓘(ℂ) p).source ∈
        𝓝 ((extChartAt 𝓘(ℂ) q).symm (extChartAt 𝓘(ℂ) q q)) := by
      rw [extChartAt_to_inv]; exact extChartAt_source_mem_nhds' hqp
    filter_upwards [(continuousAt_extChartAt_symm q).preimage_mem_nhds hmem] with w hw
    simp only [Function.comp_apply, (extChartAt 𝓘(ℂ) p).left_inv hw]
  have hF' : DifferentiableAt ℂ (F ∘ (extChartAt 𝓘(ℂ) q).symm) (extChartAt 𝓘(ℂ) q q) := by
    refine DifferentiableAt.congr_of_eventuallyEq ?_ h1
    exact DifferentiableAt.comp _ (hdz ▸ hF) hd
  have h2 : F ∘ (extChartAt 𝓘(ℂ) p).symm =ᶠ[𝓝 z]
      (F ∘ (extChartAt 𝓘(ℂ) q).symm) ∘ (extChartAt 𝓘(ℂ) q ∘ (extChartAt 𝓘(ℂ) p).symm) := by
    filter_upwards [(continuousAt_extChartAt_symm'' hz).preimage_mem_nhds
      (extChartAt_source_mem_nhds' hq)] with z' hz'
    simp only [Function.comp_apply, (extChartAt 𝓘(ℂ) q).left_inv hz']
  rw [h2.deriv_eq, deriv_comp z hF' hc]
  rfl

/-- The variation form of every deformation is a meromorphic one-form: in the chart at `p`,
`Ω = -(δy|_z (x_0 ∘ ζ_p⁻¹)' - δx|_z (y_0 ∘ ζ_p⁻¹)')` off `p`, a meromorphic function. -/
theorem isMeromorphicForm_variationForm (D : SpectralCurveDeformation X) :
    IsMeromorphicForm D.variationForm := by
  intro p
  have hx := D.meromorphicAt_x 0 p
  have hy := D.meromorphicAt_y 0 p
  refine (((D.meromorphicAt_variationAt_y p).mul hx.deriv).sub
    ((D.meromorphicAt_variationAt_x p).mul hy.deriv)).neg.congr ?_
  filter_upwards [hx.eventually_analyticAt, hy.eventually_analyticAt,
    nhdsWithin_le_nhds (extChartAt_target_mem_nhds p)] with z hxz hyz hz
  simp only [chartCoeff, SpectralCurveDeformation.variationForm, Pi.neg_apply, Pi.sub_apply,
    Pi.mul_apply, Function.comp_apply]
  rw [← deriv_chart_mul_deriv_coordChange (D.x 0) p hz hxz.differentiableAt,
    ← deriv_chart_mul_deriv_coordChange (D.y 0) p hz hyz.differentiableAt]
  ring

omit [IsManifold 𝓘(ℂ) ω X] in
/-- `IsFirstKind` agrees with `RiemannSurface.MeromorphicOneForm.IsFirstKind`: if the chart
coefficients of `η` agree with the local forms of a glued meromorphic form `α` off the centre of
each chart, then `η` is of the first kind iff `α` is (the value of `η` at a centre is not read). -/
theorem isFirstKind_iff_meromorphicOneForm_isFirstKind (α : RiemannSurface.MeromorphicOneForm X)
    (η : X → ℂ) (hη : ∀ P, chartCoeff η P =ᶠ[𝓝[≠] (extChartAt 𝓘(ℂ) P P)]
      (α.localForm ⟨chartAt ℂ P, chart_mem_atlas ℂ P⟩).coeff) :
    IsFirstKind η ↔ α.IsFirstKind := by
  have hm : IsMeromorphicForm η := fun P =>
    (((α.localForm ⟨chartAt ℂ P, chart_mem_atlas ℂ P⟩).meromorphicOn _
      (mem_chart_target ℂ P)).congr (hη P).symm)
  refine ⟨fun h P => ?_, fun h => ⟨hm, fun P => ?_⟩⟩
  · have := h.2 P
    rw [meromorphicOrderAt_congr (hη P)] at this
    exact this
  · rw [meromorphicOrderAt_congr (hη P)]
    exact h P

/-- The form `dζ_q`, `q` the point itself, has no zero: its coefficient in the chart at `p`
nowhere vanishes. -/
theorem chartCoeff_one_ne_zero (p : X) {z : ℂ} (hz : z ∈ (extChartAt 𝓘(ℂ) p).target) :
    chartCoeff (fun _ : X => 1) p z ≠ 0 := by
  set q := (extChartAt 𝓘(ℂ) p).symm z with hq
  have hqp : q ∈ (extChartAt 𝓘(ℂ) p).source := (extChartAt 𝓘(ℂ) p).map_target hz
  have h1 : chartCoeff (fun _ : X => 1) q (extChartAt 𝓘(ℂ) q q) = 1 := by
    have h : extChartAt 𝓘(ℂ) q ∘ (extChartAt 𝓘(ℂ) q).symm =ᶠ[𝓝 (extChartAt 𝓘(ℂ) q q)] id :=
      eventually_of_mem (extChartAt_target_mem_nhds q) fun w hw =>
        (extChartAt 𝓘(ℂ) q).right_inv hw
    rw [chartCoeff, extChartAt_to_inv, h.deriv_eq, deriv_id, mul_one]
  have h2 := chartCoeff_change (fun _ : X => 1) q p (extChartAt 𝓘(ℂ) q q)
    (mem_extChartAt_target q) (by rwa [extChartAt_to_inv])
  rw [h1, extChartAt_to_inv, hq, (extChartAt 𝓘(ℂ) p).right_inv hz] at h2
  exact fun h => by simp [h] at h2

/-- Two meromorphic forms agree near a point, or differ at every point near it, the point itself
left out. -/
theorem eventually_eq_or_eventually_ne {Ω Ω' : X → ℂ} (h : IsMeromorphicForm Ω)
    (h' : IsMeromorphicForm Ω') (p : X) :
    (∀ᶠ q in 𝓝[≠] p, Ω q = Ω' q) ∨ ∀ᶠ q in 𝓝[≠] p, Ω q ≠ Ω' q := by
  have ht : Tendsto (extChartAt 𝓘(ℂ) p) (𝓝[≠] p) (𝓝[≠] (extChartAt 𝓘(ℂ) p p)) := by
    refine tendsto_nhdsWithin_iff.2
      ⟨(continuousAt_extChartAt p).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (extChartAt_source_mem_nhds (I := 𝓘(ℂ)) p)]
      with q hq hs he
    exact hq ((extChartAt 𝓘(ℂ) p).injOn hs (mem_extChartAt_source (I := 𝓘(ℂ)) p) he)
  have hs : ∀ᶠ q in 𝓝[≠] p, q ∈ (extChartAt 𝓘(ℂ) p).source :=
    nhdsWithin_le_nhds (extChartAt_source_mem_nhds p)
  have hc : ∀ (η : X → ℂ) {q : X}, q ∈ (extChartAt 𝓘(ℂ) p).source →
      chartCoeff η p (extChartAt 𝓘(ℂ) p q) =
        η q * chartCoeff (fun _ : X => 1) p (extChartAt 𝓘(ℂ) p q) := fun η q hq => by
    rw [chartCoeff, chartCoeff, (extChartAt 𝓘(ℂ) p).left_inv hq, one_mul]
  refine ((h p).sub (h' p)).eventually_eq_zero_or_eventually_ne_zero.imp (fun H => ?_) fun H => ?_
  · filter_upwards [ht.eventually H, hs] with q hq hqs
    rw [Pi.sub_apply, hc Ω hqs, hc Ω' hqs, ← sub_mul] at hq
    exact sub_eq_zero.1 ((mul_eq_zero.1 hq).resolve_right
      (chartCoeff_one_ne_zero p ((extChartAt 𝓘(ℂ) p).map_source hqs)))
  · filter_upwards [ht.eventually H, hs] with q hq hqs he
    rw [Pi.sub_apply, hc Ω hqs, hc Ω' hqs, he, sub_self] at hq
    exact hq rfl

omit [IsManifold 𝓘(ℂ) ω X] in
/-- No point of a Riemann surface is isolated. -/
theorem neBot_nhdsNE (p : X) : (𝓝[≠] p).NeBot := by
  have h : Tendsto (extChartAt 𝓘(ℂ) p).symm (𝓝[≠] (extChartAt 𝓘(ℂ) p p)) (𝓝[≠] p) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (continuousAt_extChartAt_symm (I := 𝓘(ℂ)) p).tendsto
      rw [extChartAt_to_inv] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (extChartAt_target_mem_nhds p)]
        with z hz ht he
      exact hz (by rw [mem_singleton_iff, ← (extChartAt 𝓘(ℂ) p).right_inv ht, he])
  exact h.neBot

/-- The identity theorem: on a connected surface, meromorphic forms which agree on a non-empty open
set up to isolated points agree up to isolated points. -/
theorem eventuallyEq_codiscrete_of_isOpen [T1Space X] [PreconnectedSpace X] {Ω Ω' : X → ℂ}
    (h : IsMeromorphicForm Ω) (h' : IsMeromorphicForm Ω') {U : Set X} (hU : IsOpen U)
    (hne : U.Nonempty) (heq : ∀ᶠ p in codiscreteWithin U, Ω p = Ω' p) :
    ∀ᶠ p in codiscrete X, Ω p = Ω' p := by
  have hopen : ∀ P : X → Prop, IsOpen {p | ∀ᶠ q in 𝓝[≠] p, P q} := fun P => by
    refine isOpen_iff_mem_nhds.2 fun p hp => ?_
    filter_upwards [eventually_eventually_nhds.2 (eventually_nhdsWithin_iff.1 hp)] with q hq
    by_cases hqp : q = p
    · exact hqp ▸ hp
    · filter_upwards [nhdsWithin_le_nhds hq,
        nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hqp)] with r hr hrp using hr hrp
  have hclopen : IsClopen {p | ∀ᶠ q in 𝓝[≠] p, Ω q = Ω' q} := by
    refine ⟨⟨?_⟩, hopen _⟩
    convert hopen fun q => Ω q ≠ Ω' q using 1
    ext p
    refine ⟨(eventually_eq_or_eventually_ne h h' p).resolve_left,
      fun (hp : ∀ᶠ q in 𝓝[≠] p, Ω q ≠ Ω' q) hp' => ?_⟩
    have := neBot_nhdsNE p
    obtain ⟨q, hq, hq'⟩ := (hp.and hp').exists
    exact hq hq'
  obtain ⟨p, hp⟩ := hne
  have huniv := hclopen.eq_univ ⟨p, by
    filter_upwards [mem_codiscreteWithin_iff_forall_mem_nhdsNE.1 heq p hp,
      nhdsWithin_le_nhds (hU.mem_nhds hp)] with q hq hqU
    exact hq.resolve_right fun h => h hqU⟩
  refine mem_codiscreteWithin_iff_forall_mem_nhdsNE.2 fun q _ => ?_
  filter_upwards [(huniv ▸ mem_univ q : q ∈ {p | ∀ᶠ q in 𝓝[≠] p, Ω q = Ω' q})] with r hr
  exact .inl hr

end ChangeOfChart

/-- `dz`. -/
def dzForm : ℂ → ℂ := fun _ => 1

/-- `dz / z`. -/
def invForm : ℂ → ℂ := (· - 0) ^ (-1 : ℤ)

/-- `dz / z²`. -/
def invSqForm : ℂ → ℂ := (· - 0) ^ (-2 : ℤ)

/-- The unit circle `t ↦ e^{2πit}`, `t ∈ [0, 1]`, as an `A`-cycle of `ℂ`. -/
def unitCircleLoop : ℝ → ℂ := fun t => circleMap 0 1 (2 * π * t)

/-- Complex conjugation is nowhere complex-differentiable. -/
theorem not_differentiableAt_conj (y : ℂ) : ¬ DifferentiableAt ℂ (starRingEnd ℂ) y := by
  intro h
  have h1 := h.hasFDerivAt.restrictScalars ℝ
  have h2 : HasFDerivAt (starRingEnd ℂ) (conjCLE : ℂ →L[ℝ] ℂ) y := conjCLE.hasFDerivAt
  have h3 := h1.unique h2
  have e1 := congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) h3
  have eI := congrArg (fun L : ℂ →L[ℝ] ℂ => L I) h3
  simp only [ContinuousLinearMap.coe_restrictScalars', fderiv_eq_smul_deriv, smul_eq_mul,
    one_mul, ContinuousLinearEquiv.coe_coe, ContinuousAlgEquiv.coeCLE_apply, conjCAE_apply,
    map_one, conj_I] at e1 eI
  rw [e1, mul_one] at eI
  have him := congrArg im eI
  rw [neg_im, I_im] at him
  norm_num at him

/-- `conj z dz` is not meromorphic (not analytic on any punctured disc). -/
theorem not_isMeromorphicForm_conj : ¬ IsMeromorphicForm (starRingEnd ℂ : ℂ → ℂ) := by
  intro h
  have h0 := h 0
  rw [chartCoeff_complex, extChartAt_complex, PartialEquiv.refl_coe, id_eq] at h0
  obtain ⟨y, hy⟩ := h0.eventually_analyticAt.exists
  exact not_differentiableAt_conj y hy.differentiableAt

/-- `dz` is of the first kind. -/
theorem isFirstKind_dzForm : IsFirstKind dzForm := by
  refine ⟨fun p => ?_, fun p => ?_⟩ <;> rw [chartCoeff_complex]
  · exact MeromorphicAt.const 1 _
  · exact analyticAt_const.meromorphicOrderAt_nonneg

/-- `dz / z` has a pole at `0`: it is not of the first kind. -/
theorem not_isFirstKind_invForm : ¬ IsFirstKind invForm := fun h => by
  have h0 := h.2 0
  rw [chartCoeff_complex, extChartAt_complex, PartialEquiv.refl_coe, id_eq, invForm,
    meromorphicOrderAt_zpow_id_sub_const] at h0
  have h1 : ((0 : ℤ) : WithTop ℤ) ≤ ((-1 : ℤ) : WithTop ℤ) := h0
  have := WithTop.coe_le_coe.1 h1
  omega

/-- `x_t(z) = z⁻¹`, `y_t(z) = z + t z²`: `x_0` has a pole at `0`; a deformation of the curve
`y = 1/x` on `X = ℂ` whose variation form `Ω = dz` is of the first type off the pole.
See more: eynard-orantin-topological-recursion, §5, unnumbered (Eq. 5-1, 5-2), p. 31. -/
def poleX : SpectralCurveDeformation ℂ where
  x _ z := z⁻¹
  y t z := z + t * z ^ 2
  meromorphicAt_x _ p := by
    rw [extChartAt_complex, PartialEquiv.refl_symm, PartialEquiv.refl_coe, Function.comp_id]
    exact (MeromorphicAt.id p).inv
  meromorphicAt_y _ _ := meromorphicAt_complex (by fun_prop)
  analyticAt_x := by
    filter_upwards [(Set.finite_singleton (0 : ℂ)).compl_mem_codiscrete] with p hp
    exact analyticAt_chart_complex (fun _ z => z⁻¹)
      (analyticAt_snd.inv (by simpa using hp))
  analyticAt_y := Eventually.of_forall fun _ =>
    analyticAt_chart_complex (fun t z => z + t * z ^ 2)
      (analyticAt_snd.add (analyticAt_fst.mul (analyticAt_snd.pow 2)))
  meromorphicAt_variationAt_x _ :=
    meromorphicAt_variationAt_complex (fun _ => 0) (fun z => hasDerivAt_const 0 z⁻¹)
      (by fun_prop)
  meromorphicAt_variationAt_y _ := meromorphicAt_variationAt_complex (fun z => z ^ 2)
    (fun z => (((hasDerivAt_id (0 : ℂ)).mul_const (z ^ 2)).const_add z).congr_deriv (by simp))
    (by fun_prop)

/-- Off the pole of `x_0`, the variation form of `poleX` is `Ω = -(z² · (-z⁻²)) dz = dz`. -/
theorem variationForm_poleX {p : ℂ} (hp : p ≠ 0) : poleX.variationForm p = 1 := by
  have hy : deriv (fun t : ℂ => p + t * p ^ 2) 0 = p ^ 2 :=
    (((hasDerivAt_id (0 : ℂ)).mul_const (p ^ 2)).const_add p).deriv.trans (by simp)
  have hx : deriv (fun _ : ℂ => p⁻¹) 0 = 0 := deriv_const _ _
  have hdx : deriv (fun w : ℂ => w⁻¹) p = -(p ^ 2)⁻¹ := by simp
  simp only [SpectralCurveDeformation.variationForm, variationAt, poleX, extChartAt_complex,
    PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq, Function.comp_id, hy, hx, hdx]
  field_simp
  ring

/-- At the pole of `x_0` the Lean value of `Ω` is junk: `0`, not `1`. -/
theorem variationForm_poleX_zero : poleX.variationForm 0 = 0 := by
  simp [SpectralCurveDeformation.variationForm, variationAt, poleX]

/-- `Ω = dz` for `poleX` is of the first kind although its Lean value at `0` is junk. -/
theorem isFirstKind_variationForm_poleX : IsFirstKind poleX.variationForm := by
  refine ⟨isMeromorphicForm_variationForm poleX, fun p => ?_⟩
  rw [chartCoeff_complex, extChartAt_complex, PartialEquiv.refl_coe, id_eq]
  have h : poleX.variationForm =ᶠ[𝓝[≠] p] fun _ => 1 := by
    have h0 : ({0}ᶜ : Set ℂ) ∈ 𝓝[≠] p := by
      by_cases hp : p = 0
      · exact hp ▸ self_mem_nhdsWithin
      · exact nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hp)
    filter_upwards [h0] with z hz
    exact variationForm_poleX hz
  rw [meromorphicOrderAt_congr h]
  exact analyticAt_const.meromorphicOrderAt_nonneg

/-- `dz / z` has only a simple pole and no `A`-cycles to integrate over: it is of the third type. -/
theorem isThirdType_invForm : IsThirdType (Fin.elim0 : Fin 0 → ℝ → ℂ) invForm := by
  refine ⟨fun p => ?_, fun p => ?_, fun i => i.elim0⟩
  · rw [chartCoeff_complex]
    exact (MeromorphicAt.id _ |>.sub (MeromorphicAt.const _ _)).zpow _
  · rw [chartCoeff_complex, extChartAt_complex, PartialEquiv.refl_coe, id_eq]
    by_cases hp : p = 0
    · subst hp
      rw [invForm, meromorphicOrderAt_zpow_id_sub_const]
      exact le_refl _
    · refine le_trans ?_ (AnalyticAt.zpow (by fun_prop)
        (by simpa only [sub_zero, ne_eq] using hp)).meromorphicOrderAt_nonneg
      rw [negOne_withTop]
      exact_mod_cast (show (-1 : ℤ) ≤ 0 by norm_num)

/-- `dz / z` has residue `1` at `0`: it is not of the second type. -/
theorem not_isSecondType_invForm : ¬ IsSecondType (Fin.elim0 : Fin 0 → ℝ → ℂ) invForm := by
  rintro ⟨-, h, -⟩
  have h0 := h 0
  rw [chartCoeff_complex, extChartAt_complex, PartialEquiv.refl_coe, id_eq] at h0
  obtain ⟨r, hr, hpos⟩ := (h0.and self_mem_nhdsWithin).exists
  have hI := circleIntegral.integral_sub_inv_of_mem_ball (c := 0) (w := 0) (R := r)
    (Metric.mem_ball_self hpos)
  have : circleIntegral invForm 0 r = 2 * π * I := by
    rw [← hI]; congr 1; funext z
    simp only [invForm, sub_zero, Int.reduceNeg, Pi.pow_apply, zpow_neg, zpow_ofNat, pow_one]
  rw [this] at hr
  simp only [mul_eq_zero, OfNat.ofNat_ne_zero, ofReal_eq_zero, Real.pi_ne_zero, or_self,
    I_ne_zero] at hr

/-- `dz / z²` has a double pole with zero residue: it is of the second type. -/
theorem isSecondType_invSqForm : IsSecondType (Fin.elim0 : Fin 0 → ℝ → ℂ) invSqForm := by
  refine ⟨fun p => ?_, fun p => ?_, fun i => i.elim0⟩
  · rw [chartCoeff_complex]
    exact (MeromorphicAt.id _ |>.sub (MeromorphicAt.const _ _)).zpow _
  · rw [chartCoeff_complex]
    exact Eventually.of_forall fun r =>
      circleIntegral.integral_sub_zpow_of_ne (by norm_num) _ _ _

/-- `dz / z²` has a double pole: it is not of the third type. -/
theorem not_isThirdType_invSqForm : ¬ IsThirdType (Fin.elim0 : Fin 0 → ℝ → ℂ) invSqForm := by
  rintro ⟨-, h, -⟩
  have h0 := h 0
  rw [chartCoeff_complex, extChartAt_complex, PartialEquiv.refl_coe, id_eq, invSqForm,
    meromorphicOrderAt_zpow_id_sub_const] at h0
  rw [negOne_withTop] at h0
  have : (-1 : ℤ) ≤ -2 := WithTop.coe_le_coe.1 h0
  omega

/-- `dz / z` has `A`-period `2πi` on the unit circle: relative to it, not of the third type. -/
theorem not_isThirdType_invForm_unitCircle :
    ¬ IsThirdType (fun _ : Fin 1 => unitCircleLoop) invForm := by
  rintro ⟨-, -, h⟩
  have key : ∀ t : ℝ, invForm (unitCircleLoop t) *
      deriv (extChartAt 𝓘(ℂ) (unitCircleLoop t) ∘ unitCircleLoop) t = 2 * π * I := by
    intro t
    have hd : HasDerivAt unitCircleLoop ((2 * π * 1) • (circleMap 0 1 (2 * π * t) * I)) t :=
      (hasDerivAt_circleMap 0 1 (2 * π * t)).scomp t ((hasDerivAt_id t).const_mul (2 * π))
    have hne : circleMap 0 1 (2 * π * t) ≠ 0 := circleMap_ne_center one_ne_zero
    rw [extChartAt_complex, PartialEquiv.refl_coe, Function.id_comp, hd.deriv]
    show (circleMap 0 1 (2 * π * t) - 0) ^ (-1 : ℤ) *
      ((2 * π * 1 : ℝ) • (circleMap 0 1 (2 * π * t) * I)) = 2 * π * I
    rw [sub_zero, zpow_neg_one, real_smul, mul_left_comm,
      ← mul_assoc (circleMap 0 1 (2 * π * t))⁻¹, inv_mul_cancel₀ hne]
    push_cast
    ring
  have hint : integralAlong invForm unitCircleLoop = 2 * π * I := by
    unfold integralAlong
    simp only [key, intervalIntegral.integral_const, sub_zero, one_smul]
  have h0 : (2 * π * I : ℂ) = 0 := hint.symm.trans (h 0)
  simp only [mul_eq_zero, OfNat.ofNat_ne_zero, ofReal_eq_zero, Real.pi_ne_zero, or_self,
    I_ne_zero] at h0

/-- A bidifferential `B(p, q) = q dp dq` (a test kernel, not a Bergman kernel). -/
def testKernel : ℂ → ℂ → ℂ := fun _ q => q

/-- The segment `[0, 1]`. -/
def segment : Fin 1 → ℝ → ℂ := fun _ t => t

/-- The segment `[-1/2, 1/2]`, through `0`. -/
def centredSegment : ℝ → ℂ := fun t => ((t - 1 / 2 : ℝ) : ℂ)

/-- `∫_0^1 B(p, q) = (∫_0^1 q dq) dp = ½ dp`, independent of `p`. -/
theorem bergmanContourIntegral_segment (p : ℂ) :
    bergmanContourIntegral testKernel segment (fun _ _ => 1) p = 1 / 2 := by
  have hd : ∀ t : ℝ, deriv (fun s : ℝ => (s : ℂ)) t = 1 := fun t =>
    ((hasDerivAt_id t).ofReal_comp).deriv.trans ofReal_one
  have key : ∀ t : ℝ, testKernel p (segment 0 t) * 1 *
      deriv (extChartAt 𝓘(ℂ) (segment 0 t) ∘ segment 0) t = ((t : ℝ) : ℂ) := fun t => by
    rw [extChartAt_complex, PartialEquiv.refl_coe, Function.id_comp]
    show (t : ℂ) * 1 * deriv (fun s : ℝ => (s : ℂ)) t = t
    rw [hd, mul_one, mul_one]
  have hint : ∫ t in (0 : ℝ)..1, ((t : ℝ) : ℂ) = 1 / 2 := by
    rw [intervalIntegral.integral_ofReal, integral_id]
    norm_num
  rw [bergmanContourIntegral, Fin.sum_univ_one]
  exact (intervalIntegral.integral_congr fun t _ => key t).trans hint

/-- The segment `[0, 1]` is a `C¹` path. -/
theorem contMDiffOn_segment (k : Fin 1) : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (segment k) (Icc 0 1) :=
  (contMDiff_iff_contDiff.2 ofRealCLM.contDiff).contMDiffOn

/-- The segment `[0, 1]` stays away from the point `2`. -/
theorem two_not_mem_segment (k : Fin 1) : (2 : ℂ) ∉ segment k '' Icc 0 1 := by
  rintro ⟨t, ⟨-, ht⟩, h⟩
  have := congrArg re h
  simp only [segment, ofReal_re, re_ofNat] at this
  linarith

section Contour

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  {B : X → X → ℂ} {ι : Type*} {a : ι → X} {Ω Ω' : X → ℂ}

omit [IsManifold 𝓘(ℂ) ω X] in
/-- No branch point is on or near the contour: a hard edge is excluded. -/
theorem branchPoint_notMem_closure (R : ContourRepresentation B a Ω) (i : ι) (k : Fin R.n) :
    a i ∉ closure (R.path k '' Icc 0 1) :=
  ((R.disjoint_path k).closure_right R.isOpen_outside).notMem_of_mem_left (R.branchPoint_mem i)

/-- The contour and its density fix the form: on a connected surface with a branch point, two forms
represented by the same integral agree up to isolated points. -/
theorem eventuallyEq_of_contourRepresentation [T1Space X] [PreconnectedSpace X] [h : Nonempty ι]
    (R : ContourRepresentation B a Ω) (R' : ContourRepresentation B a Ω')
    (hR : ∀ p, bergmanContourIntegral B R.path R.density p =
      bergmanContourIntegral B R'.path R'.density p) : ∀ᶠ p in codiscrete X, Ω p = Ω' p := by
  obtain ⟨i⟩ := h
  refine eventuallyEq_codiscrete_of_isOpen R.isMeromorphicForm R'.isMeromorphicForm
    (R.isOpen_outside.inter R'.isOpen_outside) ⟨a i, R.branchPoint_mem i, R'.branchPoint_mem i⟩ ?_
  filter_upwards [codiscreteWithin_mono inter_subset_left R.eq_integral,
    codiscreteWithin_mono inter_subset_right R'.eq_integral] with p hp hp'
  rw [hp, hp', hR]

/-- If the identity holds at every point off the contour, on both sides, then the complement of the
contour is the side in question. -/
def contourRepresentationOfCompl [T2Space X] (hΩ : IsMeromorphicForm Ω) {n : ℕ}
    {path : Fin n → ℝ → X} {density : Fin n → ℝ → ℂ}
    (hpath : ∀ k, ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (path k) (Icc 0 1))
    (hdensity : ∀ k, ContinuousOn (density k) (Icc 0 1))
    (hne : (⋃ k, path k '' Icc 0 1)ᶜ.Nonempty) (ha : ∀ i k, a i ∉ path k '' Icc 0 1)
    (h : ∀ p, (∀ k, p ∉ path k '' Icc 0 1) → Ω p = bergmanContourIntegral B path density p) :
    ContourRepresentation B a Ω where
  n := n
  path := path
  density := density
  contMDiffOn_path := hpath
  continuousOn_density := hdensity
  outside := (⋃ k, path k '' Icc 0 1)ᶜ
  isOpen_outside := (isCompact_iUnion fun k =>
    isCompact_Icc.image_of_continuousOn (hpath k).continuousOn).isClosed.isOpen_compl
  nonempty_outside := hne
  disjoint_path k := disjoint_compl_left.mono_right (subset_iUnion (fun k => path k '' Icc 0 1) k)
  frontier_outside_subset := by
    rw [frontier_compl]
    exact (isCompact_iUnion fun k =>
      isCompact_Icc.image_of_continuousOn (hpath k).continuousOn).isClosed.frontier_subset
  branchPoint_mem i := by
    rw [mem_compl_iff, mem_iUnion, not_exists]
    exact ha i
  isMeromorphicForm := hΩ
  eq_integral := by
    filter_upwards [self_mem_codiscreteWithin _] with p hp
    exact h p fun k hk => hp (mem_iUnion_of_mem k hk)

end Contour

/-- The segment `[0, 1]` with density `1` represents `½ dp` away from a branch point at `2`. -/
theorem nonempty_contourRepresentation_segment :
    Nonempty (ContourRepresentation testKernel (fun _ : Unit => (2 : ℂ)) (fun _ => 1 / 2)) :=
  ⟨contourRepresentationOfCompl (fun p => by
      rw [chartCoeff_complex]
      exact MeromorphicAt.const _ _) contMDiffOn_segment (fun _ => continuousOn_const)
    ⟨2, by simpa using two_not_mem_segment 0⟩ (fun _ => two_not_mem_segment)
    fun p _ => (bergmanContourIntegral_segment p).symm⟩

/-- The kernel `B(p, q) = dp dq / (p - q)²`, with the Bergman double pole on the diagonal. -/
def doublePoleKernel : ℂ → ℂ → ℂ := fun p q => ((p - q) ^ 2)⁻¹

/-- The third-kind form `dp / (p (p - 1))`, with simple poles at `0` and `1`. -/
def segmentForm : ℂ → ℂ := fun p => (p * (p - 1))⁻¹

/-- `dp / (p (p - 1))` is meromorphic. -/
theorem isMeromorphicForm_segmentForm : IsMeromorphicForm segmentForm := fun p => by
  rw [chartCoeff_complex]
  exact ((MeromorphicAt.id _).mul ((MeromorphicAt.id _).sub (MeromorphicAt.const 1 _))).inv

/-- Off the segment `[0, 1]`, `∫_0^1 dq / (p - q)² = 1/(p - 1) - 1/p = 1/(p (p - 1))`. -/
theorem bergmanContourIntegral_doublePoleKernel_segment {p : ℂ}
    (hp : ∀ k, p ∉ segment k '' Icc 0 1) :
    bergmanContourIntegral doublePoleKernel segment (fun _ _ => 1) p = segmentForm p := by
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, p - t ≠ 0 := fun t ht h =>
    hp 0 ⟨t, ht, (sub_eq_zero.1 h).symm⟩
  have hd : ∀ t : ℝ, deriv (extChartAt 𝓘(ℂ) (segment 0 t) ∘ segment 0) t = 1 := fun t => by
    rw [extChartAt_complex, PartialEquiv.refl_coe, Function.id_comp]
    exact ((hasDerivAt_id t).ofReal_comp).deriv.trans ofReal_one
  have hF : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => (p - s)⁻¹) ((p - t) ^ 2)⁻¹ t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    refine (((hasDerivAt_id t).ofReal_comp.const_sub p).inv (hne t ht)).congr_deriv ?_
    simp only [id_eq, neg_neg, ofReal_one, one_div]
  have hint : IntervalIntegrable (fun t : ℝ => ((p - t) ^ 2)⁻¹) MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact ((continuous_const.sub continuous_ofReal).pow 2).continuousOn.inv₀
      fun t ht => pow_ne_zero 2 (hne t ht)
  have h0 : p ≠ 0 := by simpa only [ofReal_zero, sub_zero] using hne 0 ⟨le_rfl, zero_le_one⟩
  have h1 : p - 1 ≠ 0 := by simpa only [ofReal_one] using hne 1 ⟨zero_le_one, le_rfl⟩
  rw [bergmanContourIntegral, Fin.sum_univ_one]
  simp only [doublePoleKernel, hd, mul_one]
  rw [show (fun t : ℝ => ((p - segment 0 t) ^ 2)⁻¹) = fun t : ℝ => ((p - t) ^ 2)⁻¹ from rfl,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  simp only [ofReal_one, ofReal_zero, sub_zero, segmentForm]
  field_simp
  ring

/-- With the double-pole kernel `dp dq / (p - q)²`, the segment `[0, 1]` with density `1`
represents the third-kind form `dp / (p (p - 1))` off the segment, away from a branch point at
`2`. -/
theorem nonempty_contourRepresentation_doublePoleKernel :
    Nonempty (ContourRepresentation doublePoleKernel (fun _ : Unit => (2 : ℂ)) segmentForm) :=
  ⟨contourRepresentationOfCompl isMeromorphicForm_segmentForm contMDiffOn_segment
    (fun _ => continuousOn_const) ⟨2, by simpa using two_not_mem_segment 0⟩
    (fun _ => two_not_mem_segment)
    fun _ hp => (bergmanContourIntegral_doublePoleKernel_segment hp).symm⟩

/-- No admissible contour runs through a branch point (a hard edge): a path through the branch
point `0` in its interior is excluded. -/
theorem contourRepresentation_path_ne_centredSegment
    (R : ContourRepresentation testKernel (fun _ : Unit => (0 : ℂ)) (fun _ => 0)) (k : Fin R.n) :
    R.path k ≠ centredSegment := by
  intro hk
  apply branchPoint_notMem_closure R () k
  rw [hk]
  refine subset_closure ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  simp only [centredSegment, one_div, sub_self, ofReal_zero]

/-- The index set of the branch points for the contour models: one named branch point, as for
the Airy curve (see §10.5). -/
inductive AiryBranch
  /-- The single branch point. -/ | a
  deriving DecidableEq

instance : Unique AiryBranch := ⟨⟨.a⟩, fun x => by cases x; rfl⟩

instance : Fintype AiryBranch := Unique.fintype

/-- The single branch point placed at `2`, off the segment `[0, 1]` (the Airy curve translated to
`x = (z - 2)²`, `y = z - 2` has its branch point there). -/
def airyBranchPoint : AiryBranch → ℂ := fun _ => 2

/-- Eq. (5-27), the variation of temperatures: `∂Ω = [α, α']`, `Λ = 1`,
`Ω(p) = ∫_α^{α'} B(p, q)`, here on `X = ℂ` with the Bergman kernel `B = dp dq/(p - q)²` of the
sphere and `α = 0`, `α' = 1`, so that `Ω = dp/(p (p - 1))`, a third-kind form with simple poles
at `0` and `1`; the branch point `2` is off the contour, as Eq. (5-13) requires.
See more: eynard-orantin-topological-recursion, Eq. (5-13), p. 34, and Eq. (5-27), p. 36. -/
def temperatureContour : ContourRepresentation doublePoleKernel airyBranchPoint segmentForm :=
  contourRepresentationOfCompl isMeromorphicForm_segmentForm contMDiffOn_segment
    (fun _ => continuousOn_const) ⟨2, by simpa using two_not_mem_segment 0⟩
    (fun _ => two_not_mem_segment)
    fun _ hp => (bergmanContourIntegral_doublePoleKernel_segment hp).symm

/-- The contour of `temperatureContour` is a single path with density `1`. -/
theorem temperatureContour_n : temperatureContour.n = 1 := rfl

/-- `temperatureContour` has the Airy curve's single branch point. -/
theorem card_airyBranch : Fintype.card AiryBranch = 1 := Fintype.card_unique

section Pole

open AdditionalLemmas

/-- The velocity of the unit circle `t ↦ e^{2πit}`. -/
theorem deriv_unitCircleLoop (t : ℝ) :
    deriv (extChartAt 𝓘(ℂ) (unitCircleLoop t) ∘ unitCircleLoop) t =
      2 * π * (unitCircleLoop t * I) := by
  rw [extChartAt_complex, PartialEquiv.refl_coe, Function.id_comp]
  exact (UnitCircle.hasDerivAt_loop t).deriv

/-- The density `Λ(q) = Σ_{n ∈ s} c_n / (2πi n q^n)`: a local primitive of `Σ c_n dq / q^(n+1)`,
over `-2πi`. -/
def polarDensity (s : Finset ℕ) (c : ℕ → ℂ) (q : ℂ) : ℂ :=
  ∑ n ∈ s, c n / (2 * π * I * n) * (q ^ n)⁻¹

/-- A circle round a pole: on the sphere (`X = ℂ`, `B = dp dq/(p - q)²`), a meromorphic form which
is `Σ_{n ∈ s} c_n dp / p^(n+1)`, `n ≥ 1`, outside the unit circle is `∮ B(p, q) Λ(q)` there, for
`Λ = polarDensity s c`, if the branch points lie there too. -/
def polarContour {ι : Type*} {a : ι → ℂ} (ha : ∀ i, 1 < ‖a i‖) {s : Finset ℕ} (hs : 0 ∉ s)
    (c : ℕ → ℂ) {Ω : ℂ → ℂ} (hΩ : IsMeromorphicForm Ω)
    (h : ∀ p, 1 < ‖p‖ → Ω p = ∑ n ∈ s, c n * (p ^ (n + 1))⁻¹) :
    ContourRepresentation doublePoleKernel a Ω where
  n := 1
  path _ := unitCircleLoop
  density _ t := polarDensity s c (unitCircleLoop t)
  contMDiffOn_path _ := (contMDiff_iff_contDiff.2 UnitCircle.contDiff_loop).contMDiffOn
  continuousOn_density _ := by
    refine Continuous.continuousOn (continuous_finsetSum _ fun n _ => continuous_const.mul ?_)
    exact (UnitCircle.contDiff_loop.continuous.pow n).inv₀ fun t =>
      pow_ne_zero n (circleMap_ne_center one_ne_zero)
  outside := {p | 1 < ‖p‖}
  isOpen_outside := isOpen_lt continuous_const continuous_norm
  nonempty_outside := ⟨2, by simp⟩
  disjoint_path _ := by
    rw [show unitCircleLoop '' Icc 0 1 = _ from UnitCircle.image_loop, disjoint_left]
    intro p hp hp'
    exact (mem_sphere_zero_iff_norm.1 hp').not_gt hp
  frontier_outside_subset p hp := by
    rw [iUnion_const, show unitCircleLoop '' Icc 0 1 = _ from UnitCircle.image_loop,
      mem_sphere_zero_iff_norm]
    exact (frontier_lt_subset_eq continuous_const continuous_norm hp).symm
  branchPoint_mem := ha
  isMeromorphicForm := hΩ
  eq_integral := by
    filter_upwards [self_mem_codiscreteWithin _] with p hp
    rw [h p hp, ← UnitCircle.circleIntegral_polar hs c hp,
      ← UnitCircle.integral_eq_circleIntegral, bergmanContourIntegral, Fin.sum_univ_one]
    simp only [deriv_unitCircleLoop]
    rfl

/-- `dp / p^n` is meromorphic on `ℂ`. -/
theorem isMeromorphicForm_inv_pow (n : ℕ) : IsMeromorphicForm fun p : ℂ => (p ^ n)⁻¹ := fun p => by
  rw [chartCoeff_complex]
  exact ((MeromorphicAt.id _).pow n).inv

/-- `dp/p⁵`, a form of the second type with a pole of high order at `0`, has the standard
representation by the unit circle round its pole; the branch point `2` is outside. -/
theorem exists_contourRepresentation_unitCircle :
    ∃ R : ContourRepresentation (fun p q : ℂ => ((p - q) ^ 2)⁻¹) (fun _ : Unit => (2 : ℂ))
      fun p => (p ^ 5)⁻¹, ∀ k t, R.path k t = circleMap 0 1 (2 * π * t) :=
  ⟨polarContour (s := {4}) (c := 1) (fun _ => by simp) (by simp) (isMeromorphicForm_inv_pow 5)
    fun p _ => by simp, fun _ _ => rfl⟩

/-- The unit circle represents `dp/p⁵` only if every branch point lies outside it. -/
theorem one_lt_norm_branchPoint : ∀ (a : Unit → ℂ)
    (R : ContourRepresentation (fun p q : ℂ => ((p - q) ^ 2)⁻¹) a fun p => (p ^ 5)⁻¹),
    (∀ k t, R.path k t = circleMap 0 1 (2 * π * t)) → 1 < ‖a ()‖ := by
  intro a R hR
  have hR' : ∀ k, R.path k = unitCircleLoop := fun k => funext (hR k)
  by_contra hi
  have hfr : frontier R.outside ⊆ Metric.sphere 0 1 := fun p hp => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 (R.frontier_outside_subset hp)
    rwa [hR' k, show unitCircleLoop '' Icc 0 1 = _ from UnitCircle.image_loop] at hk
  have hball : Metric.ball (0 : ℂ) 1 ⊆ R.outside := by
    refine (convex_ball (0 : ℂ) 1).isPreconnected.subset_left_of_subset_union R.isOpen_outside
      isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure)
      (fun p hp => ?_) ?_
    · by_contra h
      rw [mem_union, mem_compl_iff, not_or, not_not] at h
      have hp' := hfr (R.isOpen_outside.frontier_eq ▸ ⟨h.2, h.1⟩ : p ∈ frontier R.outside)
      exact (mem_ball_zero_iff.1 hp).ne (mem_sphere_zero_iff_norm.1 hp')
    · have h : a () ∈ closure (Metric.ball (0 : ℂ) 1) := by
        rw [closure_ball (0 : ℂ) one_ne_zero, mem_closedBall_zero_iff]
        exact not_lt.1 hi
      rw [inter_comm]
      exact mem_closure_iff.1 h _ R.isOpen_outside (R.branchPoint_mem ())
  have h0 : (0 : ℂ) ∈ R.outside := hball (Metric.mem_ball_self one_pos)
  refine UnitCircle.not_eventually_eq_integral R.continuousOn_density ?_
  filter_upwards [mem_codiscreteWithin_iff_forall_mem_nhdsNE.1 R.eq_integral 0 h0,
    nhdsWithin_le_nhds (R.isOpen_outside.mem_nhds h0)] with p hp hp'
  refine (hp.resolve_right fun h => h hp').trans ?_
  simp only [bergmanContourIntegral, hR', deriv_unitCircleLoop]
  rfl

/-- The curve `x = z + 4/z`, `y = z` with `y_t(z) = z - t/z³`: a deformation at the pole `z = 0` of
`x`. The branch points are `±2`. -/
def poleShift : SpectralCurveDeformation ℂ where
  x _ z := z + 4 * z⁻¹
  y t z := z - t * (z ^ 3)⁻¹
  meromorphicAt_x _ p := by
    rw [extChartAt_complex, PartialEquiv.refl_symm, PartialEquiv.refl_coe, Function.comp_id]
    exact (MeromorphicAt.id p).add ((MeromorphicAt.const 4 p).mul (MeromorphicAt.id p).inv)
  meromorphicAt_y t p := by
    rw [extChartAt_complex, PartialEquiv.refl_symm, PartialEquiv.refl_coe, Function.comp_id]
    exact (MeromorphicAt.id p).sub ((MeromorphicAt.const t p).mul ((MeromorphicAt.id p).pow 3).inv)
  analyticAt_x := by
    filter_upwards [(Set.finite_singleton (0 : ℂ)).compl_mem_codiscrete] with p hp
    exact analyticAt_chart_complex (fun _ z => z + 4 * z⁻¹)
      (analyticAt_snd.add (analyticAt_const.mul (analyticAt_snd.inv (by simpa using hp))))
  analyticAt_y := by
    filter_upwards [(Set.finite_singleton (0 : ℂ)).compl_mem_codiscrete] with p hp
    exact analyticAt_chart_complex (fun t z => z - t * (z ^ 3)⁻¹) (analyticAt_snd.sub
      (analyticAt_fst.mul ((analyticAt_snd.pow 3).inv (by simpa using hp))))
  meromorphicAt_variationAt_x _ :=
    meromorphicAt_variationAt_complex (fun _ => 0) (fun z => hasDerivAt_const 0 (z + 4 * z⁻¹))
      (by fun_prop)
  meromorphicAt_variationAt_y p := by
    have h : variationAt (fun t z => z - t * (z ^ 3)⁻¹) = fun z : ℂ => -(z ^ 3)⁻¹ := funext fun z =>
      (((hasDerivAt_id (0 : ℂ)).mul_const (z ^ 3)⁻¹).const_sub z).deriv.trans (by simp)
    rw [h, extChartAt_complex, PartialEquiv.refl_symm, PartialEquiv.refl_coe, Function.comp_id]
    exact ((MeromorphicAt.id p).pow 3).inv.neg

/-- Off the pole, `Ω = (1/z³)(1 - 4/z²) dz = (1/z³ - 4/z⁵) dz`. -/
theorem variationForm_poleShift {p : ℂ} (hp : p ≠ 0) :
    poleShift.variationForm p = (p ^ 3)⁻¹ - 4 * (p ^ 5)⁻¹ := by
  have hy : deriv (fun t : ℂ => p - t * (p ^ 3)⁻¹) 0 = -(p ^ 3)⁻¹ :=
    (((hasDerivAt_id (0 : ℂ)).mul_const (p ^ 3)⁻¹).const_sub p).deriv.trans (by simp)
  have hx : deriv (fun _ : ℂ => p + 4 * p⁻¹) 0 = 0 := deriv_const _ _
  have hdx : deriv (fun w : ℂ => w + 4 * w⁻¹) p = 1 + 4 * -(p ^ 2)⁻¹ :=
    ((hasDerivAt_id p).add ((hasDerivAt_inv hp).const_mul 4)).deriv
  simp only [SpectralCurveDeformation.variationForm, variationAt, poleShift, extChartAt_complex,
    PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq, Function.comp_id, hy, hx, hdx]
  field_simp
  ring

/-- The branch points `±2` of `x = z + 4/z`. -/
def poleShiftBranchPoint : Bool → ℂ := fun b => bif b then 2 else -2

/-- They are the zeros of `dx`. -/
theorem deriv_x_poleShift_eq_zero_iff {p : ℂ} (hp : p ≠ 0) :
    deriv (poleShift.x 0) p = 0 ↔ p ∈ range poleShiftBranchPoint := by
  have hdx : deriv (poleShift.x 0) p = 1 + 4 * -(p ^ 2)⁻¹ :=
    ((hasDerivAt_id p).add ((hasDerivAt_inv hp).const_mul 4)).deriv
  have h : 1 + 4 * -(p ^ 2)⁻¹ = (p - 2) * (p + 2) * (p ^ 2)⁻¹ := by field_simp; ring
  rw [hdx, h, mul_eq_zero, or_iff_left (inv_ne_zero (pow_ne_zero 2 hp)), mul_eq_zero, sub_eq_zero,
    ← eq_neg_iff_add_eq_zero, mem_range, Bool.exists_bool, or_comm]
  exact or_congr eq_comm eq_comm

/-- The variation form of `poleShift`, with its pole of order `5` at the pole of `x`, is an integral
over the unit circle outside that circle, where both branch points lie. -/
def poleShiftContour :
    ContourRepresentation doublePoleKernel poleShiftBranchPoint poleShift.variationForm :=
  polarContour (s := {2, 4}) (c := fun n => if n = 2 then 1 else -4)
    (fun b => by cases b <;> simp [poleShiftBranchPoint]) (by simp)
    (isMeromorphicForm_variationForm poleShift) fun p hp => by
      rw [variationForm_poleShift (norm_pos_iff.1 (one_pos.trans hp))]
      simp [sub_eq_add_neg]

end Pole

end TopologicalRecursion.Sanity
