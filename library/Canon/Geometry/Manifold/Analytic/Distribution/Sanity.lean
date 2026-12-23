import Canon.Geometry.Manifold.Analytic.Distribution
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Defs

universe u

open scoped Manifold Topology ContDiff Distributions
open TopologicalSpace Set Filter

noncomputable section

section RealAnalytic

/-- A function `ℝ → ℂ` is a global section of `𝒜_ℝ` iff it is real analytic at every point.
Catches `𝒜_M` built from `C^∞` functions instead of analytic ones.
Catalogue: rt-not-standard-sheaves-real-analytic-manifold-functions-differenti. -/
theorem realAnalytic_pred_top_iff (f : ℝ → ℂ) :
    (realAnalyticLocalPredicate 𝓘(ℝ, ℝ) ℝ).pred (U := ⊤) (fun x => f x.1) ↔
      ∀ x, AnalyticAt ℝ f x := by
  refine ⟨fun h x => ?_, fun h x => ?_⟩
  · exact (contMDiffAt_iff_contDiffAt.1 (contMDiffAt_subtype_iff.1 (h ⟨x, trivial⟩))).analyticAt
  · exact contMDiffAt_subtype_iff.2 (contMDiffAt_iff_contDiffAt.2 (h x.1).contDiffAt)

/-- `t ↦ |t|` is not a section of `𝒜_ℝ` over `ℝ`. Catches `𝒜_M` built from continuous functions.
Catalogue: rt-not-standard-sheaves-real-analytic-manifold-functions-differenti. -/
theorem not_realAnalytic_abs :
    ¬ (realAnalyticLocalPredicate 𝓘(ℝ, ℝ) ℝ).pred (U := ⊤) (fun x => ((|x.1| : ℝ) : ℂ)) := by
  intro h
  have h0 := ((realAnalytic_pred_top_iff fun t : ℝ => ((|t| : ℝ) : ℂ)).1 h 0).differentiableAt
  have := Complex.reCLM.differentiableAt.comp (0 : ℝ) h0
  exact not_differentiableAt_abs_zero (by
    simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using this)

end RealAnalytic

section DifferentialOperator

/-- The extension by zero to `ℝ` of a function on an open `V ⊆ ℝ`.
Catalogue: rt-not-standard-sheaves-real-analytic-manifold-functions-differenti. -/
def extendByZero {V : Opens ℝ} (f : V → ℂ) (t : ℝ) : ℂ := by
  classical exact if h : t ∈ V then f ⟨t, h⟩ else 0

/-- The extension by zero of a section of `𝒜_ℝ` over `V` is analytic at points of `V`.
Catalogue: rt-not-standard-sheaves-real-analytic-manifold-functions-differenti. -/
theorem analyticAt_extendByZero {V : Opens ℝ} (f : realAnalyticSubalgebra 𝓘(ℝ, ℝ) ℝ V) (y : V) :
    AnalyticAt ℝ (extendByZero f.1) y := by
  have e : (fun z : V => extendByZero f.1 z) = f.1 := funext fun z => dif_pos z.2
  have h : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ω (fun z : V => extendByZero f.1 z) y := by
    rw [e]
    exact f.2 y
  exact (contMDiffAt_iff_contDiffAt.1 (contMDiffAt_subtype_iff.1 h)).analyticAt

/-- Extension by zero commutes with restriction near points of the smaller open set.
Catalogue: rt-not-standard-sheaves-real-analytic-manifold-functions-differenti. -/
theorem extendByZero_eventuallyEq {V W : Opens ℝ} (h : W ≤ V) (f : V → ℂ) (y : W) :
    extendByZero (fun z : W => f ⟨z.1, h z.2⟩) =ᶠ[𝓝 (y : ℝ)] extendByZero f := by
  filter_upwards [W.isOpen.mem_nhds y.2] with t ht
  rw [extendByZero, extendByZero, dif_pos (show t ∈ W from ht), dif_pos (show t ∈ V from h ht)]

/-- `d/dt` on `𝒜_ℝ(V)`.
Catalogue: rt-not-standard-sheaves-real-analytic-manifold-functions-differenti. -/
def derivOp (V : Opens ℝ) : Module.End ℂ (realAnalyticSubalgebra 𝓘(ℝ, ℝ) ℝ V) where
  toFun f := ⟨fun y => deriv (extendByZero f.1) y,
    show ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ω fun y : V => deriv (extendByZero f.1) y from fun y =>
      contMDiffAt_subtype_iff.2
        (contMDiffAt_iff_contDiffAt.2 (analyticAt_extendByZero f y).deriv.contDiffAt)⟩
  map_add' f g := Subtype.ext <| funext fun y => by
    have e : extendByZero (f.1 + g.1) = extendByZero f.1 + extendByZero g.1 :=
      funext fun t => by simp only [extendByZero, Pi.add_apply]; split_ifs <;> simp only [add_zero]
    change deriv (extendByZero (f.1 + g.1)) y = _
    rw [e, deriv_add (analyticAt_extendByZero f y).differentiableAt
      (analyticAt_extendByZero g y).differentiableAt]
    rfl
  map_smul' c f := Subtype.ext <| funext fun y => by
    have e : extendByZero (c • f.1) = fun t => c * extendByZero f.1 t :=
      funext fun t => by
        simp only [extendByZero, Pi.smul_apply]; split_ifs <;> simp only [smul_eq_mul, mul_zero]
    change deriv (extendByZero (c • f.1)) y = _
    rw [e, deriv_const_mul c (analyticAt_extendByZero f y).differentiableAt]
    rfl

/-- `d/dt` as a natural endomorphism of `𝒜_ℝ`.
Catalogue: rt-not-standard-sheaves-real-analytic-manifold-functions-differenti. -/
def derivEnd : analyticEndomorphisms 𝓘(ℝ, ℝ) ℝ ⊤ :=
  ⟨fun V => derivOp V.1, fun _ _ h f => Subtype.ext <| funext fun y =>
    (extendByZero_eventuallyEq h f.1 y).deriv_eq⟩

/-- `d/dt` is a global section of `𝒟_ℝ`. Catches `𝒟_M` reduced to multiplication operators.
Catalogue: rt-not-standard-sheaves-real-analytic-manifold-functions-differenti. -/
theorem deriv_mem_differentialOperator : derivEnd ∈ differentialOperatorSections 𝓘(ℝ, ℝ) ℝ ⊤ :=
  fun _ _ => ⟨⊤, trivial, fun _ _ _ => Algebra.subset_adjoin <| Or.inr fun _ f g =>
    Subtype.ext <| funext fun y => by
      have e : extendByZero (f.1 * g.1) = extendByZero f.1 * extendByZero g.1 :=
        funext fun t => by
          simp only [extendByZero, Pi.mul_apply]; split_ifs <;> simp only [mul_zero]
      have hf : extendByZero f.1 y = f.1 y := dif_pos y.2
      have hg : extendByZero g.1 y = g.1 y := dif_pos y.2
      change deriv (extendByZero (f.1 * g.1)) y =
        f.1 y * deriv (extendByZero g.1) y + deriv (extendByZero f.1) y * g.1 y
      rw [e, deriv_mul (analyticAt_extendByZero f y).differentiableAt
        (analyticAt_extendByZero g y).differentiableAt, hf, hg]
      ring⟩

/-- `d/dt ∈ 𝒟_ℝ(ℝ)` acts on `𝒜_ℝ(ℝ)` by `•`, as `f ↦ f′`.
Catalogue: rt-not-standard-sheaves-real-analytic-manifold-functions-differenti. -/
theorem derivEnd_smul (f : realAnalyticSubalgebra 𝓘(ℝ, ℝ) ℝ ⊤) :
    (⟨derivEnd, deriv_mem_differentialOperator⟩ : differentialOperatorSections 𝓘(ℝ, ℝ) ℝ ⊤) • f =
      derivOp ⊤ f :=
  rfl

end DifferentialOperator

section ScaledLine

/-- `ℝ` with the preferred chart `t ↦ σ(x) t` at `x`, `σ(x) = -2` for `x < 0` and `1`
otherwise. Catalogue: rt-def-sheaf-densities. -/
def ScaledLine : Type := ℝ

/-- The topology of `ScaledLine` is that of `ℝ`. Catalogue: rt-def-sheaf-densities. -/
instance : TopologicalSpace ScaledLine := inferInstanceAs (TopologicalSpace ℝ)

/-- The scale `σ(x)` of the chart at `x`. Catalogue: rt-def-sheaf-densities. -/
def scale (x : ℝ) : ℝ := if x < 0 then -2 else 1

/-- `σ(x) ≠ 0`. Catalogue: rt-def-sheaf-densities. -/
theorem scale_ne_zero (x : ℝ) : scale x ≠ 0 := by
  unfold scale
  split_ifs <;> norm_num

/-- The chart `t ↦ σ(x) t`. Catalogue: rt-def-sheaf-densities. -/
def scaledChart (x : ℝ) : OpenPartialHomeomorph ScaledLine ℝ :=
  (Homeomorph.mulLeft₀ (scale x) (scale_ne_zero x)).toOpenPartialHomeomorph

/-- The charted-space structure of `ScaledLine`. Catalogue: rt-def-sheaf-densities. -/
instance : ChartedSpace ℝ ScaledLine where
  atlas := range scaledChart
  chartAt x := scaledChart x
  mem_chart_source _ := trivial
  chart_mem_atlas x := ⟨x, rfl⟩

/-- `ScaledLine` is a real analytic manifold (chart changes are linear).
Catalogue: rt-def-sheaf-densities. -/
instance : IsManifold 𝓘(ℝ, ℝ) ω ScaledLine :=
  isManifold_of_contDiffOn _ _ _ (by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    have e : (𝓘(ℝ, ℝ) ∘ ((scaledChart a).symm ≫ₕ scaledChart b) ∘ 𝓘(ℝ, ℝ).symm) =
        fun t => scale b * ((scale a)⁻¹ * t) := rfl
    rw [e]
    exact (contDiff_const.mul (contDiff_const.mul contDiff_id)).contDiffOn)

/-- The preferred chart at `x` is `t ↦ σ(x) t`. Catalogue: rt-def-sheaf-densities. -/
theorem extChartAt_scaled (x : ScaledLine) (t : ℝ) : extChartAt 𝓘(ℝ, ℝ) x t = scale x * t := rfl

/-- Its inverse is `t ↦ σ(x)⁻¹ t`. Catalogue: rt-def-sheaf-densities. -/
theorem extChartAt_scaled_symm (x : ScaledLine) (t : ℝ) :
    (extChartAt 𝓘(ℝ, ℝ) x).symm t = ((scale x)⁻¹ * t : ℝ) := rfl

/-- The Jacobian of the chart change from `x` to `y` is `σ(y) σ(x)⁻¹`.
Catalogue: rt-def-sheaf-densities. -/
theorem det_tangentCoordChange_scaled (x y z : ScaledLine) :
    (tangentCoordChange 𝓘(ℝ, ℝ) x y z).det = scale y * (scale x)⁻¹ := by
  have hd : HasDerivAt (fun t : ℝ => scale y * (scale x)⁻¹ * t) (scale y * (scale x)⁻¹)
      (extChartAt 𝓘(ℝ, ℝ) x z) :=
    ((hasDerivAt_id _).const_mul (scale y * (scale x)⁻¹)).congr_deriv (mul_one _)
  have hfun : (extChartAt 𝓘(ℝ, ℝ) y ∘ (extChartAt 𝓘(ℝ, ℝ) x).symm) =
      fun t : ℝ => scale y * (scale x)⁻¹ * t := by
    funext t
    rw [Function.comp_apply, extChartAt_scaled_symm, extChartAt_scaled, mul_assoc]
  rw [tangentCoordChange_def, hfun, modelWithCornersSelf_coe, range_id, fderivWithin_univ,
    hd.hasFDerivAt.fderiv, ContinuousLinearMap.det_toSpanSingleton]

/-- The density `|dt|`, whose coefficient in the chart at `y` is `1/|σ(y)|`, is a global section
of `ν`. Catches densities without the Jacobian, with the signed Jacobian (orientation sheaf), or
with the inverse Jacobian (`1/|σ(y)|` fails in each case at `0`).
Catalogue: rt-def-sheaf-densities. -/
theorem invAbsScale_mem_density :
    (densityLocalPredicate 𝓘(ℝ, ℝ) ScaledLine).pred (U := ⊤)
      (fun y => (((|scale y.1|)⁻¹ : ℝ) : ℂ)) := by
  intro x
  refine ⟨fun _ => (((|scale x.1|)⁻¹ : ℝ) : ℂ), analyticAt_const,
    Eventually.of_forall fun y _ => ?_⟩
  dsimp only
  rw [det_tangentCoordChange_scaled, ← Complex.ofReal_mul, abs_mul, abs_inv, ← mul_assoc,
    inv_mul_cancel₀ (abs_ne_zero.2 (scale_ne_zero y)), one_mul]

/-- The section with coefficient `1` in every preferred chart is not a density on `ScaledLine`:
in the chart at `0` its coefficient jumps from `2` to `1`. Catches densities without the Jacobian.
Catalogue: rt-def-sheaf-densities. -/
theorem one_not_mem_density :
    ¬ (densityLocalPredicate 𝓘(ℝ, ℝ) ScaledLine).pred (U := ⊤) (fun _ => (1 : ℂ)) := by
  intro h
  obtain ⟨g, hg, hev⟩ := h ⟨(0 : ℝ), trivial⟩
  have hval : ∀ᶠ y in 𝓝 (0 : ℝ), ((|scale y| : ℝ) : ℂ) = g y := by
    filter_upwards [hev] with y hy
    have := hy trivial
    erw [det_tangentCoordChange_scaled, extChartAt_scaled] at this
    simpa only [scale, lt_self_iff_false, ↓reduceIte, inv_one, mul_one, one_mul] using this
  have hg0 : ContinuousAt g 0 := by
    convert hg.continuousAt using 1
    exact (mul_zero (scale 0)).symm
  have h1 : g 0 = 1 := by
    simpa only [scale, lt_self_iff_false, ↓reduceIte, abs_one, Complex.ofReal_one] using
      hval.self_of_nhds.symm
  have h2 : ∀ᶠ y in 𝓝[<] (0 : ℝ), g y = 2 := by
    filter_upwards [nhdsWithin_le_nhds hval, self_mem_nhdsWithin] with y hy hy0
    rw [← hy, scale, if_pos (show y < 0 from hy0)]
    norm_num
  have := tendsto_nhds_unique (hg0.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (h2.mono fun y hy => hy.symm))
  rw [h1] at this
  norm_num at this

/-- The section with coefficient `1` in every preferred chart is not a density with `C^∞`
coefficients on `ScaledLine`: in the chart at `0` its coefficient jumps from `2` to `1`. Catches
`C^∞` densities without the Jacobian.
Catalogue: rt-def-sheaf-densities. -/
theorem one_not_mem_smoothDensity :
    ¬ (smoothDensityLocalPredicate 𝓘(ℝ, ℝ) ScaledLine).pred (U := ⊤) (fun _ => (1 : ℂ)) := by
  intro h
  obtain ⟨g, hg, hev⟩ := h ⟨(0 : ℝ), trivial⟩
  have hval : ∀ᶠ y in 𝓝 (0 : ℝ), ((|scale y| : ℝ) : ℂ) = g y := by
    filter_upwards [hev] with y hy
    have := hy trivial
    erw [det_tangentCoordChange_scaled, extChartAt_scaled] at this
    simpa only [scale, lt_self_iff_false, ↓reduceIte, inv_one, mul_one, one_mul] using this
  have hg0 : ContinuousAt g 0 := by
    convert hg.continuousAt using 1
    exact (mul_zero (scale 0)).symm
  have h1 : g 0 = 1 := by
    simpa only [scale, lt_self_iff_false, ↓reduceIte, abs_one, Complex.ofReal_one] using
      hval.self_of_nhds.symm
  have h2 : ∀ᶠ y in 𝓝[<] (0 : ℝ), g y = 2 := by
    filter_upwards [nhdsWithin_le_nhds hval, self_mem_nhdsWithin] with y hy hy0
    rw [← hy, scale, if_pos (show y < 0 from hy0)]
    norm_num
  have := tendsto_nhds_unique (hg0.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (h2.mono fun y hy => hy.symm))
  rw [h1] at this
  norm_num at this

/-- Every point of `ℝ` lies in the chart domain of `ScaledLine`.
Catalogue: rt-not-standard-sheaves-real-analytic-manifold-functions-differenti. -/
theorem mem_scaledDomain (x : ScaledLine) (z : ℝ) :
    z ∈ distributionChartDomain 𝓘(ℝ, ℝ) ScaledLine x ⊤ :=
  ⟨⟨trivial, trivial⟩, trivial⟩

/-- The family `x ↦ |σ(x)| δ_{σ(x) p}` (complex-valued).
Catalogue: rt-not-standard-sheaves-real-analytic-manifold-functions-differenti. -/
def scaledDelta (p : ℝ) (x : ScaledLine) :
    𝓓'(distributionChartDomain 𝓘(ℝ, ℝ) ScaledLine x ⊤, ℂ) :=
  ((|scale x| : ℝ) : ℂ) • Distribution.mapCLM Complex.ofRealCLM (Distribution.delta (scale x * p))

/-- `|σ_x| δ_{φ_x(p)}` is a distribution (a generalised function) on `ScaledLine`. Catches the
transformation law without the Jacobian (densities) or with the signed Jacobian.
Catalogue: rt-not-standard-sheaves-real-analytic-manifold-functions-differenti. -/
theorem scaledDelta_mem (p : ℝ) : scaledDelta p ∈ distributionSections 𝓘(ℝ, ℝ) ScaledLine ⊤ := by
  intro x y χ ψ _ _ h₃
  have hψ := h₃ (scale x * p) (mem_scaledDomain x _) trivial
  have e : extChartAt 𝓘(ℝ, ℝ) y ((extChartAt 𝓘(ℝ, ℝ) x).symm (scale x * p)) = scale y * p := by
    show scale y * ((scale x)⁻¹ * (scale x * p)) = scale y * p
    rw [inv_mul_cancel_left₀ (scale_ne_zero x)]
  rw [det_tangentCoordChange_scaled, e] at hψ
  change ((|scale y| : ℝ) : ℂ) * ((χ (scale y * p) : ℝ) : ℂ) =
    ((|scale x| : ℝ) : ℂ) * ((ψ (scale x * p) : ℝ) : ℂ)
  rw [hψ, Complex.ofReal_mul, ← mul_assoc]
  congr 1
  rw [← Complex.ofReal_mul, abs_mul, abs_inv, mul_left_comm,
    mul_inv_cancel₀ (abs_ne_zero.2 (scale_ne_zero x)), mul_one]

/-- `σ(0) = 1`. Catalogue:
rt-not-standard-sheaves-real-analytic-manifold-functions-differenti. -/
theorem scale_zero : scale 0 = 1 := if_neg (lt_irrefl 0)

/-- `σ(-1) = -2`. Catalogue:
rt-not-standard-sheaves-real-analytic-manifold-functions-differenti. -/
theorem scale_neg_one : scale (-1) = -2 := if_pos (by norm_num)

/-- The unscaled Dirac family `x ↦ δ_{φ_x(p)}` is not a distribution on `ScaledLine`: for the
charts at `0` (`σ = 1`) and at `-1` (`σ = -2`) the law `u_y(χ) = u_x(|det Dτ| · χ ∘ τ)` reads
`χ(-2p) = 2 χ(-2p)`, false for a bump `χ` equal to `1` at `-2p`. Catches a carrier with no
transformation law (every chartwise family a distribution) and distributions transforming as
densities read with the wrong factor.
Catalogue: rt-not-standard-sheaves-real-analytic-manifold-functions-differenti. -/
theorem delta_not_mem_distributionSections (p : ℝ) :
    (fun x : ScaledLine => Distribution.mapCLM Complex.ofRealCLM
      (Distribution.delta (scale x * p))) ∉ distributionSections 𝓘(ℝ, ℝ) ScaledLine ⊤ := by
  intro h
  let x : ScaledLine := (0 : ℝ)
  let y : ScaledLine := (-1 : ℝ)
  let b : ContDiffBump (-2 * p) := ⟨1, 2, one_pos, one_lt_two⟩
  have hb : b (-2 * p) = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
  let χ : 𝓓(distributionChartDomain 𝓘(ℝ, ℝ) ScaledLine y ⊤, ℝ) :=
    ⟨b, b.contDiff, b.hasCompactSupport, fun z _ => mem_scaledDomain y z⟩
  let ψ : 𝓓(distributionChartDomain 𝓘(ℝ, ℝ) ScaledLine x ⊤, ℝ) :=
    ⟨fun z => 2 * b (-2 * z), contDiff_const.mul (b.contDiff.comp (contDiff_const.mul contDiff_id)),
      (b.hasCompactSupport.comp_homeomorph
        (Homeomorph.mulLeft₀ (-2 : ℝ) (by norm_num))).mul_left (f := fun _ => (2 : ℝ)),
      fun z _ => mem_scaledDomain x z⟩
  have key := h x y χ ψ (fun _ _ => trivial) (fun _ _ => trivial) fun z _ _ => by
    rw [det_tangentCoordChange_scaled, extChartAt_scaled_symm, extChartAt_scaled]
    change 2 * b (-2 * z) = |scale (-1) * (scale 0)⁻¹| * b (scale (-1) * ((scale 0)⁻¹ * z))
    rw [scale_zero, scale_neg_one, inv_one, one_mul, mul_one]
    norm_num
  change ((b (scale (-1) * p) : ℝ) : ℂ) = ((2 * b (-2 * (scale 0 * p)) : ℝ) : ℂ) at key
  rw [scale_zero, scale_neg_one, one_mul, hb] at key
  norm_num at key

end ScaledLine

section DensityExtra

/-- In dimension zero every function is a density (the model space is a point, so the condition
compares a section with itself). Catalogue: rt-def-sheaf-densities. -/
theorem densityLocalPredicate_dim_zero (U : Opens (Fin 0 → ℝ)) (s : U → ℂ) :
    (densityLocalPredicate 𝓘(ℝ, Fin 0 → ℝ) (Fin 0 → ℝ)).pred s := by
  intro x
  refine ⟨fun _ => s x * ((|(tangentCoordChange 𝓘(ℝ, Fin 0 → ℝ) x.1 x.1 x.1).det| : ℝ) : ℂ),
    analyticAt_const, Eventually.of_forall fun y hy => ?_⟩
  obtain rfl : y = x.1 := Subsingleton.elim _ _
  rfl

/-- On `ℝ` with its identity chart every chart change has Jacobian `1`.
Catalogue: rt-def-sheaf-densities. -/
theorem det_tangentCoordChange_real (x y z : ℝ) : (tangentCoordChange 𝓘(ℝ, ℝ) x y z).det = 1 := by
  rw [tangentCoordChange_def, extChartAt_model_space_eq_id, extChartAt_model_space_eq_id]
  simp only [PartialEquiv.refl_coe, PartialEquiv.refl_symm, CompTriple.comp_eq,
    modelWithCornersSelf_coe, range_id, id_eq, fderivWithin_univ, fderiv_id, LinearMap.det_ring,
    ContinuousLinearMap.coe_id, LinearMap.id_coe]

/-- The `C^∞`, not real analytic, function `expNegInvGlue` is a density with `C^∞` coefficients
on `ℝ`. Catches `C^∞` densities read with real analytic coefficients.
Catalogue: rt-def-sheaf-densities. -/
theorem expNegInvGlue_mem_smoothDensity :
    (smoothDensityLocalPredicate 𝓘(ℝ, ℝ) ℝ).pred (U := ⊤) (fun y => (expNegInvGlue y.1 : ℂ)) := by
  intro x
  refine ⟨fun t => (expNegInvGlue t : ℂ),
    (Complex.ofRealCLM.contDiff.comp expNegInvGlue.contDiff).contDiffAt,
    Eventually.of_forall fun y _ => ?_⟩
  rw [det_tangentCoordChange_real, extChartAt_model_space_eq_id]
  simp only [abs_one, Complex.ofReal_one, mul_one, PartialEquiv.refl_coe, id_eq]

end DensityExtra

section General

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type u} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ω M] [I.Boundaryless]

/-- Multiplication by a real analytic function `a` on `U`, a natural endomorphism.
Catalogue: rt-not-standard-sheaves-real-analytic-manifold-functions-differenti. -/
def mulEnd {U : Opens M} (a : realAnalyticSubalgebra I M U) : analyticEndomorphisms I M U :=
  ⟨fun V => LinearMap.mulLeft ℂ (realAnalyticRestrict V.2 a), fun _ _ h f => by
    rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, map_mul]
    rfl⟩

/-- Multiplication by a real analytic function is a section of `𝒟_M`. Catches `𝒟_M` generated by
derivations alone.
Catalogue: rt-not-standard-sheaves-real-analytic-manifold-functions-differenti. -/
theorem mulEnd_mem_differentialOperator {U : Opens M} (a : realAnalyticSubalgebra I M U) :
    mulEnd a ∈ differentialOperatorSections I M U :=
  fun _ hx => ⟨U, hx, fun _ _ hU => Algebra.subset_adjoin <| Or.inl
    ⟨realAnalyticRestrict hU a, fun _ _ => rfl⟩⟩

omit [IsManifold I ω M] [I.Boundaryless] in
/-- `𝒟_M(U)` acts on `𝒜_M(U)` by `P • f = P_U f`, and the action is
multiplicative (`(P * Q) • f = P • Q • f`).
Catalogue: rt-not-standard-sheaves-real-analytic-manifold-functions-differenti. -/
theorem differentialOperator_mul_smul {U : Opens M} (P Q : differentialOperatorSections I M U)
    (f : realAnalyticSubalgebra I M U) :
    P • f = P.1.1 ⟨U, le_rfl⟩ f ∧ (P * Q) • f = P • Q • f :=
  ⟨rfl, rfl⟩

omit [IsManifold I ω M] [I.Boundaryless] in
/-- Mathlib's `MulAction` API for `𝒟_M(U)` on `𝒜_M(U)` (`mul_smul`,
`smul_smul`) elaborates, and the smul of the `MulAction` shortcut is
`instSMulDifferentialOperatorSections`.
Catalogue: rt-not-standard-sheaves-real-analytic-manifold-functions-differenti. -/
theorem differentialOperator_mulAction_api {U : Opens M}
    (P Q : differentialOperatorSections I M U) (f : realAnalyticSubalgebra I M U) :
    (instMulActionDifferentialOperatorSections I M U).toSMul =
        instSMulDifferentialOperatorSections I M U ∧
      (P * Q) • f = P • Q • f ∧ P • Q • f = (P * Q) • f :=
  ⟨rfl, mul_smul P Q f, smul_smul P Q f⟩

omit [I.Boundaryless] in
/-- `𝒜_M(U)` acts on the densities over `U` by `a • s`, pointwise
multiplication of coefficients. Catalogue: rt-def-sheaf-densities. -/
theorem densitySections_smul_coe {U : Opens M} (a : realAnalyticSubalgebra I M U)
    (s : densitySections I M U) :
    ((a • s : densitySections I M U) : U → ℂ) = fun y => a.1 y * s.1 y :=
  rfl

omit [IsManifold I ω M] [I.Boundaryless] in
/-- The sections of the presheaf of rings `𝒟_M` over `U` are
`RingCat.of (𝒟_M(U))`.
Catalogue: rt-not-standard-sheaves-real-analytic-manifold-functions-differenti. -/
theorem differentialOperatorPresheaf_obj (U : Opens M) :
    (differentialOperatorPresheaf I M).obj (Opposite.op U) =
      RingCat.of (differentialOperatorSections I M U) :=
  rfl

/-- Over an empty open set the only distribution is `0`.
Catalogue: rt-not-standard-sheaves-real-analytic-manifold-functions-differenti. -/
theorem distributionSections_eq_zero_of_empty (V : Opens M) (hV : (V : Set M) = ∅)
    (u : distributionSections I M V) : u = 0 := by
  refine Subtype.ext <| funext fun x => DFunLike.ext _ _ fun χ => ?_
  have hχ : χ = 0 := TestFunction.ext fun z => image_eq_zero_of_notMem_tsupport fun h =>
    eq_empty_iff_forall_notMem.1 hV _ (χ.tsupport_subset h).2
  rw [hχ]
  simp only [map_zero, ZeroMemClass.coe_zero, Pi.zero_apply]

/-- Restriction along `U ≤ U` is the identity. Catches a restriction that forgets the section.
Catalogue: rt-not-standard-sheaves-real-analytic-manifold-functions-differenti. -/
theorem distributionRestrict_self {U : Opens M} (u : distributionSections I M U) :
    distributionRestrict le_rfl u = u := by
  refine Subtype.ext <| funext fun x => DFunLike.ext _ _ fun χ => ?_
  show u.1 x (TestFunction.monoCLM ℝ χ) = u.1 x χ
  congr 1
  ext z
  simp only [TestFunction.monoCLM_apply, le_refl, and_self, ↓reduceIte]

/-- The restriction of `0` is `0`. Catalogue: rt-def-tempered-distribution. -/
theorem distributionRestrict_zero {U V : Opens M} (h : V ≤ U) :
    distributionRestrict h (0 : distributionSections I M U) = 0 :=
  Subtype.ext <| funext fun _ => DFunLike.ext _ _ fun _ => rfl

/-- A distribution on `U` is tempered at every point of `U` (take `W = U`, `v = u`).
Catalogue: rt-def-tempered-distribution. -/
theorem isTemperedDistributionAt_of_mem {U : Opens M} (u : distributionSections I M U) {p : M}
    (hp : p ∈ U) : IsTemperedDistributionAt u p :=
  ⟨U, hp, u, rfl⟩

/-- A distribution on `U` is tempered at every point off `closure U` (take `W = (closure U)ᶜ`,
`v = 0`). This is a sanity check on the definition of temperedness: it rules out readings that
would impose a nontrivial condition at points away from `closure U`.
Catalogue: rt-def-tempered-distribution. -/
theorem isTemperedDistributionAt_of_notMem_closure {U : Opens M}
    (u : distributionSections I M U) {p : M} (hp : p ∉ closure (U : Set M)) :
    IsTemperedDistributionAt u p := by
  refine ⟨⟨(closure (U : Set M))ᶜ, isClosed_closure.isOpen_compl⟩, hp, 0, ?_⟩
  have h : ((U ⊓ ⟨(closure (U : Set M))ᶜ, isClosed_closure.isOpen_compl⟩ : Opens M) : Set M) =
      ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun z hz => ?_
    rw [Opens.coe_inf] at hz
    exact hz.2 (subset_closure hz.1)
  exact (distributionSections_eq_zero_of_empty _ h _).trans
    (distributionSections_eq_zero_of_empty _ h _).symm

/-- A distribution on `U` vanishing off a compact `K ⊆ U` is tempered (at `p ∉ U`
take `W = M ∖ K`, `v = 0`). Catalogue: rt-def-tempered-distribution. -/
theorem isTemperedDistribution_of_vanishing_off_compact [T2Space M] {U : Opens M}
    (u : distributionSections I M U) {K : Set M} (hK : IsCompact K) (hKU : K ⊆ U)
    (hu : distributionRestrict (inf_le_left : U ⊓ ⟨Kᶜ, hK.isClosed.isOpen_compl⟩ ≤ U) u = 0) :
    IsTemperedDistribution u := by
  intro p
  by_cases hp : p ∈ U
  · exact isTemperedDistributionAt_of_mem u hp
  · refine ⟨⟨Kᶜ, hK.isClosed.isOpen_compl⟩, fun hpK => hp (hKU hpK), 0, ?_⟩
    rw [hu]
    exact (distributionRestrict_zero _).symm

end General

section MathlibAgreement

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M]
  [ChartedSpace H M]

/-- For `M : Type`, `𝒜_M` is definitionally Mathlib's sheaf of real analytic
functions `(contDiffWithinAt_localInvariantProp ω).sheaf M ℂ`.
Catalogue: rt-not-standard-sheaves-real-analytic-manifold-functions-differenti. -/
theorem realAnalyticSheaf_eq_localInvariantProp_sheaf :
    realAnalyticSheaf I M =
      (contDiffWithinAt_localInvariantProp (I := I) (I' := 𝓘(ℝ, ℂ)) ω).sheaf M ℂ :=
  rfl

end MathlibAgreement

section Conjugate

/-- The identity `ℂ̄ → ℂ`. Catalogue: rt-con-complexification-real-analytic-manifold. -/
def conjCoe (z : ConjugateManifold ℂ) : ℂ := z

/-- A point of `ℂ̄`. Catalogue: rt-con-complexification-real-analytic-manifold. -/
def conjPt (z : ℂ) : ConjugateManifold ℂ := z

/-- Complex conjugation is nowhere complex differentiable.
Catalogue: rt-con-complexification-real-analytic-manifold. -/
theorem not_differentiableAt_star (z : ℂ) : ¬ DifferentiableAt ℂ (star : ℂ → ℂ) z := by
  intro h
  have h1 := h.hasFDerivAt.restrictScalars ℝ
  have h2 : HasFDerivAt (star : ℂ → ℂ) (Complex.conjCLE : ℂ →L[ℝ] ℂ) z :=
    Complex.conjCLE.hasFDerivAt
  have h3 := h1.unique h2
  have e1 : fderiv ℂ star z 1 = 1 := by
    simpa only [RCLike.star_def, fderiv_eq_smul_deriv, smul_eq_mul, one_mul,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe,
      ContinuousAlgEquiv.coeCLE_apply, Complex.conjCAE_apply, map_one] using
      congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) h3
  have eI : fderiv ℂ star z Complex.I = -Complex.I := by
    simpa only [RCLike.star_def, fderiv_eq_smul_deriv, smul_eq_mul,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe,
      ContinuousAlgEquiv.coeCLE_apply, Complex.conjCAE_apply, Complex.conj_I] using
      congrArg (fun L : ℂ →L[ℝ] ℂ => L Complex.I) h3
  have := (fderiv ℂ star z).map_smul Complex.I 1
  simp only [smul_eq_mul, mul_one, eI, e1] at this
  have := congrArg Complex.im this
  norm_num at this

/-- Conjugation `z ↦ z̄` is holomorphic on `ℂ̄`. Catches `X̄` with the charts of `X`.
Catalogue: rt-con-complexification-real-analytic-manifold. -/
theorem mdifferentiable_star_conjugate :
    MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun z : ConjugateManifold ℂ => star (conjCoe z)) := by
  intro x
  rw [mdifferentiableAt_iff]
  refine ⟨(continuous_star.comp (show Continuous conjCoe from continuous_id)).continuousAt, ?_⟩
  have : writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) x
      (fun z : ConjugateManifold ℂ => star (conjCoe z)) = id := funext fun w => star_star w
  rw [this]
  exact differentiableWithinAt_id

/-- The identity `ℂ̄ → ℂ` is not holomorphic at `0`. Catches `X̄` with the charts of `X`.
Catalogue: rt-con-complexification-real-analytic-manifold. -/
theorem not_mdifferentiableAt_conjCoe :
    ¬ MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) conjCoe (conjPt 0) := by
  rw [mdifferentiableAt_iff]
  rintro ⟨-, h⟩
  have : writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (conjPt 0) conjCoe = star := rfl
  rw [this, modelWithCornersSelf_coe, range_id, differentiableWithinAt_univ] at h
  exact not_differentiableAt_star _ h

end Conjugate
