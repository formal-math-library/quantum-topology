import Canon.Geometry.Manifold.Bordism.NormallyFramed
import Canon.Lemmas.Manifold.FramingConstructions
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Instances.Sphere

open Set
open scoped Manifold

noncomputable section

namespace Manifold.NormallyFramedImmersion

open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace H' N']
  {ν α : Type} [Fintype ν] [Fintype α]

/-- The x-axis `t ↦ (t, 0)` of `ℝ²`. -/
def xAxisMap : ℝ →L[ℝ] (Fin 2 → ℝ) := (1 : ℝ →L[ℝ] ℝ).smulRight ![1, 0]

/-- The differential `mfderivVec` of the linear x-axis is the x-axis itself. Fails if
`mfderivVec` is not the differential (a rescaled or negated `mfderiv`).
Catalogue: qt-def-normally-framed-immersion. -/
theorem mfderivVec_xAxisMap (t : ℝ) :
    mfderivVec 𝓘(ℝ, ℝ) (xAxisMap : ℝ → Fin 2 → ℝ) t = xAxisMap :=
  xAxisMap.mfderiv_eq

/-- The x-axis of `ℝ²` framed by `e₂`, the basic normally framed immersed curve: the
line `ℝ ⊂ ℝ²` with its blackboard normal framing. -/
def xAxis : NormallyFramedImmersion 𝓘(ℝ, ℝ) ℝ Unit (Fin 2) where
  toFun := xAxisMap
  contMDiff_toFun := xAxisMap.contMDiff
  injective_mfderiv t u w h := by
    rw [mfderivVec_xAxisMap] at h; simpa [xAxisMap] using congrFun h 0
  finrank_add_card := by simp
  normalFrame _ _ := ![0, 1]
  contMDiff_normalFrame _ := contMDiff_const
  normalFrame_dotProduct t _ v := by
    rw [mfderivVec_xAxisMap]; simp [xAxisMap, dotProduct, Fin.sum_univ_two]
  linearIndependent_normalFrame _ :=
    linearIndependent_unique_iff.2 fun h => by simpa using congrFun h 1

/-- Characterisation: the blackboard framing sends `(a, v)` to `Σ aᵢ sᵢ(x) + dι_x v`. Fails
for the frame negated or dropped, or the tangent part not `dι`.
Catalogue: qt-con-n-framing-induced-by-a-normally-framed-immersion. -/
theorem blackboardFrame_apply [IsManifold I ∞ M] (f : NormallyFramedImmersion I M ν α) (x : M)
    (a : ν → ℝ)
    (v : E) :
    f.blackboardFrame x (a, v) = ∑ i, a i • f.normalFrame i x + mfderivVec I f.toFun x v := rfl

/-- The model space `E²` of the half-plane. -/
abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The immersion `x ↦ (x₁, 0, x₀)` of `E²` into `ℝ³ = ℝ^{Fin 2 ⊕ Fin 1}`, as
a linear map. -/
def planeMap : E2 →L[ℝ] (Fin 2 ⊕ Fin 1 → ℝ) :=
  ContinuousLinearMap.pi fun j => Sum.elim ![EuclideanSpace.proj 1, 0] ![EuclideanSpace.proj 0] j

/-- `planeMap` in coordinates. -/
theorem planeMap_apply (v : E2) :
    planeMap v = Sum.elim ![v 1, 0] ![v 0] := by
  ext (j | j) <;> fin_cases j <;> rfl

/-- `planeMap` is injective. -/
theorem planeMap_injective : Function.Injective planeMap := by
  intro v w h
  rw [planeMap_apply, planeMap_apply] at h
  have h1 := congrFun h (.inl 0)
  have h0 := congrFun h (.inr 0)
  simp at h0 h1
  ext i; fin_cases i <;> simpa

/-- The boundary line `y ↦ (0, y)` of `E²`, as a linear map. -/
def lineMap : ℝ →L[ℝ] E2 := (1 : ℝ →L[ℝ] ℝ).smulRight (EuclideanSpace.single 1 1)

/-- The inward direction `t ↦ t e₀` of `E²`, as a linear map. -/
def normalMap : ℝ →L[ℝ] E2 := (1 : ℝ →L[ℝ] ℝ).smulRight (EuclideanSpace.single 0 1)

/-- `normalMap` in coordinates. -/
theorem normalMap_apply (t : ℝ) (i : Fin 2) : normalMap t i = if i = 0 then t else 0 := by
  fin_cases i <;> simp [normalMap]

/-- `lineMap` in coordinates. -/
theorem lineMap_apply (y : ℝ) (i : Fin 2) : lineMap y i = if i = 1 then y else 0 := by
  fin_cases i <;> simp [lineMap]

/-- A linear map composed with the model of a model space has that linear map as
derivative. -/
theorem hasMFDerivAt_comp_model {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : ModelWithCorners ℝ E H) (L : E →L[ℝ] F) (x : H) :
    HasMFDerivAt I 𝓘(ℝ, F) (fun y => L (I y)) x L := by
  refine ⟨(L.continuous.comp I.continuous).continuousAt, ?_⟩
  refine L.hasFDerivAt.hasFDerivWithinAt.congr (fun y hy => ?_) ?_
  · simp [writtenInExtChartAt, chartAt_self_eq, I.right_inv hy]
  · simp [writtenInExtChartAt, chartAt_self_eq]

/-- The half-plane, vertical over the x-axis in `ℝ³`, framed by `e₂`. -/
def halfPlane :
    NormallyFramedImmersion (𝓡∂ 2) (EuclideanHalfSpace 2) Unit (Fin 2 ⊕ Fin 1) where
  toFun x := planeMap ((𝓡∂ 2) x)
  contMDiff_toFun := planeMap.contMDiff.comp (𝓡∂ 2).contMDiff
  injective_mfderiv x := by
    rw [mfderivVec, (hasMFDerivAt_comp_model _ planeMap x).mfderiv]; exact planeMap_injective
  finrank_add_card := by simp
  normalFrame _ _ := Sum.elim ![0, 1] 0
  contMDiff_normalFrame _ := contMDiff_const
  normalFrame_dotProduct x _ v := by
    rw [mfderivVec, (hasMFDerivAt_comp_model _ planeMap x).mfderiv, planeMap_apply]
    simp [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
  linearIndependent_normalFrame _ :=
    linearIndependent_unique_iff.2 fun h => by simpa using congrFun h (.inl 1)

/-- The differential of the half-plane is `planeMap`. -/
theorem mfderivVec_halfPlane (x : EuclideanHalfSpace 2) :
    mfderivVec (𝓡∂ 2) halfPlane.toFun x = planeMap :=
  (hasMFDerivAt_comp_model _ planeMap x).mfderiv

/-- The boundary line of the half-plane as a map `ℝ → H²`. -/
def lineIncl (y : ℝ) : EuclideanHalfSpace 2 := ⟨lineMap y, by simp [lineMap_apply]⟩

/-- The derivative of the boundary line. -/
theorem hasMFDerivAt_lineIncl (y : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 2) lineIncl y lineMap := by
  refine ⟨(Continuous.subtype_mk lineMap.continuous _).continuousAt, ?_⟩
  refine lineMap.hasFDerivAt.hasFDerivWithinAt.congr (fun z _ => ?_) ?_ <;>
    simp [writtenInExtChartAt, chartAt_self_eq, lineIncl]

/-- The boundary of `H²` is the line `x₀ = 0`. -/
theorem boundary_halfPlane :
    (𝓡∂ 2).boundary (EuclideanHalfSpace 2) = range lineIncl := by
  ext x
  have hx : x ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔ 0 = x.val 0 := by
    change (𝓡∂ 2).IsBoundaryPoint x ↔ _
    rw [ModelWithCorners.isBoundaryPoint_iff,
      extChartAt_self_eq, frontier_range_modelWithCornersEuclideanHalfSpace]; rfl
  rw [hx, mem_range]
  constructor
  · intro h
    refine ⟨x.val 1, EuclideanHalfSpace.ext _ _ ?_⟩
    ext i; fin_cases i <;> simp [lineIncl, lineMap_apply, ← h]
  · rintro ⟨y, rfl⟩; simp [lineIncl, lineMap_apply]

/-- The boundary line of the half-plane, with inward normal `e₀`, a boundary piece:
the nondegenerate model of `BoundaryPiece`. -/
def halfPlaneBoundary : halfPlane.BoundaryPiece 𝓘(ℝ, ℝ) ℝ where
  toFun := lineIncl
  contMDiff_toFun y := by
    rw [contMDiffAt_iff]
    refine ⟨(Continuous.subtype_mk lineMap.continuous _).continuousAt, ?_⟩
    refine lineMap.contDiff.contDiffWithinAt.congr (fun z _ => ?_) ?_ <;>
      simp [chartAt_self_eq, lineIncl]
  injective_mfderiv y := by
    rw [(hasMFDerivAt_lineIncl y).mfderiv]
    intro a b h
    exact
      (lineMap_apply a 1).symm.trans ((congrArg (fun v : E2 => v 1) h).trans (lineMap_apply b 1))
  injective_toFun a b h := (lineMap_apply a 1).symm.trans
    ((congrArg (fun x : EuclideanHalfSpace 2 => x.val 1) h).trans (lineMap_apply b 1))
  mem_boundary y := by rw [boundary_halfPlane]; exact mem_range_self y
  finrank_add_one := by simp
  inwardNormal _ := EuclideanSpace.single 0 1
  inwardNormal_ne_zero _ := by simp
  hasMFDerivWithinAt_curve y := by
    refine ⟨fun t => ⟨lineMap y + normalMap (max t 0),
      by simp [lineMap_apply, normalMap_apply]⟩,
      by simp [lineIncl], ?_⟩
    refine ⟨(Continuous.subtype_mk (continuous_const.add (normalMap.continuous.comp
      (continuous_id.max continuous_const))) _).continuousWithinAt, ?_⟩
    refine (normalMap.hasFDerivAt.const_add (lineMap y)).hasFDerivWithinAt.congr
      (fun t ht => ?_) ?_
    · simp [chartAt_self_eq] at ht
      simp [writtenInExtChartAt, chartAt_self_eq, max_eq_left ht]
    · simp [writtenInExtChartAt, chartAt_self_eq]
  contMDiff_inwardNormal := by
    simp only [mfderivVec_halfPlane]; exact contMDiff_const
  inwardNormal_dotProduct y w := by
    rw [mfderivVec_halfPlane, (hasMFDerivAt_lineIncl y).mfderiv]
    change planeMap (EuclideanSpace.single 0 1) ⬝ᵥ planeMap (lineMap (w : ℝ)) = 0
    rw [planeMap_apply, planeMap_apply]
    simpa [dotProduct, Fintype.sum_sum_type] using lineMap_apply (w : ℝ) 0

/-- Non-instance (rank): a point has no normal framing in `ℝ²` by a single vector, its normal
bundle having rank 2. Fails if the rank `|α| - dim M` is not imposed.
Catalogue: qt-def-normally-framed-immersion. -/
theorem isEmpty_point_one_normal :
    IsEmpty (NormallyFramedImmersion 𝓘(ℝ, Fin 0 → ℝ) (Fin 0 → ℝ) Unit (Fin 2)) :=
  ⟨fun f => by have := f.finrank_add_card; simp [Module.finrank_fintype_fun_eq_card] at this⟩

/-- Non-instance (normality): the x-axis framed by the diagonal `(1, 1)` is not normally framed.
Fails if the frame need only be transverse (a lift of the normal framing), not normal.
Catalogue: qt-def-normally-framed-immersion. -/
theorem xAxis_diagonal_not_normal (f : NormallyFramedImmersion 𝓘(ℝ, ℝ) ℝ Unit (Fin 2))
    (hf : f.toFun = xAxisMap) : f.normalFrame () 0 ≠ ![1, 1] := by
  intro h
  have := f.normalFrame_dotProduct 0 () 1
  rw [hf, mfderivVec_xAxisMap, h] at this
  simp [xAxisMap, dotProduct, Fin.sum_univ_two] at this

/-- Non-instance (continuity): the x-axis framed by `e₂` for `t ≥ 0` and `-e₂` for `t < 0` is
not normally framed: a normal framing is a trivialization, hence continuous.
Catalogue: qt-def-normally-framed-immersion. -/
theorem xAxis_flip_not_normallyFramed
    (f : NormallyFramedImmersion 𝓘(ℝ, ℝ) ℝ Unit (Fin 2)) :
    ¬ ∀ t, f.normalFrame () t = if 0 ≤ t then ![0, 1] else ![0, -1] := by
  intro h
  have hc : ContinuousWithinAt (fun t => f.normalFrame () t 1) (Iio 0) 0 :=
    ((continuous_apply 1).comp (f.contMDiff_normalFrame ()).continuous).continuousWithinAt
  have h1 : Filter.Tendsto (fun t => f.normalFrame () t 1) (nhdsWithin 0 (Iio 0)) (nhds (-1)) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t (ht : t < 0) => by
      simp [h, not_le.2 ht])
  have := tendsto_nhds_unique hc h1
  norm_num [h] at this

/-- `s ↦ s |s|` has derivative `2 |t|` at `t`. -/
theorem hasDerivAt_mul_abs (t : ℝ) : HasDerivAt (fun s : ℝ => s * |s|) (2 * |t|) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h : HasDerivAt (fun s : ℝ => -1 * s ^ 2) (2 * |t|) t :=
      ((hasDerivAt_pow 2 t).const_mul (-1)).congr_deriv (by rw [abs_of_neg ht]; simp)
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht] with s hs
    rw [abs_of_neg hs]; ring
  · rw [abs_zero, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, abs_zero, mul_zero, sub_zero, smul_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
    rw [Real.norm_eq_abs, abs_mul, abs_abs, Real.norm_eq_abs]
    have : |h| < c := by simpa using hh
    nlinarith [abs_nonneg h]
  · have h : HasDerivAt (fun s : ℝ => s ^ 2) (2 * |t|) t :=
      (hasDerivAt_pow 2 t).congr_deriv (by rw [abs_of_pos ht]; simp)
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [abs_of_pos hs]; ring

/-- `s ↦ s + s |s|` is not twice continuously differentiable. -/
theorem not_contDiff_two_add_mul_abs : ¬ ContDiff ℝ 2 fun s : ℝ => s + s * |s| := by
  intro h
  have hd : deriv (fun s : ℝ => s + s * |s|) = fun t => 1 + 2 * |t| :=
    funext fun t => ((hasDerivAt_id t).add (hasDerivAt_mul_abs t)).deriv
  have h1 : ContDiff ℝ 1 (deriv fun s : ℝ => s + s * |s|) :=
    ((contDiff_succ_iff_deriv (n := 1)).1 h).2.2
  rw [hd] at h1
  have h2 : DifferentiableAt ℝ (fun t : ℝ => 1 + 2 * |t|) 0 := (h1.differentiable one_ne_zero) 0
  have h3 : DifferentiableAt ℝ (fun t : ℝ => ((1 + 2 * |t|) - 1) / 2) 0 :=
    (h2.sub_const 1).div_const 2
  exact not_differentiableAt_abs_zero (h3.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => by ring))

/-- Non-instance (smoothness of the immersion): the curve `t ↦ (t + t |t|, 0)` runs along the
x-axis with positive speed `1 + 2 |t|` and has the smooth normal field `e₂`, but it is only
`C¹`, so it underlies no normally framed immersion. Fails if the immersion need only be
`C¹`. -/
theorem not_exists_toFun_add_mul_abs :
    ¬ ∃ f : NormallyFramedImmersion 𝓘(ℝ, ℝ) ℝ Unit (Fin 2),
      ∀ t, f.toFun t = ![t + t * |t|, 0] := by
  rintro ⟨f, hf⟩
  have h1 : ContDiff ℝ ∞ fun t : ℝ => f.toFun t 0 :=
    (contDiff_apply ℝ ℝ (0 : Fin 2)).comp f.contMDiff_toFun.contDiff
  have h2 : (fun t : ℝ => f.toFun t 0) = fun s => s + s * |s| :=
    funext fun t => by rw [hf]; rfl
  rw [h2] at h1
  exact not_contDiff_two_add_mul_abs (h1.of_le (WithTop.coe_le_coe.2 le_top))

/-- Non-instance (smoothness of the framing): the x-axis with the normal field
`t ↦ (1 + |t|) e₂`, which is continuous, normal and nowhere zero but not differentiable at
`0`, is not normally framed. Fails if the normal framing need only be continuous. -/
theorem not_exists_normalFrame_abs :
    ¬ ∃ f : NormallyFramedImmersion 𝓘(ℝ, ℝ) ℝ Unit (Fin 2),
      (∀ t, f.toFun t = ![t, 0]) ∧ ∀ t, f.normalFrame () t = ![0, 1 + |t|] := by
  rintro ⟨f, -, hf⟩
  have h1 : ContDiff ℝ ∞ fun t : ℝ => f.normalFrame () t 1 :=
    (contDiff_apply ℝ ℝ (1 : Fin 2)).comp (f.contMDiff_normalFrame ()).contDiff
  have h2 : (fun t : ℝ => f.normalFrame () t 1) = fun s => 1 + |s| :=
    funext fun t => by rw [hf]; rfl
  rw [h2] at h1
  have h3 : DifferentiableAt ℝ (fun t : ℝ => (1 + |t|) - 1) 0 :=
    ((h1.differentiable (by simp)) 0).sub_const 1
  exact not_differentiableAt_abs_zero (h3.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => by ring))

/-- The line wound around the unit circle, `t ↦ (cos t, sin t)`. -/
def windingMap (t : ℝ) : Fin 2 → ℝ := ![Real.cos t, Real.sin t]

/-- The velocity of `t ↦ (cos t, sin t)` is `(-sin t, cos t)`. -/
theorem mfderivVec_windingMap (t v : ℝ) :
    mfderivVec 𝓘(ℝ, ℝ) windingMap t v = v • ![-Real.sin t, Real.cos t] := by
  have h : HasDerivAt windingMap ![-Real.sin t, Real.cos t] t := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · exact Real.hasDerivAt_cos t
    · exact Real.hasDerivAt_sin t
  rw [mfderivVec, mfderiv_eq_fderiv, h.hasFDerivAt.fderiv]
  rfl

/-- Real example (an immersion that is not an embedding): the line wound around the unit circle,
`t ↦ (cos t, sin t)`, framed by the outward normal of the circle, is a normally framed
immersion, although it is not injective. Fails if the immersion must be injective. -/
theorem exists_toFun_cos_sin :
    ∃ f : NormallyFramedImmersion 𝓘(ℝ, ℝ) ℝ Unit (Fin 2),
      (∀ t, f.toFun t = ![Real.cos t, Real.sin t]) ∧
        ∀ t, f.normalFrame () t = ![Real.cos t, Real.sin t] := by
  have hsmooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) ∞ windingMap := by
    rw [contMDiff_iff_contDiff]
    refine contDiff_pi.2 fun i => ?_
    fin_cases i
    · exact Real.contDiff_cos
    · exact Real.contDiff_sin
  have hne : ∀ t : ℝ, ![-Real.sin t, Real.cos t] ≠ 0 := fun t h => by
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, neg_eq_zero] at h0 h1
    have := Real.sin_sq_add_cos_sq t
    rw [h0, h1] at this
    norm_num at this
  refine ⟨
    { toFun := windingMap
      contMDiff_toFun := hsmooth
      injective_mfderiv := fun t v w h => by
        rw [mfderivVec_windingMap, mfderivVec_windingMap] at h
        exact smul_left_injective ℝ (hne t) h
      finrank_add_card := by simp
      normalFrame := fun _ => windingMap
      contMDiff_normalFrame := fun _ => hsmooth
      normalFrame_dotProduct := fun t _ v => by
        rw [mfderivVec_windingMap]
        simp [windingMap, dotProduct, Fin.sum_univ_two]
        ring
      linearIndependent_normalFrame := fun t =>
        linearIndependent_unique_iff.2 fun h => by
          have h0 := congrFun h 0
          have h1 := congrFun h 1
          simp only [windingMap, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
            at h0 h1
          have := Real.sin_sq_add_cos_sq t
          rw [h0, h1] at this
          norm_num at this },
    fun _ => rfl, fun _ => rfl⟩

/-- Non-instance (immersion): the smooth injective curve `t ↦ (t³, 0)`, whose velocity vanishes
at `0`, underlies no normally framed immersion. Fails if the map need only be injective, or
smooth, and not an immersion. -/
theorem not_exists_toFun_cube :
    ¬ ∃ f : NormallyFramedImmersion 𝓘(ℝ, ℝ) ℝ Unit (Fin 2), ∀ t, f.toFun t = ![t ^ 3, 0] := by
  rintro ⟨f, hf⟩
  have hf' : f.toFun = fun t : ℝ => ![t ^ 3, 0] := funext hf
  have h : HasDerivAt (fun t : ℝ => ![t ^ 3, 0]) (0 : Fin 2 → ℝ) 0 := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · simpa using hasDerivAt_pow 3 (0 : ℝ)
    · exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have h0 : mfderivVec 𝓘(ℝ, ℝ) f.toFun 0 = 0 := by
    rw [hf', mfderivVec, mfderiv_eq_fderiv, h.hasFDerivAt.fderiv]
    ext v
    simp
  have := f.injective_mfderiv 0 (a₁ := 0) (a₂ := 1) (by rw [h0]; rfl)
  exact zero_ne_one this

/-- Non-instance (independence): a point of `ℝ²` is not normally framed by two equal vectors.
Fails if the normal vectors need only be nonzero. -/
theorem not_exists_normalFrame_eq :
    ¬ ∃ f : NormallyFramedImmersion 𝓘(ℝ, Fin 0 → ℝ) (Fin 0 → ℝ) (Fin 2) (Fin 2),
      f.normalFrame 0 0 = f.normalFrame 1 0 := by
  rintro ⟨f, hf⟩
  exact zero_ne_one ((f.linearIndependent_normalFrame 0).injective hf)

/-- The blackboard framing of the x-axis framed by `e₂` sends `(a, t)` to `(t, a)`.
Fails for the normal frame negated or dropped.
Catalogue: qt-con-n-framing-induced-by-a-normally-framed-immersion. -/
theorem xAxis_blackboardFrame (t a s : ℝ) :
    xAxis.blackboardFrame t (fun _ => a, s) = ![s, a] := by
  rw [blackboardFrame_apply]; simp only [xAxis]; rw [mfderivVec_xAxisMap]
  ext i; fin_cases i <;> simp [xAxisMap]

/-- Degenerate case `dim M = 0`: the blackboard framing of `pt₊` is the identity of `ℝ²`.
Catalogue: qt-con-n-framing-induced-by-a-normally-framed-immersion. -/
theorem posPoint_blackboardFrame (a : Fin 2 → ℝ) (v : Fin 0 → ℝ) :
    posPoint.blackboardFrame 0 (a, v) = a := by
  rw [blackboardFrame_apply, Subsingleton.elim v 0, map_zero, add_zero]
  simpa [posPoint, framedPoint] using (Pi.basisFun ℝ (Fin 2)).sum_repr a

/-- Characterisation: the fibre of the `|α|`-framing induced by `(ι, φ)` at `x` is the blackboard
framing, after the numbering `σ` of the normal vectors and followed by `e`. Fails if the
framing is not built from `blackboardFrame`.
Catalogue: qt-con-n-framing-induced-by-a-normally-framed-immersion. -/
theorem toDFraming_apply [IsManifold I ∞ M] (f : NormallyFramedImmersion I M ν α)
    (e : (α → ℝ) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (Fintype.card α - Module.finrank ℝ E)) × E)
    (σ : ν ≃ Fin (Fintype.card α - Module.finrank ℝ E)) (x : M)
    (b : EuclideanSpace ℝ (Fin (Fintype.card α - Module.finrank ℝ E))) (v : E) :
    (f.toDFraming e σ).toFraming.toTrivialization ⟨x, (b, v)⟩ =
      (x, e (f.blackboardFrame x (reindexFrame σ b, v))) :=
  rfl

omit [FiniteDimensional ℝ E] [Fintype ν] in
/-- The numbering `σ` of the normal vectors reindexes coordinates, `b ↦ (b (σ i))ᵢ`.
Fails if the reindexing also rescales or negates (a sign flip on the normal vectors).
Catalogue: qt-con-n-framing-induced-by-a-normally-framed-immersion. -/
theorem reindexFrame_apply {n : ℕ} (σ : ν ≃ Fin n) (b : EuclideanSpace ℝ (Fin n)) (i : ν) :
    reindexFrame σ b i = b (σ i) :=
  rfl

/-- Non-instance (the packaged framing): `pt₊` and `pt₋` induce different `2`-framings of the
point for the same choices `e`, `σ`: at the normal vector numbered as `e₂` they differ by the
sign of the double arrow. Fails if `toDFraming` forgets the normal frame, or if `pt₊ = pt₋`.
Catalogue: qt-con-n-framing-induced-by-a-normally-framed-immersion. -/
theorem toDFraming_pos_ne_neg
    (e : (Fin 2 → ℝ) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (Fintype.card (Fin 2) - Module.finrank ℝ (Fin 0 → ℝ))) ×
        (Fin 0 → ℝ))
    (σ : Fin 2 ≃ Fin (Fintype.card (Fin 2) - Module.finrank ℝ (Fin 0 → ℝ))) :
    posPoint.toDFraming e σ ≠ negPoint.toDFraming e σ := by
  intro h
  have h1 : e (posPoint.blackboardFrame 0
        (reindexFrame σ ((reindexFrame σ).symm (Pi.single 1 1)), 0)) =
      e (negPoint.blackboardFrame 0
        (reindexFrame σ ((reindexFrame σ).symm (Pi.single 1 1)), 0)) :=
    congrArg (fun τ : DFraming 𝓘(ℝ, Fin 0 → ℝ) (Fin 0 → ℝ) 2 =>
      (τ.toFraming.toTrivialization ⟨0, ((reindexFrame σ).symm (Pi.single 1 1), 0)⟩).2) h
  rw [ContinuousLinearEquiv.apply_symm_apply, e.injective.eq_iff] at h1
  have h2 := congrFun h1 1
  rw [blackboardFrame_apply, blackboardFrame_apply] at h2
  norm_num [posPoint, negPoint, framedPoint, Module.Basis.unitsSMul_apply, Pi.single_apply,
    Fin.sum_univ_two] at h2

/-- `Manifold.NormallyFramedImmersion.standardSplit` takes the first `k` coordinates of
`ℝ^n` to the tangent summand `ℝ^k` and the last `n - k` to the normal summand `ℝ^{n-k}`. Fails
with the two blocks swapped (the normal coordinates first), or with a sign.
Catalogue: qt-con-n-framing-induced-by-a-normally-framed-immersion. -/
theorem standardSplit_apply (n k : ℕ) (h : k ≤ n) (w : Fin n → ℝ) :
    (∀ i : Fin k, (standardSplit n k h w).2 i = w (Fin.castLE h i)) ∧
    ∀ j : Fin (Fintype.card (Fin n) - Module.finrank ℝ (EuclideanSpace ℝ (Fin k))),
      (standardSplit n k h w).1 j = w ⟨k + j, by
        have := j.2; simp only [Fintype.card_fin, finrank_euclideanSpace_fin] at this; omega⟩ :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- Characterisation: the fibre of the printed `n`-framing at `x` is the blackboard framing,
the normal vectors in their given order, read by `standardSplit`. Fails if the framing is not
the blackboard framing, or is read by another identification or numbering.
Catalogue: qt-con-n-framing-induced-by-a-normally-framed-immersion. -/
theorem toDFramingStd_apply {k n : ℕ} {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin k)) H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    (f : NormallyFramedImmersion I M (Fin (n - k)) (Fin n)) (hk : k ≤ n) (x : M)
    (b : EuclideanSpace ℝ
      (Fin (Fintype.card (Fin n) - Module.finrank ℝ (EuclideanSpace ℝ (Fin k)))))
    (v : EuclideanSpace ℝ (Fin k)) :
    f.toDFramingStd.toFraming.toTrivialization ⟨x, (b, v)⟩ =
      (x, standardSplit n k hk
        (f.blackboardFrame x (reindexFrame (finCongr (card_sub_finrank n k)) b, v))) :=
  rfl

/-- Characterisation (the dictionary with the print): the printed `n`-framing sends
`(a, v) ∈ ℝ^{n-k} ⊕ T_xM` to the coordinates of `w = dι_x v + Σ aᵢ sᵢ(x) ∈ ℝ^n`, the composite
`TM ⊕ ℝ^{n-k} ≅ TM ⊕ ν(ι) ≅ ℝ^n`, tangent summand first: its `ℝ^k`-part is the first `k`
coordinates of `w`, its `ℝ^{n-k}`-part the last `n - k`. Fails with the normal coordinates
first, or for another numbering of the normal vectors.
Catalogue: qt-con-n-framing-induced-by-a-normally-framed-immersion. -/
theorem toDFramingStd_dictionary {k n : ℕ} {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin k)) H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    (f : NormallyFramedImmersion I M (Fin (n - k)) (Fin n)) (hk : k ≤ n) (x : M)
    (v : EuclideanSpace ℝ (Fin k))
    (a : EuclideanSpace ℝ
      (Fin (Fintype.card (Fin n) - Module.finrank ℝ (EuclideanSpace ℝ (Fin k))))) :
    (∀ i : Fin k, (f.toDFramingStd.toFraming.toTrivialization ⟨x, (a, v)⟩).2.2 i =
      (mfderivVec I f.toFun x v + ∑ j, a (finCongr (card_sub_finrank n k) j) •
        f.normalFrame j x) (Fin.castLE hk i)) ∧
    ∀ j : Fin (Fintype.card (Fin n) - Module.finrank ℝ (EuclideanSpace ℝ (Fin k))),
      (f.toDFramingStd.toFraming.toTrivialization ⟨x, (a, v)⟩).2.1 j =
        (mfderivVec I f.toFun x v + ∑ j, a (finCongr (card_sub_finrank n k) j) •
          f.normalFrame j x) ⟨k + j, by
            have := j.2; simp only [Fintype.card_fin, finrank_euclideanSpace_fin] at this
            omega⟩ := by
  rw [toDFramingStd_apply f hk, blackboardFrame_apply, add_comm]
  exact ⟨fun i => (standardSplit_apply n k hk _).1 i, fun j => (standardSplit_apply n k hk _).2 j⟩

/-- The printed `2`-framing of the point of `ℝ²` framed by `e₁, e₂` in order (the frame of
`pt₊`, over the model `ℝ⁰`): it sends each coordinate vector of `ℝ² ⊕ T pt` to itself, so it
is the standard frame, of determinant `+1`. Fails for the framing read through a reflection of
`ℝ²` (determinant `-1`, the opposite orientation), or with the normal vectors renumbered.
Catalogue: qt-con-n-framing-induced-by-a-normally-framed-immersion. -/
theorem toDFramingStd_standardPoint :
    ∃ f : NormallyFramedImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin 0))
        (Fin (2 - 0)) (Fin 2),
      (∀ i x, f.normalFrame i x = Pi.single (Fin.cast (by norm_num) i) 1) ∧
      ∀ b : EuclideanSpace ℝ
          (Fin (Fintype.card (Fin 2) - Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)))),
        (f.toDFramingStd.toFraming.toTrivialization ⟨0, (b, 0)⟩).2.1 = b := by
  let f : NormallyFramedImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin 0))
      (Fin (2 - 0)) (Fin 2) :=
    { toFun := fun _ => 0
      contMDiff_toFun := contMDiff_const
      injective_mfderiv := fun _ v w _ => Subsingleton.elim v w
      finrank_add_card := by simp only [finrank_euclideanSpace_fin, Fintype.card_fin]
      normalFrame := fun i _ => Pi.single (Fin.cast (by norm_num) i) 1
      contMDiff_normalFrame := fun _ => contMDiff_const
      normalFrame_dotProduct := fun _ _ v => by
        rw [Subsingleton.elim v 0, map_zero, dotProduct_zero]
      linearIndependent_normalFrame := fun _ =>
        (Pi.linearIndependent_single_one (Fin 2) ℝ).comp _ (Fin.cast_injective (by norm_num)) }
  have hf : ∀ i x, f.normalFrame i x = Pi.single (Fin.cast (by norm_num) i) 1 := fun _ _ => rfl
  refine ⟨f, hf, fun b => ?_⟩
  ext i
  have e : f.toDFramingStd.toFraming.toTrivialization ⟨0, (b, 0)⟩ =
      (0, standardSplit 2 0 (Nat.zero_le 2)
        (f.blackboardFrame 0 (reindexFrame (finCongr (card_sub_finrank 2 0)) b, 0))) := rfl
  refine (congrArg (fun p => p.2.1 i) e).trans ?_
  refine ((standardSplit_apply 2 0 _ _).2 i).trans ?_
  rw [blackboardFrame_apply]
  obtain ⟨i, hi⟩ := i
  have h2 : i < 2 - 0 := by
    simpa only [Fintype.card_fin, finrank_euclideanSpace_fin] using hi
  simp only [hf, reindexFrame_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply, Fin.ext_iff, Fin.val_cast, map_zero, Pi.add_apply,
    Pi.zero_apply, add_zero, zero_add]
  rw [Finset.sum_eq_single ⟨i, h2⟩ (fun x _ hx => by
    rw [if_neg fun h => hx (Fin.ext h.symm), mul_zero]) fun h => absurd (Finset.mem_univ _) h,
    if_pos rfl, mul_one]
  rfl

/-- The printed `3`-framing of the point of `ℝ³` framed by `e₁, e₂, e₃` in order sends each
coordinate vector of `ℝ³ ⊕ T pt` to itself. Fails if the normal vectors are renumbered (for
instance the last two exchanged), which no frame of two vectors with a sign can detect. -/
theorem toDFramingStd_standardPoint_three :
    ∃ f : NormallyFramedImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin 0))
        (Fin (3 - 0)) (Fin 3),
      (∀ i x, f.normalFrame i x = Pi.single (Fin.cast (by norm_num) i) 1) ∧
      ∀ b : EuclideanSpace ℝ
          (Fin (Fintype.card (Fin 3) - Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)))),
        (f.toDFramingStd.toFraming.toTrivialization ⟨0, (b, 0)⟩).2.1 = b := by
  let f : NormallyFramedImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin 0))
      (Fin (3 - 0)) (Fin 3) :=
    { toFun := fun _ => 0
      contMDiff_toFun := contMDiff_const
      injective_mfderiv := fun _ v w _ => Subsingleton.elim v w
      finrank_add_card := by simp only [finrank_euclideanSpace_fin, Fintype.card_fin]
      normalFrame := fun i _ => Pi.single (Fin.cast (by norm_num) i) 1
      contMDiff_normalFrame := fun _ => contMDiff_const
      normalFrame_dotProduct := fun _ _ v => by
        rw [Subsingleton.elim v 0, map_zero, dotProduct_zero]
      linearIndependent_normalFrame := fun _ =>
        (Pi.linearIndependent_single_one (Fin 3) ℝ).comp _ (Fin.cast_injective (by norm_num)) }
  have hf : ∀ i x, f.normalFrame i x = Pi.single (Fin.cast (by norm_num) i) 1 := fun _ _ => rfl
  refine ⟨f, hf, fun b => ?_⟩
  ext i
  have e : f.toDFramingStd.toFraming.toTrivialization ⟨0, (b, 0)⟩ =
      (0, standardSplit 3 0 (Nat.zero_le 3)
        (f.blackboardFrame 0 (reindexFrame (finCongr (card_sub_finrank 3 0)) b, 0))) := rfl
  refine (congrArg (fun p => p.2.1 i) e).trans ?_
  refine ((standardSplit_apply 3 0 _ _).2 i).trans ?_
  rw [blackboardFrame_apply]
  obtain ⟨i, hi⟩ := i
  have h2 : i < 3 - 0 := by
    simpa only [Fintype.card_fin, finrank_euclideanSpace_fin] using hi
  simp only [hf, reindexFrame_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply, Fin.ext_iff, Fin.val_cast, map_zero, Pi.add_apply,
    Pi.zero_apply, add_zero, zero_add]
  rw [Finset.sum_eq_single ⟨i, h2⟩ (fun x _ hx => by
    rw [if_neg fun h => hx (Fin.ext h.symm), mul_zero]) fun h => absurd (Finset.mem_univ _) h,
    if_pos rfl, mul_one]
  rfl

/-- The printed `2`-framing of the x-axis of `ℝ²` framed by `e₂` (`k = 1`, `n = 2`) is the
identity of `ℝ¹ × ℝ¹`: the tangent vector `e₁` goes to the tangent summand and the normal `e₂`
to the normal one, as the stabilized `id_ℝ`. Fails with the normal coordinates of `ℝ²` read
first: the framing is then the swap `(a, v) ↦ (v, a)`, of determinant `-1`.
Catalogue: qt-con-n-framing-induced-by-a-normally-framed-immersion. -/
theorem toDFramingStd_xAxis :
    ∃ f : NormallyFramedImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))
        (Fin (2 - 1)) (Fin 2),
      (∀ x, f.toFun x = ![x 0, 0]) ∧ (∀ i x, f.normalFrame i x = ![0, 1]) ∧
      ∀ x (a : EuclideanSpace ℝ
          (Fin (Fintype.card (Fin 2) - Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)))))
        (v : EuclideanSpace ℝ (Fin 1)),
        f.toDFramingStd.toFraming.toTrivialization ⟨x, (a, v)⟩ = (x, (a, v)) := by
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] (Fin 2 → ℝ) :=
    (EuclideanSpace.proj (0 : Fin 1)).smulRight ![1, 0]
  have hL : ∀ x, L x = ![x 0, 0] := fun x => by
    ext i; fin_cases i
    · simp only [Fin.isValue, Fin.zero_eta, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply,
        Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul, mul_one, L]
    · simp only [Fin.isValue, Fin.mk_one, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply,
        Pi.smul_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, mul_zero, L]
  have hd : ∀ x, mfderivVec 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (L : _ → Fin 2 → ℝ) x = L :=
    fun _ => L.mfderiv_eq
  let : Unique (Fin (2 - 1)) := Fin.instUnique
  let f : NormallyFramedImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))
      (Fin (2 - 1)) (Fin 2) :=
    { toFun := L
      contMDiff_toFun := L.contMDiff
      injective_mfderiv := fun x u w h => by
        rw [hd] at h
        have h0 := congrFun h 0
        simp only [hL, Matrix.cons_val_zero] at h0
        ext i; fin_cases i; exact h0
      finrank_add_card := by simp only [finrank_euclideanSpace_fin, Fintype.card_fin]
      normalFrame := fun _ _ => ![0, 1]
      contMDiff_normalFrame := fun _ => contMDiff_const
      normalFrame_dotProduct := fun x _ v => by
        rw [hd, hL]
        simp only [dotProduct, Fin.isValue, Fin.sum_univ_two, Matrix.cons_val_zero, zero_mul,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero]
      linearIndependent_normalFrame := fun _ =>
        linearIndependent_unique_iff.2 fun h => by
          simpa only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply,
            one_ne_zero] using congrFun h 1 }
  refine ⟨f, hL, fun _ _ => rfl, fun x a v => ?_⟩
  have hw : ∀ j, f.blackboardFrame x (reindexFrame (finCongr (card_sub_finrank 2 1)) a, v) j =
      ![v 0, a ⟨0, by simp⟩] j := fun j => by
    change (∑ i, reindexFrame (finCongr (card_sub_finrank 2 1)) a i • (![0, 1] : Fin 2 → ℝ) +
      mfderivVec _ L x v) j = _
    rw [hd, hL, Fintype.sum_unique]
    fin_cases j
    · simp only [Nat.add_one_sub_one, Matrix.smul_cons, smul_eq_mul, mul_zero, mul_one,
        Matrix.smul_empty, Fin.isValue, Fin.zero_eta, Pi.add_apply, Matrix.cons_val_zero, zero_add]
    · simp only [Nat.add_one_sub_one, Matrix.smul_cons, smul_eq_mul, mul_zero, mul_one,
        Matrix.smul_empty, Fin.isValue, Fin.mk_one, Pi.add_apply, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, add_zero]
      rfl
  have e : f.toDFramingStd.toFraming.toTrivialization ⟨x, (a, v)⟩ =
      (x, standardSplit 2 1 one_le_two
        (f.blackboardFrame x (reindexFrame (finCongr (card_sub_finrank 2 1)) a, v))) := rfl
  rw [e]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · ext j
    change f.blackboardFrame x (reindexFrame (finCongr (card_sub_finrank 2 1)) a, v) ⟨1 + j, by
      have := j.2; simp only [Fintype.card_fin, finrank_euclideanSpace_fin] at this; omega⟩ = a j
    rw [hw]
    obtain ⟨j, hj⟩ := j
    have hj0 : j = 0 := by
      simp only [Fintype.card_fin, finrank_euclideanSpace_fin] at hj; omega
    subst hj0
    rfl
  · ext i
    change f.blackboardFrame x (reindexFrame (finCongr (card_sub_finrank 2 1)) a, v)
      (Fin.castLE one_le_two i) = v i
    rw [hw]
    fin_cases i
    rfl

/-- Non-instance (the printed framing tells `pt₊` from `pt₋`): the points of `ℝ²` framed by
`(e₁, e₂)` and by `(e₁, -e₂)` (over the model `ℝ⁰`) induce different printed `2`-framings: at
the second normal coordinate they differ by the sign of the double arrow. Fails if
`toDFramingStd` forgets the normal frame.
Catalogue: qt-con-n-framing-induced-by-a-normally-framed-immersion. -/
theorem toDFramingStd_pos_ne_neg :
    ∃ f g : NormallyFramedImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin 0))
        (Fin (2 - 0)) (Fin 2),
      (∀ i x, f.normalFrame i x = Pi.single (Fin.cast (by norm_num) i) 1) ∧
      (∀ i x, g.normalFrame i x =
        (if (i : ℕ) = 0 then (1 : ℝ) else -1) • Pi.single (Fin.cast (by norm_num) i) 1) ∧
      f.toDFramingStd ≠ g.toDFramingStd := by
  obtain ⟨f, hf, hfb⟩ := toDFramingStd_standardPoint
  let w : Fin (2 - 0) → ℝˣ := fun i => if (i : ℕ) = 0 then 1 else -1
  let g : NormallyFramedImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin 0))
      (Fin (2 - 0)) (Fin 2) :=
    { toFun := f.toFun
      contMDiff_toFun := f.contMDiff_toFun
      injective_mfderiv := f.injective_mfderiv
      finrank_add_card := f.finrank_add_card
      normalFrame := fun i x => (w i : ℝ) • f.normalFrame i x
      contMDiff_normalFrame := fun i =>
        (contMDiff_const (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))) (I' := 𝓘(ℝ, ℝ))
          (c := (w i : ℝ))).smul (f.contMDiff_normalFrame i)
      normalFrame_dotProduct := fun x i v => by
        rw [smul_dotProduct, f.normalFrame_dotProduct, smul_zero]
      linearIndependent_normalFrame := fun x => (f.linearIndependent_normalFrame x).units_smul w }
  have hg : ∀ i x, g.normalFrame i x =
      (if (i : ℕ) = 0 then (1 : ℝ) else -1) • Pi.single (Fin.cast (by norm_num) i) 1 :=
    fun i x => by
      change (w i : ℝ) • f.normalFrame i x = _
      rw [hf]
      by_cases h : (i : ℕ) = 0
      · simp only [w, h, if_true, Units.val_one]
      · simp only [w, h, if_false, Units.val_neg, Units.val_one]
  refine ⟨f, g, hf, hg, fun h => ?_⟩
  let j₁ : Fin (Fintype.card (Fin 2) - Module.finrank ℝ (EuclideanSpace ℝ (Fin 0))) :=
    ⟨1, by simp only [Fintype.card_fin, finrank_euclideanSpace_fin]; omega⟩
  let b := EuclideanSpace.single j₁ (1 : ℝ)
  have h1 := congrArg (fun τ : DFraming 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))
      (EuclideanSpace ℝ (Fin 0)) (Fintype.card (Fin 2)) =>
    (τ.toFraming.toTrivialization ⟨0, (b, 0)⟩).2.1 j₁) h
  have hf1 : (f.toDFramingStd.toFraming.toTrivialization ⟨0, (b, 0)⟩).2.1 j₁ = 1 := by
    rw [hfb b]
    change EuclideanSpace.single j₁ (1 : ℝ) j₁ = 1
    rw [PiLp.single_apply]
    exact if_pos rfl
  have hg1 : (g.toDFramingStd.toFraming.toTrivialization ⟨0, (b, 0)⟩).2.1 j₁ = -1 := by
    refine ((toDFramingStd_dictionary g (Nat.zero_le 2) 0 0 b).2 j₁).trans ?_
    rw [map_zero, zero_add, Finset.sum_apply, Finset.sum_eq_single (⟨1, by norm_num⟩ : Fin (2 - 0))
      (fun j _ hj => ?_) (fun h => absurd (Finset.mem_univ _) h)]
    · rw [Pi.smul_apply, hg]
      simp only [Nat.sub_zero, Fin.mk_one, Fin.isValue, PiLp.single_apply, finCongr_apply,
        one_ne_zero, ↓reduceIte, Fin.cast_eq_self, zero_add, Pi.smul_apply, Pi.single_eq_same,
        smul_eq_mul, mul_one, mul_neg, neg_inj, ite_eq_left_iff, zero_ne_one, imp_false,
        Decidable.not_not, j₁, b]
      exact Fin.ext rfl
    · have hb : b (finCongr (card_sub_finrank 2 0) j) = 0 := by
        change EuclideanSpace.single j₁ (1 : ℝ) (finCongr (card_sub_finrank 2 0) j) = 0
        rw [PiLp.single_apply]
        exact if_neg (show finCongr (card_sub_finrank 2 0) j ≠ j₁ from
          fun h' => hj (Fin.ext (show (j : ℕ) = 1 from congrArg Fin.val h')))
      rw [Pi.smul_apply, hb, zero_smul]
  change (f.toDFramingStd.toFraming.toTrivialization ⟨0, (b, 0)⟩).2.1 j₁ =
    (g.toDFramingStd.toFraming.toTrivialization ⟨0, (b, 0)⟩).2.1 j₁ at h1
  rw [hf1, hg1] at h1
  norm_num at h1

/-- `ℝ² = ℝ¹ × ℝ¹` splits the first coordinate (the old one) from the second (the
new one). Fails with the new coordinates put first.
Catalogue: qt-con-stabilization-of-a-framing. -/
theorem finSplit_apply (b : EuclideanSpace ℝ (Fin 2)) :
    (DFraming.finSplit 0 1 2 zero_le_one one_le_two b).1 (0 : Fin 1) = b 0 ∧
      (DFraming.finSplit 0 1 2 zero_le_one one_le_two b).2 (0 : Fin 1) = b 1 :=
  ⟨rfl, rfl⟩

/-- Characterisation (compatibility): the blackboard framing of the stabilized immersion is the
stabilization `τ ⊕ id` of its blackboard framing. Fails for `φ ⊕ -id`.
Catalogue: qt-con-stabilization-of-a-framing. -/
theorem blackboardFrame_stabilize [IsManifold I ∞ M] (f : NormallyFramedImmersion I M ν α)
    (β : Type) [Fintype β] [DecidableEq β] (x : M) (a : ν → ℝ) (c : β → ℝ) (v : E) :
    (f.stabilize β).blackboardFrame x (Sum.elim a c, v) =
      Sum.elim (f.blackboardFrame x (a, v)) c := by
  have hd : mfderivVec I (f.stabilize β).toFun x =
      (stabilizeInclusion α β).comp (mfderivVec I f.toFun x) := by
    unfold mfderivVec
    rw [show (f.stabilize β).toFun = stabilizeInclusion α β ∘ f.toFun from rfl,
      mfderiv_comp x (stabilizeInclusion α β).mdifferentiableAt
        (f.contMDiff_toFun.mdifferentiableAt (by simp)), ContinuousLinearMap.mfderiv_eq]; rfl
  rw [blackboardFrame_apply, blackboardFrame_apply, hd]
  ext (j | j) <;> simp [stabilize, stabilizeInclusion, Fintype.sum_sum_type, Pi.single_apply]

omit [FiniteDimensional ℝ E] in
/-- Characterisation: the stabilized immersion lies in `ℝ^α × 0`. Fails for another inclusion.
Catalogue: qt-con-stabilization-of-a-framing. -/
theorem stabilize_toFun_inr [IsManifold I ∞ M] (f : NormallyFramedImmersion I M ν α) (β : Type)
    [Fintype β] [DecidableEq β] (x : M) (b : β) : (f.stabilize β).toFun x (.inr b) = 0 := by
  simp [stabilize, stabilizeInclusion]

/-- Characterisation: `τ ⊕ id` applies `τ` to the first `m - k` coordinates and `TM`, and the
identity to the new `n - m` coordinates. Fails for `τ ⊕ -id`.
Catalogue: qt-con-stabilization-of-a-framing. -/
theorem dFraming_stabilize_apply [IsManifold I 1 M] {m : ℕ} (τ : DFraming I M m) (n : ℕ)
    (h : m ≤ n) (x : M) (b : EuclideanSpace ℝ (Fin (n - Module.finrank ℝ E))) (v : E) :
    DFraming.finSplit _ m n τ.finrank_le h
        ((τ.stabilize n h).toFraming.toTrivialization ⟨x, (b, v)⟩).2.1 =
      ((τ.toFraming.toTrivialization
          ⟨x, ((DFraming.finSplit _ m n τ.finrank_le h b).1, v)⟩).2.1,
        (DFraming.finSplit _ m n τ.finrank_le h b).2) ∧
    ((τ.stabilize n h).toFraming.toTrivialization ⟨x, (b, v)⟩).2.2 =
      (τ.toFraming.toTrivialization
        ⟨x, ((DFraming.finSplit _ m n τ.finrank_le h b).1, v)⟩).2.2 :=
  ⟨(DFraming.finSplit _ m n τ.finrank_le h).apply_symm_apply _, rfl⟩

/-- Degenerate case `n = m`: stabilizing an `m`-framing to an `m`-framing changes nothing; the
fibre of `τ ⊕ id_{ℝ⁰}` is that of `τ`. Fails if the stabilization alters `τ`'s own fibre.
Catalogue: qt-con-stabilization-of-a-framing. -/
theorem dFraming_stabilize_self [IsManifold I 1 M] {m : ℕ} (τ : DFraming I M m) (x : M)
    (b : EuclideanSpace ℝ (Fin (m - Module.finrank ℝ E))) (v : E) :
    ((τ.stabilize m le_rfl).toFraming.toTrivialization ⟨x, (b, v)⟩).2 =
      (τ.toFraming.toTrivialization ⟨x, (b, v)⟩).2 := by
  have hs : ∀ z, (DFraming.finSplit _ m m τ.finrank_le le_rfl z).1 = z := fun z => by
    ext i; simp only [DFraming.finSplit]; exact congrArg z.ofLp (Fin.ext rfl)
  obtain ⟨h1, h2⟩ := dFraming_stabilize_apply τ m le_rfl x b v
  rw [hs] at h1 h2
  exact Prod.ext ((hs _).symm.trans (congrArg Prod.fst h1)) h2

/-- Value: the stabilisation to a `3`-framing of the printed `2`-framing of the point of `ℝ²`
framed by `e₁, e₂` is the standard `3`-framing: it sends each vector of `ℝ³ ⊕ T pt` to itself.
Fails for `τ ⊕ -id`, or if the new coordinate is not the last one. -/
theorem dFraming_stabilize_standardPoint :
    ∃ f : NormallyFramedImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin 0))
        (Fin (2 - 0)) (Fin 2),
      (∀ i x, f.normalFrame i x = Pi.single (Fin.cast (by norm_num) i) 1) ∧
      ∀ b : EuclideanSpace ℝ (Fin (3 - Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)))),
        ((f.toDFramingStd.stabilize 3 (by simp)).toFraming.toTrivialization ⟨0, (b, 0)⟩).2.1 =
          b := by
  obtain ⟨f, hf, hfb⟩ := toDFramingStd_standardPoint
  refine ⟨f, hf, fun b => ?_⟩
  have h := (dFraming_stabilize_apply f.toDFramingStd 3 (by simp) 0 b 0).1
  exact (DFraming.finSplit _ _ _ _ _).injective (h.trans (Prod.ext (hfb _) rfl))

/-- Value: over the point (the model space `ℝ⁰`) let `τ` be the `1`-framing `-id` of
`ℝ¹ ⊕ T pt`. Its stabilisation to a `2`-framing sends `(b₀, b₁)` to `(-b₀, b₁)`: `τ` acts on
the first (old) coordinate and the second (new) coordinate is fixed. Fails if the new
coordinate is put first, or for `τ ⊕ -id`. -/
theorem dFraming_stabilize_neg_ofModel
    (b : EuclideanSpace ℝ (Fin (2 - Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)))))
    (i : Fin (2 - Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)))) :
    ((((DFraming.ofModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) (D := 1) (by simp)).postcomp
        (ContinuousLinearEquiv.neg ℝ)).stabilize 2 one_le_two).toFraming.toTrivialization
          ⟨0, (b, 0)⟩).2.1 i = if (i : ℕ) = 0 then -b i else b i := by
  have h := (dFraming_stabilize_apply ((DFraming.ofModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) (D := 1)
    (by simp)).postcomp (ContinuousLinearEquiv.neg ℝ)) 2 one_le_two 0 b 0).1
  have hi : (i : ℕ) < 2 := by
    have := i.2; simp only [finrank_euclideanSpace_fin] at this; omega
  by_cases h0 : (i : ℕ) = 0
  · rw [if_pos h0]
    have h1 := congrArg (fun p => p.1 ⟨0, by simp⟩) h
    have hi0 : i = ⟨0, by simp⟩ := Fin.ext h0
    rw [hi0]
    exact h1
  · rw [if_neg h0]
    have h1 := congrArg (fun p => p.2 ⟨0, by simp⟩) h
    have hi1 : i = ⟨(1 - Module.finrank ℝ (EuclideanSpace ℝ (Fin 0))) + 0, by simp⟩ :=
      Fin.ext (by simp only [finrank_euclideanSpace_fin]; omega)
    rw [hi1]
    exact h1

/-- Value: stabilising `pt₊ ⊂ ℝ²` by one coordinate gives the origin of `ℝ³` framed by
`e₁, e₂, e₃` in this order: the old normal vectors, then the new coordinate vector. Fails if
the new normal vector is `-e₃`, or if the old frame is changed. -/
theorem stabilize_posPoint :
    (posPoint.stabilize (Fin 1)).toFun 0 = 0 ∧
    (posPoint.stabilize (Fin 1)).normalFrame (.inl 0) 0 = Sum.elim ![1, 0] ![0] ∧
    (posPoint.stabilize (Fin 1)).normalFrame (.inl 1) 0 = Sum.elim ![0, 1] ![0] ∧
    (posPoint.stabilize (Fin 1)).normalFrame (.inr 0) 0 = Sum.elim ![0, 0] ![1] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext (j | j) <;> fin_cases j <;>
    simp [stabilize, stabilizeInclusion, posPoint, framedPoint]

/-- Degenerate case `β = ∅`: stabilizing an immersion by no new coordinates leaves its
blackboard framing unchanged on the old coordinates. Fails if the stabilization alters the old
frame or the immersion.
Catalogue: qt-con-stabilization-of-a-framing. -/
theorem stabilize_empty [IsManifold I ∞ M] (f : NormallyFramedImmersion I M ν α) (x : M)
    (a : ν → ℝ) (v : E) :
    (f.stabilize Empty).blackboardFrame x (Sum.elim a Empty.elim, v) =
      Sum.elim (f.blackboardFrame x (a, v)) Empty.elim :=
  blackboardFrame_stabilize f Empty x a Empty.elim v

/-- Characterisation (compatibility): the `|α ⊕ β|`-framing induced by the stabilized immersion
is the stabilization `τ ⊕ id` of the `|α|`-framing `τ` it induces, for compatible choices of
`e`, `σ` (the old coordinates first, then the new ones, numbered by `ρ`). Fails for `τ ⊕ -id`
or `φ ⊕ -id`.
Catalogue: qt-con-stabilization-of-a-framing. -/
theorem toDFraming_stabilize [IsManifold I ∞ M] (f : NormallyFramedImmersion I M ν α) (β : Type)
    [Fintype β] [DecidableEq β]
    (e : (α → ℝ) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (Fintype.card α - Module.finrank ℝ E)) × E)
    (σ : ν ≃ Fin (Fintype.card α - Module.finrank ℝ E))
    (e' : (α ⊕ β → ℝ) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (Fintype.card (α ⊕ β) - Module.finrank ℝ E)) × E)
    (σ' : ν ⊕ β ≃ Fin (Fintype.card (α ⊕ β) - Module.finrank ℝ E))
    (h : Fintype.card α ≤ Fintype.card (α ⊕ β))
    (ρ : β ≃ Fin (Fintype.card (α ⊕ β) - Fintype.card α))
    (he' : ∀ u c, e' (Sum.elim u c) =
      ((DFraming.finSplit _ _ _ (f.toDFraming e σ).finrank_le h).symm
        ((e u).1, (reindexFrame ρ).symm c), (e u).2))
    (hσ' : ∀ b, reindexFrame σ' b =
      Sum.elim (reindexFrame σ (DFraming.finSplit _ _ _ (f.toDFraming e σ).finrank_le h b).1)
        (reindexFrame ρ (DFraming.finSplit _ _ _ (f.toDFraming e σ).finrank_le h b).2))
    (x : M) (b : EuclideanSpace ℝ (Fin (Fintype.card (α ⊕ β) - Module.finrank ℝ E)))
    (v : E) :
    ((f.stabilize β).toDFraming e' σ').toFraming.toTrivialization ⟨x, (b, v)⟩ =
      ((f.toDFraming e σ).stabilize _ h).toFraming.toTrivialization ⟨x, (b, v)⟩ := by
  change (x, e' ((f.stabilize β).blackboardFrame x (reindexFrame σ' b, v))) = (x, _)
  rw [hσ', blackboardFrame_stabilize, he', ContinuousLinearEquiv.symm_apply_apply]
  rfl

/-- Characterisation (compatibility with stabilization): the printed `(n + m)`-framing of the
stabilized immersion `f.stabilize (Fin m)`, its normal vectors numbered old first, then new, and
`ℝ^{Fin n ⊕ Fin m} = ℝ^{n + m}` read tangent coordinates first, is the stabilization `τ ⊕ id` of
the printed `n`-framing `τ` of `f`. Fails for the normal coordinates read first, or for
`τ ⊕ -id`.
Catalogue: qt-con-stabilization-of-a-framing. -/
theorem toDFramingStd_stabilize {k n : ℕ} {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin k)) H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    (f : NormallyFramedImmersion I M (Fin (n - k)) (Fin n)) (m : ℕ) (x : M)
    (b : EuclideanSpace ℝ
      (Fin (Fintype.card (Fin n ⊕ Fin m) - Module.finrank ℝ (EuclideanSpace ℝ (Fin k)))))
    (v : EuclideanSpace ℝ (Fin k)) :
    ((f.stabilize (Fin m)).toDFraming
        ((LinearEquiv.funCongrLeft ℝ ℝ finSumFinEquiv.symm).toContinuousLinearEquiv.trans
          ((standardSplit (n + m) k (by
              have h := f.finrank_add_card
              simp only [finrank_euclideanSpace_fin, Fintype.card_fin] at h
              omega)).trans
            ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (by
              rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin])))
              |>.toContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ _))))
        (finSumFinEquiv.trans (finCongr (by
          have h := f.finrank_add_card
          simp only [finrank_euclideanSpace_fin, Fintype.card_fin] at h
          rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, finrank_euclideanSpace_fin]
          omega)))).toFraming.toTrivialization ⟨x, (b, v)⟩ =
      (f.toDFramingStd.stabilize _ (by
          rw [Fintype.card_sum]; exact Nat.le_add_right _ _)).toFraming.toTrivialization
        ⟨x, (b, v)⟩ := by
  have hk : k ≤ n := by
    have h := f.finrank_add_card
    simp only [finrank_euclideanSpace_fin, Fintype.card_fin] at h
    omega
  refine toDFraming_stabilize f (Fin m) (standardSplit n k hk) (finCongr (card_sub_finrank n k))
    _ _ _ (finCongr (by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_sub_cancel_left]))
    (fun u c => ?_) (fun b' => ?_) x b v
  · refine Prod.ext ?_ ?_
    · rw [ContinuousLinearEquiv.eq_symm_apply]
      refine Prod.ext ?_ ?_
      · ext i
        obtain ⟨i, hi⟩ := i
        have hi' : i < n - k := by
          simpa only [Fintype.card_fin, finrank_euclideanSpace_fin] using hi
        change Sum.elim u c (finSumFinEquiv.symm (Fin.castAdd m ⟨k + i, by omega⟩)) =
          u ⟨k + i, by omega⟩
        rw [finSumFinEquiv_symm_apply_castAdd]
        rfl
      · ext j
        obtain ⟨j, hj⟩ := j
        have hj' : j < m := by
          simpa only [Fintype.card_sum, Fintype.card_fin, Nat.add_sub_cancel_left] using hj
        have hn : Fintype.card (Fin n) - Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = n - k :=
          (card_sub_finrank n k).symm
        change Sum.elim u c (finSumFinEquiv.symm ⟨k + (Fintype.card (Fin n) -
          Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) + j), by omega⟩) = c ⟨j, hj'⟩
        rw [show (⟨k + (Fintype.card (Fin n) - Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) + j),
            by omega⟩ : Fin (n + m)) = Fin.natAdd n ⟨j, hj'⟩ from
          Fin.ext (by simp only [Fin.val_natAdd]; omega), finSumFinEquiv_symm_apply_natAdd]
        rfl
    · ext j
      change Sum.elim u c (finSumFinEquiv.symm (Fin.castAdd m (Fin.castLE hk j))) =
        u (Fin.castLE hk j)
      rw [finSumFinEquiv_symm_apply_castAdd]
      rfl
  · funext t
    rcases t with i | j
    · rfl
    · exact congrArg b' (Fin.ext (congrArg (· + (j : ℕ)) (card_sub_finrank n k)))

omit [FiniteDimensional ℝ E] in
/-- Characterisation: on an incoming piece the induced frame is `(dι l, s)`, `l` pointing into the
bulk. Fails under the opposite arrow convention, or with the frame of `M` reordered.
Catalogue: qt-con-induced-normal-framing-on-the-boundary-and-corners-of-a-bord. -/
theorem restrictBoundary_incoming [IsManifold I ∞ M] [IsManifold I' ∞ N]
    (f : NormallyFramedImmersion I M ν α) (b : f.BoundaryPiece I' N) (y : N) :
    (f.restrictBoundary b .incoming).normalFrame none y =
      mfderivVec I f.toFun (b.toFun y) (b.inwardNormal y) ∧
    ∀ i, (f.restrictBoundary b .incoming).normalFrame (some i) y =
      f.normalFrame i (b.toFun y) := by
  simp [restrictBoundary, BoundaryPiece.arrow, Bordism.BoundarySide.arrowSign]

omit [FiniteDimensional ℝ E] in
/-- Characterisation: the first induced vector of an outgoing piece is minus that of an incoming
one (`(-l, s)`). Fails if the side is ignored.
Catalogue: qt-con-induced-normal-framing-on-the-boundary-and-corners-of-a-bord. -/
theorem restrictBoundary_outgoing [IsManifold I ∞ M] [IsManifold I' ∞ N]
    (f : NormallyFramedImmersion I M ν α) (b : f.BoundaryPiece I' N) (y : N) :
    (f.restrictBoundary b .outgoing).normalFrame none y =
      -(f.restrictBoundary b .incoming).normalFrame none y := by
  simp [restrictBoundary, BoundaryPiece.arrow, Bordism.BoundarySide.arrowSign]

omit [FiniteDimensional ℝ E] in
/-- Degenerate case: a manifold without boundary has no boundary pieces from a nonempty `N`.
Fails if pieces need not lie in `∂M`.
Catalogue: qt-con-induced-normal-framing-on-the-boundary-and-corners-of-a-bord. -/
theorem isEmpty_boundaryPiece [IsManifold I ∞ M] [IsManifold I' ∞ N] [BoundarylessManifold I M]
    [Nonempty N] (f : NormallyFramedImmersion I M ν α) : IsEmpty (f.BoundaryPiece I' N) :=
  ⟨fun b => IsEmpty.false (⟨_, b.mem_boundary (Classical.arbitrary N)⟩ : I.boundary M)⟩

/-- Non-instance (inward law): `-e₀`, which points out of `H² = {x₀ ≥ 0}`, is not an inward
normal of its boundary line. Fails if the inward normal need not be the velocity of a curve into
`M`.
Catalogue: qt-con-induced-normal-framing-on-the-boundary-and-corners-of-a-bord. -/
theorem not_inwardNormal_neg : ¬ ∃ b : halfPlane.BoundaryPiece 𝓘(ℝ, ℝ) ℝ,
    b.toFun = lineIncl ∧ ∀ y, b.inwardNormal y = -EuclideanSpace.single 0 1 := by
  rintro ⟨b, hb, hl⟩
  obtain ⟨γ, hγ0, hγ⟩ := b.hasMFDerivWithinAt_curve 0
  rw [hl] at hγ
  have hf : HasFDerivWithinAt (fun t => ((γ t).val : E2))
      ((1 : ℝ →L[ℝ] ℝ).smulRight (-EuclideanSpace.single 0 1 : E2)) (Ici 0) 0 := by
    have h2 := hγ.2
    simp [writtenInExtChartAt, chartAt_self_eq] at h2
    exact h2
  have hg := (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).hasFDerivAt.comp_hasFDerivWithinAt
    (0 : ℝ) hf
  have hmin : IsLocalMinOn (fun t => EuclideanSpace.proj (0 : Fin 2) ((γ t).val : E2))
      (Ici 0) 0 := Filter.Eventually.of_forall fun t => by
    have h0 : (γ 0).val 0 = 0 := by rw [hγ0, hb]; simp [lineIncl]
    simpa [h0] using (γ t).2
  have := hmin.hasFDerivWithinAt_nonneg hg (y := 1)
    (mem_posTangentConeAt_of_segment_subset fun t ht => by
      rw [zero_add, segment_eq_Icc zero_le_one] at ht; exact ht.1)
  norm_num at this

/-- Non-instance (injective boundary piece): no boundary piece of the half-line `H¹` folds the
two points of `ℝ⁰ ⊔ ℝ⁰` onto one point of its boundary: a boundary piece is injective, a subset
of `∂M`, not a cover of it. Fails if the piece need not be injective (the fold is then a piece).
Catalogue: qt-con-induced-normal-framing-on-the-boundary-and-corners-of-a-bord. -/
theorem not_boundaryPiece_fold :
    ¬ ∃ (f : NormallyFramedImmersion (𝓡∂ 1) (EuclideanHalfSpace 1) (Fin 0) (Fin 1))
      (b : f.BoundaryPiece 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))
        (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0))),
      b.toFun (.inl 0) = b.toFun (.inr 0) :=
  fun ⟨_, b, h⟩ => Sum.inl_ne_inr (b.injective_toFun h)

omit [FiniteDimensional ℝ E] in
/-- The arrow is `dι l` (into the bulk) on incoming and `-dι l` (out of it) on outgoing
pieces. Fails with the signs swapped or equal.
Catalogue: qt-not-drawing-conventions-for-incoming-outgoing-boundary-and-induc. -/
theorem arrow_incoming_outgoing [IsManifold I ∞ M] [IsManifold I' ∞ N]
    {f : NormallyFramedImmersion I M ν α} (b : f.BoundaryPiece I' N) (y : N) :
    b.arrow .incoming y = mfderivVec I f.toFun (b.toFun y) (b.inwardNormal y) ∧
      b.arrow .outgoing y = -mfderivVec I f.toFun (b.toFun y) (b.inwardNormal y) := by
  simp [BoundaryPiece.arrow, Bordism.BoundarySide.arrowSign]

/-- Test (half-plane): on the boundary line of `H² ⊂ ℝ³`, labelled outgoing, the arrow is
`-e₃`: it points out of the bulk `{x₃ ≥ 0}`. Fails with the signs swapped or equal.
Catalogue: qt-not-drawing-conventions-for-incoming-outgoing-boundary-and-induc. -/
theorem arrow_outgoing_halfPlaneBoundary (y : ℝ) :
    halfPlaneBoundary.arrow .outgoing y =
      -(Sum.elim 0 (Pi.single 0 1) : Fin 2 ⊕ Fin 1 → ℝ) := by
  rw [BoundaryPiece.arrow, mfderivVec_halfPlane]
  ext (j | j) <;> fin_cases j <;>
    simp [planeMap_apply, halfPlaneBoundary, Bordism.BoundarySide.arrowSign]

/-- The frames of `pt₊`, `pt₋` are the columns of Freed–Teleman's `+` and of its dual
(the double arrow reversed) in `Bordism.OrthoFramedPoints`.
Catalogue: qt-def-the-standard-points-and. -/
theorem points_frame_eq_orthoFramedPoints (i j : Fin 2) :
    posPoint.normalFrame j 0 i =
      (Bordism.OrthoFramedPoints.posPoint.frame () : Matrix (Fin 2) (Fin 2) ℝ) i j ∧
    negPoint.normalFrame j 0 i =
      (Bordism.OrthoFramedPoints.posPoint.dual.frame () : Matrix (Fin 2) (Fin 2) ℝ) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [posPoint, negPoint, framedPoint, Module.Basis.unitsSMul_apply,
      Bordism.OrthoFramedPoints.posPoint, Bordism.OrthoFramedPoints.dual, Bordism.reflectLast]

/-- Non-instance: `pt₋` is not `pt₊` rotated: its frame has determinant `-1`, that of `pt₊` is
`1`, so they lie in different components of `GL₂(ℝ)`. Fails if `pt₋` is `pt₊` rotated by
`π`.
Catalogue: qt-def-the-standard-points-and. -/
theorem det_points : (Matrix.of fun i j => posPoint.normalFrame j 0 i).det = 1 ∧
    (Matrix.of fun i j => negPoint.normalFrame j 0 i).det = -1 := by
  simp [Matrix.det_fin_two, posPoint, negPoint, framedPoint, Module.Basis.unitsSMul_apply,
    Pi.single_apply]

omit [FiniteDimensional ℝ E] in
/-- Characterisation: with empty target the boundary of the surface is the incoming piece.
Fails if the pieces need not cover `∂M`.
Catalogue: qt-con-the-immersed-surface-representing-a-3-framed-2-manifold-bord. -/
theorem boundary_eq_incoming_of_isEmpty [IsManifold I ∞ M] [IsManifold I' ∞ N]
    [IsManifold I' ∞ N'] [IsEmpty N'] (S : Bordism.StabilizedSurfaceBordism I M I' N N') :
    I.boundary M = range S.incoming.toFun := by
  rw [S.boundary_eq, range_eq_empty S.outgoing.toFun, union_empty]

omit [FiniteDimensional ℝ E] in
/-- Characterisation: the incoming boundary is immersed in the plane `ℝ² × 0`.
Catalogue: qt-con-the-immersed-surface-representing-a-3-framed-2-manifold-bord. -/
theorem incoming_mem_plane [IsManifold I ∞ M] [IsManifold I' ∞ N] [IsManifold I' ∞ N']
    (S : Bordism.StabilizedSurfaceBordism I M I' N N') (y : N) :
    S.surface.toFun (S.incoming.toFun y) (.inr 0) = 0 := by
  simpa [stabilize, stabilizeInclusion] using congrFun (congrFun S.incoming_toFun y) (.inr 0)

/-- The empty manifold, charted over any model. -/
abbrev emptyChartedSpace (H : Type*) [TopologicalSpace H] : ChartedSpace H Empty :=
  ChartedSpace.empty H Empty

attribute [local instance] emptyChartedSpace

/-- The empty curve in `ℝ²`, normally framed. -/
def emptyCurve : NormallyFramedImmersion 𝓘(ℝ, ℝ) Empty Unit (Fin 2) where
  toFun := Empty.elim
  contMDiff_toFun x := x.elim
  injective_mfderiv x := x.elim
  finrank_add_card := by simp
  normalFrame _ := Empty.elim
  contMDiff_normalFrame _ := fun x => x.elim
  normalFrame_dotProduct x := x.elim
  linearIndependent_normalFrame x := x.elim

/-- The empty surface in `ℝ³ = ℝ^{Fin 2 ⊕ Fin 1}`, normally framed. -/
def emptySurface :
    NormallyFramedImmersion 𝓘(ℝ, Fin 2 → ℝ) Empty Unit (Fin 2 ⊕ Fin 1) where
  toFun := Empty.elim
  contMDiff_toFun x := x.elim
  injective_mfderiv x := x.elim
  finrank_add_card := by simp
  normalFrame _ := Empty.elim
  contMDiff_normalFrame _ := fun x => x.elim
  normalFrame_dotProduct x := x.elim
  linearIndependent_normalFrame x := x.elim

/-- The empty boundary piece of the empty surface. -/
def emptyBoundaryPiece : emptySurface.BoundaryPiece 𝓘(ℝ, ℝ) Empty where
  toFun := Empty.elim
  contMDiff_toFun x := x.elim
  injective_mfderiv x := x.elim
  injective_toFun x := x.elim
  mem_boundary x := x.elim
  finrank_add_one := by simp
  inwardNormal := Empty.elim
  inwardNormal_ne_zero x := x.elim
  hasMFDerivWithinAt_curve x := x.elim
  contMDiff_inwardNormal := fun x => x.elim
  inwardNormal_dotProduct x := x.elim

/-- The degenerate bordism `∅ → ∅` (empty surface, empty source and target). -/
def emptyBordism :
    Bordism.StabilizedSurfaceBordism 𝓘(ℝ, Fin 2 → ℝ) Empty 𝓘(ℝ, ℝ) Empty Empty where
  surface := emptySurface
  source := emptyCurve
  target := emptyCurve
  incoming := emptyBoundaryPiece
  outgoing := emptyBoundaryPiece
  compactSpace_surface := inferInstance
  compactSpace_source := inferInstance
  compactSpace_target := inferInstance
  injective_incoming x := x.elim
  injective_outgoing x := x.elim
  boundary_eq := Subsingleton.elim _ _
  disjoint := Set.disjoint_left.2 fun x => x.elim
  incoming_toFun := funext fun x => x.elim
  outgoing_toFun := funext fun x => x.elim
  incoming_normalFrame x := x.elim
  outgoing_normalFrame x := x.elim

/-- The unit circle `S¹ ⊂ ℝ²`. -/
abbrev S1 : Type := Metric.sphere (0 : E2) 1

/-- `ℝ²` has dimension `1 + 1`, so its unit sphere is a `1`-manifold. -/
instance factFinrankE2 : Fact (Module.finrank ℝ E2 = 1 + 1) := ⟨by simp⟩

/-- The plane coordinates `ℝ² → (Fin 2 → ℝ)`. -/
def planeCoord : E2 →L[ℝ] (Fin 2 → ℝ) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).toContinuousLinearMap

/-- `planeCoord` is injective. -/
theorem planeCoord_injective : Function.Injective planeCoord :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).injective

/-- The dot product of plane coordinates is the inner product of `ℝ²`. -/
theorem planeCoord_dotProduct (u v : E2) : planeCoord u ⬝ᵥ planeCoord v = inner ℝ u v := by
  simp [planeCoord, dotProduct, PiLp.inner_apply, mul_comm]

/-- Tangent vectors of `S¹` at `x` are orthogonal to `x`. -/
theorem inner_mfderiv_coe_sphere (x : S1) (w : TangentSpace (𝓡 1) x) :
    inner ℝ (x : E2) (mfderiv (𝓡 1) 𝓘(ℝ, E2) ((↑) : S1 → E2) x w) = 0 := by
  have h : (mfderiv (𝓡 1) 𝓘(ℝ, E2) ((↑) : S1 → E2) x).range = (ℝ ∙ (x : E2))ᗮ :=
    range_mvfderiv_subtypeVal (n := 1) x
  have hw : mfderiv (𝓡 1) 𝓘(ℝ, E2) ((↑) : S1 → E2) x w ∈ (ℝ ∙ (x : E2))ᗮ := by
    rw [← h]; exact LinearMap.mem_range_self _ w
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 hw

/-- Tangent vectors of `S¹` at `x` are orthogonal to `x`, in coordinates. -/
theorem planeCoord_dotProduct_mfderiv (x : S1) (w : TangentSpace (𝓡 1) x) :
    planeCoord x ⬝ᵥ planeCoord (mfderiv (𝓡 1) 𝓘(ℝ, E2) ((↑) : S1 → E2) x w) = 0 :=
  (planeCoord_dotProduct _ _).trans (inner_mfderiv_coe_sphere x w)

/-- Points of `S¹` are unit vectors. -/
theorem planeCoord_self (x : S1) : planeCoord x ⬝ᵥ planeCoord x = 1 := by
  rw [planeCoord_dotProduct, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow]

/-- The derivative of the circle `x ↦ c x` of radius `c`. -/
theorem hasMFDerivAt_circle (c : ℝ) (x : S1) :
    HasMFDerivAt (𝓡 1) 𝓘(ℝ, Fin 2 → ℝ) (fun x : S1 => c • planeCoord x) x
      ((c • planeCoord).comp (mfderiv (𝓡 1) 𝓘(ℝ, E2) ((↑) : S1 → E2) x)) :=
  (c • planeCoord).hasMFDerivAt.comp x
    ((contMDiff_coe_sphere (m := 1) x).mdifferentiableAt one_ne_zero).hasMFDerivAt

/-- The circle `x ↦ c x` of radius `c ≠ 0` in `ℝ²`, framed by its outward normal
`x`. -/
def circle (c : ℝ) (hc : c ≠ 0) : NormallyFramedImmersion (𝓡 1) S1 Unit (Fin 2) where
  toFun x := c • planeCoord x
  contMDiff_toFun := (c • planeCoord).contMDiff.comp contMDiff_coe_sphere
  injective_mfderiv x := by
    rw [mfderivVec, (hasMFDerivAt_circle c x).mfderiv]
    have hs : Function.Injective (mfderiv (𝓡 1) 𝓘(ℝ, E2) ((↑) : S1 → E2) x) :=
      injective_mvfderiv_subtypeVal_sphere (n := 1) x
    have hL : Function.Injective fun u : E2 => c • planeCoord u := fun u v h =>
      planeCoord_injective (smul_right_injective _ hc h)
    exact hL.comp hs
  finrank_add_card := by simp
  normalFrame _ x := planeCoord x
  contMDiff_normalFrame _ := planeCoord.contMDiff.comp contMDiff_coe_sphere
  normalFrame_dotProduct x _ v := by
    rw [mfderivVec, (hasMFDerivAt_circle c x).mfderiv]
    change planeCoord x ⬝ᵥ
      c • planeCoord (mfderiv (𝓡 1) 𝓘(ℝ, E2) ((↑) : S1 → E2) x v) = 0
    rw [dotProduct_smul]
    exact (congrArg (c • ·) (planeCoord_dotProduct_mfderiv x v)).trans (smul_zero c)
  linearIndependent_normalFrame x :=
    linearIndependent_unique_iff.2 fun h => by simpa [h] using planeCoord_self x

/-- `1 < 2`, so that `[1, 2]` is a manifold with boundary. -/
instance factOneLtTwo : Fact ((1 : ℝ) < 2) := ⟨one_lt_two⟩

/-- `1 ≤ 2`, for the endpoints `⊥ = 1`, `⊤ = 2` of `[1, 2]`. -/
instance factOneLeTwo : Fact ((1 : ℝ) ≤ 2) := ⟨one_le_two⟩

/-- The annulus `S¹ × [1, 2]`. -/
abbrev Ann : Type := S1 × Icc (1 : ℝ) 2

/-- The model of the annulus. -/
abbrev annModel := (𝓡 1).prod (𝓡∂ 1)

/-- The derivative of `[1, 2] ⊂ ℝ`, a real number. -/
def dIcc (z : Icc (1 : ℝ) 2) (τ : TangentSpace (𝓡∂ 1) z) : ℝ :=
  mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (1 : ℝ) 2 → ℝ) z τ

/-- The unit tangent vector `1` of `[1, 2]` maps to `1 ∈ ℝ`. -/
theorem dIcc_one (z : Icc (1 : ℝ) 2) : dIcc z 1 = 1 := mfderiv_subtypeVal_Icc_one z

/-- Every tangent vector `τ` of `[1, 2]` is `dIcc τ • 1`. -/
theorem eq_smul_one_Icc (z : Icc (1 : ℝ) 2) (τ : TangentSpace (𝓡∂ 1) z) :
    τ = dIcc z τ • (1 : TangentSpace (𝓡∂ 1) z) := by
  have h1 : (1 : TangentSpace (𝓡∂ 1) z) ≠ 0 := fun h => by
    have := dIcc_one z; rw [h, dIcc, map_zero] at this
    exact (one_ne_zero : (1 : ℝ) ≠ 0) this.symm
  have hf : Module.finrank ℝ (TangentSpace (𝓡∂ 1) z) = 1 := by
    show Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1; simp
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ h1).1 hf τ
  have : dIcc z τ = c := by
    rw [← hc, dIcc, map_smul]; exact (congrArg (c • ·) (dIcc_one z)).trans (mul_one c)
  rw [this, hc]

/-- The scalar `t` as the constant vector `(t, t)`. -/
def constVec : ℝ →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ

/-- The annulus in the plane `ℝ² × 0 ⊂ ℝ³`, `(x, t) ↦ (t x, 0)`. -/
def annulusMap (p : Ann) : Fin 2 ⊕ Fin 1 → ℝ :=
  stabilizeInclusion (Fin 2) (Fin 1) ((p.2 : ℝ) • planeCoord p.1)

/-- The differential of the annulus, `(v, τ) ↦ (τ x + t v, 0)`. -/
theorem mfderivVec_annulusMap (p : Ann)
    (v : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    mfderivVec annModel annulusMap p v = stabilizeInclusion (Fin 2) (Fin 1)
      (dIcc p.2 v.2 • planeCoord p.1 +
        (p.2 : ℝ) •
          planeCoord (mfderiv (𝓡 1) 𝓘(ℝ, E2) ((↑) : S1 → E2) p.1 v.1)) := by
  have hI : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (1 : ℝ) 2 → ℝ) p.2
      (mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (1 : ℝ) 2 → ℝ) p.2) :=
    ((contMDiff_subtypeVal_Icc (n := 1) p.2).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have hS : HasMFDerivAt (𝓡 1) 𝓘(ℝ, E2) ((↑) : S1 → E2) p.1
      (mfderiv (𝓡 1) 𝓘(ℝ, E2) ((↑) : S1 → E2) p.1) :=
    ((contMDiff_coe_sphere (m := 1) p.1).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have h2 : HasMFDerivAt annModel (𝓡∂ 1) (Prod.snd : Ann → Icc (1 : ℝ) 2) p _ :=
    hasMFDerivAt_snd p
  have h1 : HasMFDerivAt annModel (𝓡 1) (Prod.fst : Ann → S1) p _ := hasMFDerivAt_fst p
  have hp := constVec.hasMFDerivAt.comp p (hI.comp p h2)
  have hq := planeCoord.hasMFDerivAt.comp p (hS.comp p h1)
  have h := (stabilizeInclusion (Fin 2) (Fin 1)).hasMFDerivAt.comp p (hp.mul hq)
  have he : annulusMap = (stabilizeInclusion (Fin 2) (Fin 1)) ∘
      ((constVec ∘ Subtype.val ∘ Prod.snd) * (planeCoord ∘ Subtype.val ∘ Prod.fst)) := by
    funext p; congr 1
  rw [mfderivVec, he, h.mfderiv]
  show stabilizeInclusion (Fin 2) (Fin 1)
      (constVec (p.2 : ℝ) *
          planeCoord (mfderiv (𝓡 1) 𝓘(ℝ, E2) ((↑) : S1 → E2) p.1 v.1) +
        planeCoord p.1 * constVec (dIcc p.2 v.2)) = _
  congr 1
  funext i
  simp [constVec, mul_comm, add_comm]

/-- `stabilizeInclusion` in coordinates. -/
theorem stabilizeInclusion_apply (u : Fin 2 → ℝ) :
    stabilizeInclusion (Fin 2) (Fin 1) u = Sum.elim u 0 := rfl

/-- `stabilizeInclusion` is injective. -/
theorem stabilizeInclusion_injective :
    Function.Injective (stabilizeInclusion (Fin 2) (Fin 1)) := fun u w h => by
  simpa [stabilizeInclusion_apply] using
    congrArg (fun f : Fin 2 ⊕ Fin 1 → ℝ => f ∘ Sum.inl) h

/-- `stabilizeInclusion` preserves the dot product. -/
theorem stabilizeInclusion_dotProduct (u w : Fin 2 → ℝ) :
    stabilizeInclusion (Fin 2) (Fin 1) u ⬝ᵥ stabilizeInclusion (Fin 2) (Fin 1) w =
      u ⬝ᵥ w := by
  simp [stabilizeInclusion_apply, sumElim_dotProduct_sumElim]

/-- The vertical vector `e₃` of `ℝ³ = ℝ^{Fin 2 ⊕ Fin 1}`. -/
def e3 : Fin 2 ⊕ Fin 1 → ℝ := Sum.elim 0 (Pi.single 0 1)

/-- `e₃` is orthogonal to `ℝ² × 0`. -/
theorem e3_dotProduct (u : Fin 2 → ℝ) : e3 ⬝ᵥ stabilizeInclusion (Fin 2) (Fin 1) u = 0 := by
  simp [e3, stabilizeInclusion_apply]

/-- The annulus is an immersion. -/
theorem injective_mfderivVec_annulusMap (p : Ann) :
    Function.Injective (mfderivVec annModel annulusMap p) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  rw [mfderivVec_annulusMap] at hv
  have h0 := stabilizeInclusion_injective (hv.trans (map_zero _).symm)
  have hx := congrArg (planeCoord p.1 ⬝ᵥ ·) h0
  simp only [dotProduct_add, dotProduct_smul, planeCoord_self, dotProduct_zero] at hx
  have hd := planeCoord_dotProduct_mfderiv p.1 v.1
  have hx' : dIcc p.2 v.2 = 0 := by simpa [hd] using hx
  simp only [hx', zero_smul, zero_add] at h0
  have ht : (p.2 : ℝ) ≠ 0 := by linarith [p.2.2.1]
  have hw := (smul_eq_zero.1 h0).resolve_left ht
  have hs : Function.Injective (mfderiv (𝓡 1) 𝓘(ℝ, E2) ((↑) : S1 → E2) p.1) :=
    injective_mvfderiv_subtypeVal_sphere (n := 1) p.1
  have hv1 : v.1 = 0 := hs ((planeCoord_injective (hw.trans (map_zero _).symm)).trans
    (map_zero _).symm)
  have hv2 : v.2 = 0 := (eq_smul_one_Icc p.2 v.2).trans (by rw [hx', zero_smul]; rfl)
  exact Prod.ext hv1 hv2

/-- The annulus `S¹ × [1, 2] → ℝ² × 0 ⊂ ℝ³`, `(x, t) ↦ (t x, 0)`, framed by
`e₃`. -/
def annulus : NormallyFramedImmersion annModel Ann Unit (Fin 2 ⊕ Fin 1) where
  toFun := annulusMap
  contMDiff_toFun := (stabilizeInclusion (Fin 2) (Fin 1)).contMDiff.comp
    ((contMDiff_subtypeVal_Icc.comp contMDiff_snd).smul
      (planeCoord.contMDiff.comp (contMDiff_coe_sphere.comp contMDiff_fst)))
  injective_mfderiv := injective_mfderivVec_annulusMap
  finrank_add_card := by simp
  normalFrame _ _ := e3
  contMDiff_normalFrame _ := contMDiff_const
  normalFrame_dotProduct p _ v := by rw [mfderivVec_annulusMap]; exact e3_dotProduct _
  linearIndependent_normalFrame _ :=
    linearIndependent_unique_iff.2 fun h => by simpa [e3] using congrFun h (.inr 0)

/-- The curve `s ↦ a + σ s` of `[1, 2]` from `t = a` has velocity `σ • 1`. -/
theorem hasMFDerivWithinAt_curve_Icc (t : Icc (1 : ℝ) 2) (a σ : ℝ) (hta : (t : ℝ) = a)
    (hmaps : MapsTo (fun s : ℝ => a + σ * s) (Ico 0 1) (Icc 1 2)) :
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 1)
      (fun s : ℝ => projIcc (1 : ℝ) 2 one_le_two (a + σ * s)) (Ici 0) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (σ • (1 : TangentSpace (𝓡∂ 1) t))) := by
  have ha : a ∈ Icc (1 : ℝ) 2 := hta ▸ t.2
  have hP := ((contMDiffOn_projIcc (x := (1 : ℝ)) (y := 2) (n := 1) (a + σ * 0)
    (by simpa using ha)).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  have hA : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => a + σ * s) (Ico 0 1) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (σ * 1)) :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.2
      (((hasDerivAt_id (0 : ℝ)).const_mul σ).const_add a).hasFDerivAt.hasFDerivWithinAt
  have hc := hP.comp 0 hA fun x hx => mem_preimage.2 (hmaps hx)
  refine (hasMFDerivWithinAt_inter (Iio_mem_nhds one_pos)).1
    ((hc.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)).mono fun x hx => ⟨hx.1, hx.2⟩)
  have hpt : projIcc (1 : ℝ) 2 one_le_two (a + σ * 0) = t := by
    rw [mul_zero, add_zero, ← hta, projIcc_val]
  have h1 := mfderivWithin_projIcc_one (x := (1 : ℝ)) (y := 2) (z := a + σ * 0)
    (by simpa using ha)
  let D :=
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 1) (projIcc (1 : ℝ) 2 one_le_two) (Icc 1 2) (a + σ * 0)
  show D ((1 : ℝ) • (σ * 1)) = (1 : ℝ) • σ • (1 : TangentSpace (𝓡∂ 1) t)
  have e1 : (1 : ℝ) • (σ * 1) = σ • (1 : ℝ) := by simp
  refine (congrArg D e1).trans
    ((map_smul D σ (1 : ℝ)).trans ((congrArg (σ • ·) h1).trans ?_))
  exact (congrArg (fun z => σ • (oneTangentSpaceIcc z : EuclideanSpace ℝ (Fin 1))) hpt).trans
    (one_smul ℝ _).symm

/-- The circle `S¹ × {t}` of the annulus. -/
def annulusSlice (t : Icc (1 : ℝ) 2) (x : S1) : Ann := (x, t)

/-- The derivative of the slice `x ↦ (x, t)` is `w ↦ (w, 0)`. -/
theorem hasMFDerivAt_annulusSlice (t : Icc (1 : ℝ) 2) (x : S1) :
    HasMFDerivAt (𝓡 1) annModel (annulusSlice t) x
      ((ContinuousLinearMap.id ℝ (TangentSpace (𝓡 1) x)).prod 0) :=
  (hasMFDerivAt_id x).prodMk (hasMFDerivAt_const t x)

/-- The annulus maps the normal vector `σ • 1` at `(y, t)` to `(σ y, 0)`. -/
theorem mfderivVec_annulusMap_normal (t : Icc (1 : ℝ) 2) (y : S1) (σ : ℝ) :
    mfderivVec annModel annulusMap (y, t)
        ((0 : EuclideanSpace ℝ (Fin 1)), σ • (1 : TangentSpace (𝓡∂ 1) t)) =
      stabilizeInclusion (Fin 2) (Fin 1) (σ • planeCoord y) := by
  rw [mfderivVec_annulusMap]
  have h1 : dIcc t (σ • 1) = σ := by
    rw [dIcc, map_smul]; exact (congrArg (σ • ·) (dIcc_one t)).trans (mul_one σ)
  have h2 :
      mfderiv (𝓡 1) 𝓘(ℝ, E2) ((↑) : S1 → E2) y (0 : EuclideanSpace ℝ (Fin 1)) = 0 :=
    map_zero _
  simp only [h1, h2]
  show stabilizeInclusion (Fin 2) (Fin 1)
    (σ • planeCoord y + (t : ℝ) • planeCoord (0 : E2)) = _
  rw [map_zero, smul_zero, add_zero]

/-- The annulus maps the tangent `w` of the slice at `(y, t)` to `(t w, 0)`. -/
theorem mfderivVec_annulusMap_tangent (t : Icc (1 : ℝ) 2) (y : S1) (w : TangentSpace (𝓡 1) y) :
    mfderivVec annModel annulusMap (y, t) (mfderiv (𝓡 1) annModel (annulusSlice t) y w) =
      stabilizeInclusion (Fin 2) (Fin 1)
        ((t : ℝ) • planeCoord (mfderiv (𝓡 1) 𝓘(ℝ, E2) ((↑) : S1 → E2) y w)) := by
  have hj : mfderiv (𝓡 1) annModel (annulusSlice t) y w =
      ((w : EuclideanSpace ℝ (Fin 1)), (0 : EuclideanSpace ℝ (Fin 1))) := by
    rw [(hasMFDerivAt_annulusSlice t y).mfderiv]; rfl
  have h1 : dIcc t (0 : EuclideanSpace ℝ (Fin 1)) = 0 := map_zero _
  refine (congrArg (mfderivVec annModel annulusMap (y, t)) hj).trans
    ((mfderivVec_annulusMap (y, t) (w, 0)).trans ?_)
  show stabilizeInclusion (Fin 2) (Fin 1)
    (dIcc t (0 : EuclideanSpace ℝ (Fin 1)) • planeCoord y +
      (t : ℝ) • planeCoord (mfderiv (𝓡 1) 𝓘(ℝ, E2) ((↑) : S1 → E2) y w)) = _
  rw [h1, zero_smul, zero_add]

/-- The end circle `S¹ × {t}` (`t = a ∈ {1, 2}`) of the annulus, a boundary piece with
inward normal `σ • 1`, the velocity of `s ↦ a + σ s`. -/
def annulusEnd (t : Icc (1 : ℝ) 2) (ht : t = ⊥ ∨ t = ⊤) (a σ : ℝ) (hσ : σ ≠ 0)
    (hta : (t : ℝ) = a) (hmaps : MapsTo (fun s : ℝ => a + σ * s) (Ico 0 1) (Icc 1 2)) :
    annulus.BoundaryPiece (𝓡 1) S1 where
  toFun := annulusSlice t
  contMDiff_toFun := contMDiff_id.prodMk contMDiff_const
  injective_mfderiv y := by
    rw [(hasMFDerivAt_annulusSlice t y).mfderiv]
    exact fun u w h => congrArg Prod.fst h
  injective_toFun u w h := congrArg Prod.fst h
  mem_boundary y := by
    rw [boundary_product]
    exact ⟨mem_univ _, ht⟩
  finrank_add_one := by simp
  inwardNormal _ := ((0 : EuclideanSpace ℝ (Fin 1)), σ • (1 : TangentSpace (𝓡∂ 1) t))
  inwardNormal_ne_zero _ h := by
    have h2 := congrArg (fun v => dIcc t v.2) h
    have h3 : dIcc t (σ • 1) = σ := by
      rw [dIcc, map_smul]; exact (congrArg (σ • ·) (dIcc_one t)).trans (mul_one σ)
    exact hσ (h3.symm.trans (h2.trans (map_zero _)))
  hasMFDerivWithinAt_curve y := by
    refine ⟨fun s => (y, projIcc (1 : ℝ) 2 one_le_two (a + σ * s)), ?_, ?_⟩
    · simp [annulusSlice, ← hta]
    · have hy : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡 1) (fun _ : ℝ => y) (Ici 0) 0 0 :=
        hasMFDerivWithinAt_const y _ 0
      have h := hy.prodMk
        (hasMFDerivWithinAt_curve_Icc t a σ hta hmaps)
      exact h.congr_mfderiv (ContinuousLinearMap.ext_ring (Prod.ext (smul_zero _).symm rfl))
  contMDiff_inwardNormal := by
    have h : (fun y => mfderivVec annModel annulusMap (annulusSlice t y)
        ((0 : EuclideanSpace ℝ (Fin 1)), σ • (1 : TangentSpace (𝓡∂ 1) t))) =
        fun y : S1 => stabilizeInclusion (Fin 2) (Fin 1) ((σ • planeCoord) (y : E2)) :=
      funext fun y => mfderivVec_annulusMap_normal t y σ
    exact h ▸ (stabilizeInclusion (Fin 2) (Fin 1)).contMDiff.comp
      ((σ • planeCoord).contMDiff.comp contMDiff_coe_sphere)
  inwardNormal_dotProduct y w := by
    refine (congrArg₂ (· ⬝ᵥ ·) (mfderivVec_annulusMap_normal t y σ)
      (mfderivVec_annulusMap_tangent t y w)).trans ?_
    rw [stabilizeInclusion_dotProduct, smul_dotProduct, dotProduct_smul]
    exact (congrArg (σ • ·)
      ((congrArg ((t : ℝ) • ·) (planeCoord_dotProduct_mfderiv y w)).trans
        (smul_zero _))).trans (smul_zero _)

/-- The inner circle `S¹ × {1}`, incoming, with inward normal `+∂_t`. -/
def annulusIn : annulus.BoundaryPiece (𝓡 1) S1 :=
  annulusEnd ⊥ (.inl rfl) 1 1 one_ne_zero rfl fun s hs => by
    simp only [one_mul, mem_Icc]; constructor <;> linarith [hs.1, hs.2]

/-- The outer circle `S¹ × {2}`, outgoing, with inward normal `-∂_t`. -/
def annulusOut : annulus.BoundaryPiece (𝓡 1) S1 :=
  annulusEnd ⊤ (.inr rfl) 2 (-1) (by norm_num) rfl fun s hs => by
    simp only [neg_one_mul, mem_Icc]; constructor <;> linarith [hs.1, hs.2]

/-- The annulus `1 ≤ |x| ≤ 2` in the plane `ℝ² × 0 ⊂ ℝ³`, framed by `e₃`, as a
3-framed bordism from the unit circle to the circle of radius 2, each framed by its outward
normal: the cylinder `S¹ × [0, 1]`, drawn flat: the nondegenerate model of
`StabilizedSurfaceBordism`. -/
def cylinder : Bordism.StabilizedSurfaceBordism annModel Ann (𝓡 1) S1 S1 where
  surface := annulus
  source := circle 1 one_ne_zero
  target := circle 2 two_ne_zero
  compactSpace_surface := inferInstance
  compactSpace_source := inferInstance
  compactSpace_target := inferInstance
  incoming := annulusIn
  outgoing := annulusOut
  injective_incoming _ _ h := congrArg Prod.fst h
  injective_outgoing _ _ h := congrArg Prod.fst h
  boundary_eq := by
    rw [boundary_product]
    ext ⟨x, t⟩
    show x ∈ univ ∧ (t = ⊥ ∨ t = ⊤) ↔ _
    simp only [mem_univ, true_and, mem_union, mem_range]
    constructor
    · rintro (rfl | rfl)
      exacts [.inl ⟨x, rfl⟩, .inr ⟨x, rfl⟩]
    · rintro (⟨y, h⟩ | ⟨y, h⟩)
      exacts [.inl (congrArg Prod.snd h).symm, .inr (congrArg Prod.snd h).symm]
  disjoint := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨y, rfl⟩ ⟨y', h⟩
    have h2 := congrArg (fun p : Ann => (p.2 : ℝ)) h
    norm_num [annulusIn, annulusOut, annulusEnd, annulusSlice] at h2
  incoming_toFun := funext fun y => by
    simp [annulus, annulusIn, annulusEnd, annulusSlice, annulusMap, circle, stabilize]
  outgoing_toFun := funext fun y => by
    simp [annulus, annulusOut, annulusEnd, annulusSlice, annulusMap, circle, stabilize]
  incoming_normalFrame y := by
    refine ⟨?_, rfl⟩
    show mfderivVec annModel annulusMap (y, ⊥)
      ((1 : ℝ) •
        ((0 : EuclideanSpace ℝ (Fin 1)), (1 : ℝ) • (1 : TangentSpace (𝓡∂ 1) ⊥))) =
        stabilizeInclusion (Fin 2) (Fin 1) (planeCoord y)
    refine (map_smul (mfderivVec annModel annulusMap (y, ⊥)) (1 : ℝ) _).trans ?_
    exact (congrArg ((1 : ℝ) • ·) (mfderivVec_annulusMap_normal ⊥ y 1)).trans (by simp)
  outgoing_normalFrame y := by
    refine ⟨?_, rfl⟩
    show mfderivVec annModel annulusMap (y, ⊤)
      ((-1 : ℝ) •
        ((0 : EuclideanSpace ℝ (Fin 1)), (-1 : ℝ) • (1 : TangentSpace (𝓡∂ 1) ⊤))) =
        stabilizeInclusion (Fin 2) (Fin 1) (planeCoord y)
    refine (map_smul (mfderivVec annModel annulusMap (y, ⊤)) (-1 : ℝ) _).trans ?_
    exact (congrArg ((-1 : ℝ) • ·) (mfderivVec_annulusMap_normal ⊤ y (-1))).trans (by simp)

/-- Non-instance (compactness): neither the plane `ℝ² ⊂ ℝ³` from `∅` to `∅` nor the
half-plane `H²` from the x-axis to `∅` is a bordism. Fails if `M` or `N` need not be compact.
Catalogue: qt-con-the-immersed-surface-representing-a-3-framed-2-manifold-bord. -/
theorem isEmpty_stabilizedSurfaceBordism_noncompact :
    IsEmpty (Bordism.StabilizedSurfaceBordism 𝓘(ℝ, E2) E2 𝓘(ℝ, ℝ) Empty Empty) ∧
    IsEmpty (Bordism.StabilizedSurfaceBordism (𝓡∂ 2) (EuclideanHalfSpace 2) 𝓘(ℝ, ℝ) ℝ
      Empty) :=
  ⟨⟨fun S => noncompact_univ E2 (@isCompact_univ _ _ S.compactSpace_surface)⟩,
    ⟨fun S => noncompact_univ ℝ (@isCompact_univ _ _ S.compactSpace_source)⟩⟩

omit [FiniteDimensional ℝ E] in
/-- Characterisation (embedded boundary): `∂M` is the disjoint union `N ⊔ N'` of the source and
target, via `j_in ⊔ j_out`. Fails if the pieces need not be injective.
Catalogue: qt-con-the-immersed-surface-representing-a-3-framed-2-manifold-bord. -/
theorem boundary_eq_range_sumElim [IsManifold I ∞ M] [IsManifold I' ∞ N] [IsManifold I' ∞ N']
    (S : Bordism.StabilizedSurfaceBordism I M I' N N') :
    Function.Injective (Sum.elim S.incoming.toFun S.outgoing.toFun) ∧
      range (Sum.elim S.incoming.toFun S.outgoing.toFun) = I.boundary M :=
  ⟨S.injective_incoming.sumElim S.injective_outgoing fun a b =>
      S.disjoint.ne_of_mem (mem_range_self a) (mem_range_self b),
    by rw [Set.Sum.elim_range, S.boundary_eq]⟩

omit [FiniteDimensional ℝ E] in
/-- Characterisation (collar convention): along both boundary pieces the arrow `±dι l` is the
curve's normal `s_N` in `ℝ² × 0` and the surface's normal is `e₃`, the direction of time.
Fails if the induced framings need not match the stabilized ones, or match them in the other
order.
Catalogue: qt-con-the-immersed-surface-representing-a-3-framed-2-manifold-bord. -/
theorem arrow_eq_stabilized_normal [IsManifold I ∞ M] [IsManifold I' ∞ N] [IsManifold I' ∞ N']
    (S : Bordism.StabilizedSurfaceBordism I M I' N N') (y : N) (y' : N') :
    (S.incoming.arrow .incoming y = Sum.elim (S.source.normalFrame () y) 0 ∧
      S.surface.normalFrame () (S.incoming.toFun y) =
        (Sum.elim 0 (Pi.single 0 1) : Fin 2 ⊕ Fin 1 → ℝ)) ∧
    (S.outgoing.arrow .outgoing y' = Sum.elim (S.target.normalFrame () y') 0 ∧
      S.surface.normalFrame () (S.outgoing.toFun y') =
        (Sum.elim 0 (Pi.single 0 1) : Fin 2 ⊕ Fin 1 → ℝ)) :=
  ⟨S.incoming_normalFrame y, S.outgoing_normalFrame y'⟩

end Manifold.NormallyFramedImmersion
