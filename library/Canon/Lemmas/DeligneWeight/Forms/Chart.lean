/-
Forms on a complex manifold in complex charts.
-/
import Canon.Lemmas.DeligneWeight.Crossing.ComplexChart
import Canon.Lemmas.DeligneWeight.Forms.Open
import Canon.Lemmas.Manifold.DifferentialForm.PullbackComp

/-!
# Forms in complex charts

A complex chart of a complex manifold is a diffeomorphism with complex linear derivatives from an
open part of the manifold to one of `ℂ^d`.  It reads forms on the manifold as forms on `ℂ^d`.

## Main definitions

* `FurtherNotions.DeligneWeight.IsHolomorphicMap d d' g`: the map `g` of complex manifolds of dimensions
  `d` and `d'` is holomorphic.
* `FurtherNotions.DeligneWeight.inChart e η`: the form `η` in the chart `e`.
* `FurtherNotions.DeligneWeight.ofChart e f`: the form `f` on `ℂ^d` as one on the domain of `e`.

## Main results

* `FurtherNotions.DeligneWeight.IsHolomorphicMap.inChart_pullback`: pull-backs in charts.
* `FurtherNotions.DeligneWeight.IsComplexChart.extDeriv_inChart`: the exterior derivative in a chart.
-/

open Set Filter Topology
open scoped Manifold ContDiff
open FurtherNotions.WeightFiltration (realCoordinates complexStructure complexStructure_apply)

noncomputable section

namespace FurtherNotions.DeligneWeight

variable {d : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * d))) M] {e e' : OpenPartialHomeomorph M (Fin d → ℂ)}

namespace IsComplexChart

/-- The chart at the point with coordinates `z`, in the coordinates of a complex chart. -/
theorem hasFDerivAt_symm (he : IsComplexChart e) {z : Fin d → ℂ} (hz : z ∈ e.target) :
    ContDiffAt ℝ ∞ (extChartAt (𝓡 (2 * d)) (e.symm z) ∘ e.symm) z ∧
      HasFDerivAt (extChartAt (𝓡 (2 * d)) (e.symm z) ∘ e.symm)
        ((realCoordinates d : (Fin d → ℂ) →L[ℝ] _).comp
          ((fderiv ℂ (complexChartAt d (e.symm z) ∘ e.symm) z).restrictScalars ℝ)) z := by
  have h0 : extChartAt (𝓡 (2 * d)) (e.symm z) ∘ e.symm =
      realCoordinates d ∘ complexChartAt d (e.symm z) ∘ e.symm :=
    funext fun w => ((realCoordinates d).apply_symm_apply _).symm
  have hO := e.isOpen_inter_preimage_symm (complexChartAt d (e.symm z)).open_source
  have hzO : z ∈ e.target ∩ e.symm ⁻¹' (complexChartAt d (e.symm z)).source :=
    ⟨hz, mem_complexChartAt_source _⟩
  have h1 := he.differentiableOn_symm (e.symm z)
  rw [h0]
  exact ⟨(realCoordinates d).contDiff.contDiffAt.comp z
    (((StableMappingClass.Moduli.contDiffOn_of_differentiableOn hO h1).contDiffAt
      (hO.mem_nhds hzO)).restrict_scalars ℝ), (realCoordinates d).hasFDerivAt.comp z
        ((h1.differentiableAt (hO.mem_nhds hzO)).hasFDerivAt.restrictScalars ℝ)⟩

/-- The inverse of a complex chart is smooth. -/
theorem contMDiffAt_symm (he : IsComplexChart e) {z : Fin d → ℂ} (hz : z ∈ e.target) :
    ContMDiffAt 𝓘(ℝ, Fin d → ℂ) (𝓡 (2 * d)) ∞ e.symm z :=
  contMDiffAt_iff.2 ⟨e.continuousAt_symm hz, (he.hasFDerivAt_symm hz).1.contDiffWithinAt⟩

/-- The derivative of the inverse of a complex chart. -/
theorem mfderiv_symm (he : IsComplexChart e) {z : Fin d → ℂ} (hz : z ∈ e.target) (v : Fin d → ℂ) :
    mfderiv 𝓘(ℝ, Fin d → ℂ) (𝓡 (2 * d)) e.symm z v =
      realCoordinates d (fderiv ℂ (complexChartAt d (e.symm z) ∘ e.symm) z v) := by
  rw [((he.contMDiffAt_symm hz).mdifferentiableAt (by simp)).mfderiv,
    ModelWithCorners.range_eq_univ, fderivWithin_univ]
  exact congrArg (fun L : (Fin d → ℂ) →L[ℝ] _ => L v) (he.hasFDerivAt_symm hz).2.fderiv

/-- The derivative of the inverse of a complex chart is complex linear. -/
theorem mfderiv_symm_smul (he : IsComplexChart e) {z : Fin d → ℂ} (hz : z ∈ e.target)
    (v : Fin d → ℂ) : mfderiv 𝓘(ℝ, Fin d → ℂ) (𝓡 (2 * d)) e.symm z (Complex.I • v) =
      complexStructure d (mfderiv 𝓘(ℝ, Fin d → ℂ) (𝓡 (2 * d)) e.symm z v) := by
  refine (he.mfderiv_symm hz _).trans ?_
  rw [he.mfderiv_symm hz, map_smul, complexStructure_apply,
    ContinuousLinearEquiv.symm_apply_apply]

/-- A complex chart in the coordinates of the chart at a point. -/
theorem hasFDerivAt_coe (he : IsComplexChart e) {x : M} (hx : x ∈ e.source) :
    ContDiffAt ℝ ∞ (e ∘ (extChartAt (𝓡 (2 * d)) x).symm) (extChartAt (𝓡 (2 * d)) x x) ∧
      HasFDerivAt (e ∘ (extChartAt (𝓡 (2 * d)) x).symm)
        (((fderiv ℂ (e ∘ (complexChartAt d x).symm) (complexChartAt d x x)).restrictScalars ℝ).comp
          ((realCoordinates d).symm : _ →L[ℝ] Fin d → ℂ)) (extChartAt (𝓡 (2 * d)) x x) := by
  have h0 : e ∘ (extChartAt (𝓡 (2 * d)) x).symm =
      (e ∘ (complexChartAt d x).symm) ∘ (realCoordinates d).symm :=
    funext fun w => congrArg (fun w => e ((extChartAt (𝓡 (2 * d)) x).symm w))
      ((realCoordinates d).apply_symm_apply w).symm
  have hO := (complexChartAt d x).isOpen_inter_preimage_symm e.open_source
  have hxO : complexChartAt d x x ∈
      (complexChartAt d x).target ∩ (complexChartAt d x).symm ⁻¹' e.source :=
    ⟨(complexChartAt d x).map_source (mem_complexChartAt_source x), by
      rwa [mem_preimage, (complexChartAt d x).left_inv (mem_complexChartAt_source x)]⟩
  have h1 := he.differentiableOn_coe x
  have h2 : ContDiffAt ℝ ∞ (e ∘ (complexChartAt d x).symm)
      ((realCoordinates d).symm (extChartAt (𝓡 (2 * d)) x x)) :=
    ((StableMappingClass.Moduli.contDiffOn_of_differentiableOn hO h1).contDiffAt
      (hO.mem_nhds hxO)).restrict_scalars ℝ
  have h3 : HasFDerivAt (e ∘ (complexChartAt d x).symm)
      ((fderiv ℂ (e ∘ (complexChartAt d x).symm) (complexChartAt d x x)).restrictScalars ℝ)
      ((realCoordinates d).symm (extChartAt (𝓡 (2 * d)) x x)) :=
    (h1.differentiableAt (hO.mem_nhds hxO)).hasFDerivAt.restrictScalars ℝ
  rw [h0]
  exact ⟨h2.comp _ (realCoordinates d).symm.contDiff.contDiffAt,
    h3.comp _ (realCoordinates d).symm.hasFDerivAt⟩

/-- A complex chart is smooth. -/
theorem contMDiffAt_coe (he : IsComplexChart e) {x : M} (hx : x ∈ e.source) :
    ContMDiffAt (𝓡 (2 * d)) 𝓘(ℝ, Fin d → ℂ) ∞ e x :=
  contMDiffAt_iff.2 ⟨e.continuousAt hx, (he.hasFDerivAt_coe hx).1.contDiffWithinAt⟩

/-- The derivative of a complex chart is complex linear. -/
theorem mfderiv_coe_complexStructure (he : IsComplexChart e) {x : M} (hx : x ∈ e.source)
    (v : EuclideanSpace ℝ (Fin (2 * d))) :
    mfderiv (𝓡 (2 * d)) 𝓘(ℝ, Fin d → ℂ) e x (complexStructure d v) =
      Complex.I • show Fin d → ℂ from mfderiv (𝓡 (2 * d)) 𝓘(ℝ, Fin d → ℂ) e x v := by
  have h1 (v : EuclideanSpace ℝ (Fin (2 * d))) : mfderiv (𝓡 (2 * d)) 𝓘(ℝ, Fin d → ℂ) e x v =
      fderiv ℂ (e ∘ (complexChartAt d x).symm) (complexChartAt d x x)
        ((realCoordinates d).symm v) := by
    rw [((he.contMDiffAt_coe hx).mdifferentiableAt (by simp)).mfderiv,
      ModelWithCorners.range_eq_univ, fderivWithin_univ]
    exact congrArg (fun L : _ →L[ℝ] Fin d → ℂ => L v) (he.hasFDerivAt_coe hx).2.fderiv
  rw [h1, complexStructure_apply, ContinuousLinearEquiv.symm_apply_apply, map_smul]
  exact congrArg (Complex.I • ·) (h1 v).symm

end IsComplexChart

/-! ### Holomorphic maps -/

/-- A real differentiable map whose derivative commutes with `i` is complex differentiable. -/
theorem differentiableAt_of_fderiv_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {φ : E → F} {z : E} (h : DifferentiableAt ℝ φ z)
    (hI : ∀ v, fderiv ℝ φ z (Complex.I • v) = Complex.I • fderiv ℝ φ z v) :
    DifferentiableAt ℂ φ z := by
  let L : E →L[ℂ] F :=
    { toFun := fderiv ℝ φ z
      map_add' := map_add _
      map_smul' c v := by
        conv_lhs => rw [← Complex.re_add_im c, add_smul, mul_smul, Complex.coe_smul,
          Complex.coe_smul, map_add, map_smul, map_smul, hI]
        conv_rhs => rw [RingHom.id_apply, ← Complex.re_add_im c, add_smul, mul_smul,
          Complex.coe_smul, Complex.coe_smul]
      cont := (fderiv ℝ φ z).continuous }
  exact (hasFDerivAt_of_restrictScalars ℝ (f' := L) h.hasFDerivAt rfl).differentiableAt

variable {d' : ℕ} {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * d'))) N]

variable (d d') in
/-- A **holomorphic map** of complex manifolds of dimensions `d` and `d'`: a smooth map with complex
linear derivatives. -/
structure IsHolomorphicMap (g : M → N) : Prop where
  contMDiff : ContMDiff (𝓡 (2 * d)) (𝓡 (2 * d')) ∞ g
  mfderiv_complexStructure : ∀ (x : M) (v : EuclideanSpace ℝ (Fin (2 * d))),
    mfderiv (𝓡 (2 * d)) (𝓡 (2 * d')) g x (complexStructure d v) =
      complexStructure d' (mfderiv (𝓡 (2 * d)) (𝓡 (2 * d')) g x v)

section

variable {g : M → N} {f : OpenPartialHomeomorph N (Fin d' → ℂ)} {z : Fin d → ℂ}
  (hg : IsHolomorphicMap d d' g) (he : IsComplexChart e) (hf : IsComplexChart f) (hz : z ∈ e.target)
  (hz' : g (e.symm z) ∈ f.source)

include hg he hf hz hz'

/-- A holomorphic map in complex charts is smooth. -/
theorem IsHolomorphicMap.contMDiffAt :
    ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d' → ℂ) ∞ (f ∘ g ∘ e.symm) z :=
  (hf.contMDiffAt_coe hz').comp z ((hg.contMDiff _).comp z (he.contMDiffAt_symm hz))

/-- A holomorphic map in complex charts is holomorphic. -/
theorem IsHolomorphicMap.differentiableAt : DifferentiableAt ℂ (f ∘ g ∘ e.symm) z := by
  refine differentiableAt_of_fderiv_smul
    ((hg.contMDiffAt he hf hz hz').contDiffAt.differentiableAt (by simp)) fun v => ?_
  have h1 := (he.contMDiffAt_symm hz).mdifferentiableAt (by simp)
  have h2 := (hg.contMDiff (e.symm z)).mdifferentiableAt (by simp)
  have h3 := (hf.contMDiffAt_coe hz').mdifferentiableAt (by simp)
  have h4 (v : Fin d → ℂ) : fderiv ℝ (f ∘ g ∘ e.symm) z v =
      mfderiv (𝓡 (2 * d')) 𝓘(ℝ, Fin d' → ℂ) f (g (e.symm z)) (mfderiv (𝓡 (2 * d)) (𝓡 (2 * d')) g
        (e.symm z) (mfderiv 𝓘(ℝ, Fin d → ℂ) (𝓡 (2 * d)) e.symm z v)) := by
    rw [← mfderiv_eq_fderiv, mfderiv_comp z h3 (h2.comp z h1), mfderiv_comp z h2 h1]
    rfl
  refine (h4 _).trans (Eq.trans ?_ (congrArg (Complex.I • ·) (h4 v).symm))
  exact (congrArg _ ((congrArg _ (he.mfderiv_symm_smul hz v)).trans
    (hg.mfderiv_complexStructure _ _))).trans (hf.mfderiv_coe_complexStructure hz' _)

end

/-! ### Forms in charts -/

/-- The form `η` **in the chart** `e`. -/
def inChart (e : OpenPartialHomeomorph M (Fin d → ℂ)) {k : ℕ}
    (η : (x : M) → TangentSpace (𝓡 (2 * d)) x [⋀^Fin k]→L[ℝ] ℂ) :
    (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ :=
  Manifold.pullback 𝓘(ℝ, Fin d → ℂ) (𝓡 (2 * d)) e.symm η

/-- The pull-back of a form in charts. -/
theorem IsHolomorphicMap.inChart_pullback {g : M → N} {f : OpenPartialHomeomorph N (Fin d' → ℂ)}
    {z : Fin d → ℂ} (hg : IsHolomorphicMap d d' g) (he : IsComplexChart e) (hf : IsComplexChart f)
    (hz : z ∈ e.target) (hz' : g (e.symm z) ∈ f.source) {k : ℕ}
    (η : (x : N) → TangentSpace (𝓡 (2 * d')) x [⋀^Fin k]→L[ℝ] ℂ) :
    inChart e (Manifold.pullback (𝓡 (2 * d)) (𝓡 (2 * d')) g η) z =
      (inChart f η ((f ∘ g ∘ e.symm) z)).compContinuousLinearMap
        (fderiv ℝ (f ∘ g ∘ e.symm) z) := by
  have h1 := (he.contMDiffAt_symm hz).mdifferentiableAt (by simp)
  have h2 := (hg.contMDiff (e.symm z)).mdifferentiableAt (by simp)
  refine (Manifold.pullback_pullback_apply h1 h2 η).trans ?_
  have h3 : g ∘ e.symm =ᶠ[𝓝 z] f.symm ∘ f ∘ g ∘ e.symm := by
    filter_upwards [(h2.comp z h1).continuousAt.preimage_mem_nhds (f.open_source.mem_nhds hz')]
      with w hw
    exact (f.left_inv hw).symm
  refine (Manifold.pullback_congr h3 η).trans ?_
  rw [← mfderiv_eq_fderiv]
  exact (Manifold.pullback_pullback_apply
    ((hg.contMDiffAt he hf hz hz').mdifferentiableAt (by simp))
    ((hf.contMDiffAt_symm (f.map_source hz')).mdifferentiableAt (by simp)) η).symm

/-- The exterior derivative in a chart. -/
theorem IsComplexChart.extDeriv_inChart [IsManifold (𝓡 (2 * d)) ∞ M] (he : IsComplexChart e)
    {z : Fin d → ℂ} (hz : z ∈ e.target) {k : ℕ}
    {η : (x : M) → TangentSpace (𝓡 (2 * d)) x [⋀^Fin k]→L[ℝ] ℂ}
    (hη : IsSmoothFormAt (𝓡 (2 * d)) η (e.symm z)) :
    _root_.extDeriv (inChart e η) z = inChart e (Manifold.extDeriv (𝓡 (2 * d)) η) z := by
  rw [← Manifold.extDeriv_self]
  exact Manifold.extDeriv_pullback_apply_of_contMDiffAt (he.contMDiffAt_symm hz)
    (hη.differentiableWithinAt (by simp))

/-- A form on an open set of `ℂ^d`, as a smooth form on the domain of the chart `e`. -/
def ofChart (e : OpenPartialHomeomorph M (Fin d → ℂ)) {k : ℕ}
    (f : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    (x : M) → TangentSpace (𝓡 (2 * d)) x [⋀^Fin k]→L[ℝ] ℂ :=
  Manifold.pullback (𝓡 (2 * d)) 𝓘(ℝ, Fin d → ℂ) e f

/-- The chart gives the form back. -/
theorem IsComplexChart.inChart_ofChart (he : IsComplexChart e) {z : Fin d → ℂ} (hz : z ∈ e.target)
    {k : ℕ} (f : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) : inChart e (ofChart e f) z = f z := by
  refine (Manifold.pullback_pullback_apply ((he.contMDiffAt_symm hz).mdifferentiableAt (by simp))
    ((he.contMDiffAt_coe (e.map_target hz)).mdifferentiableAt (by simp)) f).trans ?_
  refine (Manifold.pullback_congr (g := id) (eventually_of_mem (e.open_target.mem_nhds hz)
    fun w hw => e.right_inv hw) f).trans ?_
  ext v
  exact congrArg (fun L : (Fin d → ℂ) →L[ℝ] Fin d → ℂ => f z fun i => L (v i))
    (mfderiv_id (I := 𝓘(ℝ, Fin d → ℂ)) (x := z))

/-- A form on the domain of the chart is given by the form in the chart. -/
theorem IsComplexChart.ofChart_inChart (he : IsComplexChart e) {x : M} (hx : x ∈ e.source) {k : ℕ}
    (η : (x : M) → TangentSpace (𝓡 (2 * d)) x [⋀^Fin k]→L[ℝ] ℂ) :
    ofChart e (inChart e η) x = η x := by
  refine (Manifold.pullback_pullback_apply ((he.contMDiffAt_coe hx).mdifferentiableAt (by simp))
    ((he.contMDiffAt_symm (e.map_source hx)).mdifferentiableAt (by simp)) η).trans ?_
  refine (Manifold.pullback_congr (g := id) (eventually_of_mem (e.open_source.mem_nhds hx)
    fun w hw => e.left_inv hw) η).trans ?_
  ext v
  rw [Manifold.pullback_apply, mfderiv_id]
  rfl

variable [IsManifold (𝓡 (2 * d)) ∞ M]

/-- The form of a smooth form on an open set of `ℂ^d` is smooth. -/
theorem IsComplexChart.isSmoothFormAt_ofChart (he : IsComplexChart e) {x : M} (hx : x ∈ e.source)
    {k : ℕ} {f : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ} (hf : ContDiffAt ℝ ∞ f (e x)) :
    IsSmoothFormAt (𝓡 (2 * d)) (ofChart e f) x := by
  refine Manifold.contDiffWithinAt_formInChart_pullback
    (eventually_of_mem (e.open_source.mem_nhds hx) fun y hy => he.contMDiffAt_coe hy) ?_
  exact ContDiffWithinAt.congr_of_eventuallyEq hf.contDiffWithinAt (Eventually.of_forall fun w =>
    congrFun (Manifold.formInChart_modelSpace 𝓘(ℝ, Fin d → ℂ) (e x) f) w)
      (congrFun (Manifold.formInChart_modelSpace 𝓘(ℝ, Fin d → ℂ) (e x) f) _)

/-- A smooth form is smooth in a chart. -/
theorem IsComplexChart.contDiffAt_inChart (he : IsComplexChart e) {z : Fin d → ℂ}
    (hz : z ∈ e.target) {k : ℕ} {η : (x : M) → TangentSpace (𝓡 (2 * d)) x [⋀^Fin k]→L[ℝ] ℂ}
    (hη : IsSmoothFormAt (𝓡 (2 * d)) η (e.symm z)) : ContDiffAt ℝ ∞ (inChart e η) z := by
  have h := Manifold.contDiffWithinAt_formInChart_pullback (I := 𝓘(ℝ, Fin d → ℂ))
    (eventually_of_mem (e.open_target.mem_nhds hz) fun w hw => he.contMDiffAt_symm hw) hη
  rw [Manifold.formInChart_modelSpace, ModelWithCorners.range_eq_univ] at h
  exact contDiffWithinAt_univ.1 h

end FurtherNotions.DeligneWeight
