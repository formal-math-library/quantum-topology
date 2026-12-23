/-
Complex-valued differential forms on the complement of a closed set.
-/
import Canon.Lemmas.Manifold.DifferentialForm.LocalSmooth
import Canon.Lemmas.Manifold.DifferentialForm.PullbackComp
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Forms on the complement of a closed set

For a closed subset `D` of a manifold `M`, the smooth forms on the complement of `D` with complex
values are taken as functions on all of `M` that vanish on `D`.  They form a complex; they can be
multiplied by smooth functions, conjugated, and pulled back along the smooth maps of pairs.

## Main definitions

* `ComparisonTheorems.DeligneWeights.IsSmoothFormAt I η x`: the form `η` is smooth at the point `x`.
* `ComparisonTheorems.DeligneWeights.openForms I D q`: the forms of degree `q` on the complement of `D`.
* `ComparisonTheorems.DeligneWeights.openDeriv`: the exterior derivative.
* `ComparisonTheorems.DeligneWeights.openPullback`: the pull-back along a smooth map.
* `ComparisonTheorems.DeligneWeights.openConj`: the conjugation.
-/

open Set Filter Manifold
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace ComparisonTheorems.DeligneWeights

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] {q : ℕ}

/-! ### Forms that are smooth at a point -/

variable (I) in
/-- A form is **smooth at a point** when it is so in the chart at this point. -/
def IsSmoothFormAt (η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] V) (x : M) : Prop :=
  ContDiffWithinAt ℝ ∞ (formInChartB I x η) (range I) (extChartAt I x x)

variable {η θ : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] V} {x : M}

/-- A form that is smooth at a point is differentiable there. -/
theorem IsSmoothFormAt.differentiableWithinAt (h : IsSmoothFormAt I η x) :
    DifferentiableWithinAt ℝ (formInChartB I x η) (range I) (extChartAt I x x) :=
  ContDiffWithinAt.differentiableWithinAt h (by simp)

/-- The zero form is smooth. -/
theorem isSmoothFormAt_zero :
    IsSmoothFormAt I (0 : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] V) x := by
  rw [IsSmoothFormAt, formInChart_zero]
  exact contDiffWithinAt_const

/-- The sum of two forms is smooth where both are. -/
theorem IsSmoothFormAt.add (h : IsSmoothFormAt I η x) (h' : IsSmoothFormAt I θ x) :
    IsSmoothFormAt I (η + θ) x := by
  rw [IsSmoothFormAt, formInChart_add]
  exact ContDiffWithinAt.add h h'

/-- Whether a form is smooth at a point depends only on the form near the point. -/
theorem IsSmoothFormAt.congr (h : IsSmoothFormAt I η x) (he : ∀ᶠ y in 𝓝 x, θ y = η y) :
    IsSmoothFormAt I θ x := by
  have he' : formInChartB I x θ =ᶠ[𝓝[range I] (extChartAt I x x)] formInChartB I x η :=
    formInChart_eventuallyEq_of_eventuallyEq x (mem_extChartAt_target x)
      (by rwa [extChartAt_to_inv])
  exact ContDiffWithinAt.congr_of_eventuallyEq h he'
    (he'.self_of_nhdsWithin (mem_range_self _))

/-- The form read in a chart after a linear map of the values. -/
theorem formInChart_comp (L : V →L[ℝ] V') (η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] V)
    (x : M) : formInChartB I x (fun y => L.compContinuousAlternatingMap (η y)) =
      fun z => ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E V V' (Fin q) L
        (formInChartB I x η z) := by
  funext z
  ext v
  rfl

/-- A linear map of the values keeps the forms that are smooth at a point. -/
theorem IsSmoothFormAt.comp (L : V →L[ℝ] V') (h : IsSmoothFormAt I η x) :
    IsSmoothFormAt I (fun y => L.compContinuousAlternatingMap (η y)) x := by
  rw [IsSmoothFormAt, formInChart_comp]
  exact (ContinuousLinearMap.contDiff _).comp_contDiffWithinAt h

/-- The exterior derivative commutes with linear maps of the values, at a point where the form is
smooth. -/
theorem IsSmoothFormAt.extDeriv_comp (L : V →L[ℝ] V') (h : IsSmoothFormAt I η x) :
    extDeriv I (fun y => L.compContinuousAlternatingMap (η y)) x =
      L.compContinuousAlternatingMap (extDeriv I η x) := by
  have hs : UniqueDiffWithinAt ℝ (range I) (extChartAt I x x) :=
    I.uniqueDiffOn _ (mem_range_self _)
  have h2 := ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E V V' (Fin q)
    L).hasFDerivAt.comp_hasFDerivWithinAt _
      h.differentiableWithinAt.hasFDerivWithinAt).fderivWithin hs
  change extDerivWithin (formInChartB I x (fun y => L.compContinuousAlternatingMap (η y)))
      (range I) (extChartAt I x x) =
    L.compContinuousAlternatingMap (extDerivWithin (formInChartB I x η) (range I)
      (extChartAt I x x))
  rw [formInChart_comp]
  ext v
  simp only [extDerivWithin, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply, map_sum, map_zsmul]
  exact Finset.sum_congr rfl fun i _ => congrArg _
    (congrArg (fun T : E →L[ℝ] E [⋀^Fin q]→L[ℝ] V' => T (v i) (Fin.removeNth i v)) h2)

/-- The product of a form with a function is smooth where both are. -/
theorem IsSmoothFormAt.smul {f : M → ℝ} (hf : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f x)
    (h : IsSmoothFormAt I η x) : IsSmoothFormAt I (fun y => f y • η y) x := by
  have h1 : ContDiffWithinAt ℝ ∞ (f ∘ (extChartAt I x).symm) (range I) (extChartAt I x x) := by
    have := (contMDiffAt_iff.1 hf).2
    simpa [chartAt_self_eq, Function.comp_def] using this
  exact h1.smul h

/-- The exterior derivative of a form that is smooth on an open set is smooth there. -/
theorem isSmoothFormAt_extDeriv {U : Set M} (hU : IsOpen U) (h : ∀ y ∈ U, IsSmoothFormAt I η y)
    (hx : x ∈ U) : IsSmoothFormAt I (extDeriv I η) x :=
  contDiffWithinAt_formInChart_extDeriv hU h hx

/-- The pull-back of a form that is smooth at the image of a point is smooth at the point. -/
theorem IsSmoothFormAt.pullback {f : M → N} (hf : ContMDiff I I' ∞ f)
    {η : (y : N) → TangentSpace I' y [⋀^Fin q]→L[ℝ] V} (h : IsSmoothFormAt I' η (f x)) :
    IsSmoothFormAt I (pullback I I' f η) x :=
  contDiffWithinAt_formInChart_pullback (Eventually.of_forall fun y => hf y) h

/-! ### Forms on the complement of a closed set -/

omit [IsManifold I ∞ M] in
/-- A complex multiple of a form, as a linear map of its values. -/
theorem smul_eq_comp (c : ℂ) (η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℂ) : c • η =
    fun y => (c • ContinuousLinearMap.id ℝ ℂ).compContinuousAlternatingMap (η y) := rfl

variable (I) in
/-- The **forms on the complement** of `D`: complex-valued forms of degree `q` that are smooth
outside `D` and zero on `D`. -/
def openForms (D : Set M) (q : ℕ) :
    Submodule ℂ ((x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℂ) where
  carrier := {w | (∀ x ∉ D, IsSmoothFormAt I w x) ∧ ∀ x ∈ D, w x = 0}
  zero_mem' := ⟨fun _ _ => isSmoothFormAt_zero, fun _ _ => rfl⟩
  add_mem' {v w} hv hw := ⟨fun x hx => (hv.1 x hx).add (hw.1 x hx), fun x hx => by
    rw [Pi.add_apply, hv.2 x hx, hw.2 x hx, add_zero]⟩
  smul_mem' c w hw := ⟨fun x hx => by
    rw [smul_eq_comp]
    exact (hw.1 x hx).comp _, fun x hx => by rw [Pi.smul_apply, hw.2 x hx, smul_zero]⟩

variable {D : Set M} {D' : Set N}

open Classical in
/-- The **exterior derivative** of the forms on the complement of a closed set. -/
def openDeriv (hD : IsClosed D) (q : ℕ) : openForms I D q →ₗ[ℂ] openForms I D (q + 1) where
  toFun w := ⟨fun x => if x ∈ D then 0 else extDeriv I w.1 x, fun x hx =>
    (isSmoothFormAt_extDeriv hD.isOpen_compl w.2.1 hx).congr
      (eventually_of_mem (hD.isOpen_compl.mem_nhds hx) fun _ hy => if_neg hy),
    fun _ hx => if_pos hx⟩
  map_add' v w := Subtype.ext <| funext fun x => by
    by_cases hx : x ∈ D
    · simp [hx]
    · simpa [hx] using extDeriv_add_apply (v.2.1 x hx).differentiableWithinAt
        (w.2.1 x hx).differentiableWithinAt
  map_smul' c w := Subtype.ext <| funext fun x => by
    change (if x ∈ D then 0 else extDeriv I (c • w.1) x) = c • if x ∈ D then 0 else extDeriv I w.1 x
    split_ifs with hx
    · exact (smul_zero c).symm
    · exact (w.2.1 x hx).extDeriv_comp (c • ContinuousLinearMap.id ℝ ℂ)

/-- The derivative outside the closed set. -/
theorem openDeriv_apply (hD : IsClosed D) (w : openForms I D q) (hx : x ∉ D) :
    (openDeriv hD q w).1 x = extDeriv I w.1 x := if_neg hx

/-- The derivative near a point outside the closed set. -/
theorem eventually_openDeriv_apply (hD : IsClosed D) (w : openForms I D q) (hx : x ∉ D) :
    ∀ᶠ y in 𝓝 x, (openDeriv hD q w).1 y = extDeriv I w.1 y :=
  eventually_of_mem (hD.isOpen_compl.mem_nhds hx) fun _ hy => openDeriv_apply hD w hy

/-- Forms on the complement are equal when they are so outside the closed set. -/
theorem openForms_ext {v w : openForms I D q} (h : ∀ x ∉ D, v.1 x = w.1 x) : v = w :=
  Subtype.ext <| funext fun x => by
    by_cases hx : x ∈ D
    · rw [v.2.2 x hx, w.2.2 x hx]
    · exact h x hx

/-- The derivative of a derivative vanishes. -/
theorem openDeriv_openDeriv (hD : IsClosed D) (w : openForms I D q) :
    openDeriv hD (q + 1) (openDeriv hD q w) = 0 :=
  openForms_ext fun x hx => by
    rw [openDeriv_apply hD _ hx,
      extDeriv_congr_of_eventuallyEq (eventually_openDeriv_apply hD w hx)]
    exact extDeriv_extDeriv_apply hD.isOpen_compl w.2.1 hx

/-- The derivative at a point depends only on the form near the point. -/
theorem openDeriv_congr (hD : IsClosed D) {v w : openForms I D q} (h : ∀ᶠ y in 𝓝 x, v.1 y = w.1 y) :
    (openDeriv hD q v).1 x = (openDeriv hD q w).1 x := by
  by_cases hx : x ∈ D
  · rw [(openDeriv hD q v).2.2 x hx, (openDeriv hD q w).2.2 x hx]
  · rw [openDeriv_apply hD v hx, openDeriv_apply hD w hx, extDeriv_congr_of_eventuallyEq h]

/-! ### Pull-back, conjugation and products with functions -/

/-- The **pull-back** of forms along a smooth map of pairs. -/
def openPullback {f : M → N} (hf : ContMDiff I I' ∞ f) (h : ∀ x, f x ∈ D' ↔ x ∈ D) (q : ℕ) :
    openForms I' D' q →ₗ[ℂ] openForms I D q where
  toFun w := ⟨pullback I I' f w.1, fun x hx => (w.2.1 (f x) ((h x).not.2 hx)).pullback hf,
    fun x hx => by
      ext v
      rw [pullback_apply, w.2.2 (f x) ((h x).2 hx)]
      rfl⟩
  map_add' _ _ := Subtype.ext (pullback_add f _ _)
  map_smul' _ _ := rfl

/-- The pull-back commutes with the exterior derivative. -/
theorem openDeriv_openPullback (hD : IsClosed D) (hD' : IsClosed D') {f : M → N}
    (hf : ContMDiff I I' ∞ f) (h : ∀ x, f x ∈ D' ↔ x ∈ D) (w : openForms I' D' q) :
    openDeriv hD q (openPullback hf h q w) = openPullback hf h (q + 1) (openDeriv hD' q w) :=
  openForms_ext fun x hx => by
    have hx' : f x ∉ D' := (h x).not.2 hx
    rw [openDeriv_apply hD _ hx]
    refine (extDeriv_pullback_apply (Eventually.of_forall fun y => hf y)
      (w.2.1 (f x) hx').differentiableWithinAt).trans ?_
    ext v
    exact congrArg (fun A : TangentSpace I' (f x) [⋀^Fin (q + 1)]→L[ℝ] ℂ => A fun i =>
      mfderiv I I' f x (v i)) (openDeriv_apply hD' w hx').symm

/-- The pull-back along a composition. -/
theorem openPullback_openPullback {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
    {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold I'' ∞ P] {D'' : Set P}
    {f : M → N} {g : N → P} (hf : ContMDiff I I' ∞ f) (hg : ContMDiff I' I'' ∞ g)
    (h : ∀ x, f x ∈ D' ↔ x ∈ D) (h' : ∀ x, g x ∈ D'' ↔ x ∈ D') (w : openForms I'' D'' q) :
    openPullback hf h q (openPullback hg h' q w) =
      openPullback (hg.comp hf) (fun x => (h' (f x)).trans (h x)) q w :=
  Subtype.ext <| funext fun x => pullback_pullback_apply (hf.mdifferentiable (by simp) x)
    (hg.mdifferentiable (by simp) (f x)) w.1

variable (I) in
/-- The **conjugation** of forms on the complement. -/
def openConj (D : Set M) (q : ℕ) : openForms I D q →+ openForms I D q :=
  AddMonoidHom.mk' (fun w =>
    ⟨fun y => (Complex.conjCLE : ℂ →L[ℝ] ℂ).compContinuousAlternatingMap (w.1 y),
      fun x hx => (w.2.1 x hx).comp _, fun x hx => by
        ext v
        exact (congrArg (fun A => Complex.conjCLE (A v)) (w.2.2 x hx)).trans
          (map_zero Complex.conjCLE)⟩) fun v w => Subtype.ext <| funext fun x => by
      ext u
      exact map_add Complex.conjCLE (v.1 x u) (w.1 x u)

/-- The conjugation is an involution. -/
theorem openConj_openConj (w : openForms I D q) : openConj I D q (openConj I D q w) = w :=
  Subtype.ext <| funext fun x => by
    ext v
    exact Complex.conj_conj (w.1 x v)

/-- The conjugation commutes with the exterior derivative. -/
theorem openDeriv_openConj (hD : IsClosed D) (w : openForms I D q) :
    openDeriv hD q (openConj I D q w) = openConj I D (q + 1) (openDeriv hD q w) :=
  openForms_ext fun x hx => by
    rw [openDeriv_apply hD _ hx]
    refine ((w.2.1 x hx).extDeriv_comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)).trans ?_
    exact congrArg (Complex.conjCLE : ℂ →L[ℝ] ℂ).compContinuousAlternatingMap
      (openDeriv_apply hD w hx).symm

/-- The product of a form on the complement with a smooth function. -/
def smulForms (D : Set M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (q : ℕ) :
    openForms I D q →ₗ[ℂ] openForms I D q where
  toFun w := ⟨fun y => f y • w.1 y, fun x hx => (w.2.1 x hx).smul (hf x), fun x hx =>
    (congrArg (f x • ·) (w.2.2 x hx)).trans (smul_zero _)⟩
  map_add' v w := Subtype.ext <| funext fun x => smul_add (f x) (v.1 x) (w.1 x)
  map_smul' c w := Subtype.ext <| funext fun x => smul_comm (f x) c (w.1 x)

open Classical in
/-- A form that is smooth near a point, outside the closed set, agrees there with a form on the
complement. -/
theorem exists_openForms_eq [FiniteDimensional ℝ E] [T2Space M] (hD : IsClosed D) {U : Set M}
    (hU : U ∈ 𝓝 x) {w : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℂ}
    (hw : ∀ y ∈ U, y ∉ D → IsSmoothFormAt I w y) :
    ∃ v : openForms I D q, ∀ᶠ y in 𝓝 x, y ∉ D → v.1 y = w y := by
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1 hU
  refine ⟨⟨fun y => if y ∈ D then 0 else f y • w y, fun y hy => ?_, fun y hy => if_pos hy⟩, ?_⟩
  · by_cases hyf : y ∈ tsupport f
    · exact ((hw y (hf hyf) hy).smul f.contMDiff.contMDiffAt).congr
        (eventually_of_mem (hD.isOpen_compl.mem_nhds hy) fun _ hz => if_neg hz)
    · refine isSmoothFormAt_zero.congr ?_
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hyf] with z hz
      rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]
      exact ite_self _
  · filter_upwards [f.eventuallyEq_one] with y hy hyD
    exact (if_neg hyD).trans (by rw [hy, Pi.one_apply, one_smul])

end ComparisonTheorems.DeligneWeights
