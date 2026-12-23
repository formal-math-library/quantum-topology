/-
The complex valued forms on an open part of a manifold.
-/
import Canon.Lemmas.Manifold.DifferentialForm.LocalSmooth
import Canon.Lemmas.Manifold.DifferentialForm.PullbackAt
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Forms on an open part of a manifold

Let `U` be an open part of a manifold `M`.  The smooth complex valued forms on `U` are extended by
zero to `M`, so that conditions on their behaviour near a point of `M` are conditions on their
values on `M`.

## Main definitions

* `FurtherNotions.DeligneWeight.openForms I U`: the forms of all degrees.
* `FurtherNotions.DeligneWeight.openForms.deriv`: the exterior derivative.
* `FurtherNotions.DeligneWeight.openForms.pullback`: the pull-back along a smooth map.

## Main results

* `FurtherNotions.DeligneWeight.openForms.deriv_pullback`: the exterior derivative commutes with
  pull-backs.
* `FurtherNotions.DeligneWeight.openForms.exists_eq`: a form that is smooth on `U` near a point agrees
  near this point with a form on `U`.
-/

open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.DeligneWeight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The form `η` is **smooth at the point** `x`. -/
def IsSmoothFormAt {k : ℕ} (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ) (x : M) : Prop :=
  ContDiffWithinAt ℝ ∞ (Manifold.formInChartB I x η) (range I) (extChartAt I x x)

namespace IsSmoothFormAt

variable {I} {k : ℕ} {η η' : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ} {x : M}

theorem zero : IsSmoothFormAt I (0 : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ) x := by
  rw [IsSmoothFormAt, Manifold.formInChart_zero]
  exact contDiffWithinAt_const

theorem add (h : IsSmoothFormAt I η x) (h' : IsSmoothFormAt I η' x) :
    IsSmoothFormAt I (η + η') x := by
  rw [IsSmoothFormAt, Manifold.formInChart_add]
  exact ContDiffWithinAt.add h h'

theorem smul (c : ℂ) (h : IsSmoothFormAt I η x) : IsSmoothFormAt I (c • η) x :=
  ContDiffWithinAt.const_smul c h

/-- Smoothness at a point depends only on the values near the point. -/
theorem congr (h : IsSmoothFormAt I η x) (h' : ∀ᶠ y in 𝓝 x, η y = η' y) :
    IsSmoothFormAt I η' x := by
  have h1 := Manifold.formInChart_eventuallyEq_of_eventuallyEq x (mem_extChartAt_target (I := I) x)
    (by rwa [extChartAt_to_inv])
  exact ContDiffWithinAt.congr_of_eventuallyEq h h1.symm
    (h1.symm.self_of_nhdsWithin (mem_range_self _))

/-- The exterior derivative at a point is additive. -/
theorem extDeriv_add (h : IsSmoothFormAt I η x) (h' : IsSmoothFormAt I η' x) :
    Manifold.extDeriv I (η + η') x = Manifold.extDeriv I η x + Manifold.extDeriv I η' x :=
  Manifold.extDeriv_add_apply (h.differentiableWithinAt (by simp))
    (h'.differentiableWithinAt (by simp))

/-- A real linear map of the values takes smooth forms to smooth forms. -/
theorem comp (L : ℂ →L[ℝ] ℂ) (h : IsSmoothFormAt I η x) :
    IsSmoothFormAt I (fun y => L.compContinuousAlternatingMap (η y)) x :=
  (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E ℂ ℂ (Fin k)
    L).contDiff.contDiffAt.comp_contDiffWithinAt _ h

/-- The exterior derivative commutes with real linear maps of the values. -/
theorem extDeriv_comp (L : ℂ →L[ℝ] ℂ) (h : IsSmoothFormAt I η x) :
    Manifold.extDeriv I (fun y => L.compContinuousAlternatingMap (η y)) x =
      L.compContinuousAlternatingMap (Manifold.extDeriv I η x) := by
  have h1 := (h.differentiableWithinAt (by simp)).hasFDerivWithinAt
  have h2 := ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E ℂ ℂ (Fin k)
    L).hasFDerivAt.comp_hasFDerivWithinAt _ h1).fderivWithin (I.uniqueDiffOn _ (mem_range_self _))
  change ContinuousAlternatingMap.alternatizeUncurryFin (fderivWithin ℝ
    (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E ℂ ℂ (Fin k) L ∘
      Manifold.formInChartB I x η) (range I) (extChartAt I x x)) = _
  rw [h2]
  ext v
  change _ = L (ContinuousAlternatingMap.alternatizeUncurryFin (fderivWithin ℝ
    (Manifold.formInChartB I x η) (range I) (extChartAt I x x)) v)
  simp only [ContinuousAlternatingMap.alternatizeUncurryFin_apply, map_sum, map_zsmul]
  rfl

/-- The product of a smooth function and a smooth form. -/
theorem fun_smul {f : M → ℝ} (hf : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f x) (h : IsSmoothFormAt I η x) :
    IsSmoothFormAt I (fun y => f y • η y) x :=
  (contMDiffAt_iff.1 hf).2.smul h

end IsSmoothFormAt

/-- The **complex valued forms on the open part `U`** of the manifold `M`, of all degrees, extended
by zero to `M`. -/
def openForms (U : Opens M) : Submodule ℂ (∀ k : ℕ, (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ)
    where
  carrier := {α | ∀ k x, (x ∈ U → IsSmoothFormAt I (α k) x) ∧ (x ∉ U → α k x = 0)}
  zero_mem' _ _ := ⟨fun _ => .zero, fun _ => rfl⟩
  add_mem' h h' k x := ⟨fun hx => ((h k x).1 hx).add ((h' k x).1 hx), fun hx =>
    (congrArg₂ (· + ·) ((h k x).2 hx) ((h' k x).2 hx)).trans (add_zero _)⟩
  smul_mem' c _ h k x := ⟨fun hx => ((h k x).1 hx).smul c, fun hx =>
    (congrArg (c • ·) ((h k x).2 hx)).trans (smul_zero c)⟩

namespace openForms

variable {I} {U : Opens M} {k : ℕ} {x : M}

open Classical in
/-- The exterior derivative of a family of forms, set to zero off `U`. -/
def derivFun (U : Opens M) (α : ∀ k : ℕ, (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ) :
    ∀ k : ℕ, (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ
  | 0 => 0
  | k + 1 => fun x => if x ∈ U then Manifold.extDeriv I (α k) x else 0

theorem derivFun_apply {α : ∀ k : ℕ, (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ} (hx : x ∈ U) :
    derivFun U α (k + 1) x = Manifold.extDeriv I (α k) x :=
  if_pos hx

/-- The **exterior derivative** of the forms on `U`. -/
def deriv (U : Opens M) : openForms I U →ₗ[ℂ] openForms I U where
  toFun α := ⟨derivFun U α.1, fun k x => by
    cases k with
    | zero => exact ⟨fun _ => .zero, fun _ => rfl⟩
    | succ k =>
      refine ⟨fun hx => ?_, fun hx => if_neg hx⟩
      refine IsSmoothFormAt.congr (Manifold.contDiffWithinAt_formInChart_extDeriv U.2
        (fun y hy => (α.2 k y).1 hy) hx) ?_
      filter_upwards [U.2.mem_nhds hx] with y hy
      exact (derivFun_apply hy).symm⟩
  map_add' α β := Subtype.ext <| funext fun k => funext fun x => by
    cases k with
    | zero => exact (add_zero _).symm
    | succ k =>
      by_cases hx : x ∈ U
      · refine (derivFun_apply hx).trans ?_
        exact (((α.2 k x).1 hx).extDeriv_add ((β.2 k x).1 hx)).trans
          (congrArg₂ (· + ·) (derivFun_apply hx).symm (derivFun_apply hx).symm)
      · exact (if_neg hx).trans
          ((add_zero _).symm.trans (congrArg₂ (· + ·) (if_neg hx).symm (if_neg hx).symm))
  map_smul' c α := Subtype.ext <| funext fun k => funext fun x => by
    cases k with
    | zero => exact (smul_zero c).symm
    | succ k =>
      by_cases hx : x ∈ U
      · refine (derivFun_apply hx).trans ?_
        exact (((α.2 k x).1 hx).extDeriv_comp (ContinuousLinearMap.mul ℝ ℂ c)).trans
          (congrArg (c • ·) (derivFun_apply hx).symm)
      · exact (if_neg hx).trans ((smul_zero c).symm.trans (congrArg (c • ·) (if_neg hx).symm))

theorem deriv_apply (α : openForms I U) (hx : x ∈ U) :
    (deriv U α).1 (k + 1) x = Manifold.extDeriv I (α.1 k) x :=
  derivFun_apply hx

/-- The derivative of a family of forms vanishes in the degree after one in which the family
vanishes. -/
theorem deriv_apply_eq_zero {α : openForms I U} (h : α.1 k = 0) : (deriv U α).1 (k + 1) = 0 := by
  funext x
  by_cases hx : x ∈ U
  · refine (deriv_apply α hx).trans ?_
    rw [h]
    exact (IsSmoothFormAt.zero (I := I) (k := k) (x := x)).extDeriv_comp (0 : ℂ →L[ℝ] ℂ)
  · exact ((deriv U α).2 _ x).2 hx

/-- The derivative of a derivative vanishes. -/
theorem deriv_deriv (α : openForms I U) : deriv U (deriv U α) = 0 := by
  refine Subtype.ext <| funext fun k => ?_
  rcases k with _ | _ | k
  · rfl
  · exact deriv_apply_eq_zero (α := deriv U α) rfl
  · funext x
    by_cases hx : x ∈ U
    · refine (deriv_apply _ hx).trans ((Manifold.extDeriv_congr_of_eventuallyEq ?_).trans
        (Manifold.extDeriv_extDeriv_apply U.2 (fun y hy => (α.2 k y).1 hy) hx))
      filter_upwards [U.2.mem_nhds hx] with y hy
      exact deriv_apply α hy
    · exact ((deriv U (deriv U α)).2 _ x).2 hx

variable (I U) in
/-- The forms of degree `n`. -/
def ofDegree (n : ℤ) : Submodule ℂ (openForms I U) where
  carrier := {α | ∀ k : ℕ, (k : ℤ) ≠ n → α.1 k = 0}
  zero_mem' _ _ := rfl
  add_mem' h h' k hk := (congrArg₂ (· + ·) (h k hk) (h' k hk)).trans (add_zero _)
  smul_mem' c _ h k hk := (congrArg (c • ·) (h k hk)).trans (smul_zero c)

theorem deriv_mem_ofDegree {n : ℤ} {α : openForms I U} (h : α ∈ ofDegree I U n) :
    deriv U α ∈ ofDegree I U (n + 1) := fun k hk => by
  cases k with
  | zero => rfl
  | succ k => exact deriv_apply_eq_zero (h k fun h => hk (by rw [← h]; push_cast; rfl))

/-! ### Pull-backs -/

section Pullback

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {V : Opens N} {g : M → N}

/-- The **pull-back of forms** along a smooth map that takes exactly the points of `U` to `V`. -/
def pullback (hg : ContMDiff I I' ∞ g) (h : ∀ x, g x ∈ V ↔ x ∈ U) :
    openForms I' V →ₗ[ℂ] openForms I U where
  toFun α := ⟨fun k => Manifold.pullback I I' g (α.1 k), fun k x =>
    ⟨fun hx => Manifold.contDiffWithinAt_formInChart_pullback (Eventually.of_forall hg)
      ((α.2 k (g x)).1 ((h x).2 hx)), fun hx => by
        show (α.1 k (g x)).compContinuousLinearMap _ = 0
        rw [(α.2 k (g x)).2 (mt (h x).1 hx)]
        rfl⟩⟩
  map_add' α β := rfl
  map_smul' c α := rfl

theorem pullback_apply (hg : ContMDiff I I' ∞ g) (h : ∀ x, g x ∈ V ↔ x ∈ U) (α : openForms I' V)
    (k : ℕ) : (pullback hg h α).1 k = Manifold.pullback I I' g (α.1 k) := rfl

theorem pullback_apply_eq_zero (hg : ContMDiff I I' ∞ g) (h : ∀ x, g x ∈ V ↔ x ∈ U)
    {α : openForms I' V} (hα : α.1 k = 0) : (pullback hg h α).1 k = 0 := by
  rw [pullback_apply, hα, Manifold.pullback_zero]

/-- **The exterior derivative commutes with pull-backs.** -/
theorem deriv_pullback (hg : ContMDiff I I' ∞ g) (h : ∀ x, g x ∈ V ↔ x ∈ U) (α : openForms I' V) :
    deriv U (pullback hg h α) = pullback hg h (deriv V α) := by
  refine Subtype.ext <| funext fun k => funext fun x => ?_
  by_cases hx : x ∈ U
  · cases k with
    | zero => rfl
    | succ k =>
      refine (deriv_apply _ hx).trans ?_
      refine (Manifold.extDeriv_pullback_apply_of_contMDiffAt (hg x)
        (((α.2 k _).1 ((h x).2 hx)).differentiableWithinAt (by simp))).trans ?_
      show _ = ((deriv V α).1 (k + 1) (g x)).compContinuousLinearMap _
      rw [deriv_apply α ((h x).2 hx)]
      rfl
  · exact ((deriv U _).2 k x).2 hx |>.trans (((pullback hg h _).2 k x).2 hx).symm

end Pullback

/-! ### Extensions -/

open Classical in
/-- **Extension of forms.**  A family of forms that is smooth at the points of `U` near `y` agrees
near `y` with a family of forms on `U`, on a neighbourhood that does not depend on the forms. -/
theorem exists_eq [FiniteDimensional ℝ E] [T2Space M] (U : Opens M) {y : M} {N : Set M}
    (hN : N ∈ 𝓝 y) : ∃ N' ∈ 𝓝 y, N' ⊆ N ∧
      ∀ α : ∀ k : ℕ, (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ,
        (∀ k, ∀ x ∈ N, x ∈ U → IsSmoothFormAt I (α k) x) →
          ∃ β : openForms I U, (∀ k, ∀ x ∈ N', x ∈ U → β.1 k x = α k x) ∧
            ∀ k, α k = 0 → β.1 k = 0 := by
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) y).mem_iff.1 hN
  refine ⟨{x | f x = 1} ∩ N, Filter.inter_mem f.eventuallyEq_one hN, inter_subset_right,
    fun α hα => ⟨⟨fun k x => if x ∈ U then f x • α k x else 0, fun k x => ⟨fun hx => ?_,
      fun hx => if_neg hx⟩⟩,
      fun k x hx hxU => ?_, fun k hk => ?_⟩⟩
  · have h : IsSmoothFormAt I (fun x => f x • α k x) x := by
      by_cases hxf : x ∈ tsupport f
      · exact (hα k x (hf hxf) hx).fun_smul f.contMDiff.contMDiffAt
      · refine IsSmoothFormAt.zero.congr ?_
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hxf] with z hz
        rw [hz]
        exact (zero_smul ℝ (α k z)).symm
    refine h.congr ?_
    filter_upwards [U.2.mem_nhds hx] with z hz
    exact (if_pos hz).symm
  · refine (if_pos hxU).trans ?_
    rw [show f x = 1 from hx.1]
    exact one_smul ℝ (α k x)
  · funext x
    by_cases hx : x ∈ U
    · refine (if_pos hx).trans ?_
      rw [hk]
      exact smul_zero (f x)
    · exact if_neg hx

end openForms

end FurtherNotions.DeligneWeight
