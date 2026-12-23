/-
Convergence of functions with all their derivatives.
-/
import Canon.Lemmas.FloerAnalysis.TR.PathFamily
import Canon.Lemmas.Manifold.SmoothFormTopology.AlongCurve
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Filter.Germ.Basic

/-!
# Functions in the smooth topology

A function on a manifold is a form of degree zero, so the smooth topology of the forms gives one on
the functions. Here are the continuous linear forms and the continuous families that examples of
distributions need.

## Main statements

* `ComplementaryLemmas.TraceFormula.eventually_forall_norm_sub_lt`: convergence in the smooth topology is
  uniform on every compact set.
* `ComplementaryLemmas.TraceFormula.continuous_of_norm_le`: a linear form that is bounded by the supremum
  over a compact set is continuous.
* `ComplementaryLemmas.TraceFormula.continuous_zeroForm`: a smooth family of functions is continuous.
* `ComplementaryLemmas.TraceFormula.continuous_mfderiv`: derivatives are continuous.
* `ComplementaryLemmas.TraceFormula.exists_germ_form`: a linear form on germs that is not continuous.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.TraceFormula

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A function as a form of degree zero. -/
abbrev zeroForm (f : M → ℂ) : (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] ℂ :=
  fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) (f x)

variable [IsManifold I ∞ M]

/-- Functions near a function in the smooth topology are uniformly near it on compact sets. -/
theorem eventually_forall_norm_sub_lt [R1Space M] (f : M → ℂ) {K : Set M} (hK : IsCompact K) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ η in @nhds _ (Manifold.smoothFormTopology I M ℂ 0) (zeroForm I f), ∀ x ∈ K,
      ‖η x 0 - f x‖ < ε := by
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' (fun x _ => (extChartAt I x).source)
    fun x _ => extChartAt_source_mem_nhds x
  obtain ⟨L, hL, hLs, hKL⟩ := hK.finite_compact_cover t
    (fun x => (extChartAt I (x : M)).source) (fun x _ => isOpen_extChartAt_source _) ht
  have h : ∀ x ∈ t, ∀ᶠ η in @nhds _ (Manifold.smoothFormTopology I M ℂ 0) (zeroForm I f),
      ∀ z ∈ extChartAt I (x : M) '' L x, ‖Manifold.formInChartB I (x : M) η z -
        Manifold.formInChartB I (x : M) (zeroForm I f) z‖ < ε := fun x _ =>
    Manifold.eventually_forall_norm_formInChartB_sub_lt _ _
      ((hL x).image_of_continuousOn ((continuousOn_extChartAt _).mono (hLs x)))
      (image_subset_iff.2 fun z hz => (extChartAt I (x : M)).map_source (hLs x hz)) hε
  filter_upwards [(eventually_all_finset t).2 h] with η hη x hx
  rw [hKL] at hx
  obtain ⟨x₀, hx₀, hx⟩ := mem_iUnion₂.1 hx
  have h1 := hη x₀ hx₀ _ (mem_image_of_mem _ hx)
  have h2 (η : (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] ℂ) :
      Manifold.formInChartB I (x₀ : M) η (extChartAt I (x₀ : M) x) 0 = η x 0 := by
    refine Eq.trans ?_ (Manifold.formInChartB_extChartAt η (hLs x₀ hx) 0)
    exact congrArg _ (Subsingleton.elim _ _)
  have h3 := (Manifold.formInChartB I (x₀ : M) η (extChartAt I (x₀ : M) x) -
    Manifold.formInChartB I (x₀ : M) (zeroForm I f) (extChartAt I (x₀ : M) x)).le_opNorm 0
  rw [ContinuousAlternatingMap.sub_apply, h2, h2] at h3
  simpa using h3.trans_lt (by simpa using h1)

/-- **Measures of compact support are distributions.**  A linear form that is bounded by the
supremum over a compact set, at one value `y` of the parameter, is continuous. -/
theorem continuous_of_norm_le [R1Space M] {α Y : Type*} [AddCommGroup α] [Module ℂ α]
    (F : α →ₗ[ℂ] M × Y → ℂ) {T : α →ₗ[ℂ] ℂ} {y : Y} {K : Set M} (hK : IsCompact K) {C : ℝ}
    (hT : ∀ (a : α) (ε : ℝ), (∀ x ∈ K, ‖F a (x, y)‖ ≤ ε) → ‖T a‖ ≤ C * ε) :
    @Continuous α ℂ (⨅ y, .induced (fun a => zeroForm I fun x => F a (x, y))
      (Manifold.smoothFormTopology I M ℂ 0)) _ T := by
  refine continuous_iInf_dom (i := y) ?_
  let := Manifold.smoothFormTopology I M ℂ 0
  let : TopologicalSpace α := .induced (fun a => zeroForm I fun x => F a (x, y)) inferInstance
  refine continuous_iff_continuousAt.2 fun a => Metric.tendsto_nhds.2 fun ε hε => ?_
  have hC : 0 < ε / (|C| + 1) := by positivity
  filter_upwards [(continuous_induced_dom.tendsto a).eventually
    (eventually_forall_norm_sub_lt I (fun x => F a (x, y)) hK hC)] with b hb
  rw [dist_eq_norm, ← map_sub]
  refine (hT (b - a) _ fun x hx => ?_).trans_lt (?_ : C * (ε / (|C| + 1)) < ε)
  · rw [map_sub]
    exact (hb x hx).le
  · rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [le_abs_self C]

/-- A smooth family of functions is continuous in the smooth topology. -/
theorem continuous_zeroForm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : V → M → ℂ}
    (hg : ContMDiff (𝓘(ℝ, V).prod I) 𝓘(ℝ, ℂ) ∞ fun z : V × M => g z.1 z.2) :
    Continuous[_, Manifold.smoothFormTopology I M ℂ 0] fun v => zeroForm I (g v) := by
  refine continuous_iInf_rng.2 fun x₀ => continuous_iInf_rng.2 fun j => continuous_induced_rng.2 ?_
  refine continuous_iff_continuousAt.2 fun v => UniformOnFun.tendsto_iff_tendstoUniformlyOn.2
    fun K hK => ?_
  have h : ContMDiffOn (𝓘(ℝ, V).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℂ) ∞
      (fun z : V × E => g z.1 ((extChartAt I x₀).symm z.2)) (univ ×ˢ (extChartAt I x₀).target) :=
    hg.comp_contMDiffOn (contMDiffOn_fst.prodMk
      ((contMDiffOn_extChartAt_symm x₀).comp contMDiffOn_snd fun z hz => hz.2))
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiffOn_iff_contDiffOn] at h
  rw [← nhdsWithin_univ]
  exact FloerAnalysis.tendstoUniformlyOn_iteratedFDerivWithin_section isOpen_univ
    (uniqueDiffOn_extChartAt_target x₀)
    ((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℂ (Fin 0)).contDiff.comp_contDiffOn h) j
    (mem_univ v) hK.1 hK.2

/-- **Derivatives are distributions.**  In a family of functions that is continuous in the smooth
topology, the derivative along a tangent vector is continuous. -/
theorem continuous_mfderiv {S : Type*} [TopologicalSpace S] {g : S → M → ℂ}
    (hg : ∀ s, MDifferentiable I 𝓘(ℝ, ℂ) (g s))
    (h : Continuous[_, Manifold.smoothFormTopology I M ℂ 0] fun s => zeroForm I (g s)) (x : M)
    (v : TangentSpace I x) : Continuous fun s => (mfderiv I 𝓘(ℝ, ℂ) (g s) x v : ℂ) := by
  let := Manifold.smoothFormTopology I M ℂ 0
  set T := (extChartAt I x).target
  set z := extChartAt I x x
  have hz : z ∈ T := mem_extChartAt_target x
  have hT : UniqueDiffOn ℝ T := uniqueDiffOn_extChartAt_target x
  have h1 : Continuous fun η : (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] ℂ =>
      UniformOnFun.ofFun {K | IsCompact K ∧ K ⊆ T}
        (iteratedFDerivWithin ℝ 1 (Manifold.formInChartB I x η) T) :=
    continuous_iInf_dom (i := x) (continuous_iInf_dom (i := 1) continuous_induced_dom)
  have h2 := (UniformOnFun.uniformContinuous_eval_of_mem
    (β := ContinuousMultilinearMap ℝ (fun _ : Fin 1 => E) (E [⋀^Fin 0]→L[ℝ] ℂ))
    (𝔖 := {K | IsCompact K ∧ K ⊆ T}) (mem_singleton z)
    ⟨isCompact_singleton, singleton_subset_iff.2 hz⟩).continuous.comp (h1.comp h)
  have h3 (w : E) : Continuous fun m : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => E)
      (E [⋀^Fin 0]→L[ℝ] ℂ) => m (fun _ => w) (0 : Fin 0 → E) :=
    (continuous_eval_const (F := E [⋀^Fin 0]→L[ℝ] ℂ) (0 : Fin 0 → E)).comp
      (continuous_eval_const fun _ => w)
  have e (s : S) (w : E) :
      iteratedFDerivWithin ℝ 1 (Manifold.formInChartB I x (zeroForm I (g s))) T z (fun _ => w) =
        ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℂ (Fin 0)
          (fderivWithin ℝ (writtenInExtChartAt I 𝓘(ℝ, ℂ) x (g s)) (range I) z w) := by
    rw [iteratedFDerivWithin_one_apply (hT z hz),
      ← fderivWithin_congr_set (extChartAt_target_eventuallyEq_of_mem hz)]
    exact congrArg (fun L : E →L[ℝ] E [⋀^Fin 0]→L[ℝ] ℂ => L w)
      ((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℂ (Fin 0)).comp_fderivWithin (hT z hz))
  refine ((h3 v).comp h2).congr fun s => ?_
  rw [(hg s x).mfderiv]
  exact congrArg (fun q : E [⋀^Fin 0]→L[ℝ] ℂ => q 0) (e s v)

/-- The germs at `0` of the exponential functions are linearly independent. -/
theorem linearIndependent_exp_germ : LinearIndependent ℂ fun s : ℝ =>
    ((fun x : ℝ => Complex.exp (s * x) : ℝ → ℂ) : Germ (𝓝 (0 : ℝ)) ℂ) := by
  let Λ : (ℝ → ℂ) →ₗ[ℂ] Germ (𝓝 (0 : ℝ)) ℂ :=
    { toFun f := f, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  refine linearIndependent_iff'.2 fun t g h s hs => ?_
  have h1 : ∀ᶠ x : ℝ in 𝓝 0, ∑ s ∈ t, g s * Complex.exp (s * x) = 0 := by
    have h2 : Λ (∑ s ∈ t, g s • fun x : ℝ => Complex.exp (s * x)) = 0 := by
      rw [map_sum, ← h]
      exact Finset.sum_congr rfl fun s _ => map_smul Λ _ _
    refine (Germ.coe_eq.1 h2).mono fun x hx => ?_
    simpa using hx
  have h2 : (fun z : ℂ => ∑ s ∈ t, g s * Complex.exp (s * z)) = 0 := by
    refine AnalyticOnNhd.eq_of_frequently_eq (z₀ := 0)
      ((by fun_prop : Differentiable ℂ _).differentiableOn.analyticOnNhd isOpen_univ)
      (fun _ _ => analyticAt_const) ?_
    refine Tendsto.frequently (f := ((↑) : ℝ → ℂ)) (l₁ := 𝓝[≠] 0) ?_
      (h1.filter_mono nhdsWithin_le_nhds).frequently
    exact tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto' 0 0 rfl).mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun x hx => by simpa using hx⟩
  let e (s : ℝ) : Multiplicative ℂ →* ℂ :=
    { toFun z := Complex.exp (s * z.toAdd)
      map_one' := by simp
      map_mul' z w := by simp [mul_add, Complex.exp_add] }
  have he : Function.Injective e := fun s s' h => Real.exp_injective (Complex.ofReal_injective (by
    simpa [e] using DFunLike.congr_fun h (Multiplicative.ofAdd 1)))
  refine linearIndependent_iff'.1 ((linearIndependent_monoidHom _ _).comp e he) t g ?_ s hs
  funext z
  simpa [e] using congrFun h2 z.toAdd

/-- **A linear form on germs that is not continuous.**  There is a linear form on the germs at `0`
of functions on the line that is `1` at the constant `1` and `0` at `x ↦ exp (s x)` for every
`s ≠ 0`. -/
theorem exists_germ_form : ∃ L : Germ (𝓝 (0 : ℝ)) ℂ →ₗ[ℂ] ℂ, L 1 = 1 ∧
    ∀ s : ℝ, s ≠ 0 → L (fun x : ℝ => Complex.exp (s * x) : ℝ → ℂ) = 0 := by
  obtain ⟨L, h1, h0⟩ := Submodule.exists_le_ker_of_notMem
    (linearIndependent_exp_germ.notMem_span_image (s := {0}ᶜ) (x := 0) (by simp))
  have h1 : L 1 ≠ 0 := by
    refine fun h => h1 (Eq.trans (congrArg L ?_) h)
    exact Germ.coe_eq.2 (.of_forall fun x => by simp)
  refine ⟨(L 1)⁻¹ • L, inv_mul_cancel₀ h1, fun s hs => ?_⟩
  have h2 := h0 (Submodule.subset_span ⟨s, hs, rfl⟩)
  rw [LinearMap.smul_apply, LinearMap.mem_ker.1 h2, smul_zero]

end ComplementaryLemmas.TraceFormula
