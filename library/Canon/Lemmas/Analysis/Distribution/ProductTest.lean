/-
Functions on a product which integrate to zero against products of test functions.
-/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.MeasurableSpace.Pi

/-!
# Testing with products of smooth functions

Let `g` be a function on a finite product of finite-dimensional spaces whose product with every
`∏ φ i (u i)`, the `φ i` smooth with compact support in open sets `U i`, is integrable with
integral zero.  Then `g` vanishes almost everywhere on the product of the `U i`.

## Main results

* `exists_contDiff_tendsto_indicator`: indicators of open sets are limits of smooth functions.
* `ae_eq_zero_of_forall_integral_prod_smul_eq_zero`
-/

open MeasureTheory Set Filter
open scoped Topology ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The indicator of an open set is a limit of smooth functions with values in `[0, 1]` and
support in the set. -/
theorem exists_contDiff_tendsto_indicator {O : Set E} (hO : IsOpen O) :
    ∃ ψ : ℕ → E → ℝ, (∀ m, ContDiff ℝ ∞ (ψ m)) ∧ (∀ m x, ψ m x ∈ Icc 0 1) ∧
      (∀ m, ∀ x ∉ O, ψ m x = 0) ∧ ∀ x ∈ O, ∀ᶠ m in atTop, ψ m x = 1 := by
  obtain ⟨f, hsupp, hf, hrange⟩ := hO.exists_contDiff_support_eq (n := ⊤)
  refine ⟨fun m x => Real.smoothTransition (m * f x),
    fun m => Real.smoothTransition.contDiff.comp (contDiff_const.mul hf),
    fun m x => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun m x hx => ?_, fun x hx => ?_⟩
  · rw [← hsupp, Function.notMem_support] at hx
    simp [hx]
  · have hpos : 0 < f x :=
      lt_of_le_of_ne (hrange ⟨x, rfl⟩).1 (Ne.symm (by rwa [← hsupp, Function.mem_support] at hx))
    filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const hpos).eventually_ge_atTop 1]
      with m hm
    exact Real.smoothTransition.one_of_one_le hm

/-- A smooth function with compact support in an open set which is one on a compact subset. -/
theorem exists_contDiff_eq_one_of_isCompact {K U : Set E} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧ ∀ x ∈ K, χ x = 1 := by
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨f, hsupp, hf, hrange⟩ := (isOpen_interior (s := L)).exists_contDiff_support_eq (n := ⊤)
  obtain ⟨c, hc, hcK⟩ : ∃ c > (0 : ℝ), ∀ x ∈ K, c ≤ f x :=
    hK.exists_forall_le' hf.continuous.continuousOn fun x hx =>
      lt_of_le_of_ne (hrange ⟨x, rfl⟩).1
        (Ne.symm (show x ∈ Function.support f from hsupp.symm ▸ hKL hx))
  have hsub : Function.support (fun x => Real.smoothTransition (f x / c)) ⊆ L := fun x hx => by
    refine interior_subset (hsupp ▸ fun h => hx ?_)
    simp [h]
  refine ⟨fun x => Real.smoothTransition (f x / c),
    Real.smoothTransition.contDiff.comp (hf.div_const c),
    hL.of_isClosed_subset isClosed_closure (closure_minimal hsub hL.isClosed),
    (closure_minimal hsub hL.isClosed).trans hLU,
    fun x hx => Real.smoothTransition.one_of_one_le ((one_le_div hc).2 (hcK x hx))⟩

variable {ι : Type*} [Fintype ι] {W : ι → Type*} [∀ i, NormedAddCommGroup (W i)]
  [∀ i, NormedSpace ℝ (W i)] [∀ i, FiniteDimensional ℝ (W i)] [∀ i, MeasurableSpace (W i)]
  [∀ i, BorelSpace (W i)] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {μ : Measure (∀ i, W i)} {U : ∀ i, Set (W i)} {g : (∀ i, W i) → F}

/-- **A function which integrates to zero against all products of test functions** on a product
of open sets vanishes almost everywhere there. -/
theorem ae_eq_zero_of_forall_integral_prod_smul_eq_zero (hU : ∀ i, IsOpen (U i))
    (h : ∀ φ : ∀ i, W i → ℝ, (∀ i, ContDiff ℝ ∞ (φ i)) → (∀ i, HasCompactSupport (φ i)) →
      (∀ i, tsupport (φ i) ⊆ U i) →
        Integrable (fun u => (∏ i, φ i (u i)) • g u) μ ∧ ∫ u, (∏ i, φ i (u i)) • g u ∂μ = 0) :
    ∀ᵐ u ∂μ, (∀ i, u i ∈ U i) → g u = 0 := by
  classical
  -- the open sets are countable unions of relatively compact ones
  have hcover : ∀ i, ∃ T : Set (Set (W i)), T.Countable ∧ U i ⊆ ⋃₀ T ∧
      ∀ V ∈ T, IsOpen V ∧ IsCompact (closure V) ∧ closure V ⊆ U i := fun i => by
    have : ProperSpace (W i) := FiniteDimensional.proper_real (W i)
    choose r hr hrU using fun x : U i => Metric.nhds_basis_closedBall.mem_iff.1
      ((hU i).mem_nhds x.2)
    obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun x : U i => Metric.ball (x : W i) (r x)) fun _ => Metric.isOpen_ball
    refine ⟨(fun x : U i => Metric.ball (x : W i) (r x)) '' T, hT.image _, fun x hx => ?_, ?_⟩
    · rw [sUnion_image, hTU]
      exact mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (hr _)⟩
    · rintro _ ⟨x, -, rfl⟩
      exact ⟨Metric.isOpen_ball, (isCompact_closedBall (x : W i) (r x)).of_isClosed_subset
        isClosed_closure Metric.closure_ball_subset_closedBall,
        Metric.closure_ball_subset_closedBall.trans (hrU x)⟩
  choose T hT hUT hTV using hcover
  suffices key : ∀ V : ∀ i, Set (W i), (∀ i, V i ∈ T i) →
      ∀ᵐ u ∂μ, (∀ i, u i ∈ V i) → g u = 0 by
    have : ∀ i, Countable (T i) := fun i => (hT i).to_subtype
    filter_upwards [ae_all_iff.2 fun V : (∀ i, T i) => key (fun i => V i) fun i => (V i).2]
      with u hu hmem
    choose V hV huV using fun i => hUT i (hmem i)
    exact hu (fun i => ⟨V i, hV i⟩) huV
  intro V hV
  set B : Set (∀ i, W i) := univ.pi V with hB
  have hBm : MeasurableSet B := MeasurableSet.univ_pi fun i => (hTV i _ (hV i)).1.measurableSet
  have hint : Integrable (B.indicator g) μ := by
    choose χ hχ hχc hχU hχ1 using fun i =>
      exists_contDiff_eq_one_of_isCompact (hTV i _ (hV i)).2.1 (hU i) (hTV i _ (hV i)).2.2
    refine ((h χ hχ hχc hχU).1.indicator hBm).congr (Eventually.of_forall fun u => ?_)
    refine congrFun (indicator_congr fun v hv => ?_) u
    rw [Finset.prod_eq_one fun i _ => hχ1 i _ (subset_closure (hv i trivial)), one_smul]
  have hopen : ∀ O : ∀ i, Set (W i), (∀ i, IsOpen (O i)) →
      ∫ u in univ.pi O, B.indicator g u ∂μ = 0 := by
    intro O hO
    have hOV : ∀ i, IsOpen (O i ∩ V i) := fun i => (hO i).inter (hTV i _ (hV i)).1
    choose ψ hψ hψI hψ0 hψ1 using fun i => exists_contDiff_tendsto_indicator (hOV i)
    have hsupp : ∀ m i, tsupport (ψ i m) ⊆ closure (V i) := fun m i =>
      closure_mono fun x hx => (not_not.1 fun hn => hx (hψ0 i m x hn) : x ∈ O i ∩ V i).2
    have hzero : ∀ m, ∫ u, (∏ i, ψ i m (u i)) • g u ∂μ = 0 := fun m =>
      (h (fun i => ψ i m) (fun i => hψ i m)
        (fun i => (hTV i _ (hV i)).2.1.of_isClosed_subset (isClosed_tsupport _) (hsupp m i))
        fun i => (hsupp m i).trans (hTV i _ (hV i)).2.2).2
    rw [setIntegral_indicator hBm, ← integral_indicator ((MeasurableSet.univ_pi fun i =>
      (hO i).measurableSet).inter hBm)]
    refine tendsto_nhds_unique (f := fun m => ∫ u, (∏ i, ψ i m (u i)) • g u ∂μ) (l := atTop) ?_
      (tendsto_const_nhds.congr fun m => (hzero m).symm)
    refine tendsto_integral_of_dominated_convergence (fun u => ‖B.indicator g u‖)
      (fun m => ((h (fun i => ψ i m) (fun i => hψ i m)
        (fun i => (hTV i _ (hV i)).2.1.of_isClosed_subset (isClosed_tsupport _) (hsupp m i))
        fun i => (hsupp m i).trans (hTV i _ (hV i)).2.2).1.aestronglyMeasurable))
      hint.norm (fun m => Eventually.of_forall fun u => ?_) (Eventually.of_forall fun u => ?_)
    · by_cases hu : u ∈ B
      · rw [indicator_of_mem hu, norm_smul, Real.norm_eq_abs, Finset.abs_prod]
        refine mul_le_of_le_one_left (norm_nonneg _) (Finset.prod_le_one (fun _ _ => abs_nonneg _)
          fun i _ => abs_le.2 ⟨by linarith [(hψI i m (u i)).1], (hψI i m (u i)).2⟩)
      · obtain ⟨i, hi⟩ : ∃ i, u i ∉ V i := by
          by_contra hne
          exact hu fun i _ => not_not.1 fun hn => hne ⟨i, hn⟩
        rw [indicator_of_notMem hu, Finset.prod_eq_zero (Finset.mem_univ i)
          (hψ0 i m _ fun hh => hi hh.2), zero_smul]
    · by_cases hu : u ∈ univ.pi O ∩ B
      · rw [indicator_of_mem hu]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_all.2 fun i => hψ1 i (u i) ⟨hu.1 i trivial, hu.2 i trivial⟩]
          with m hm
        rw [Finset.prod_eq_one fun i _ => hm i, one_smul]
      · obtain ⟨i, hi⟩ : ∃ i, u i ∉ O i ∩ V i := by
          by_contra hne
          push Not at hne
          exact hu ⟨fun i _ => (hne i).1, fun i _ => (hne i).2⟩
        rw [indicator_of_notMem hu]
        refine tendsto_const_nhds.congr fun m => ?_
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (hψ0 i m _ hi), zero_smul]
  have hall : ∀ s, MeasurableSet s → ∫ u in s, B.indicator g u ∂μ = 0 := by
    intro s hs
    induction s, hs using MeasurableSpace.induction_on_inter
      (generateFrom_eq_pi (C := fun i => {O : Set (W i) | IsOpen O})
        (fun i => (BorelSpace.measurable_eq).symm)
        fun i => ⟨fun _ => univ, fun _ => isOpen_univ, iUnion_const _⟩).symm
      (IsPiSystem.pi fun _ => isPiSystem_isOpen) with
    | empty => simp
    | basic s hs =>
      obtain ⟨O, hO, rfl⟩ := hs
      exact hopen O fun i => hO i trivial
    | compl s hs ih =>
      rw [setIntegral_compl hs hint, ih, sub_zero, ← setIntegral_univ, ← pi_univ]
      exact hopen (fun _ => univ) fun _ => isOpen_univ
    | iUnion f hd hf ih =>
      rw [integral_iUnion hf hd hint.integrableOn]
      simp [ih]
  filter_upwards [hint.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ => hall s hs]
    with u hu hmem
  rw [indicator_of_mem (show u ∈ B from fun i _ => hmem i)] at hu
  exact hu
