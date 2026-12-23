/-
The index of the normal forms of Cauchy-Riemann operators between square integrable paths.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.RegularIndex
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.SignConstant
import Canon.Lemmas.FloerAnalysis.SquareStrip.SquareRealisation
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Index
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.StaticTerms

/-!
# The index between square integrable paths

The normal form of a Cauchy-Riemann operator on the strip has the same index between smooth
functions and between square integrable paths.

## Main results

* `FloerAnalysis.Orientation.IsSliceTerm.isInvertible`: constant potentials.
* `FloerAnalysis.Orientation.isFredholm_index_greenOperator`: **the index.**
* `FloerAnalysis.Orientation.realises_greenOperator`: the operators realise the normal forms.
-/

open scoped BoundedContinuousFunction RealInnerProductSpace Topology
open Complex (I)
open ContinuousLinearMap (IsFredholm)
open Set Filter MeasureTheory HeegaardFloer
open FurtherProofs.InstantonKnot

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {a b : Fin d → ℝ} {β : IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1}

/-- The term of a constant potential. -/
private theorem IsSliceTerm.coeFn_apply (hβ : IsSliceTerm (fun _ => diagI a) β)
    (f : IntervalFunctions d 0 1) : β f =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun s =>
      hermitian d fun k => (a k - intervalMass 0 1 : ℝ) • f s k := by
  refine (hβ (f := f) (g := fun s => (hermitian d).symm (f s)) (.of_forall fun s =>
    ((hermitian d).apply_symm_apply (f s)).symm)).trans (.of_forall fun s => ?_)
  refine congrArg (hermitian d) (funext fun k => ?_)
  change -(I * (a k * I * f s k - intervalMass 0 1 * I * f s k)) = (a k - intervalMass 0 1) • f s k
  rw [Complex.real_smul]
  push_cast
  linear_combination (-(a k * f s k) + intervalMass 0 1 * f s k) * Complex.I_mul_I

private theorem IsSliceTerm.isSymmetric (hβ : IsSliceTerm (fun _ => diagI a) β) :
    β.toLinearMap.IsSymmetric := fun f g => by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hβ.coeFn_apply f, hβ.coeFn_apply g] with s h1 h2
  rw [ContinuousLinearMap.coe_coe, h1, h2, PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hermitian_apply, hermitian_apply, real_inner_smul_left, real_inner_smul_right]

/-- Functions on the interval with real values at its ends. -/
private theorem eq_zero_of_hasDerivAt {a : ℝ} (ha : ∀ n : ℤ, a ≠ n * Real.pi) {u : ℝ → ℂ}
    (hu : ∀ s, s ∈ Icc (0 : ℝ) 1 → HasDerivAt u (-(I * a * u s)) s) (h0 : (u 0).im = 0)
    (h1 : (u 1).im = 0) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : u s = 0 := by
  have h2 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s : ℝ => Complex.exp (I * a * s) * u s) 0 s := by
    have h3 : HasDerivAt (fun s : ℝ => I * a * (s : ℂ)) (I * a) s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (I * a)
    refine (h3.cexp.mul (hu s hs)).congr_deriv ?_
    ring
  have h3 := constant_of_has_deriv_right_zero (f := fun s : ℝ => Complex.exp (I * a * s) * u s)
    (fun s hs => (h2 s hs).continuousAt.continuousWithinAt)
    fun s hs => (h2 s (Ico_subset_Icc_self hs)).hasDerivWithinAt
  have h4 : u 1 = 0 := by
    have h4 := congrArg Complex.im (h3 1 (right_mem_Icc.2 zero_le_one))
    rw [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, h0,
      Complex.mul_im, h1, mul_zero, zero_add, mul_comm I, Complex.exp_ofReal_mul_I_im] at h4
    refine Complex.ext ((mul_eq_zero.1 h4).resolve_left fun h5 => ?_) h1
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h5
    exact ha n hn.symm
  have h5 := h3 1 (right_mem_Icc.2 zero_le_one)
  have h6 := h3 s hs
  simp only [h4, mul_zero] at h5
  rw [← h5] at h6
  exact (mul_eq_zero.1 h6).resolve_left (Complex.exp_ne_zero _)

/-- The operator on the interval with a constant potential is injective. -/
private theorem eq_zero_of_add_eq_zero (ha : IsGeneric a) (hβ : IsSliceTerm (fun _ => diagI a) β)
    {f : IntervalFunctions d 0 1} (hf : f + β (intervalInverse 0 1 f) = 0) : f = 0 := by
  let g (s : ℝ) : EuclideanSpace ℂ (Fin d) :=
    hermitian d fun k => (intervalMass 0 1 - a k) • intervalSolution 0 1 s f k
  have hv := continuous_intervalSolution (α := 0) (β := 1) 0 1 f
  have hg : Continuous g := (hermitian d).continuous.comp (by fun_prop)
  have h1 : f =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] g := by
    filter_upwards [hβ.coeFn_apply (intervalInverse 0 1 f), coeFn_intervalInverse 0 1 f,
      Lp.coeFn_add f (β (intervalInverse 0 1 f)), ae_restrict_mem measurableSet_Icc,
      Lp.coeFn_zero (EuclideanSpace ℂ (Fin d)) 2 (volume.restrict (Icc (0 : ℝ) 1))]
      with s h1 h2 h3 hs h4
    rw [hf, h4, Pi.add_apply, h1, h2, indicator_of_mem hs] at h3
    rw [eq_neg_of_add_eq_zero_left h3.symm]
    refine PiLp.ext fun k => ?_
    change -((a k - intervalMass 0 1) • intervalSolution 0 1 s f k) =
      (intervalMass 0 1 - a k) • intervalSolution 0 1 s f k
    rw [← neg_smul, neg_sub]
  obtain ⟨u, hu, h0, h1', h2⟩ := exists_intervalInverse_eq zero_lt_one subset_rfl hg h1
  have h3 : ∀ s ∈ Icc (0 : ℝ) 1, intervalSolution 0 1 s f = u s := by
    refine Measure.eqOn_Icc_of_ae_eq volume zero_ne_one ?_ hv.continuousOn
      fun s _ => (hu s).continuousAt.continuousWithinAt
    filter_upwards [h2, coeFn_intervalInverse 0 1 f, ae_restrict_mem measurableSet_Icc]
      with s h3 h4 hs
    rw [h3, indicator_of_mem hs, indicator_of_mem hs] at h4
    exact h4.symm
  have h4 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : g s = 0 := by
    refine PiLp.ext fun k => ?_
    have h5 : u s k = 0 := by
      refine eq_zero_of_hasDerivAt (u := fun s => u s k) (ha k) (fun s hs => ?_) ?_ ?_ hs
      · refine (((EuclideanSpace.proj k : EuclideanSpace ℂ (Fin d) →L[ℂ] ℂ).restrictScalars
          ℝ).hasFDerivAt.comp_hasDerivAt s (hu s)).congr_deriv ?_
        change I * ((intervalMass 0 1 - a k) • intervalSolution 0 1 s f k -
          (intervalMass 0 1 : ℂ) * u s k) = _
        rw [h3 s hs, Complex.real_smul]
        push_cast
        ring
      · exact Complex.conj_eq_iff_im.1 (congrArg (fun v : EuclideanSpace ℂ (Fin d) => v k) h0)
      · exact Complex.conj_eq_iff_im.1 (congrArg (fun v : EuclideanSpace ℂ (Fin d) => v k) h1')
    change (intervalMass 0 1 - a k) • intervalSolution 0 1 s f k = 0
    rw [h3 s hs, h5, smul_zero]
  refine Lp.ext ?_
  filter_upwards [h1, ae_restrict_mem measurableSet_Icc,
    Lp.coeFn_zero (EuclideanSpace ℂ (Fin d)) 2 (volume.restrict (Icc (0 : ℝ) 1))] with s h5 hs h6
  rw [h5, h4 s hs, h6, Pi.zero_apply]

/-- **Constant potentials** give invertible operators. -/
theorem IsSliceTerm.isInvertible (hβ : IsSliceTerm (fun _ => diagI a) β) (ha : IsGeneric a) :
    (greenOperator (timeGreen (intervalInverse 0 1)) (.const ℝ β)).IsInvertible := by
  refine isInvertible_greenOperator_timeGreen (isSymmetric_intervalInverse zero_lt_one subset_rfl)
    hβ.isSymmetric ?_
  have h1 := isFredholm_add_compact (isFredholm_equiv (.refl ℝ (IntervalFunctions d 0 1)))
    (K := β ∘L intervalInverse 0 1) ((isCompactOperator_intervalInverse 0 1).clm_comp β)
  have h2 : Function.Injective
      (.id ℝ _ + β ∘L intervalInverse 0 1 : IntervalFunctions d 0 1 →L[ℝ] _) := by
    refine (injective_iff_map_eq_zero _).2 fun f hf => ?_
    exact eq_zero_of_add_eq_zero ha hβ hf
  have h3 : Function.Surjective
      (.id ℝ _ + β ∘L intervalInverse 0 1 : IntervalFunctions d 0 1 →L[ℝ] _) := by
    have h4 := (LinearMap.index_of_injective h2).symm.trans (h1.2.trans LinearEquiv.index_eq_zero)
    have : FiniteDimensional ℝ (_ ⧸ (.id ℝ _ + β ∘L intervalInverse 0 1 :
      IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1).range) := h1.1.finite_coker
    rw [neg_eq_zero, Nat.cast_eq_zero, Module.finrank_zero_iff,
      Submodule.Quotient.subsingleton_iff] at h4
    exact LinearMap.range_eq_top.1 h4
  exact ⟨.ofBijective _ (LinearMap.ker_eq_bot.2 h2) (LinearMap.range_eq_top.2 h3),
    ContinuousLinearEquiv.coe_ofBijective _ _ _⟩

variable {b : Fin d → ℝ} {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {B : ℝ →ᵇ IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1}
  {β' : IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1}

/-- The terms of a potential converge at its ends. -/
theorem tendsto_term {A : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {σ : ℤˣ}
    (hS : ConvergesAtEnd S A σ) (hB : ∀ t, IsSliceTerm (fun s => S (s, t)) (B t))
    (hβ : IsSliceTerm A β) {l : Filter ℝ}
    (hl : Tendsto (fun t : ℝ => ((σ : ℤ) : ℝ) * t) l atTop) : Tendsto B l (𝓝 β) := by
  obtain ⟨δ, hδ, C, R, h1⟩ := hS 0
  have h2 : Tendsto (fun t : ℝ => |C| * Real.exp (-(δ * (((σ : ℤ) : ℝ) * t)))) l (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hl.const_mul_atTop hδ)).const_mul |C|
  have h3 := (h2.mul_const ‖((hermitian d).symm : EuclideanSpace ℂ (Fin d) →L[ℝ]
    (Fin d → ℂ))‖).const_mul ‖(hermitian d : (Fin d → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin d))‖
  rw [zero_mul, mul_zero] at h3
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    ?_ h3)
  filter_upwards [hl.eventually_ge_atTop (max R 0)] with t ht
  refine IsSliceTerm.norm_sub_le (hB t) hβ (by positivity) fun s hs => ?_
  have h4 := h1 (s, t) ⟨hs, mem_univ t⟩ ((le_max_left _ _).trans ht)
  rw [norm_iteratedFDerivWithin_zero] at h4
  refine h4.trans (mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
    (abs_nonneg C))
  rw [neg_mul, neg_le_neg_iff]
  refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans_eq ?_) hδ.le
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp

/-- The operator of a potential has the terms of its ends as limits. -/
theorem greenOperator_mem_greenOperators (hS : IsPotential a b S)
    (hB : ∀ t, IsSliceTerm (fun s => S (s, t)) (B t)) (hβ : IsSliceTerm (fun _ => diagI a) β)
    (hβ' : IsSliceTerm (fun _ => diagI b) β') :
    greenOperator (timeGreen (intervalInverse 0 1)) B ∈
      greenOperators 1 (timeGreen (intervalInverse 0 1)) β β' := by
  refine ⟨B, ?_, ?_, rfl⟩
  · simpa using tendsto_term hS.left hB hβ (l := atBot) (by simpa using tendsto_neg_atBot_atTop)
  · simpa using tendsto_term hS.right hB hβ' (l := atTop) (tendsto_id.congr fun t => by simp)

/-- Constant potentials have terms. -/
theorem exists_isSliceTerm_diagI (a : Fin d → ℝ) :
    ∃ β : IntervalFunctions d 0 1 →L[ℝ] _, IsSliceTerm (fun _ => diagI a) β := by
  obtain ⟨B, hB⟩ := exists_isSliceTerm (S := fun _ => diagI a) continuousOn_const
    (C := ‖diagI a‖) fun _ _ => le_rfl
  exact ⟨B 0, hB 0⟩

/-- The Green operator of paths in the interval. -/
theorem isGreen_interval :
    IsGreen (timeGreen (intervalInverse 0 1 : IntervalFunctions d 0 1 →L[ℝ] _)) :=
  isGreen_timeGreen (isSymmetric_intervalInverse zero_lt_one subset_rfl)
    (isCompactOperator_intervalInverse 0 1)

private theorem isFredholm_greenOperator (ha : IsGeneric a) (hb : IsGeneric b)
    (hS : IsPotential a b S) (hB : ∀ t, IsSliceTerm (fun s => S (s, t)) (B t)) :
    IsFredholm (greenOperator (timeGreen (intervalInverse 0 1)) B) := by
  obtain ⟨β, hβ⟩ := exists_isSliceTerm_diagI a
  obtain ⟨β', hβ'⟩ := exists_isSliceTerm_diagI b
  exact isGreen_interval.isFredholm (one_mul 1) (hβ.isInvertible ha) (hβ'.isInvertible hb)
    (greenOperator_mem_greenOperators hS hB hβ hβ')

/-- The operator on the sections. -/
private theorem greenOperator_emb (ha : IsGeneric a) (hb : IsGeneric b) (hS : IsPotential a b S)
    (hB : ∀ t, IsSliceTerm (fun s => S (s, t)) (B t)) (u : sectionSubmodule d) :
    greenOperator (timeGreen (intervalInverse 0 1)) B ((squareRealisation d).emb u) =
      (squareRealisation d).tgt ⟨modelOperator S u,
        ((stripModel d).realises a b S ha hb hS).mapsTo u⟩ :=
  greenOperator_squareEmb hB rfl

private theorem le_index (ha : IsGeneric a) (hb : IsGeneric b) (hS : IsPotential a b S)
    (hB : ∀ t, IsSliceTerm (fun s => S (s, t)) (B t)) :
    ∑ k, ⌊b k / Real.pi⌋ - ∑ k, ⌊a k / Real.pi⌋ ≤
      (greenOperator (timeGreen (intervalInverse 0 1)) B).toLinearMap.index := by
  have hR := (stripModel d).realises a b S ha hb hS
  obtain ⟨f, hf⟩ := (realisation d).exists_framing hR ((stripModel d).isFredholm a b S ha hb hS)
  exact (IsModelFraming.index_eq ha hb hS hf).symm.trans_le ((squareRealisation d).le_index
    hR.isLinearMap hR.mapsTo hf (isFredholm_greenOperator ha hb hS hB)
      (greenOperator_emb ha hb hS hB))

/-- **The index** of the operator of a potential between square integrable paths. -/
theorem isFredholm_index_greenOperator (ha : IsGeneric a) (hb : IsGeneric b)
    (hS : IsPotential a b S) (hB : ∀ t, IsSliceTerm (fun s => S (s, t)) (B t)) :
    IsFredholm (greenOperator (timeGreen (intervalInverse 0 1)) B) ∧
      (greenOperator (timeGreen (intervalInverse 0 1)) B).toLinearMap.index =
        ∑ k, ⌊b k / Real.pi⌋ - ∑ k, ⌊a k / Real.pi⌋ := by
  obtain ⟨β, hβ⟩ := exists_isSliceTerm_diagI a
  obtain ⟨β', hβ'⟩ := exists_isSliceTerm_diagI b
  obtain ⟨S', hS', -⟩ := exists_static_potential b a
  obtain ⟨C, hC⟩ := hS'.exists_bound
  obtain ⟨B', hB'⟩ := exists_isSliceTerm hS'.contDiffOn.continuousOn hC
  have h1 := isGreen_interval.index_add_eq_zero (one_mul 1) (hβ.isInvertible ha)
    (hβ'.isInvertible hb) (greenOperator_mem_greenOperators hS hB hβ hβ')
      (greenOperator_mem_greenOperators hS' hB' hβ' hβ)
  have h2 := le_index ha hb hS hB
  have h3 := le_index hb ha hS' hB'
  exact ⟨isFredholm_greenOperator ha hb hS hB, by omega⟩

/-- **The operators realise the normal forms** between square integrable paths. -/
theorem realises_greenOperator (ha : IsGeneric a) (hb : IsGeneric b) (hS : IsPotential a b S)
    (hB : ∀ t, IsSliceTerm (fun s => S (s, t)) (B t)) :
    (squareRealisation d).Realises (modelOperator S)
      (greenOperator (timeGreen (intervalInverse 0 1)) B) := by
  have hR := (stripModel d).realises a b S ha hb hS
  obtain ⟨f, hf⟩ := (realisation d).exists_framing hR ((stripModel d).isFredholm a b S ha hb hS)
  have h1 := isFredholm_index_greenOperator ha hb hS hB
  exact (squareRealisation d).realises_of_index_le hR.isLinearMap hR.mapsTo hf h1.1
    (greenOperator_emb ha hb hS hB)
    (h1.2.trans (IsModelFraming.index_eq ha hb hS hf).symm).le

end FloerAnalysis.Orientation
