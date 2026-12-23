/-
Sets invariant under a twist are invariant under the closures of the powers of its values.
-/
import Mathlib.Analysis.InnerProductSpace.MeanErgodic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.CompactOpen

/-!
# From invariance under a twist to invariance under the closure of its powers

A twist moves a point `q y` by an element `c y` of a compact group that does not change along the
move, so its iterates move it by the powers of `c y`.  The averages of a continuous function along
the orbit therefore change by arbitrarily little when `q y` is moved by an element of the closure
of these powers, and by the mean ergodic theorem they converge along subsequences almost
everywhere to functions that approximate a given invariant set in mean square.  So an invariant
set agrees almost everywhere with a measurable set that is exactly invariant under the closures:
for an element that generates a maximal torus densely, under the twists by all of that torus.

## Main results

* `Goldman.CompactErgodicity.exists_ae_eq_invariant_closure_powers`
-/

open Filter Function MeasureTheory Set
open scoped Topology

noncomputable section

namespace Goldman.CompactErgodicity

variable {X Y G : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace G] [CompactSpace G] [Monoid G] [ContinuousMul G]
  {q : C(Y, X)} {c : Y → G} {act : C(G × Y, Y)} {φ : X → X}

/-- The averages of a continuous function along the orbits of a twist change arbitrarily little
under a move by an element of the closure of the powers. -/
theorem tendsto_birkhoffAverage_sub_of_mem_closure_powers [CompactSpace X]
    (hone : ∀ y, act (1, y) = y)
    (hpow : ∀ (n : ℕ) (y : Y), ∀ k ∈ closure (range fun m : ℕ => c y ^ m),
      φ^[n] (q (act (k, y))) = q (act (c y ^ n * k, y)))
    (g : C(X, ℝ)) {y : Y} {k : G} (hk : k ∈ closure (range fun m : ℕ => c y ^ m)) :
    Tendsto (fun N => birkhoffAverage ℝ φ g N (q (act (k, y))) - birkhoffAverage ℝ φ g N (q y))
      atTop (𝓝 0) := by
  let F : C(G, C(G, ℝ)) :=
    (g.comp (q.comp (act.comp ⟨fun p : G × G => (p.2 * p.1, y), by fun_prop⟩))).curry
  have hshift : ∀ m : ℕ, Tendsto (fun N => birkhoffAverage ℝ φ g N (φ^[m] (q y)) -
      birkhoffAverage ℝ φ g N (q y)) atTop (𝓝 0) := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      have h := (tendsto_birkhoffAverage_apply_sub_birkhoffAverage' ℝ
        (isCompact_range g.continuous).isBounded φ (φ^[m] (q y))).add ih
      rw [add_zero] at h
      simpa only [iterate_succ_apply', sub_add_sub_cancel] using h
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- a power near `k` moves the function everywhere by less than `ε / 2` more
  obtain ⟨_, hm, m, rfl⟩ := mem_closure_iff_nhds.1 hk _
    (F.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (F k) (half_pos hε)))
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 (hshift m) _ (half_pos hε)
  refine ⟨N₀, fun N hN => ?_⟩
  have hterm : ∀ j : ℕ, |g (φ^[j] (q (act (k, y)))) - g (φ^[j] (φ^[m] (q y)))| ≤ ε / 2 := by
    intro j
    have h1 : φ^[m] (q y) = q (act (c y ^ m, y)) := by
      simpa [hone] using hpow m y 1 (subset_closure ⟨0, pow_zero _⟩)
    rw [h1, hpow j y k hk, hpow j y _ (subset_closure ⟨m, rfl⟩), ← Real.dist_eq]
    refine le_trans ?_ (le_of_lt (Metric.mem_ball'.1 hm))
    exact ContinuousMap.dist_apply_le_dist (f := F k) (g := F (c y ^ m)) (c y ^ j)
  have hmain : |birkhoffAverage ℝ φ g N (q (act (k, y))) -
      birkhoffAverage ℝ φ g N (φ^[m] (q y))| ≤ ε / 2 := by
    rcases Nat.eq_zero_or_pos N with rfl | hN'
    · simpa using (half_pos hε).le
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, ← mul_sub, ← Finset.sum_sub_distrib,
      abs_mul, abs_inv, Nat.abs_cast]
    rw [inv_mul_le_iff₀ (Nat.cast_pos.2 hN')]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.range N) => hterm j
  have h2 := hN₀ N hN
  rw [dist_zero_right, Real.norm_eq_abs] at h2
  rw [dist_zero_right, Real.norm_eq_abs]
  calc |birkhoffAverage ℝ φ g N (q (act (k, y))) - birkhoffAverage ℝ φ g N (q y)|
      ≤ _ + _ := abs_sub_le _ (birkhoffAverage ℝ φ g N (φ^[m] (q y))) _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hmain h2
    _ = ε := add_halves ε

variable [MeasurableSpace X]

omit [TopologicalSpace X] in
/-- The Birkhoff averages of the composition operator on square integrable functions are the
averages along the orbits. -/
theorem coeFn_birkhoffAverage_compMeasurePreserving {μ : Measure X} (hφ : MeasurePreserving φ μ μ)
    (v : Lp ℝ 2 μ) (N : ℕ) :
    ((birkhoffAverage ℝ (Lp.compMeasurePreservingₗᵢ ℝ φ hφ).toContinuousLinearMap
        (id : Lp ℝ 2 μ → Lp ℝ 2 μ) N v : Lp ℝ 2 μ) : X → ℝ)
      =ᵐ[μ] birkhoffAverage ℝ φ v N := by
  simp only [birkhoffAverage, birkhoffSum, id_eq]
  refine (Lp.coeFn_smul _ _).trans ?_
  have hi : ∀ n, ((Lp.compMeasurePreservingₗᵢ ℝ φ hφ).toContinuousLinearMap)^[n] v
      =ᵐ[μ] fun x => v (φ^[n] x) := fun n => by
    have h : ((Lp.compMeasurePreservingₗᵢ ℝ φ hφ).toContinuousLinearMap)^[n] v =
        Lp.compMeasurePreserving φ^[n] (hφ.iterate n) v :=
      congrFun (Lp.compMeasurePreserving_iterate hφ n) v
    rw [h]
    exact Lp.coeFn_compMeasurePreserving v (hφ.iterate n)
  filter_upwards [Lp.coeFn_finsetSum (Finset.range N) fun n =>
      ((Lp.compMeasurePreservingₗᵢ ℝ φ hφ).toContinuousLinearMap)^[n] v,
    eventually_countable_forall.2 hi] with x hs hx
  simp only [Pi.smul_apply, hs, Finset.sum_apply, hx]
  rfl

/-- The limits of the averages of a contraction of a Hilbert space depend continuously on the
vector and fix the fixed vectors. -/
theorem exists_continuous_tendsto_birkhoffAverage {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (U : E →L[ℝ] E) (hU : ‖U‖ ≤ 1) :
    ∃ P : E → E, Continuous P ∧ (∀ v, U v = v → P v = v) ∧
      ∀ v, Tendsto (fun N => birkhoffAverage ℝ U (id : E → E) N v) atTop (𝓝 (P v)) :=
  ⟨fun v => (U.eqLocus (1 : E →L[ℝ] E)).orthogonalProjectionOnto v,
    continuous_subtype_val.comp (U.eqLocus (1 : E →L[ℝ] E)).orthogonalProjectionOnto.continuous,
    fun v hv => congrArg Subtype.val
      ((U.eqLocus (1 : E →L[ℝ] E)).orthogonalProjectionOnto_mem_subspace_eq_self ⟨v, hv⟩),
    U.tendsto_birkhoffAverage_orthogonalProjection hU⟩

/-- An invariant measurable set has continuous functions whose averages along the orbits converge
along subsequences almost everywhere to functions converging almost everywhere to its indicator. -/
theorem exists_continuous_birkhoffAverage_tendsto [TopologicalSpace.PseudoMetrizableSpace X]
    [CompactSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (hφ : MeasurePreserving φ μ μ) {A : Set X} (hA : MeasurableSet A) (hinv : φ ⁻¹' A =ᵐ[μ] A) :
    ∃ (g : ℕ → C(X, ℝ)) (N : ℕ → ℕ → ℕ) (l : ℕ → X → ℝ), (∀ i, StrictMono (N i)) ∧
      (∀ᵐ x ∂μ, ∀ i, Tendsto (fun j => birkhoffAverage ℝ φ (g i) (N i j) x) atTop (𝓝 (l i x))) ∧
      ∀ᵐ x ∂μ, Tendsto (fun i => l i x) atTop (𝓝 (A.indicator (fun _ => 1) x)) := by
  classical
  let U : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
    (Lp.compMeasurePreservingₗᵢ ℝ φ hφ).toContinuousLinearMap
  obtain ⟨P, hP, hPfix, hPlim⟩ := exists_continuous_tendsto_birkhoffAverage U
    (U.opNorm_le_bound zero_le_one fun v =>
      ((Lp.norm_compMeasurePreserving v hφ).trans (one_mul _).symm).le)
  let f : Lp ℝ 2 μ := indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℝ)
  have hfx : (f : X → ℝ) =ᵐ[μ] A.indicator fun _ => 1 := indicatorConstLp_coeFn
  clear_value f
  have hUf : U f = Lp.compMeasurePreserving φ hφ f := rfl
  have hf : U f = f := by
    rw [hUf]
    refine Lp.ext ((Lp.coeFn_compMeasurePreserving f hφ).trans ?_)
    refine (hφ.quasiMeasurePreserving.ae_eq_comp hfx).trans ?_
    refine EventuallyEq.trans ?_ hfx.symm
    filter_upwards [indicator_ae_eq_of_ae_eq_set (f := fun _ : X => (1 : ℝ)) hinv] with x hx
    rw [← hx]
    rfl
  have hPf : P f = f := hPfix f hf
  -- continuous functions whose limits of averages tend to the indicator
  have hd : DenseRange (ContinuousMap.toLp 2 μ ℝ : C(X, ℝ) →L[ℝ] Lp ℝ 2 μ) :=
    ContinuousMap.toLp_denseRange ℝ μ ℝ ENNReal.ofNat_ne_top
  choose g₀ hg₀ using fun m : ℕ =>
    Metric.denseRange_iff.1 hd f (1 / ((m : ℝ) + 1)) Nat.one_div_pos_of_nat
  have hg₀' : Tendsto (fun m => P (ContinuousMap.toLp 2 μ ℝ (g₀ m))) atTop (𝓝 f) := by
    have h : Tendsto (fun m => P (ContinuousMap.toLp 2 μ ℝ (g₀ m))) atTop (𝓝 (P f)) :=
      (hP.tendsto f).comp (tendsto_iff_dist_tendsto_zero.2
        (squeeze_zero (fun _ => dist_nonneg) (fun m => (dist_comm _ _).trans_le (hg₀ m).le)
          tendsto_one_div_add_atTop_nhds_zero_nat))
    rwa [hPf] at h
  obtain ⟨ms, -, hms⟩ := (tendstoInMeasure_of_tendsto_Lp hg₀').exists_seq_tendsto_ae
  choose N hN hN' using fun i => (tendstoInMeasure_of_tendsto_Lp
    (hPlim (ContinuousMap.toLp 2 μ ℝ (g₀ (ms i))))).exists_seq_tendsto_ae
  refine ⟨fun i => g₀ (ms i), N, fun i => P (ContinuousMap.toLp 2 μ ℝ (g₀ (ms i))), hN,
    eventually_countable_forall.2 fun i => ?_, ?_⟩
  · have hg : ∀ n : ℕ, (fun x => (ContinuousMap.toLp 2 μ ℝ (g₀ (ms i)) : Lp ℝ 2 μ) (φ^[n] x))
        =ᵐ[μ] fun x => g₀ (ms i) (φ^[n] x) := fun n =>
      (hφ.iterate n).quasiMeasurePreserving.ae_eq_comp
        (ContinuousMap.coeFn_toLp (μ := μ) (p := 2) (𝕜 := ℝ) (g₀ (ms i)))
    filter_upwards [hN' i, eventually_countable_forall.2 hg,
      eventually_countable_forall.2 fun j => coeFn_birkhoffAverage_compMeasurePreserving hφ
        (ContinuousMap.toLp 2 μ ℝ (g₀ (ms i))) (N i j)] with x h1 h2 h3
    refine h1.congr fun j => ?_
    rw [h3 j]
    simp only [birkhoffAverage, birkhoffSum, h2]
  · filter_upwards [hms, hfx] with x hx hfx
    rwa [hfx] at hx

/-- **From invariance under a twist to exact invariance under the closures of powers.**  A
measurable set invariant up to null sets under `φ`, whose iterates move `q y` by the powers of
`c y`, agrees almost everywhere with a measurable set that for every `y` contains `q y` exactly
when it contains the moves of `q y` by the closure of these powers. -/
theorem exists_ae_eq_invariant_closure_powers [CompactSpace X]
    [TopologicalSpace.PseudoMetrizableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (hφ : MeasurePreserving φ μ μ)
    (hone : ∀ y, act (1, y) = y)
    (hpow : ∀ (n : ℕ) (y : Y), ∀ k ∈ closure (range fun m : ℕ => c y ^ m),
      φ^[n] (q (act (k, y))) = q (act (c y ^ n * k, y)))
    {A : Set X} (hA : MeasurableSet A) (hinv : φ ⁻¹' A =ᵐ[μ] A) :
    ∃ B, MeasurableSet B ∧ B =ᵐ[μ] A ∧
      ∀ y, ∀ k ∈ closure (range fun m : ℕ => c y ^ m), q (act (k, y)) ∈ B ↔ q y ∈ B := by
  obtain ⟨g, N, l, hN, hx₁, hx₂⟩ := exists_continuous_birkhoffAverage_tendsto hφ hA hinv
  let a : ℕ → ℕ → X → ℝ := fun i j => birkhoffAverage ℝ φ (g i) (N i j)
  have hmeas : ∀ i j, Measurable (a i j) := fun i j => by
    show Measurable fun x => ((N i j : ℝ))⁻¹ * ∑ n ∈ Finset.range (N i j), g i (φ^[n] x)
    exact (Finset.measurable_sum (Finset.range (N i j)) fun n _ =>
      (g i).continuous.measurable.comp (hφ.measurable.iterate n)).const_mul _
  refine ⟨{x | ∃ d : ℕ, ∃ i₀, ∀ i ≥ i₀, ∃ j₀, ∀ j ≥ j₀, 1 / 2 + 1 / ((d : ℝ) + 1) ≤ a i j x},
    ?_, ?_, fun y k hk => ?_⟩
  · simp only [ofPred_exists, ofPred_forall]
    exact MeasurableSet.iUnion fun d => MeasurableSet.iUnion fun i₀ => MeasurableSet.iInter fun i =>
      MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun j₀ => MeasurableSet.iInter fun j =>
        MeasurableSet.iInter fun _ => measurableSet_le measurable_const (hmeas i j)
  · refine eventuallyEq_set.2 ?_
    filter_upwards [hx₁, hx₂] with x hx hx'
    constructor
    · rintro ⟨d, i₀, h⟩
      by_contra hxA
      rw [indicator_of_notMem hxA] at hx'
      have h3 : (1 / 2 : ℝ) + 1 / ((d : ℝ) + 1) ≤ 0 := ge_of_tendsto hx'
        (eventually_atTop.2 ⟨i₀, fun i hi => ge_of_tendsto (hx i) (eventually_atTop.2 (h i hi))⟩)
      have h4 : (0 : ℝ) < 1 / ((d : ℝ) + 1) := Nat.one_div_pos_of_nat
      linarith
    · intro hxA
      rw [indicator_of_mem hxA] at hx'
      obtain ⟨i₀, hi₀⟩ := eventually_atTop.1
        (hx'.eventually (lt_mem_nhds (a := 3 / 4) (by norm_num)))
      refine ⟨3, i₀, fun i hi => ?_⟩
      obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 ((hx i).eventually (lt_mem_nhds (hi₀ i hi)))
      exact ⟨j₀, fun j hj => le_trans (by norm_num) (hj₀ j hj).le⟩
  · have hdiff : ∀ i, Tendsto (fun j => a i j (q (act (k, y))) - a i j (q y)) atTop (𝓝 0) :=
      fun i => (tendsto_birkhoffAverage_sub_of_mem_closure_powers hone hpow (g i) hk).comp
        (hN i).tendsto_atTop
    constructor <;> rintro ⟨d, i₀, h⟩ <;>
      refine ⟨d + 1, i₀, fun i hi => ?_⟩ <;>
      obtain ⟨j₀, hj₀⟩ := h i hi <;>
      obtain ⟨j₁, hj₁⟩ := Metric.tendsto_atTop.1 (hdiff i)
        (1 / ((d : ℝ) + 1) - 1 / (((d + 1 : ℕ) : ℝ) + 1))
        (sub_pos.2 (Nat.one_div_lt_one_div (Nat.lt_succ_self d))) <;>
      refine ⟨max j₀ j₁, fun j hj => ?_⟩ <;>
      have h1 := hj₀ j (le_of_max_le_left hj) <;>
      have h2 := hj₁ j (le_of_max_le_right hj) <;>
      rw [dist_zero_right, Real.norm_eq_abs, abs_lt] at h2 <;>
      linarith [h2.1, h2.2]

end Goldman.CompactErgodicity
