/-
The parts of low weight of the observables of a free theory.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Convenient.Dual
import Canon.Lemmas.FieldTheory.BV.Quantum.Derivation.Scales
import Canon.Lemmas.FieldTheory.BV.Quantum.Free.Flow

/-!
# The parts of low weight of observables

With `ħ` of weight two the flow of the observables of a free theory keeps the weights.  So the part
of weight less than a bound is an observable.  It has finitely many coefficients, with supports in
one compact set, and a bounded linear form depends on one of these parts only.

## Main definitions

* `BVTheory.QuantumSeries.truncate`: the parts.

## Main results

* `BVTheory.GaugeFixing.isObservable_truncate`: they are observables.
* `BVTheory.GaugeFixing.exists_compact_truncate`: their supports.
* `BVTheory.GaugeFixing.exists_dual_truncate`: bounded linear forms.
-/

open scoped Manifold ContDiff
open Set Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

section

variable {E : FieldBundle n M} {P : Kernel E 2}

/-- A coefficient of an iterated contraction depends on one coefficient. -/
theorem iterate_observableContract_congr {A B : Jet E} (j : ℕ) {m : ℕ}
    (h : ∀ k, k = 2 * j + m → A k = B k) :
    (observableContract P)^[j] A m = (observableContract P)^[j] B m := by
  induction j generalizing m with
  | zero => exact h m (by simp)
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', observableContract,
      observableContract, ih fun k hk => h k (by omega)]

/-- The exponential keeps the weights. -/
theorem expContract_truncate (N : ℕ) (X : Series E) :
    expContract P (fun i m => if 2 * i + m < N then X i m else 0) =
      fun i m => if 2 * i + m < N then expContract P X i m else 0 := by
  have h0 : ∀ j, (observableContract P)^[j] 0 = 0 := fun j => by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih]
      simpa using observableContract_smul P 0 0
  funext i m
  simp only [expContract, Finset.sum_apply, Pi.smul_apply]
  split_ifs with h
  · refine Finset.sum_congr rfl fun p hp => congrArg _ (iterate_observableContract_congr _ ?_)
    intro k hk
    have := mem_antidiagonal.1 hp
    exact if_pos (by omega)
  · refine Finset.sum_eq_zero fun p hp => ?_
    rw [iterate_observableContract_congr (B := 0) _ fun k hk => ?_, h0]
    · exact smul_zero _
    · have := mem_antidiagonal.1 hp
      exact if_neg (by omega)

end

variable [MeasurableSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T}

/-- The part of a series of weight less than `N`, where `ħ` has weight two. -/
def QuantumSeries.truncate (N : ℕ) (O : QuantumSeries G) : QuantumSeries G := fun a Φ =>
  if 2 * a.1 + a.2 < N then O a Φ else 0

variable [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [BorelSpace M]
  (h : T.interaction = 0) {O : QuantumSeries G} {U : Set M} {p : ℤ}

namespace GaugeFixing

/-- **The parts of low weight are observables.** -/
theorem isObservable_truncate (N : ℕ) (hO : (G.freeQuantisation h).IsObservable U p O.family) :
    (G.freeQuantisation h).IsObservable U p (O.truncate N).family := by
  have hmem : ∀ Φ i, IsClassicalObservable univ p ((O.truncate N).family Φ i) := fun Φ i =>
    isClassicalObservable_of_coeff fun k => by
      show (if 2 * i + k < N then O (i, k) Φ else 0) ∈ _
      split_ifs
      · exact (hO.isClassicalObservable Φ i).coeff k
      · exact Submodule.zero_mem _
  refine ⟨hO.isOpen, fun Φ i => (hmem Φ i).isDistribution, fun Φ i => (hmem Φ i).isSymmetric,
    fun Φ i => (hmem Φ i).isOfDegree, fun Φ i => (hmem Φ i).hasCompactSupportIn,
    fun Φ Ψ P hP => (isObservableFlow_zero_iff hP.isContractionKernel (hmem Φ)).2 ?_, fun i k => ?_⟩
  · have h1 := G.family_eq_expContract h (hO.mono isOpen_univ (subset_univ U)) hP
    refine (funext₂ fun i m => ?_).trans (expContract_truncate N (O.family Φ)).symm
    rw [← h1]
    rfl
  · obtain ⟨C, hCU, hC, W, hW, hs⟩ := hO.support i k
    refine ⟨C, hCU, hC, W, hW, fun Φ hΦ => ?_⟩
    show distSupport (if 2 * i + k < N then O (i, k) Φ else 0) ⊆ _
    split_ifs
    · exact hs Φ hΦ
    · exact distSupport_zero.trans_subset (empty_subset _)

/-- **The parts of low weight have their supports over one compact set.** -/
theorem exists_compact_truncate (N : ℕ) (hO : (G.freeQuantisation h).IsObservable U p O.family) :
    ∃ C ⊆ U, IsCompact C ∧ ∀ V, IsOpen V → C ⊆ V →
      (G.freeQuantisation h).IsObservable V p (O.truncate N).family := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  choose C hCU hC W K hW hK hs using (G.freeQuantisation h).hasSupportsOverCompacts_singleton
    (exists_difference_supported exists_isPropagatorDifference)
    (fun _ => G.exists_isWithin) hO.isOpen hO
  obtain ⟨s, hs'⟩ := exists_finset_weight_le N
  refine ⟨⋃ a ∈ s, C a, iUnion₂_subset fun a _ => hCU a, s.isCompact_biUnion fun a _ => hC a,
    fun V hV hCV => ((isObservable_truncate h N hO).mono isOpen_univ
      (subset_univ U)).of_hasSupportsOverCompacts hV fun a => ⟨⋃ a ∈ s, C a, hCV,
        s.isCompact_biUnion fun a _ => hC a, W a, K a, hW a, hK a, ?_⟩⟩
  rintro _ rfl Φ hΦ
  show distSupport (if 2 * a.1 + a.2 < N then O a Φ else 0) ⊆ _
  split_ifs with ha
  · exact (hs a O rfl Φ hΦ).trans (pi_mono fun _ _ => subset_biUnion_of_mem (u := C) (hs' a ha.le))
  · exact distSupport_zero.trans_subset (empty_subset _)

/-- **A bounded linear form depends on a part of low weight only.** -/
theorem exists_dual_truncate (hU : IsOpen U) {φ : QuantumSeries G → ℝ}
    (hφ : φ ∈ (G.freeQuantisation h).observablesDual U p) : ∃ N, ∀ O : QuantumSeries G,
      (G.freeQuantisation h).IsObservable U p O.family → φ (O.truncate N) = φ O := by
  by_contra! hn
  choose O hO hne using hn
  have hS := (G.freeQuantisation h).isConvenientOn_eval (p := p) exists_isPropagatorDifference
    (fun _ => G.exists_isWithin) hU
  let R : ℕ → QuantumSeries G := fun N => O N + (-1 : ℝ) • (O N).truncate N
  have hR : ∀ N, (G.freeQuantisation h).IsObservable U p (R N).family := fun N =>
    hS.add_mem _ (hO N) _ (hS.smul_mem _ _ (isObservable_truncate h N (hO N)))
  have hφR : ∀ N, φ (R N) ≠ 0 := fun N => by
    rw [hφ.1 _ (hO N) _ (hS.smul_mem _ _ (isObservable_truncate h N (hO N))),
      hφ.2.1 _ _ (isObservable_truncate h N (hO N)), neg_one_mul, ← sub_eq_add_neg]
    exact sub_ne_zero.2 (hne N).symm
  let Y : ℕ → QuantumSeries G := fun N => (N / φ (R N)) • R N
  have hY : range Y ⊆ {O | (G.freeQuantisation h).IsObservable U p O.family} := by
    rintro _ ⟨N, rfl⟩
    exact hS.smul_mem _ _ (hR N)
  have hb : IsScalarlyBounded (ObservableProbe.eval (G := G) (U := U)) (range Y) := fun q => by
    refine ⟨∑ N ∈ range (2 * q.index.1 + q.index.2 + 1), |q.eval (Y N)|, ?_⟩
    rintro _ ⟨N, rfl⟩
    by_cases hN : N < 2 * q.index.1 + q.index.2 + 1
    · exact single_le_sum (f := fun N => |q.eval (Y N)|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 hN)
    · have e : q.eval (Y N) = 0 := by
        refine finsum_eq_zero_of_forall_eq_zero fun j => ?_
        show N / φ (R N) * (O N q.index _ _ + -1 * (O N).truncate N q.index _ _) = 0
        rw [QuantumSeries.truncate, if_pos (by omega)]
        ring
      rw [e, abs_zero]
      exact sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨c, hc⟩ := hφ.2.2 _ hY ((Quantisation.isScalarlyBounded_eval_iff_isBoundedObservables _
    exists_isPropagatorDifference (fun _ => G.exists_isWithin) hU hY).1 hb)
  obtain ⟨N, hN⟩ := exists_nat_gt c
  have h1 := hc _ ⟨N, rfl⟩
  rw [hφ.2.1 _ _ (hR N), div_mul_cancel₀ _ (hφR N), Nat.abs_cast] at h1
  exact hN.not_ge h1

end GaugeFixing

end BVTheory
