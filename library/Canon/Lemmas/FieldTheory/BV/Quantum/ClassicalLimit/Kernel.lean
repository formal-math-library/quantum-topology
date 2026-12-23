/-
Observables with classical limit zero are multiples of `ħ`.
-/
import Canon.Lemmas.FieldTheory.BV.LocalOrder.Quantisation
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalLimit.Limit
import Canon.Lemmas.FieldTheory.BV.Quantum.FlatComplete
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.Shrinking

/-!
# The kernel of the classical limit

In order zero in `ħ` the flow of observables is triangular in the polynomial degree, so the lowest
coefficient of order zero is the same at every scale and equals its classical limit.  So an
observable with limit zero has no coefficients of order zero, and the shifted series is again an
observable, of which it is `ħ` times.

## Main results

* `BVTheory.seriesCross_zero_eq_zero`: the cross terms of order zero.
* `BVTheory.QuantisationOf.IsObservable.apply_zero_eq`: the lowest coefficient of order zero.
* `BVTheory.QuantisationOf.exists_eq_X_smul`: division by `ħ`.
* `BVTheory.QuantisationOf.exists_eq_X_smul_of_limitOf_eq_zero`: the kernel.
-/

open scoped Manifold ContDiff Topology
open Set Filter
open TopologicalSpace (Opens)

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M}

/-- **In order zero the cross terms with an interaction see only lower coefficients.** -/
theorem seriesCross_zero_eq_zero {P : Kernel E 2} {A B : Series E} (hA : IsInteraction A) {l : ℕ}
    (h : ∀ k < l, B 0 k = 0) : seriesCross P A B 0 l = 0 := by
  classical
  rw [seriesCross_congr hA (B' := Function.update B 0 0) fun j k hjk => ?_]
  · funext w
    simp only [seriesCross, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      Function.update_self, jetCross, Finset.sum_apply, castFunctional, Pi.zero_apply,
      crossContract_zero_right P (hA.isDistribution 0 _), Finset.sum_const_zero]
  rcases eq_or_ne j 0 with rfl | hj
  · rw [Function.update_self, h k (by omega)]
    rfl
  · rw [Function.update_of_ne hj]

namespace QuantisationOf

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {T : ClassicalTheory n M} {G : GaugeFixing T} {S₀ : Jet T.bundle} (I : QuantisationOf G S₀)
  {U : Set M} {p : ℤ} {O : QuantumSeries G}

/-- **The lowest coefficient of order zero does not flow.** -/
theorem IsObservable.apply_zero_eq (hO : I.IsObservable U p O.family) {m : ℕ}
    (h : ∀ l < m, ∀ Φ : Parametrix G, O (0, l) Φ = 0) (Φ Ψ : Parametrix G) :
    O (0, m) Φ = O (0, m) Ψ := by
  classical
  obtain ⟨P, hPd⟩ := exists_isPropagatorDifference Φ Ψ
  have hP := hPd.isContractionKernel
  obtain ⟨γ, hγ0, -, hγ, hdγ⟩ := I.isRGFlow Φ Ψ P hPd
  have hterm : ∀ j l, O.family Φ j l ∈ observableTerms T.bundle l univ p := fun j l =>
    ⟨hO.isDistribution Φ j l, hO.hasCompactSupportIn Φ j l, hO.isSymmetric Φ j l,
      hO.isOfDegree Φ j l⟩
  obtain ⟨η, hη0, hη1, hη, hdη⟩ :=
    (hO.isObservableFlow Φ Ψ P hPd).exists_path hP hγ0 hγ hdγ hterm
  suffices key : ∀ l, l ≤ m → ∀ t, η t 0 l = η 0 0 l by
    show O.family Φ 0 m = O.family Ψ 0 m
    rw [← hη1, key m le_rfl 1, hη0]
  intro l
  induction l using Nat.strong_induction_on with
  | _ l ih =>
  intro hl t
  refine (hη t 0 l).1.ext_testKernel (hη 0 0 l).1 (hη t 0 l).2.1.isCompact_distSupport
    (hη 0 0 l).2.1.isCompact_distSupport fun w hw => ?_
  refine eq_of_hasDerivAt_eq (f := fun t => η t 0 l w) (g := fun _ => η 0 0 l w) (hdη 0 l w hw)
    (fun s => ?_) rfl t
  refine (hasDerivAt_const s (η 0 0 l w)).congr_deriv ?_
  -- in order zero the cross terms see only lower coefficients, which vanish
  rw [seriesCross_zero_eq_zero (hγ s) fun k hk => by
    rw [ih k (by omega) (by omega) s, hη0]
    exact h k (by omega) Φ]
  exact (add_zero _).symm

/-- **Division by `ħ`**: an observable without coefficients of order zero is `ħ` times one. -/
theorem exists_eq_X_smul (hO : I.IsObservable U p O.family)
    (h : ∀ k, ∀ Φ : Parametrix G, O (0, k) Φ = 0) :
    ∃ O' : QuantumSeries G, I.IsObservable U p O'.family ∧
      O = (PowerSeries.X : PowerSeries ℝ) • O' := by
  let O' : QuantumSeries G := fun a => O (a.1 + 1, a.2)
  refine ⟨O', ⟨hO.isOpen, fun Φ i k => hO.isDistribution Φ (i + 1) k,
    fun Φ i k => hO.isSymmetric Φ (i + 1) k, fun Φ i k => hO.isOfDegree Φ (i + 1) k,
    fun Φ i k => hO.hasCompactSupportIn Φ (i + 1) k,
    fun Φ Ψ P hPd => ?_, fun i k => hO.support (i + 1) k⟩, ?_⟩
  · have hP := hPd.isContractionKernel
    obtain ⟨γ, hγ0, -, hγ, hdγ⟩ := I.isRGFlow Φ Ψ P hPd
    have hterm : ∀ j l, O.family Φ j l ∈ observableTerms T.bundle l univ p := fun j l =>
      ⟨hO.isDistribution Φ j l, hO.hasCompactSupportIn Φ j l, hO.isSymmetric Φ j l,
        hO.isOfDegree Φ j l⟩
    obtain ⟨η, hη0, hη1, hη, hdη⟩ :=
      (hO.isObservableFlow Φ Ψ P hPd).exists_path hP hγ0 hγ hdγ hterm
    -- the path has no coefficients of order zero
    have hzero : ∀ l t, η t 0 l = 0 := by
      intro l
      induction l using Nat.strong_induction_on with
      | _ l ih =>
      intro t
      refine (hη t 0 l).1.ext_testKernel (Submodule.zero_mem (observableTerms T.bundle l univ p)).1
        (hη t 0 l).2.1.isCompact_distSupport (by simp [distSupport_zero]) fun w hw => ?_
      refine eq_of_hasDerivAt_eq (f := fun t => η t 0 l w) (g := fun _ => 0) (hdη 0 l w hw)
        (fun s => (hasDerivAt_const s (0 : ℝ)).congr_deriv ?_) ?_ t
      · rw [seriesCross_zero_eq_zero (hγ s) fun k hk => ih k hk s]
        exact (add_zero _).symm
      · exact congrFun ((congrFun (congrFun hη0 0) l).trans (h l Φ)) w
    refine ⟨γ, fun t i l => η t (i + 1) l, hγ0, hγ, fun i l w _ => ?_,
      funext fun i => funext fun l => congrFun (congrFun hη1 (i + 1)) l,
      fun t i l => ⟨(hη t (i + 1) l).1, (hη t (i + 1) l).2.2.1, (hη t (i + 1) l).2.1⟩, hdγ,
      fun i l w hw t => (hdη (i + 1) l w hw t).congr_deriv ?_⟩
    · exact congrFun (congrFun (congrFun hη0 (i + 1)) l) w
    · refine congrArg₂ (· + ·) ?_ ?_
      · rcases i with _ | i
        · show contract P (η t 0 (2 + l)) w = 0
          simp [hzero, contract]
        · rfl
      · simp only [seriesCross, Finset.sum_apply]
        rw [Finset.Nat.sum_antidiagonal_succ' (n := i)
          (f := fun q => jetCross P (γ t q.1) (η t q.2) l w)]
        have h0 : η t 0 = 0 := funext fun l => hzero l t
        simp only [h0, jetCross, Finset.sum_apply, castFunctional, Pi.zero_apply,
          crossContract_zero_right P ((hγ t).isDistribution _ _), Finset.sum_const_zero, zero_add]
  · funext ⟨i, k⟩
    rcases i with _ | i
    · rw [← pow_one (PowerSeries.X : PowerSeries ℝ),
        QuantumSeries.X_pow_smul_of_lt _ (a := (0, k)) Nat.zero_lt_one]
      exact funext fun Φ => h k Φ
    · rw [Nat.add_comm i 1, ← pow_one (PowerSeries.X : PowerSeries ℝ),
        QuantumSeries.X_pow_smul_add]
      show O (1 + i, k) = O (i + 1, k)
      rw [Nat.add_comm]

/-- **Observables with classical limit zero are multiples of `ħ`.** -/
theorem exists_eq_X_smul_of_limitOf_eq_zero
    (hwithin : ∀ W : Set (Fin 2 → M), IsDiagonalNhd W → ∃ Φ : Parametrix G, Φ.IsWithin W)
    {U : Opens M} (hO : I.IsObservable U p O.family) (h0 : I.limitOf O = 0) :
    ∃ O' : QuantumSeries G, I.IsObservable U p O'.family ∧
      O = (PowerSeries.X : PowerSeries ℝ) • O' := by
  obtain ⟨o, ho, hl⟩ := I.exists_isClassicalLimit hwithin U.isOpen hO
  rw [I.limitOf_eq ho hl] at h0
  obtain ⟨Φs, hΦs, hΦsp⟩ := exists_tendsToZero_parametrices G
  refine I.exists_eq_X_smul hO fun k => ?_
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro Φ
  refine (hO.isDistribution Φ 0 k).ext_testKernel
    (Submodule.zero_mem (observableTerms T.bundle k univ p)).1
    (hO.hasCompactSupportIn Φ 0 k).isCompact_distSupport (by simp [distSupport_zero]) fun w hw => ?_
  refine tendsto_nhds_unique ?_ (h0 ▸ hl Φs hΦs hΦsp k w hw)
  refine (tendsto_const_nhds (x := O (0, k) Φ w)).congr fun j => ?_
  exact congrFun (IsObservable.apply_zero_eq I hO ih Φ (Φs j)) w

end QuantisationOf

end BVTheory

/-! ### The quantisations of a theory -/

namespace BVTheory.Quantisation

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M}
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M]
  [BorelSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T} (I : Quantisation G)
  {U : Set M} {p : ℤ} {O : QuantumSeries G}

/-- **Observables with classical limit zero are multiples of `ħ`.** -/
theorem exists_eq_X_smul_of_limitOf_eq_zero
    (hwithin : ∀ W : Set (Fin 2 → M), IsDiagonalNhd W → ∃ Φ : Parametrix G, Φ.IsWithin W)
    {U : Opens M} (hO : I.IsObservable U p O.family) (h0 : I.limitOf O = 0) :
    ∃ O' : QuantumSeries G, I.IsObservable U p O'.family ∧
      O = (PowerSeries.X : PowerSeries ℝ) • O' := by
  rw [I.isObservable_eq] at *
  exact I.toQuantisationOf.exists_eq_X_smul_of_limitOf_eq_zero hwithin hO h0

end BVTheory.Quantisation
