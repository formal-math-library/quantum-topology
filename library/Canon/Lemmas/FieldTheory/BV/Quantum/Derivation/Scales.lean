/-
Operators on quantum observables from operators at a sequence of scales.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Assembly.Operations
import Canon.Lemmas.FieldTheory.BV.Quantum.EveryScale
import Canon.Lemmas.FieldTheory.BV.Quantum.Product.Bounded

/-!
# Operators on quantum observables from a sequence of scales

Let operators on sequences of functionals be given at the parametrices of a sequence that tends to
zero, and let the flow intertwine them.  Then they are the values at these parametrices of one
operator on the quantum observables.  When the operators enlarge supports less and less it keeps the
observables of every open set, and it takes bounded sets to bounded sets.

## Main definitions

* `BVTheory.Quantisation.IsScaleDerivation`: derivations at a sequence of scales.
* `BVTheory.Quantisation.ofSeries`: the observable with a given value at one scale.
* `BVTheory.Quantisation.scaleMap`: the operator on observables.

## Main results

* `BVTheory.Quantisation.IsScaleDerivation.family_scaleMap`: its values at the scales.
* `BVTheory.Quantisation.IsScaleDerivation.isBoundedObservables_scaleMap`: it is bounded.
-/

open scoped Manifold ContDiff
open Set Filter

noncomputable section

universe u

namespace BVTheory.Quantisation

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T} (I : Quantisation G)

/-- The operators `D j` on classical observables form a derivation of degree `k` of the quantum
observables at the parametrices `Φ j`: each is a derivation of the product given by vector fields of
degree at most one in the fields, the flow from the first parametrix to the others intertwines them,
and they enlarge supports less and less. -/
structure IsScaleDerivation (Φ : ℕ → Parametrix G) (k : ℤ)
    (D : ℕ → Jet T.bundle →ₗ[ℝ] Jet T.bundle) : Prop where
  /-- Observables go to observables. -/
  mem : ∀ j p X, IsClassicalObservable univ p X → IsClassicalObservable univ (p + k) (D j X)
  /-- The Leibniz rule. -/
  map_mul : ∀ j p q X Y, IsClassicalObservable univ p X → IsClassicalObservable univ q Y →
    D j (observableMul X Y) = observableMul (D j X) Y + (k * p).negOnePow • observableMul X (D j Y)
  /-- A value is one of at most two coefficients, at smooth arrays. -/
  apply_eq : ∀ j m (w : Kernel T.bundle m), IsTestKernel w →
    ∃ (v : Kernel T.bundle (1 + m)) (v' : Kernel T.bundle m), IsSmoothKernel v ∧ IsSmoothKernel v' ∧
      ∀ p X, IsClassicalObservable univ p X → D j X m w = X (1 + m) v + X m v'
  /-- The flow intertwines the operators. -/
  isObservableFlow : ∀ j P, IsPropagatorDifference (Φ 0) (Φ j) P → ∀ p (X Y : Series T.bundle),
    (∀ i, IsClassicalObservable univ p (X i)) → IsObservableFlow P (I.interaction (Φ 0)) X Y →
      IsObservableFlow P (I.interaction (Φ 0)) (fun i => D 0 (X i)) fun i => D j (Y i)
  /-- Supports grow less and less. -/
  support : ∀ (m : ℕ) (U C : Set M), IsOpen U → IsCompact C → C ⊆ U → ∃ C' ⊆ U, IsCompact C' ∧
    ∀ᶠ j in atTop, ∀ p X, IsClassicalObservable univ p X →
      (∀ l ≤ 1 + m, distSupport (X l) ⊆ univ.pi fun _ => C) →
        distSupport (D j X m) ⊆ univ.pi fun _ => C'

/-- The observable on the manifold with the series `A` as its value at the parametrix `Φ`. -/
def ofSeries (Φ : Parametrix G) (A : Series T.bundle) : QuantumSeries G :=
  Classical.epsilon fun O => (∃ q, I.IsObservable univ q O.family) ∧ O.family Φ = A

/-- The observable on the manifold whose value at the parametrix `Φ` is that of the operator `D`. -/
def scaleMap (Φ : Parametrix G) (D : Jet T.bundle →ₗ[ℝ] Jet T.bundle) (O : QuantumSeries G) :
    QuantumSeries G :=
  I.ofSeries Φ fun i => D (O.family Φ i)

variable {I} [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [BorelSpace M]
  {Φ : ℕ → Parametrix G} {k p : ℤ} {D : ℕ → Jet T.bundle →ₗ[ℝ] Jet T.bundle} {O : QuantumSeries G}
  {U : Set M}

/-- Observables with the same value at one parametrix are equal. -/
theorem IsObservable.ext_of_family_eq {V W : Set M} {q : ℤ} {O' : QuantumSeries G}
    {Ψ : Parametrix G} (hO : I.IsObservable V p O.family) (hO' : I.IsObservable W q O'.family)
    (h : O.family Ψ = O'.family Ψ) : O = O' :=
  funext fun _ => funext fun Θ => hO.apply_eq_of_scale exists_isPropagatorDifference hO' Θ Ψ
    fun b _ w _ => congrFun (congrFun (congrFun h b.1) b.2) w

/-- The observable of a series of classical observables. -/
theorem ofSeries_spec (Ψ : Parametrix G) {A : Series T.bundle}
    (hA : ∀ i, IsClassicalObservable univ p (A i)) :
    I.IsObservable univ p (I.ofSeries Ψ A).family ∧ (I.ofSeries Ψ A).family Ψ = A := by
  obtain ⟨Q, hQ, hQ0⟩ := I.exists_isObservable_family_eq Ψ hA
  obtain ⟨⟨q, hq⟩, h0⟩ := Classical.epsilon_spec (p := fun O : QuantumSeries G =>
    (∃ q, I.IsObservable univ q O.family) ∧ O.family Ψ = A) ⟨Q, ⟨_, hQ⟩, hQ0⟩
  have e : Q = I.ofSeries Ψ A := hQ.ext_of_family_eq hq (hQ0.trans h0.symm)
  exact ⟨e ▸ hQ, h0⟩

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [BorelSpace M] in
/-- An observable whose supports over compacts lie in an open set is one on this set. -/
theorem IsObservable.of_hasSupportsOverCompacts {V : Set M} (hO : I.IsObservable V p O.family)
    (hU : IsOpen U) (h : HasSupportsOverCompacts U ({O} : Set (QuantumSeries G))) :
    I.IsObservable U p O.family where
  isOpen := hU
  isDistribution := hO.isDistribution
  isSymmetric := hO.isSymmetric
  isOfDegree := hO.isOfDegree
  hasCompactSupportIn := hO.hasCompactSupportIn
  isObservableFlow := hO.isObservableFlow
  support i m := by
    obtain ⟨C, hCU, hC, W, K, hW, -, hs⟩ := h (i, m)
    exact ⟨C, hCU, hC, W, hW, fun Φ hΦ => hs O rfl Φ (inter_subset_left.trans hΦ)⟩

namespace IsScaleDerivation

variable (h : I.IsScaleDerivation Φ k D)
include h

/-- The value at the first parametrix. -/
theorem scaleMap_spec (hO : I.IsObservable univ p O.family) :
    I.IsObservable univ (p + k) (I.scaleMap (Φ 0) (D 0) O).family ∧
      (I.scaleMap (Φ 0) (D 0) O).family (Φ 0) = fun i => D 0 (O.family (Φ 0) i) :=
  ofSeries_spec (Φ 0) fun i => h.mem 0 p _ (hO.isClassicalObservable (Φ 0) i)

/-- **The values at all parametrices of the sequence.** -/
theorem family_scaleMap (hO : I.IsObservable univ p O.family) (j i : ℕ) :
    (I.scaleMap (Φ 0) (D 0) O).family (Φ j) i = D j (O.family (Φ j) i) := by
  obtain ⟨hQ, h0⟩ := h.scaleMap_spec hO
  obtain ⟨P, hP⟩ := exists_isPropagatorDifference (Φ 0) (Φ j)
  have h1 := h.isObservableFlow j P hP p _ _ (hO.isClassicalObservable (Φ 0))
    (hO.isObservableFlow (Φ 0) (Φ j) P hP)
  rw [← h0] at h1
  exact congrFun ((hQ.isObservableFlow (Φ 0) (Φ j) P hP).unique h1) i

/-- **Supports of the values** for observables with supports in common. -/
theorem hasSupportsOverCompacts_scaleMap (hΦ : TendsToZero Φ) (hU : IsOpen U)
    {B : Set (QuantumSeries G)} (hB : B ⊆ {O | I.IsObservable univ p O.family})
    (hs : HasSupportsOverCompacts U B) :
    HasSupportsOverCompacts U (I.scaleMap (Φ 0) (D 0) '' B) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  refine I.hasSupportsOverCompacts_of_tendsToZero
    (exists_difference_supported exists_isPropagatorDifference) (fun _ => G.exists_isWithin) hΦ hU
    (U' := univ) (p := p + k) ?_ fun b => ?_
  · rintro _ ⟨O, hO, rfl⟩
    exact (h.scaleMap_spec (hB hO)).1
  · choose C hCU hC W K hW hK hs using fun l : Finset.range (2 + b.2) => hs (b.1, l)
    obtain ⟨C', hC'U, hC', hev⟩ := h.support b.2 U (⋃ l, C l) hU (isCompact_iUnion hC)
      (iUnion_subset hCU)
    refine ⟨C', hC'U, hC', ?_⟩
    filter_upwards [hev, eventually_all.2 fun l => hΦ _ _ (hW l) (hK l)] with j hj hjl
    rintro _ ⟨O, hO, rfl⟩
    show distSupport ((I.scaleMap (Φ 0) (D 0) O).family (Φ j) b.1 b.2) ⊆ _
    rw [h.family_scaleMap (hB hO)]
    refine hj p _ ((hB hO).isClassicalObservable (Φ j) b.1) fun l hl => ?_
    have hl' : l ∈ Finset.range (2 + b.2) := Finset.mem_range.2 (by omega)
    exact (hs ⟨l, hl'⟩ O hO (Φ j) (hjl ⟨l, hl'⟩)).trans (pi_mono fun _ _ => subset_iUnion C _)

/-- **Observables on an open set go to observables on it.** -/
theorem isObservable_scaleMap (hΦ : TendsToZero Φ) (hO : I.IsObservable U p O.family) :
    I.IsObservable U (p + k) (I.scaleMap (Φ 0) (D 0) O).family := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  have hO' := hO.mono isOpen_univ (subset_univ U)
  refine (h.scaleMap_spec hO').1.of_hasSupportsOverCompacts hO.isOpen ?_
  have h1 := h.hasSupportsOverCompacts_scaleMap hΦ hO.isOpen (B := {O}) (fun _ h => h ▸ hO')
    (I.hasSupportsOverCompacts_singleton (exists_difference_supported exists_isPropagatorDifference)
      (fun _ => G.exists_isWithin) hO.isOpen hO)
  rwa [image_singleton] at h1

/-- **Bounded sets of observables go to bounded sets.** -/
theorem isBoundedObservables_scaleMap (hΦ : TendsToZero Φ) (hU : IsOpen U)
    {B : Set (QuantumSeries G)} (hB : B ⊆ {O | I.IsObservable U p O.family})
    (hb : IsBoundedObservables U B) :
    IsBoundedObservables U (I.scaleMap (Φ 0) (D 0) '' B) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  have hP := exists_difference_supported (G := G) exists_isPropagatorDifference
  have hB' : B ⊆ {O | I.IsObservable univ p O.family} := fun O hO =>
    (hB hO).mono isOpen_univ (subset_univ U)
  have hs := h.hasSupportsOverCompacts_scaleMap hΦ hU hB' hb.2
  have hDB : I.scaleMap (Φ 0) (D 0) '' B ⊆ {O | I.IsObservable U (p + k) O.family} := by
    rintro _ ⟨O, hO, rfl⟩
    exact h.isObservable_scaleMap hΦ (hB hO)
  refine ⟨fun a Ψ w hw => ?_, hs⟩
  obtain ⟨P, hPd⟩ := exists_isPropagatorDifference (Φ 0) Ψ
  refine I.exists_bound_of_scale hPd hPd.isContractionKernel hDB a
    (fun b _ => I.exists_common_compact hP (fun _ => G.exists_isWithin) hDB hs b (Φ 0))
    (fun b _ u hu => ?_) hw
  obtain ⟨v, v', hv, hv', hD⟩ := h.apply_eq 0 b.2 u hu
  have hbd : ∀ {l : ℕ} {s : Kernel T.bundle l}, IsSmoothKernel s →
      ∃ c : ℝ, ∀ O ∈ B, |O.family (Φ 0) b.1 l s| ≤ c := fun {l s} hs => by
    obtain ⟨L, hL, hLs⟩ := I.exists_common_compact hP (fun _ => G.exists_isWithin) hB hb.2 (b.1, l)
      (Φ 0)
    exact exists_bound_smoothKernel (S := B) (F := fun O => O.family (Φ 0) b.1 l)
      (fun O hO => (hB hO).isDistribution (Φ 0) b.1 l) (isCompact_univ_pi fun _ => hL) hLs
      (hb.1 (b.1, l) (Φ 0)) hs
  obtain ⟨c, hc⟩ := hbd hv
  obtain ⟨c', hc'⟩ := hbd hv'
  refine ⟨c + c', ?_⟩
  rintro _ ⟨O, hO, rfl⟩
  show |(I.scaleMap (Φ 0) (D 0) O).family (Φ 0) b.1 b.2 u| ≤ _
  rw [h.family_scaleMap (hB' hO), hD p _ ((hB hO).isClassicalObservable (Φ 0) b.1)]
  exact (abs_add_le _ _).trans (add_le_add (hc O hO) (hc' O hO))

end IsScaleDerivation

end BVTheory.Quantisation
