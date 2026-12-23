/-
Bounded sets of classical observables lift to bounded sets of quantum observables.
-/
import Canon.Lemmas.FieldTheory.BV.LocalOrder.Quantisation
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalLimit.LinearLift

/-!
# Bounded lifts of classical observables

In each degree the members of a bounded set of classical observables have their supports in one
compact set.  So the linear lifts of the observables with such supports take the set to a bounded
set of quantum observables with the given classical limits.

## Main results

* `BVTheory.QuantisationOf.exists_bounded_lift`: bounded lifts of bounded sets.
* `BVTheory.QuantisationOf.exists_bounded_lift_of_lt`: those of sets without low coefficients.
-/

open scoped Manifold ContDiff
open MeasureTheory Set
open TopologicalSpace (Opens)

noncomputable section

universe u

namespace BVTheory.QuantisationOf

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {T : ClassicalTheory n M} {G : GaugeFixing T} {S₀ : Jet T.bundle} (I : QuantisationOf G S₀)
  (hwithin : ∀ W : Set (Fin 2 → M), IsDiagonalNhd W → ∃ Φ : Parametrix G, Φ.IsWithin W)
include hwithin

/-- **Bounded lifts of low weight zero**: the members of a bounded set of classical observables
without coefficients of degree below `N` are the classical limits of quantum observables without
coefficients of weight below `N`, which form a bounded set. -/
theorem exists_bounded_lift_of_lt (U : Opens M) (p : ℤ) (N₀ : ℕ) {B : Set (Jet T.bundle)}
    (hB : B ⊆ {O | IsClassicalObservable (U : Set M) p O})
    (hbd : IsScalarlyBounded (observableValue (U : Set M)) B)
    (hB₀ : ∀ o ∈ B, ∀ k < N₀, o k = 0) :
    ∃ O : Jet T.bundle → QuantumSeries G, (∀ o ∈ B, I.IsObservable U p (O o).family ∧
        I.limitOf (O o) = o ∧ ∀ a : ℕ × ℕ, 2 * a.1 + a.2 < N₀ → O o a = 0) ∧
      IsScalarlyBounded (ObservableProbe.eval (G := G) (U := (U : Set M))) (O '' B) := by
  choose C hCU hC hs using exists_common_support U.isOpen hB hbd
  obtain ⟨L, hL, hLb⟩ := I.exists_linear_lift hwithin U p hC hCU
  refine ⟨L, fun o ho => ?_, hLb B (fun o ho => ⟨hB ho, fun k => hs k o ho⟩) hbd⟩
  obtain ⟨h1, h2, h3⟩ := hL o (hB ho) fun k => hs k o ho
  exact ⟨h1, h2, fun a ha => h3 a fun k hk => hB₀ o ho k (hk.trans_lt ha)⟩

/-- **Bounded lifts**: a bounded set of classical observables is the set of classical limits of a
bounded set of quantum observables. -/
theorem exists_bounded_lift (U : Opens M) (p : ℤ) {B : Set (Jet T.bundle)}
    (hB : B ⊆ {O | IsClassicalObservable (U : Set M) p O})
    (hbd : IsScalarlyBounded (observableValue (U : Set M)) B) :
    ∃ A ⊆ {O | I.IsObservable U p O.family},
      IsScalarlyBounded (ObservableProbe.eval (G := G) (U := (U : Set M))) A ∧
        I.limitOf '' A = B := by
  obtain ⟨O, hO, hOb⟩ := I.exists_bounded_lift_of_lt hwithin U p 0 hB hbd fun _ _ _ h =>
    absurd h (Nat.not_lt_zero _)
  refine ⟨O '' B, ?_, hOb, ?_⟩
  · rintro _ ⟨o, ho, rfl⟩
    exact (hO o ho).1
  · rw [image_image]
    exact (image_congr fun o ho => (hO o ho).2.1).trans (image_id' B)

end BVTheory.QuantisationOf

/-! ### The quantisations of a theory -/

namespace BVTheory.Quantisation

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] [SecondCountableTopology M] [MeasurableSpace M]
  [BorelSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T} (I : Quantisation G)
  (hwithin : ∀ W : Set (Fin 2 → M), IsDiagonalNhd W → ∃ Φ : Parametrix G, Φ.IsWithin W)
include hwithin

/-- **Bounded lifts**: a bounded set of classical observables is the set of classical limits of a
bounded set of quantum observables. -/
theorem exists_bounded_lift (U : Opens M) (p : ℤ) {B : Set (Jet T.bundle)}
    (hB : B ⊆ {O | IsClassicalObservable (U : Set M) p O})
    (hbd : IsScalarlyBounded (observableValue (U : Set M)) B) :
    ∃ A ⊆ {O | I.IsObservable U p O.family},
      IsScalarlyBounded (ObservableProbe.eval (G := G) (U := (U : Set M))) A ∧
        I.limitOf '' A = B := by
  rw [I.isObservable_eq] at *
  exact I.toQuantisationOf.exists_bounded_lift hwithin U p hB hbd

end BVTheory.Quantisation
