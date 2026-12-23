/-
Common supports of sets of quantum observables.
-/
import Canon.Lemmas.FieldTheory.BV.LocalOrder.Quantisation
import Canon.Lemmas.FieldTheory.BV.Quantum.Convenient.Probe
import Canon.Lemmas.FieldTheory.BV.Quantum.Support.Observables
import Canon.Lemmas.FieldTheory.BV.Quantum.Support.Proper

/-!
# Common supports of sets of observables

An observable has its supports over compacts, and a set of observables with common supports over
compacts has, at each parametrix, common compact supports.

## Main results

* `BVTheory.QuantisationOf.hasSupportsOverCompacts_singleton`: one observable.
* `BVTheory.QuantisationOf.hasSupportsOverCompacts_of_tendsToZero`: one sequence of scales will do.
* `BVTheory.QuantisationOf.exists_common_compact`: common supports at every parametrix.
-/

open scoped Manifold ContDiff
open Set Filter

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M] [MeasurableSpace M]
  {T : ClassicalTheory n M} {G : GaugeFixing T} {S₀ : Jet T.bundle} (I : QuantisationOf G S₀)
  (hP : ∀ Φ Ψ : Parametrix G, ∃ P, IsPropagatorDifference Φ Ψ P ∧
    tsupport P ⊆ distSupport Φ.1 ∪ distSupport Ψ.1)
  (hwithin : ∀ W : Set (Fin 2 → M), IsDiagonalNhd W → ∃ Φ : Parametrix G, Φ.IsWithin W)
  {U : Set M} {p : ℤ}
include hP hwithin

/-- **An observable has its supports over compacts.** -/
theorem QuantisationOf.hasSupportsOverCompacts_singleton (hU : IsOpen U) {O : QuantumSeries G}
    (hO : I.IsObservable U p O.family) : HasSupportsOverCompacts U
    ({O} : Set (QuantumSeries G)) := by
  intro a
  obtain ⟨C, hCU, hC, V, hV, K, hK, h⟩ :=
    QuantisationOf.IsObservable.exists_scale_support I hP hwithin hU hO a
  exact ⟨C, hCU, hC, V, K, hV, hK, fun O' hO' Φ hΦ => hO' ▸ h Φ (Φ.isSmallOver hΦ)⟩

/-- A set of observables with common supports for small parametrices has its supports over
compacts in common. -/
theorem QuantisationOf.hasSupportsOverCompacts_of_common (hU : IsOpen U)
    {B : Set (QuantumSeries G)} (hB : B ⊆ {O | I.IsObservable U p O.family})
    (h : ∀ a : ℕ × ℕ, ∃ C ⊆ U, IsCompact C ∧ ∃ W, IsDiagonalNhd W ∧
      ∀ O ∈ B, ∀ Φ : Parametrix G, Φ.IsWithin W → distSupport (O a Φ) ⊆ univ.pi fun _ => C) :
    HasSupportsOverCompacts U B := by
  intro a
  obtain ⟨C, hCU, hC, V, hV, K, hK, hs⟩ := I.exists_scale_observables hP hwithin hU
    (B := QuantumSeries.family '' B) (by rintro _ ⟨O, hO, rfl⟩; exact hB hO) a fun b _ =>
      let ⟨C, hCU, hC, W, hW, hs⟩ := h b
      ⟨C, hCU, hC, W, hW, by rintro _ ⟨O, hO, rfl⟩; exact hs O hO⟩
  exact ⟨C, hCU, hC, V, K, hV, hK, fun O hO Φ hΦ =>
    hs O.family (mem_image_of_mem _ hO) Φ (Φ.isSmallOver hΦ)⟩

/-- **Common supports from one sequence of scales.**  Observables with common supports in `U` at the
parametrices of one sequence that tends to zero have their supports over compacts in common. -/
theorem QuantisationOf.hasSupportsOverCompacts_of_tendsToZero {Φ : ℕ → Parametrix G}
    (hΦ : TendsToZero Φ) (hU : IsOpen U) {U' : Set M} {B : Set (QuantumSeries G)}
    (hB : B ⊆ {O | I.IsObservable U' p O.family})
    (h : ∀ b : ℕ × ℕ, ∃ C ⊆ U, IsCompact C ∧ ∀ᶠ j in atTop, ∀ O ∈ B,
      distSupport (O b (Φ j)) ⊆ univ.pi fun _ => C) : HasSupportsOverCompacts U B := by
  intro a
  choose Cb hCbU hCb hsupp using h
  obtain ⟨s, hs⟩ := exists_finset_weight_le (2 * a.1 + a.2)
  obtain ⟨C, hCU, hC, V, hV, K, hK, hscale⟩ := I.exists_support_of_scale hP hwithin hU
    (isCompact_iUnion fun b : s => hCb b.1) (iUnion_subset fun b => hCbU b.1) a
  obtain ⟨j, hj, hsj⟩ := ((hΦ V K hV hK).and
    ((eventually_all_finset s).2 fun b _ => hsupp b)).exists
  refine ⟨C, hCU, hC, V, K, hV, hK, fun O hO Ψ hΨ => hscale U' p O.family (hB hO) (Φ j) Ψ
    ((Φ j).isSmallOver hj) (Ψ.isSmallOver hΨ) fun b hb => (hsj b (hs b hb) O hO).trans ?_⟩
  exact pi_mono fun _ _ => subset_iUnion (fun b : s => Cb b.1) ⟨b, hs b hb⟩

omit [SecondCountableTopology M] in
/-- **Common compact supports at every parametrix.** -/
theorem QuantisationOf.exists_common_compact {B : Set (QuantumSeries G)}
    (hB : B ⊆ {O | I.IsObservable U p O.family}) (h : HasSupportsOverCompacts U B) (a : ℕ × ℕ)
    (Φ : Parametrix G) :
    ∃ L, IsCompact L ∧ ∀ O ∈ B, distSupport (O a Φ) ⊆ univ.pi fun _ => L := by
  obtain ⟨s, hs⟩ := exists_finset_weight_le (2 * a.1 + a.2)
  choose Cb _ hCb Wb Kb hWb _ hsupp using fun b : s => h b.1
  obtain ⟨Ψ, hΨ⟩ := hwithin _ (IsDiagonalNhd.iInter hWb)
  obtain ⟨P, hPd, hPs⟩ := hP Ψ Φ
  have hproper : ∀ (j : Fin 2) (C : Set M), IsCompact C →
      IsCompact (tsupport P ∩ {x | x j ∈ C}) := fun j C hC =>
    ((Ψ.2.hasProperSupport j C hC).union (Φ.2.hasProperSupport j C hC)).of_isClosed_subset
      ((isClosed_tsupport P).inter (hC.isClosed.preimage (continuous_apply j)))
      fun x hx => (hPs hx.1).imp (fun h => ⟨h, hx.2⟩) fun h => ⟨h, hx.2⟩
  obtain ⟨L, hL, hconf⟩ := exists_confined_support (E := T.bundle) hproper
    (I.isInteraction Ψ).hasProperSupport a (isCompact_iUnion hCb)
  refine ⟨L, hL, fun O hO => ?_⟩
  obtain ⟨γ, η, hγ0, hγ, hη0, hη1, hηd, hdγ, hdη⟩ := (hB hO).isObservableFlow Ψ Φ P hPd
  have := hconf P subset_rfl γ η hγ0 hγ hdγ (fun t i k => (hηd t i k).1) hdη (fun b hb => by
    rw [distSupport_congr (hη0 b.1 b.2)]
    exact (hsupp ⟨b, hs b hb⟩ O hO Ψ fun x hx => mem_iInter.1 (hΨ hx.1) _).trans
      (pi_mono fun _ _ => subset_iUnion Cb _)) 1
  rwa [hη1] at this

end BVTheory

/-! ### The quantisations of a theory -/

namespace BVTheory.Quantisation

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M] [MeasurableSpace M]
  {T : ClassicalTheory n M} {G : GaugeFixing T} (I : Quantisation G)
  (hP : ∀ Φ Ψ : Parametrix G, ∃ P, IsPropagatorDifference Φ Ψ P ∧
    tsupport P ⊆ distSupport Φ.1 ∪ distSupport Ψ.1)
  (hwithin : ∀ W : Set (Fin 2 → M), IsDiagonalNhd W → ∃ Φ : Parametrix G, Φ.IsWithin W)
  {U : Set M} {p : ℤ}
include hP hwithin

/-- **An observable has its supports over compacts.** -/
theorem hasSupportsOverCompacts_singleton (hU : IsOpen U) {O : QuantumSeries G}
    (hO : I.IsObservable U p O.family) : HasSupportsOverCompacts U
    ({O} : Set (QuantumSeries G)) := by
  rw [I.isObservable_eq] at *
  exact I.toQuantisationOf.hasSupportsOverCompacts_singleton hP hwithin hU hO

/-- A set of observables with common supports for small parametrices has its supports over
compacts in common. -/
theorem hasSupportsOverCompacts_of_common (hU : IsOpen U)
    {B : Set (QuantumSeries G)} (hB : B ⊆ {O | I.IsObservable U p O.family})
    (h : ∀ a : ℕ × ℕ, ∃ C ⊆ U, IsCompact C ∧ ∃ W, IsDiagonalNhd W ∧
      ∀ O ∈ B, ∀ Φ : Parametrix G, Φ.IsWithin W → distSupport (O a Φ) ⊆ univ.pi fun _ => C) :
    HasSupportsOverCompacts U B := by
  rw [I.isObservable_eq] at *
  exact I.toQuantisationOf.hasSupportsOverCompacts_of_common hP hwithin hU hB h

/-- **Common supports from one sequence of scales.**  Observables with common supports in `U` at the
parametrices of one sequence that tends to zero have their supports over compacts in common. -/
theorem hasSupportsOverCompacts_of_tendsToZero {Φ : ℕ → Parametrix G}
    (hΦ : TendsToZero Φ) (hU : IsOpen U) {U' : Set M} {B : Set (QuantumSeries G)}
    (hB : B ⊆ {O | I.IsObservable U' p O.family})
    (h : ∀ b : ℕ × ℕ, ∃ C ⊆ U, IsCompact C ∧ ∀ᶠ j in atTop, ∀ O ∈ B,
      distSupport (O b (Φ j)) ⊆ univ.pi fun _ => C) : HasSupportsOverCompacts U B := by
  rw [I.isObservable_eq] at *
  exact I.toQuantisationOf.hasSupportsOverCompacts_of_tendsToZero hP hwithin hΦ hU hB h

omit [SecondCountableTopology M] in
/-- **Common compact supports at every parametrix.** -/
theorem exists_common_compact {B : Set (QuantumSeries G)}
    (hB : B ⊆ {O | I.IsObservable U p O.family}) (h : HasSupportsOverCompacts U B) (a : ℕ × ℕ)
    (Φ : Parametrix G) :
    ∃ L, IsCompact L ∧ ∀ O ∈ B, distSupport (O a Φ) ⊆ univ.pi fun _ => L := by
  rw [I.isObservable_eq] at *
  exact I.toQuantisationOf.exists_common_compact hP hwithin hB h a Φ

end BVTheory.Quantisation
