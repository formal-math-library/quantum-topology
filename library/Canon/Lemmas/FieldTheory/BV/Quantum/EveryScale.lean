/-
Quantum observables on the whole manifold are series at one parametrix.
-/
import Canon.FieldTheory.BV.QuantumObservables
import Canon.Lemmas.FieldTheory.BV.Quantum.Flow.Compose
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.ContractionKernel
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.DiagonalCutoff
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.Difference
import Canon.Lemmas.FieldTheory.BV.Quantum.Support.Proper

/-!
# Observables on the whole manifold at one parametrix

The linearised flow carries a series of coefficients of observables from one parametrix to all
others, and the parametrices in a proper neighbourhood of the diagonal keep the supports of each
coefficient in one compact set.  So the quantum observables on the whole manifold are the series of
classical observables at any one parametrix.

## Main results

* `BVTheory.IsObservableFlow.eq_of_zero`: the flow along the zero kernel is constant.
* `BVTheory.exists_isDiagonalNhd_proper`: proper neighbourhoods of the diagonal.
* `BVTheory.Quantisation.exists_isObservable_family_eq`: the observable of a series.
* `BVTheory.Quantisation.bijOn_family`: the bijection.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]

/-- The flow along the zero kernel is constant. -/
theorem IsObservableFlow.eq_of_zero {E : FieldBundle n M} {A O R : Series E} {p : ℤ}
    (h : IsObservableFlow 0 A O R) (hO : ∀ i m, O i m ∈ observableTerms E m univ p) : R = O := by
  obtain ⟨γ, η, -, hγ, hη0, hη1, hηd, -, hdη⟩ := h
  funext i m
  rw [← hη1]
  refine (hηd 1 i m).1.ext_testKernel (hO i m).1 (hηd 1 i m).2.2.isCompact_distSupport
    (hO i m).2.1.isCompact_distSupport fun w hw => ?_
  rw [← hη0 i m w hw]
  refine eq_of_hasDerivAt_eq (f := fun t => η t i m w) (g := fun _ => η 0 i m w) (f' := fun _ => 0)
    (fun t => ?_) (fun t => hasDerivAt_const t _) rfl 1
  convert hdη i m w hw t using 1
  have h₁ : hbarShift (fun _ => contract (0 : Kernel E 2)) (η t) i m w = 0 := by
    rcases i with _ | i
    · rfl
    · show contract (0 : Kernel E 2) (η t i (2 + m)) w = 0
      simpa using contract_smul_kernel 0 (0 : Kernel E 2) (hηd t i (2 + m)).1 w
  have h₂ : seriesCross (0 : Kernel E 2) (γ t) (η t) i m w = 0 := by
    simpa using seriesCross_smul_kernel 0 (0 : Kernel E 2) (hγ t).isDistribution
      (fun i k => (hηd t i k).1) i m w
  rw [h₁, h₂, add_zero]

variable (n M) in
include n in
/-- **Proper neighbourhoods of the diagonal**: the diagonal has a neighbourhood in a set of pairs
of which those with a point in a compact set form a compact set. -/
theorem exists_isDiagonalNhd_proper [SecondCountableTopology M] :
    ∃ W S : Set (Fin 2 → M), IsDiagonalNhd W ∧ W ⊆ S ∧
      ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (S ∩ {x | x j ∈ C}) := by
  obtain ⟨χ, χ', hχ, -, -, -, hproper, hχ', h⟩ :=
    exists_diagonal_cutoffs (n := n) (M := M) (W := univ) ⟨isOpen_univ, fun _ => trivial⟩
  refine ⟨Function.support χ, tsupport χ, ⟨hχ.continuous.isOpen_support, fun x => ?_⟩,
    subset_tsupport χ, hproper⟩
  have hx : (fun _ => x) ∈ tsupport χ' := subset_tsupport χ' (by
    rw [Function.mem_support, (hχ' x).self_of_nhds]
    exact one_ne_zero)
  rw [Function.mem_support, (h _ hx).self_of_nhds]
  exact one_ne_zero

end BVTheory

namespace BVTheory.Quantisation

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [SecondCountableTopology M] [MeasurableSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T}
  (I : Quantisation G) (Φ : Parametrix G) {p : ℤ}

/-- **The observable of a series**: each series of classical observables is the value at a given
parametrix of a quantum observable on the manifold. -/
theorem exists_isObservable_family_eq {A : Series T.bundle}
    (hA : ∀ i, IsClassicalObservable univ p (A i)) :
    ∃ O : QuantumSeries G, I.IsObservable univ p O.family ∧ O.family Φ = A := by
  have := T.isManifold
  have := T.t2Space
  have := T.borelSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  have hA' : ∀ i m, A i m ∈ observableTerms T.bundle m univ p := fun i m =>
    ⟨(hA i).isDistribution m, (hA i).hasCompactSupportIn m, (hA i).isSymmetric m,
      (hA i).isOfDegree m⟩
  choose D hD using fun Ψ => exists_isPropagatorDifference (G := G) Φ Ψ
  choose F hF hFmem using fun Ψ => exists_isObservableFlow (hD Ψ).isContractionKernel
    (I.isRGFlow _ _ _ (hD Ψ)) hA'
  have hflow : ∀ Ψ Θ P, IsPropagatorDifference Ψ Θ P →
      IsObservableFlow P (I.interaction Ψ) (F Ψ) (F Θ) := fun Ψ Θ P hP => by
    obtain ⟨R, hR, -⟩ := exists_isObservableFlow hP.isContractionKernel (I.isRGFlow _ _ _ hP)
      (hFmem Ψ)
    rwa [(hF Θ).unique (I.isObservableFlow_comp (hD Ψ) hP (hD Θ) (hD Ψ).isContractionKernel
      hP.isContractionKernel hA' (hF Ψ) hR)]
  refine ⟨fun a Ψ => F Ψ a.1 a.2, ⟨isOpen_univ, fun Ψ i m => (hFmem Ψ i m).1,
    fun Ψ i m => (hFmem Ψ i m).2.2.1, fun Ψ i m => (hFmem Ψ i m).2.2.2,
    fun Ψ i m => (hFmem Ψ i m).2.1, hflow, fun i m => ?_⟩, ?_⟩
  · obtain ⟨W, S, hW, hWS, hS⟩ := exists_isDiagonalNhd_proper n M
    choose C _ hC hAC using fun b : ℕ × ℕ => (hA b.1).hasCompactSupportIn b.2
    obtain ⟨s, hs⟩ := exists_finset_weight_le (2 * i + m)
    obtain ⟨L, hL, h⟩ := exists_confined_support (E := T.bundle) (S := distSupport Φ.1 ∪ S)
      (fun j C hC => by
        rw [union_inter_distrib_right]
        exact (Φ.2.hasProperSupport j C hC).union (hS j C hC))
      (I.isInteraction Φ).hasProperSupport (i, m)
      (s.finite_toSet.isCompact_biUnion fun b _ => hC b)
    refine ⟨L, subset_univ L, hL, W, hW, fun Ψ hΨ => ?_⟩
    obtain ⟨γ, η, hγ0, hγ, hη0, hη1, hηd, hdγ, hdη⟩ := hF Ψ
    have := h (D Ψ) ((hD Ψ).tsupport_subset.trans (union_subset_union_right _ (hΨ.trans hWS)))
      γ η hγ0 hγ hdγ (fun t i k => (hηd t i k).1) hdη (fun b hb => by
        rw [distSupport_congr (hη0 b.1 b.2)]
        exact (hAC b).trans (pi_mono fun _ _ => subset_biUnion_of_mem (u := C) (hs b hb))) 1
    rwa [hη1] at this
  · have h₀ : D Φ = 0 := (hD Φ).eq ⟨contMDiff_const, fun t _ => by simp [kernelIntegral]⟩
    exact (h₀ ▸ hF Φ).eq_of_zero hA'

/-- **Observables on the manifold at one parametrix**: the quantum observables on the manifold are
the series of classical observables at any one parametrix. -/
theorem bijOn_family : BijOn (fun O : QuantumSeries G => O.family Φ)
    {O | I.IsObservable univ p O.family}
    {A : Series T.bundle | ∀ i, IsClassicalObservable univ p (A i)} := by
  have := T.isManifold
  have := T.t2Space
  have := T.borelSpace
  refine ⟨fun O hO i => ⟨hO.isDistribution Φ i, hO.isSymmetric Φ i, hO.isOfDegree Φ i,
    hO.hasCompactSupportIn Φ i⟩, fun O hO O' hO' h => funext fun a => funext fun Ψ => ?_,
    fun A hA => I.exists_isObservable_family_eq Φ hA⟩
  obtain ⟨P, hP⟩ := exists_isPropagatorDifference Φ Ψ
  have h₁ := hO'.isObservableFlow Φ Ψ P hP
  rw [← show O.family Φ = O'.family Φ from h] at h₁
  exact congrFun (congrFun ((hO.isObservableFlow Φ Ψ P hP).unique h₁) a.1) a.2

end BVTheory.Quantisation
