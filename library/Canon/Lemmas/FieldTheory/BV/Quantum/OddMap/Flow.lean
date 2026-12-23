/-
Derivations of odd degree and the linearised flow between two scales.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Laplacian.Flow
import Canon.Lemmas.FieldTheory.BV.Quantum.OddMap.FlowOperator
import Canon.Lemmas.FieldTheory.BV.Quantum.Product.Leibniz

/-!
# Derivations of odd degree and the flow of observables

Let two derivations of odd degree commute with the contraction with the propagator between two
scales.  When the derivations on the line between them have one and the same value on the
interactions along the flow, and their difference is minus the cross terms with this value, then the
flow of observables intertwines them.

## Main results

* `BVTheory.IsOddDerivation.combination`: combinations of derivations.
* `BVTheory.IsOddDerivation.hasDerivAt_line`: the values of the derivations on the line flow.
* `BVTheory.Quantisation.isObservableFlow_map`: the flow intertwines the derivations.
-/

open scoped Manifold ContDiff
open Set Finset Polynomial

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M]

namespace IsOddDerivation

variable {E : FieldBundle n M} {a p : ℤ} {P : Kernel E 2} {D₀ D₁ : Jet E →ₗ[ℝ] Jet E}
  {q : Series E} {γ η : ℝ → Series E}

/-- Combinations of derivations of one odd degree are derivations. -/
theorem combination (h₀ : IsOddDerivation a D₀) (h₁ : IsOddDerivation a D₁) (r s : ℝ) :
    IsOddDerivation a (r • D₀ + s • D₁) where
  odd := h₀.odd
  mem f X hX := isClassicalObservable_of_coeff fun k => Submodule.add_mem _
    (Submodule.smul_mem _ r ((h₀.mem f X hX).coeff k))
    (Submodule.smul_mem _ s ((h₁.mem f X hX).coeff k))
  map_mul f g X Y hX hY := by
    have hr : IsClassicalObservable univ (g + a) (r • D₀ Y) :=
      isClassicalObservable_of_coeff fun k => Submodule.smul_mem _ r ((h₀.mem g Y hY).coeff k)
    have hs : IsClassicalObservable univ (g + a) (s • D₁ Y) :=
      isClassicalObservable_of_coeff fun k => Submodule.smul_mem _ s ((h₁.mem g Y hY).coeff k)
    simp only [LinearMap.add_apply, LinearMap.smul_apply, h₀.map_mul f g X Y hX hY,
      h₁.map_mul f g X Y hX hY, observableMul_add_left, observableMul_smul_left]
    rw [hX.observableMul_add_right hr hs, observableMul_smul_right hX r (h₀.mem g Y hY),
      observableMul_smul_right hX s (h₁.mem g Y hY)]
    simp only [smul_add, smul_comm ((-1 : ℝ) ^ f)]
    abel
  congr m X Y h1 h2 := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply,
      h₀.congr m X Y h1 h2, h₁.congr m X Y h1 h2]

/-- The values of the derivations on the line between two on a path of the linearised flow solve
its equation. -/
theorem hasDerivAt_line (h₀ : IsOddDerivation a D₀) (h₁ : IsOddDerivation a D₁)
    (hP : IsContractionKernel P) (hPD₀ : IsInvariantContraction P D₀)
    (hPD₁ : IsInvariantContraction P D₁) (hγ : ∀ t, IsInteraction (γ t))
    (hdγ : ∀ i m, 0 < m → ∀ w : Kernel E m, IsTestKernel w → ∀ t : ℝ,
      HasDerivAt (fun t => γ t i m w) (hbarShift (fun _ => contract P) (γ t) i m w +
        (1 / 2 : ℝ) * seriesCross P (γ t) (γ t) i m w) t)
    (hη : ∀ t j l, η t j l ∈ observableTerms E l univ p)
    (hdη : ∀ i m, ∀ w : Kernel E m, IsTestKernel w → ∀ t : ℝ, HasDerivAt (fun t => η t i m w)
      (hbarShift (fun _ => contract P) (η t) i m w + seriesCross P (γ t) (η t) i m w) t)
    (hq : ∀ t : ℝ, IsValueOnInteraction ((1 - t) • D₀ + t • D₁) (γ t) q)
    (hN : ∀ t i m, ∀ w : Kernel E m, IsTestKernel w →
      D₁ (η t i) m w - D₀ (η t i) m w = -seriesCross P q (η t) i m w)
    (i : ℕ) {m : ℕ} {w : Kernel E m} (hw : IsTestKernel w) (t : ℝ) :
    HasDerivAt (fun t => ((1 - t) • D₀ + t • D₁) (η t i) m w)
      (hbarShift (fun _ => contract P) (fun j => ((1 - t) • D₀ + t • D₁) (η t j)) i m w +
        seriesCross P (γ t) (fun j => ((1 - t) • D₀ + t • D₁) (η t j)) i m w) t := by
  obtain ⟨N, hN'⟩ := exists_observablePath_eq_sum E i (1 + m)
  have h := fun t => hN' P γ η p hP hγ hdγ hη hdη t i le_rfl
  let L : ℕ → ℝ[X] := Lagrange.basis (range (N + 1)) fun r : ℕ => (r : ℝ)
  have hsum : ∀ {D : Jet E →ₗ[ℝ] Jet E}, IsOddDerivation a D → ∀ (c : ℕ → ℝ) (X : Jet E),
      (∀ l ≤ 1 + m, X l = ∑ r ∈ range (N + 1), c r • η r i l) →
      D X m w = ∑ r ∈ range (N + 1), c r * D (η r i) m w := fun {D} hD c X hX => by
    rw [hD.congr m X (∑ r ∈ range (N + 1), c r • η r i)
      ((hX _ le_rfl).trans (by simp [Finset.sum_apply]))
      ((hX _ (by omega)).trans (by simp [Finset.sum_apply]))]
    simp [Finset.sum_apply]
  have hD := h₀.combination h₁ (1 - t) t
  have hPD : IsInvariantContraction P ((1 - t) • D₀ + t • D₁) := fun f X hX => by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, observableContract_add,
      observableContract_smul, hPD₀ f X hX, hPD₁ f X hX]
  have key := hD.map_flowOperator_of_isInteraction hP.isSmoothKernel hP.isProper hP.apply_eq_zero
    hPD (hγ t) (hη t) (hq t) i hw
  have hd : ∀ {D : Jet E →ₗ[ℝ] Jet E}, IsOddDerivation a D →
      HasDerivAt (fun t => D (η t i) m w) (D (flowOperator P (γ t) (η t) i) m w) t := by
    intro D hD
    rw [hsum hD _ _ fun l hl => (h t l hl).2, funext fun t => hsum hD _ _ fun l hl => (h t l hl).1]
    exact HasDerivAt.fun_sum fun r _ => ((L r).hasDerivAt t).mul_const _
  have hmain := ((((hasDerivAt_id t).const_sub 1).mul (hd h₀)).add ((hasDerivAt_id t).mul (hd h₁)))
  refine hmain.congr_deriv ?_
  rw [flowOperator, onSmooth_apply _ hw.1, Pi.add_apply] at key
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    id] at key ⊢
  linarith [hN t i m w hw]

end IsOddDerivation

/-! ### Two scales of a quantisation -/

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  {T : ClassicalTheory n M} {G : GaugeFixing T}

/-- **The flow of observables intertwines the derivations**: two derivations that commute with the
contraction with the propagator between two scales, with one value on the interactions on the line
between the scales, and with minus the cross terms with this value as their difference. -/
theorem Quantisation.isObservableFlow_map (I : Quantisation G) {Φ Ψ : Parametrix G}
    {P : Kernel T.bundle 2} (hP : IsPropagatorDifference Φ Ψ P) {a p : ℤ}
    {D₀ D₁ : Jet T.bundle →ₗ[ℝ] Jet T.bundle} (h₀ : IsOddDerivation a D₀)
    (h₁ : IsOddDerivation a D₁)
    (hPD₀ : IsInvariantContraction P D₀) (hPD₁ : IsInvariantContraction P D₁) {q : Series T.bundle}
    (hq : ∀ t : ℝ,
      IsValueOnInteraction ((1 - t) • D₀ + t • D₁) (I.interaction (Parametrix.line Φ Ψ t)) q)
    (hN : ∀ X : Series T.bundle, (∀ i, IsClassicalObservable univ p (X i)) → ∀ i m,
      ∀ w : Kernel T.bundle m, IsTestKernel w →
        D₁ (X i) m w - D₀ (X i) m w = -seriesCross P q X i m w)
    {X Y : Series T.bundle} (hX : ∀ i, IsClassicalObservable univ p (X i))
    (h : IsObservableFlow P (I.interaction Φ) X Y) :
    IsObservableFlow P (I.interaction Φ) (fun i => D₀ (X i)) fun i => D₁ (Y i) := by
  have hPc := hP.isContractionKernel
  let γ : ℝ → Series T.bundle := fun t => I.interaction (Parametrix.line Φ Ψ t)
  have hγ : ∀ t, IsInteraction (γ t) := fun t => I.isInteraction _
  have hdγ : ∀ i m, 0 < m → ∀ w : Kernel T.bundle m, IsTestKernel w → ∀ t : ℝ,
      HasDerivAt (fun t => γ t i m w) (hbarShift (fun _ => contract P) (γ t) i m w +
        (1 / 2 : ℝ) * seriesCross P (γ t) (γ t) i m w) t := fun i m hm w hw t =>
      I.hasDerivAt_interaction (x := Parametrix.line Φ Ψ)
        (fun a b => Parametrix.isPropagatorDifference_line hP a b) i hm hw t
  obtain ⟨η, hη0, hη, hdη⟩ := exists_observablePath hPc hγ hdγ fun i => (hX i).coeff
  have hηc : ∀ t i, IsClassicalObservable univ p (η t i) := fun t i =>
    isClassicalObservable_of_coeff (hη t i)
  obtain ⟨γ', ζ, hγ0, hγ', hζ0, hζ1, hζ, hdγ', hdζ⟩ := h
  have e : ∀ t, γ' t = γ t :=
    interactionPath_unique hγ' hγ hdγ' hdγ (by rw [hγ0]; simp [γ, Parametrix.line_zero])
  have hY : η 1 = Y := by
    rw [← hζ1]
    funext i m
    exact observablePath_unique (N := seriesRank (i, m) + 1) hγ
      (fun t j l => ⟨(hη t j l).1, (hη t j l).2.1⟩) (fun t j l => ⟨(hζ t j l).1, (hζ t j l).2.2⟩)
      hdη (fun j l w hw t => by simpa only [e] using hdζ j l w hw t)
      (fun j l _ w hw => by rw [hη0, hζ0 j l w hw]) (Nat.lt_succ_self _) 1
  refine ⟨γ, fun t i => ((1 - t) • D₀ + t • D₁) (η t i), by simp [γ, Parametrix.line_zero], hγ,
    fun i m w _ => by simp [hη0], by simp [hY], fun t i k => ?_, hdγ, fun i m w hw t =>
      h₀.hasDerivAt_line h₁ hPc hPD₀ hPD₁ hγ hdγ hη hdη hq
        (fun t i m w hw => hN (η t) (hηc t) i m w hw) i hw t⟩
  have hmem := ((h₀.combination h₁ (1 - t) t).mem p _ (hηc t i)).coeff k
  exact ⟨hmem.1, hmem.2.2.1, hmem.2.1⟩

end BVTheory
