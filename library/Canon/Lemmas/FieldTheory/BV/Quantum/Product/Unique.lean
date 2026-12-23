/-
Observables are determined at small scales; products at small scales as functionals.
-/
import Canon.Lemmas.FieldTheory.BV.LocalOrder.Quantisation
import Canon.Lemmas.FieldTheory.BV.Quantum.FlowUnique
import Canon.Lemmas.FieldTheory.BV.Quantum.Product.Series
import Canon.Lemmas.FieldTheory.BV.Quantum.Product.SmallScale
import Canon.Lemmas.FieldTheory.BV.Quantum.Support.Propagation

/-!
# Uniqueness at small scales

An observable is carried by the flow from any scale, and in each order and degree the flow sees
finitely many coefficients.  So observables that agree at all small scales, order by order and
degree by degree, are equal, and so the product at small scales determines the product.

## Main results

* `BVTheory.QuantisationOf.IsObservable.ext_of_scales`: uniqueness.
* `BVTheory.QuantisationOf.IsObservable.ext_of_eventually`: uniqueness along a sequence of scales.
* `BVTheory.QuantisationOf.IsSmallScaleProduct.exists_eq_mul`: a product at small scales.
-/

open scoped Manifold ContDiff
open Filter

noncomputable section

universe u

namespace BVTheory.QuantisationOf

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [MeasurableSpace M] {T : ClassicalTheory n M}
  {G : GaugeFixing T} {S₀ : Jet T.bundle} {I : QuantisationOf G S₀} {U V W : Set M} {p q r : ℤ}
  {A B O O' : I.Family}

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] in
/-- The coefficients of an observable are observables of compact support. -/
theorem IsObservable.isClassicalObservable (hO : I.IsObservable U p O) (Φ : Parametrix G)
    (i : ℕ) : IsClassicalObservable Set.univ p (O Φ i) :=
  ⟨hO.isDistribution Φ i, hO.isSymmetric Φ i, hO.isOfDegree Φ i, hO.hasCompactSupportIn Φ i⟩

/-- **A coefficient of an observable is determined by finitely many** at any one scale. -/
theorem IsObservable.apply_eq_of_scale
    (hP : ∀ Φ Ψ : Parametrix G, ∃ P, IsPropagatorDifference Φ Ψ P)
    (hO : I.IsObservable U p O) (hO' : I.IsObservable V q O') (Φ Ψ : Parametrix G) {i m : ℕ}
    (h : ∀ b : ℕ × ℕ, 2 * b.1 + b.2 ≤ seriesRank (i, m) → ∀ w : Kernel T.bundle b.2,
      IsTestKernel w → O Ψ b.1 b.2 w = O' Ψ b.1 b.2 w) : O Φ i m = O' Φ i m := by
  obtain ⟨P, hPd⟩ := hP Ψ Φ
  obtain ⟨γ, η, hγ0, hγ, hη0, hη1, hηd, hdγ, hdη⟩ := hO.isObservableFlow Ψ Φ P hPd
  obtain ⟨γ', η', hγ0', hγ', hη0', hη1', hηd', hdγ', hdη'⟩ := hO'.isObservableFlow Ψ Φ P hPd
  have hγγ : ∀ t, γ' t = γ t :=
    interactionPath_unique hγ' hγ hdγ' hdγ (hγ0'.trans hγ0.symm)
  rw [← hη1, ← hη1']
  refine observablePath_unique (N := seriesRank (i, m) + 1) hγ
    (fun t a b => ⟨(hηd t a b).1, (hηd t a b).2.2⟩)
    (fun t a b => ⟨(hηd' t a b).1, (hηd' t a b).2.2⟩) hdη
    (fun a b w hw t => by simpa only [hγγ] using hdη' a b w hw t) (fun a b hab w hw => ?_)
    (Nat.lt_succ_self _) 1
  rw [hη0 a b w hw, hη0' a b w hw]
  exact h (a, b) ((weight_le_seriesRank (a, b)).trans (Nat.lt_succ_iff.1 hab)) w hw

/-- **Observables are determined at small scales.** -/
theorem IsObservable.ext_of_scales
    (hP : ∀ Φ Ψ : Parametrix G, ∃ P, IsPropagatorDifference Φ Ψ P)
    (hwithin : ∀ W, IsDiagonalNhd W → ∃ Φ : Parametrix G, Φ.IsWithin W)
    (hO : I.IsObservable U p O) (hO' : I.IsObservable V q O')
    (h : ∀ i m, ∃ W, IsDiagonalNhd W ∧ ∀ Ψ : Parametrix G, Ψ.IsWithin W →
      ∀ w, IsTestKernel w → O Ψ i m w = O' Ψ i m w) : O = O' := by
  funext Φ i m
  obtain ⟨s, hs⟩ := exists_finset_weight_le (seriesRank (i, m))
  choose W hW hEq using fun b : ℕ × ℕ => h b.1 b.2
  obtain ⟨Ψ, hΨ⟩ := hwithin _ (IsDiagonalNhd.iInter fun b : s => hW b.1)
  exact hO.apply_eq_of_scale hP hO' Φ Ψ fun b hb w hw => hEq b Ψ
    (hΨ.trans (Set.iInter_subset (fun c : s => W c.1) ⟨b, hs b hb⟩)) w hw

/-- **Observables are determined along any sequence of scales.** -/
theorem IsObservable.ext_of_eventually
    (hP : ∀ Φ Ψ : Parametrix G, ∃ P, IsPropagatorDifference Φ Ψ P)
    (hO : I.IsObservable U p O) (hO' : I.IsObservable V q O') {Φ : ℕ → Parametrix G}
    (h : ∀ i m, ∀ᶠ j in atTop, ∀ w, IsTestKernel w → O (Φ j) i m w = O' (Φ j) i m w) :
    O = O' := by
  funext Ψ i m
  obtain ⟨s, hs⟩ := exists_finset_weight_le (seriesRank (i, m))
  obtain ⟨j, hj⟩ := ((eventually_all_finset s).2 fun b _ => h b.1 b.2).exists
  exact hO.apply_eq_of_scale hP hO' Ψ (Φ j) fun b hb => hj b (hs b hb)

/-- **A product at small scales**: in any finitely many orders and degrees it is the product of
series of observables at all small scales. -/
theorem IsSmallScaleProduct.exists_eq_mul (h : I.IsSmallScaleProduct A B O)
    (hA : I.IsObservable U p A) (hB : I.IsObservable V q B) (hO : I.IsObservable W r O)
    (s : Finset (ℕ × ℕ)) : ∃ Z, IsDiagonalNhd Z ∧ ∀ Ψ : Parametrix G, Ψ.IsWithin Z → ∀ a ∈ s,
      O Ψ a.1 a.2 = seriesObservableMul (A Ψ) (B Ψ) a.1 a.2 := by
  obtain ⟨Z, hZ, hEq⟩ := h.exists_common s
  refine ⟨Z, hZ, fun Ψ hΨ a ha => ?_⟩
  have hAB := (seriesObservableMul_mem (hA.isClassicalObservable Ψ) (hB.isClassicalObservable Ψ)
    a.1).coeff a.2
  refine (hO.isDistribution Ψ a.1 a.2).ext_testKernel hAB.1
    (hO.hasCompactSupportIn Ψ a.1 a.2).isCompact_distSupport hAB.2.1.isCompact_distSupport
    fun w hw => ?_
  rw [hEq Ψ hΨ a ha w hw, seriesObservableMul_apply _ _ _ _ hw.1]

end BVTheory.QuantisationOf

/-! ### The quantisations of a theory -/

namespace BVTheory.Quantisation

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [MeasurableSpace M] {T : ClassicalTheory n M}
  {G : GaugeFixing T} {I : Quantisation G} {U V W : Set M} {p q r : ℤ} {A B O O' : I.Family}

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] in
/-- The coefficients of an observable are observables of compact support. -/
theorem IsObservable.isClassicalObservable (hO : I.IsObservable U p O) (Φ : Parametrix G)
    (i : ℕ) : IsClassicalObservable Set.univ p (O Φ i) := by
  rw [I.isObservable_eq] at *
  exact QuantisationOf.IsObservable.isClassicalObservable hO Φ i

/-- **A coefficient of an observable is determined by finitely many** at any one scale. -/
theorem IsObservable.apply_eq_of_scale
    (hP : ∀ Φ Ψ : Parametrix G, ∃ P, IsPropagatorDifference Φ Ψ P)
    (hO : I.IsObservable U p O) (hO' : I.IsObservable V q O') (Φ Ψ : Parametrix G) {i m : ℕ}
    (h : ∀ b : ℕ × ℕ, 2 * b.1 + b.2 ≤ seriesRank (i, m) → ∀ w : Kernel T.bundle b.2,
      IsTestKernel w → O Ψ b.1 b.2 w = O' Ψ b.1 b.2 w) : O Φ i m = O' Φ i m := by
  rw [I.isObservable_eq] at *
  exact QuantisationOf.IsObservable.apply_eq_of_scale hP hO hO' Φ Ψ h

/-- **Observables are determined at small scales.** -/
theorem IsObservable.ext_of_scales
    (hP : ∀ Φ Ψ : Parametrix G, ∃ P, IsPropagatorDifference Φ Ψ P)
    (hwithin : ∀ W, IsDiagonalNhd W → ∃ Φ : Parametrix G, Φ.IsWithin W)
    (hO : I.IsObservable U p O) (hO' : I.IsObservable V q O')
    (h : ∀ i m, ∃ W, IsDiagonalNhd W ∧ ∀ Ψ : Parametrix G, Ψ.IsWithin W →
      ∀ w, IsTestKernel w → O Ψ i m w = O' Ψ i m w) : O = O' := by
  rw [I.isObservable_eq] at *
  exact QuantisationOf.IsObservable.ext_of_scales hP hwithin hO hO' h

/-- **Observables are determined along any sequence of scales.** -/
theorem IsObservable.ext_of_eventually
    (hP : ∀ Φ Ψ : Parametrix G, ∃ P, IsPropagatorDifference Φ Ψ P)
    (hO : I.IsObservable U p O) (hO' : I.IsObservable V q O') {Φ : ℕ → Parametrix G}
    (h : ∀ i m, ∀ᶠ j in atTop, ∀ w, IsTestKernel w → O (Φ j) i m w = O' (Φ j) i m w) :
    O = O' := by
  rw [I.isObservable_eq] at *
  exact QuantisationOf.IsObservable.ext_of_eventually hP hO hO' h

/-- **A product at small scales**: in any finitely many orders and degrees it is the product of
series of observables at all small scales. -/
theorem IsSmallScaleProduct.exists_eq_mul (h : I.IsSmallScaleProduct A B O)
    (hA : I.IsObservable U p A) (hB : I.IsObservable V q B) (hO : I.IsObservable W r O)
    (s : Finset (ℕ × ℕ)) : ∃ Z, IsDiagonalNhd Z ∧ ∀ Ψ : Parametrix G, Ψ.IsWithin Z → ∀ a ∈ s,
      O Ψ a.1 a.2 = seriesObservableMul (A Ψ) (B Ψ) a.1 a.2 := by
  rw [I.isObservable_eq] at *
  exact QuantisationOf.IsSmallScaleProduct.exists_eq_mul h hA hB hO s

end BVTheory.Quantisation
