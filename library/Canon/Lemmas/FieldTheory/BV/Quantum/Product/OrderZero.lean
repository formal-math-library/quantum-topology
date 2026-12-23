/-
The product of quantum observables in order zero.
-/
import Canon.Lemmas.FieldTheory.BV.LocalOrder.Quantisation
import Canon.Lemmas.FieldTheory.BV.Quantum.Product.Stable

/-!
# The product in order zero

In order zero in `ħ` the linearised flow is a derivation of the product of observables, whatever
the supports.  So the product of two observables is in order zero the product of their classical
parts at every parametrix, not only at small scales.

## Main results

* `BVTheory.QuantisationOf.IsSmallScaleProduct.apply_zero`: the equality.
-/

open scoped Manifold ContDiff
open Set Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [MeasurableSpace M]
  {T : ClassicalTheory n M} {G : GaugeFixing T} {S₀ : Jet T.bundle} {I : QuantisationOf G S₀}
  {U V W : Set M} {p q r : ℤ} {A B O : I.Family}

/-- **The product in order zero** is, at every parametrix, the product of the classical parts. -/
theorem QuantisationOf.IsSmallScaleProduct.apply_zero
    (hPc : ∀ (Φ Ψ : Parametrix G) (P : Kernel T.bundle 2),
      IsPropagatorDifference Φ Ψ P → IsContractionKernel P)
    (hex : ∀ Φ Ψ : Parametrix G, ∃ P, IsPropagatorDifference Φ Ψ P)
    (hwithin : ∀ W, IsDiagonalNhd W → ∃ Φ : Parametrix G, Φ.IsWithin W)
    (hA : I.IsObservable U p A) (hB : I.IsObservable V q B) (hO : I.IsObservable W r O)
    (h : I.IsSmallScaleProduct A B O) (Φ : Parametrix G) (m : ℕ) :
    O Φ 0 m = observableMul (A Φ 0) (B Φ 0) m := by
  obtain ⟨Z, hZ, hEq⟩ := h.exists_eq_mul hA hB hO ({0} ×ˢ Finset.range (m + 1))
  obtain ⟨Ψ, hΨ⟩ := hwithin Z hZ
  obtain ⟨P, hPd⟩ := hex Ψ Φ
  have hP := hPc Ψ Φ P hPd
  obtain ⟨γ, hγ0, -, hγ, hdγ⟩ := I.isRGFlow Ψ Φ P hPd
  have hmem : ∀ {X : I.Family} {S : Set M} {d : ℤ}, I.IsObservable S d X → ∀ j l,
      X Ψ j l ∈ observableTerms T.bundle l Set.univ d := fun h j l =>
    (h.isClassicalObservable Ψ j).coeff l
  obtain ⟨α, hα0, hα1, hα, hdα⟩ :=
    (hA.isObservableFlow Ψ Φ P hPd).exists_path hP hγ0 hγ hdγ (hmem hA)
  obtain ⟨β, hβ0, hβ1, hβ, hdβ⟩ :=
    (hB.isObservableFlow Ψ Φ P hPd).exists_path hP hγ0 hγ hdγ (hmem hB)
  obtain ⟨η, hη0, hη1, hη, hdη⟩ :=
    (hO.isObservableFlow Ψ Φ P hPd).exists_path hP hγ0 hγ hdγ (hmem hO)
  have hjets : ∀ {ζ : ℝ → Series T.bundle} {d : ℤ},
      (∀ t i l, ζ t i l ∈ observableTerms T.bundle l Set.univ d) →
        ∀ t j, ζ t j ∈ observableJets T.bundle d :=
    fun h t j => mem_observableJets.2 (h t j)
  have hprod : ∀ t j l, seriesObservableMul (α t) (β t) j l ∈
      observableTerms T.bundle l Set.univ (p + q) := fun t j l =>
    (seriesObservableMul_mem (fun j => isClassicalObservable_of_mem (hjets hα t j))
      (fun j => isClassicalObservable_of_mem (hjets hβ t j)) j).coeff l
  have hzero : ∀ X Y : Series T.bundle, seriesObservableMul X Y 0 = observableMul (X 0) (Y 0) :=
    fun X Y => by simp [seriesObservableMul]
  suffices key : ∀ l ≤ m, ∀ t, η t 0 l = seriesObservableMul (α t) (β t) 0 l by
    rw [← hη1, key m le_rfl 1, hzero, hα1, hβ1]
  intro l
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro hl t
    refine (hη t 0 l).1.ext_testKernel (hprod t 0 l).1 (hη t 0 l).2.1.isCompact_distSupport
      (hprod t 0 l).2.1.isCompact_distSupport fun w hw => ?_
    refine eq_of_hasDerivAt_eq (f := fun t => η t 0 l w)
      (g := fun t => seriesObservableMul (α t) (β t) 0 l w) (hdη 0 l w hw) (fun s => ?_) ?_ t
    · refine (hasDerivAt_seriesObservableMul hP hγ hdγ hα hdα hβ hdβ 0 l w s).congr_deriv ?_
      rw [← Pi.add_apply (seriesObservableMul (flowOperator P (γ s) (α s)) (β s) 0 l),
        ← flowOperator_seriesObservableMul hP (hγ s) (hjets hα s) (hjets hβ s)
          (fun r r' hr => absurd hr (Nat.not_lt_zero _)),
        flowOperator, onSmooth_apply _ hw.1, Pi.add_apply]
      -- in order zero the cross terms see the coefficients of order zero and lower degree
      set X := seriesObservableMul (α s) (β s)
      have hcross : seriesCross P (γ s) X 0 l = seriesCross P (γ s) (η s) 0 l := by
        have e : seriesCross P (γ s) X 0 l =
            seriesCross P (γ s) (Function.update (η s) 0 (X 0)) 0 l := by simp [seriesCross]
        rw [e]
        refine seriesCross_congr (hγ s) fun j k hjk => ?_
        rcases eq_or_ne j 0 with rfl | hj
        · rw [Function.update_self, ih k (by omega) (by omega) s]
        · rw [Function.update_of_ne hj]
      rw [hcross]
      rfl
    · show η 0 0 l w = seriesObservableMul (α 0) (β 0) 0 l w
      rw [hη0, hα0, hβ0, hEq Ψ hΨ (0, l)
        (Finset.mem_product.2 ⟨Finset.mem_singleton_self 0, Finset.mem_range.2 (by omega)⟩)]

end BVTheory
