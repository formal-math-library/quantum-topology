/-
Observables with smooth first derivative satisfy descent for Weiss covers.
-/
import Canon.Lemmas.FieldTheory.BV.FirstDerivative.Terms
import Canon.Lemmas.FieldTheory.BV.ObservableAlgebra

/-!
# Descent for the observables with smooth first derivative

Products with smooth functions keep smooth first derivatives, so that the partitions that resolve
the coefficients resolve those with smooth first derivative too.  If the differential keeps them,
they are a locally finite complex, so that they satisfy descent for Weiss covers.

## Main results

* `BVTheory.isStablePiece_smoothTerms`
* `BVTheory.LInfinityTheory.isLocallyFiniteComplex_smoothObservables`
-/

open scoped Manifold ContDiff
open MeasureTheory TopologicalSpace

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] {E : FieldBundle n M}
  {μ : Measure M} {k : ℕ} {d : ℤ}

/-- **The coefficients with smooth first derivative are stable pieces.** -/
theorem isStablePiece_smoothTerms (hμ : IsSmoothPositiveDensity n μ) :
    IsStablePiece (fun V => smoothTerms E k hμ V d) d :=
  ⟨fun _ => smoothTerms_le, fun _ _ h => smoothTerms_mono h,
    fun hφ _ _ _ hF h => mulFunctional_mem_smoothTerms hF hφ h⟩

namespace LInfinityTheory

variable (T : LInfinityTheory n M)

omit [BorelSpace M] in
/-- The observables with smooth first derivative on a smaller open are ones on a larger one. -/
theorem smoothObservables_mono {U V : Opens M} (h : U ≤ V) (q : ℤ) :
    T.smoothObservables U q ⊆ T.smoothObservables V q :=
  fun _ hO => ⟨T.observables_mono h q hO.1, hO.2⟩

/-- The observables with smooth first derivative are cut out degree by degree, and a differential
that keeps them and looks for each degree at those up to it makes them a locally finite complex. -/
theorem isLocallyFiniteComplex_smoothObservables {d : Jet T.bundle → Jet T.bundle}
    (hA : ∀ U : Opens M, IsCommDGAlgebraOn ℝ (T.observables U) (observableOne T.bundle)
      observableMul d)
    (hle : ∀ (U : Opens M) q, ∀ x ∈ T.observables U q, ∀ y ∈ T.observables U q, ∀ m,
      (∀ j ≤ m, x j = y j) → d x m = d y m)
    (hd : ∀ (U : Opens M) q, ∀ O ∈ T.smoothObservables U q, d O ∈ T.smoothObservables U (q + 1)) :
    Cech.IsLocallyFiniteComplex
      (fun (U : Opens M) q m =>
        (smoothTerms T.bundle m T.isSmoothPositiveDensity (U : Set M) q).toAddSubgroup)
      (fun m => Finset.range (m + 1)) d where
  mono h _ _ := smoothTerms_mono (hμ := T.isSmoothPositiveDensity) h
  bound m := by
    obtain ⟨N, hN⟩ := exists_observableTerms_eq_bot T.bundle m
    exact ⟨N, fun U q hq => by
      have h : smoothTerms T.bundle m T.isSmoothPositiveDensity (U : Set M) q = ⊥ :=
        le_bot_iff.1 (smoothTerms_le.trans (hN (U : Set M) q hq).le)
      simp [h]⟩
  d_mem U q x hx :=
    T.mem_smoothObservables_iff.1 (hd U q x (T.mem_smoothObservables_iff.2 hx))
  d_add U q x y hx hy := (hA U).d_add q x (T.mem_smoothObservables_iff.2 hx).1 y
    (T.mem_smoothObservables_iff.2 hy).1
  d_congr U q x y hx hy m h := hle U q x (T.mem_smoothObservables_iff.2 hx).1 y
    (T.mem_smoothObservables_iff.2 hy).1 m fun j hj => h j (Finset.mem_range.2 (by omega))
  d_d U q x hx := (hA U).d_d q x (T.mem_smoothObservables_iff.2 hx).1

end LInfinityTheory

end BVTheory
