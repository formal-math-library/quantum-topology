/-
Linearity of the differential of observables at one scale.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Closure
import Canon.Lemmas.FieldTheory.BV.Quantum.Laplacian.Defs

/-!
# Linearity of the differential at one scale

On series of one degree with compact supports the differential at one scale is a derivation plus a
signed operator of the linearised flow, so it is linear and commutes with formal series in `ħ`.

## Main results

* `BVTheory.scaleDifferential_add`, `BVTheory.scaleDifferential_seriesSMul`
-/

open scoped Manifold ContDiff
open Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] {E : FieldBundle n M} {p : ℤ} {K : Kernel E 2}
  {Q : FieldOp E} {A O O' : Series E}

/-- The differential at one scale is additive. -/
theorem scaleDifferential_add (hK : IsSmoothKernel K)
    (hKp : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport K ∩ {x | x j ∈ C}))
    (hKe : ∀ x α, E.wordDegree α ≠ 1 → K x α = 0) (hA : IsInteraction A)
    (hO : ∀ j l, O j l ∈ observableTerms E l Set.univ p)
    (hO' : ∀ j l, O' j l ∈ observableTerms E l Set.univ p) (i m : ℕ) :
    scaleDifferential Q K A (O + O') i m =
      scaleDifferential Q K A O i m + scaleDifferential Q K A O' i m := by
  have hs : ∀ j l, (O + O') j l ∈ observableTerms E l Set.univ p := fun j l =>
    Submodule.add_mem _ (hO j l) (hO' j l)
  have e : flowOperator K A (O + O') i m =
      flowOperator K A O i m + flowOperator K A O' i m := by
    funext w
    by_cases hw : IsSmoothKernel w
    swap
    · simp [flowOperator, onSmooth_of_not _ hw]
    have h := hbarShift_add_seriesCross_eq_sum hK hKp hA (κ := Bool) (u := Finset.univ)
      (e := fun _ => 1) (O := O + O') (Os := fun b => bif b then O else O')
      (fun j l => ⟨(hs j l).1, (hs j l).2.1⟩)
      (fun b _ j l => by
        cases b
        exacts [⟨(hO' j l).1, (hO' j l).2.1⟩, ⟨(hO j l).1, (hO j l).2.1⟩])
      (i := i) (m := m) (fun j _ l _ s _ => by simp) hw
    simp only [flowOperator, Pi.add_apply, onSmooth_apply _ hw] at h ⊢
    simpa using h
  rw [scaleDifferential_eq hK hKp hKe hA hs, scaleDifferential_eq hK hKp hKe hA hO,
    scaleDifferential_eq hK hKp hKe hA hO', e, Pi.add_apply, Pi.add_apply, map_add, smul_add]
  abel

/-- The differential at one scale commutes with series in `ħ`. -/
theorem scaleDifferential_seriesSMul (hK : IsSmoothKernel K)
    (hKp : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport K ∩ {x | x j ∈ C}))
    (hKe : ∀ x α, E.wordDegree α ≠ 1 → K x α = 0) (hA : IsInteraction A) (c : PowerSeries ℝ)
    (hO : ∀ j l, O j l ∈ observableTerms E l Set.univ p) (i m : ℕ) :
    scaleDifferential Q K A (seriesSMul c O) i m =
      seriesSMul c (scaleDifferential Q K A O) i m := by
  have hsum : ∀ (S : Series E) (j l : ℕ), seriesSMul c S j l =
      ∑ q ∈ antidiagonal j, PowerSeries.coeff q.1 c • S q.2 l := fun S j l =>
    funext fun s => by simp [seriesSMul_apply, Finset.sum_apply]
  have hs : ∀ j l, seriesSMul c O j l ∈ observableTerms E l Set.univ p := fun j l => by
    rw [hsum]
    exact Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (hO q.2 l)
  have e : flowOperator K A (seriesSMul c O) i m =
      ∑ q ∈ antidiagonal i, PowerSeries.coeff q.1 c • flowOperator K A O q.2 m := by
    funext w
    by_cases hw : IsSmoothKernel w
    swap
    · simp [flowOperator, onSmooth_of_not _ hw, Finset.sum_apply]
    simp only [flowOperator, Pi.add_apply, onSmooth_apply _ hw, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    exact hbarShift_add_seriesCross_seriesSMul hK hKp hA c
      (fun j l => ⟨(hO j l).1, (hO j l).2.1⟩) i m hw
  rw [scaleDifferential_eq hK hKp hKe hA hs, hsum, e, map_sum, Finset.smul_sum, hsum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [scaleDifferential_eq hK hKp hKe hA hO, map_smul, smul_add, smul_comm]

end BVTheory
