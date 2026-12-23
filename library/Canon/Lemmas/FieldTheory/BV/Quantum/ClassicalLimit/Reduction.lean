/-
The quantum observables with a given classical limit.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalLimit.Kernel
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalLimit.LinearLift

/-!
# Classical observables are quantum observables modulo `ħ`

Every classical observable is the classical limit of a quantum observable, which is unique up to
multiples of `ħ`.

## Main result

* `BVTheory.Quantisation.exists_isClassicalLimit_iff`
-/

open scoped Manifold ContDiff
open TopologicalSpace (Opens)

universe u

namespace BVTheory.Quantisation

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] [SecondCountableTopology M] [MeasurableSpace M]
  [BorelSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T} (I : Quantisation G)

/-- **Classical observables are quantum observables modulo `ħ`.**  Every classical observable on an
open set is the classical limit of a quantum observable there, and of those that differ from it by a
multiple of `ħ`, but of no others. -/
theorem exists_isClassicalLimit_iff {U : Opens M} {p : ℤ} {o : Jet T.bundle}
    (ho : IsClassicalObservable (U : Set M) p o) :
    ∃ O : QuantumSeries G, I.IsObservable U p O.family ∧
      ∀ O' : QuantumSeries G, I.IsObservable U p O'.family →
        (I.IsClassicalLimit O'.family o ↔ ∃ R : QuantumSeries G, I.IsObservable U p R.family ∧
          O' = O + (PowerSeries.X : PowerSeries ℝ) • R) := by
  have hw : ∀ W : Set (Fin 2 → M), IsDiagonalNhd W → ∃ Φ : Parametrix G, Φ.IsWithin W :=
    fun _ => G.exists_isWithin
  have hlim : ∀ (U : Opens M) p (O : QuantumSeries G), I.IsObservable U p O.family →
      ∃ o, IsClassicalObservable (U : Set M) p o ∧ I.IsClassicalLimit O.family o :=
    fun U _ _ hO => I.exists_isClassicalLimit hw U.isOpen hO
  have hconv := I.isConvenientOn_eval (p := p) exists_isPropagatorDifference hw U.isOpen
  choose C hCU hC hs using ho.hasCompactSupportIn
  obtain ⟨L, hL, -⟩ := I.exists_linear_lift hw U p hC hCU
  obtain ⟨hO, hlo, -⟩ := hL o ho hs
  have hl : I.IsClassicalLimit (L o).family o := by
    have h := (I.limitOf_spec hlim hO).2
    rwa [hlo] at h
  refine ⟨L o, hO, fun O' hO' => ⟨fun h => ?_, ?_⟩⟩
  · have hd : I.IsObservable U p (O' + (-1 : ℝ) • L o).family :=
      hconv.add_mem _ hO' _ (hconv.smul_mem (-1) _ hO)
    have h0 : I.limitOf (O' + (-1 : ℝ) • L o) = 0 :=
      I.limitOf_eq (classicalSubmodule T.bundle (U : Set M) p).zero_mem fun Φ hΦ hp k w hw => by
        have hs := (h Φ hΦ hp k w hw).add ((hl Φ hΦ hp k w hw).const_mul (-1))
        rwa [neg_one_mul, add_neg_cancel] at hs
    obtain ⟨R, hR, e⟩ := I.exists_eq_X_smul_of_limitOf_eq_zero hw hd h0
    exact ⟨R, hR, by rw [← e]; module⟩
  · rintro ⟨R, hR, rfl⟩
    obtain ⟨r, -, hr⟩ := I.exists_isClassicalLimit hw U.isOpen hR
    change I.toQuantisationOf.IsClassicalLimit _ _
    simpa using QuantisationOf.IsClassicalLimit.add _ hl (hr.powerSeries_smul I PowerSeries.X)

end BVTheory.Quantisation
