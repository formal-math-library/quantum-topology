import Canon.Bridge.Proofs.Export.FiniteType.KZHolonomyValue
import Canon.Export.FiniteType.Kzassociator.Statements
import Canon.Lemmas.Export.FiniteType.KZHolonomyUnique
import Canon.Lemmas.Export.FiniteType.KZRealisation

/-!
# Proof of the realisation of the KZ associator by nilpotent elements

The solutions normalised at the two ends, read at nilpotent elements, give the holonomy; it is the
value of the truncated associator, and it is the only one.

## Main results

* `Export.kzAssociator_realises_proved`
-/

namespace Export

open ChordDiagram

/-- The renormalised holonomy at two normalised elements of a nilpotent ideal exists, is unique
and is the value of the associator truncated at the order of nilpotency.

Route: existence and value by `isKZHolonomy_sum_coeff_eval`, which reads
`KZ.exists_isSolutionAtZero`, `KZ.exists_isSolutionAtOne` and `Bridge.KZ.seriesValue_phi` at the
two elements; uniqueness by `IsKZHolonomy.unique`; the lift is `kzTruncation m`, whose values in
the algebra and in the Drinfeld–Kohno algebra are both given by `lift_kzTruncation`, so the
difference in the statement is zero. -/
theorem kzAssociator_realises_proved {A : Type*} [Ring A] [Algebra ℂ A] (I : Ideal A)
    [I.IsTwoSided] (m : ℕ) (hI : I ^ (m + 1) = ⊥) (t : Fin 3 → Fin 3 → A) (h₀₁ : t 0 1 ∈ I)
    (h₁₂ : t 1 2 ∈ I) :
    let c : ℂ := (2 * (Real.pi : ℂ) * Complex.I)⁻¹
    let u : (p : {p : Fin 3 × Fin 3 // p.1 ≠ p.2}) → HorizontalAlgebra ℂ 3 :=
      fun p => HorizontalAlgebra.chord ℂ p.1.1 p.1.2 p.2
    let universal : PowerSeries (HorizontalAlgebra ℂ 3) :=
      Associator.eval KZ.phi (c • HorizontalAlgebra.chord ℂ (0 : Fin 3) 1 (by decide))
        (c • HorizontalAlgebra.chord ℂ (1 : Fin 3) 2 (by decide))
    ∃ Φ : A, (∀ Ψ : A, IsKZHolonomy (c • t 0 1) (c • t 1 2) Ψ ↔ Ψ = Φ) ∧
      Φ = ∑ d ∈ Finset.range (m + 1),
        PowerSeries.coeff d (Associator.eval KZ.phi (c • t 0 1) (c • t 1 2)) ∧
      ∃ h : FreeAlgebra ℂ {p : Fin 3 × Fin 3 // p.1 ≠ p.2},
        FreeAlgebra.lift ℂ (fun p => t p.1.1 p.1.2) h = Φ ∧
        FreeAlgebra.lift ℂ u h - ∑ d ∈ Finset.range (m + 1), PowerSeries.coeff d universal ∈
          ⨆ d > m, HorizontalAlgebra.gradedPart ℂ 3 d := by
  intro c u universal
  have ha : c • t 0 1 ∈ I := Submodule.smul_of_tower_mem I c h₀₁
  have hb : c • t 1 2 ∈ I := Submodule.smul_of_tower_mem I c h₁₂
  have hΦ := isKZHolonomy_sum_coeff_eval hI ha hb
  refine ⟨_, fun Ψ => ⟨fun h => IsKZHolonomy.unique hI ha hb h hΦ, fun h => h ▸ hΦ⟩, rfl,
    kzTruncation m, lift_kzTruncation (fun p => t p.1.1 p.1.2) m, ?_⟩
  rw [lift_kzTruncation u m, sub_self]
  exact Submodule.zero_mem _

end Export
