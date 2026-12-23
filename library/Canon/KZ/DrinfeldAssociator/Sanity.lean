/-
Tests of the Knizhnik–Zamolodchikov (Drinfeld) associator `Φ_KZ`.
-/
import Canon.KZ.DrinfeldAssociator
import Canon.KZ.Associator.Sanity
import Canon.StrandChord.KZAssociator

/-!
# Tests for the Drinfeld associator `Φ_KZ`

* The series is `KZ.phi`, and in the setting of chord diagrams it gives the associator of the
  completed algebra of chord diagrams on three strands.
* The definition in its own words: the two normalised solutions of the reduced equation exist
  and are unique on the domain, and `Φ_KZ` is their ratio `G₁(z)⁻¹ G₀(z)` at every point `z` of
  the domain, whichever normalised solutions are taken; it is the only series `Φ` with
  `G₀(z) = G₁(z) Φ`.
* Values: `Φ_KZ = 1 - ζ(2) [A, B] - ζ(3) [A + B, [A, B]] + …`, so `Φ_KZ ≠ 1`; with
  `A = a / (2 π i)`, `B = b / (2 π i)` the term of degree two is `(1 / 24) [a, b]`.
* Properties: the image in the commutative power series is `1`, and exchanging the two variables
  inverts the series, so that the ratio taken the other way round is a different series.
-/

namespace KZ

/-- The Drinfeld associator is the series `KZ.phi`. -/
theorem drinfeldAssociator_eq_phi : drinfeldAssociator = phi :=
  rfl

/-- In the setting of chord diagrams: putting `u₁₂ / (2 π i)` for `A` and `u₂₃ / (2 π i)` for
`B` in the Drinfeld associator gives the Knizhnik–Zamolodchikov associator of the completed
algebra of chord diagrams on three strands. -/
theorem evalChords_drinfeldAssociator :
    StrandChord.CompletedChordAlgebra.evalChords ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹
      drinfeldAssociator = StrandChord.kzAssociator :=
  rfl

/-- The two solutions of the definition exist: a solution of the reduced equation normalised at
`0` and one normalised at `1`. -/
theorem exists_isSolutionAtZero_isSolutionAtOne :
    ∃ G₀ G₁ : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2)),
      IsSolutionAtZero G₀ ∧ IsSolutionAtOne G₁ := by
  obtain ⟨⟨G₀, h₀⟩, G₁, h₁⟩ := exists_isSolutionAtZero_and_exists_isSolutionAtOne
  exact ⟨G₀, G₁, h₀, h₁⟩

/-- The two solutions of the definition are unique on the domain. -/
theorem eq_of_isSolutionAtZero_of_isSolutionAtOne
    {G₀ G₀' G₁ G₁' : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))}
    (h₀ : IsSolutionAtZero G₀) (h₀' : IsSolutionAtZero G₀') (h₁ : IsSolutionAtOne G₁)
    (h₁' : IsSolutionAtOne G₁') {z : ℂ} (hz : z ∈ lens) : G₀ z = G₀' z ∧ G₁ z = G₁' z :=
  ⟨h₀.unique h₀' hz, h₁.unique h₁' hz⟩

/-- The Drinfeld associator is the ratio `G₁(z)⁻¹ G₀(z)` of the two normalised solutions at
every point `z` of the domain, whichever normalised solutions are taken; the value `G₁(z)` is
invertible. -/
theorem drinfeldAssociator_eq_inverse_mul
    {G₀ G₁ : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))}
    (h₀ : IsSolutionAtZero G₀) (h₁ : IsSolutionAtOne G₁) {z : ℂ} (hz : z ∈ lens) :
    IsUnit (G₁ z) ∧ drinfeldAssociator = Ring.inverse (G₁ z) * G₀ z :=
  ⟨(h₁.isUnit hz).2, phi_eq_inverse_mul h₀ h₁ hz⟩

/-- The solution normalised at `0` is the solution normalised at `1` times the Drinfeld
associator on the right, at every point of the domain. -/
theorem IsSolutionAtZero.eq_mul_drinfeldAssociator
    {G₀ G₁ : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))}
    (h₀ : IsSolutionAtZero G₀) (h₁ : IsSolutionAtOne G₁) {z : ℂ} (hz : z ∈ lens) :
    G₀ z = G₁ z * drinfeldAssociator :=
  h₀.eq_mul_phi h₁ hz

/-- The Drinfeld associator is the only series `Φ` with `G₀(z) = G₁(z) Φ` at a point `z` of the
domain. -/
theorem eq_drinfeldAssociator_of_eq_mul
    {G₀ G₁ : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))}
    (h₀ : IsSolutionAtZero G₀) (h₁ : IsSolutionAtOne G₁) {z : ℂ} (hz : z ∈ lens)
    {Φ : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))} (h : G₀ z = G₁ z * Φ) :
    Φ = drinfeldAssociator :=
  eq_phi_of_eq_mul h₀ h₁ hz h

/-- The Drinfeld associator begins with `1` and has no term of degree one. -/
theorem component_zero_one_drinfeldAssociator :
    GradedCompletion.component (FreeAlgebra.gradedPart ℂ (Fin 2)) 0 drinfeldAssociator = 1 ∧
      GradedCompletion.component (FreeAlgebra.gradedPart ℂ (Fin 2)) 1 drinfeldAssociator = 0 :=
  ⟨component_zero_phi, component_one_phi⟩

/-- The term of degree two of the Drinfeld associator is `-ζ(2) [A, B]` with
`ζ(2) = π ^ 2 / 6`. -/
theorem component_two_drinfeldAssociator :
    GradedCompletion.component (FreeAlgebra.gradedPart ℂ (Fin 2)) 2 drinfeldAssociator =
      -((Real.pi ^ 2 / 6 : ℝ) : ℂ) • (FreeAlgebra.ι ℂ (0 : Fin 2) * FreeAlgebra.ι ℂ (1 : Fin 2) -
        FreeAlgebra.ι ℂ (1 : Fin 2) * FreeAlgebra.ι ℂ (0 : Fin 2)) :=
  component_two_phi

/-- With `A = a / (2 π i)` and `B = b / (2 π i)`, as in the setting of chord diagrams, the term
of degree two of the Drinfeld associator is `(1 / 24) [a, b]`. -/
theorem inv_two_pi_I_sq_smul_component_two_drinfeldAssociator :
    ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ 2 •
        GradedCompletion.component (FreeAlgebra.gradedPart ℂ (Fin 2)) 2 drinfeldAssociator =
      (1 / 24 : ℂ) • (FreeAlgebra.ι ℂ (0 : Fin 2) * FreeAlgebra.ι ℂ (1 : Fin 2) -
        FreeAlgebra.ι ℂ (1 : Fin 2) * FreeAlgebra.ι ℂ (0 : Fin 2)) :=
  inv_two_pi_I_sq_smul_component_two_phi

/-- The term of degree three of the Drinfeld associator is `-ζ(3) [A + B, [A, B]]`. -/
theorem component_three_drinfeldAssociator :
    GradedCompletion.component (FreeAlgebra.gradedPart ℂ (Fin 2)) 3 drinfeldAssociator =
      -riemannZeta 3 •
        ((FreeAlgebra.ι ℂ (0 : Fin 2) + FreeAlgebra.ι ℂ (1 : Fin 2)) *
            (FreeAlgebra.ι ℂ (0 : Fin 2) * FreeAlgebra.ι ℂ (1 : Fin 2) -
              FreeAlgebra.ι ℂ (1 : Fin 2) * FreeAlgebra.ι ℂ (0 : Fin 2)) -
          (FreeAlgebra.ι ℂ (0 : Fin 2) * FreeAlgebra.ι ℂ (1 : Fin 2) -
              FreeAlgebra.ι ℂ (1 : Fin 2) * FreeAlgebra.ι ℂ (0 : Fin 2)) *
            (FreeAlgebra.ι ℂ (0 : Fin 2) + FreeAlgebra.ι ℂ (1 : Fin 2))) :=
  component_three_phi

/-- The coefficients of the words `A B` and `B A` in the Drinfeld associator are `-ζ(2)` and
`ζ(2)`. -/
theorem wordCoeff_drinfeldAssociator :
    wordCoeff (FreeMonoid.of 0 * FreeMonoid.of 1) drinfeldAssociator =
        -((Real.pi ^ 2 / 6 : ℝ) : ℂ) ∧
      wordCoeff (FreeMonoid.of 1 * FreeMonoid.of 0) drinfeldAssociator =
        ((Real.pi ^ 2 / 6 : ℝ) : ℂ) :=
  wordCoeff_phi

/-- The Drinfeld associator is not the trivial series `1`. -/
theorem drinfeldAssociator_ne_one : drinfeldAssociator ≠ 1 :=
  phi_ne_one

/-- The image of the Drinfeld associator in the commutative power series is `1`. -/
theorem abelianization_drinfeldAssociator (d : ℕ) :
    FreeAlgebra.lift ℂ (fun i : Fin 2 => (MvPolynomial.X i : MvPolynomial (Fin 2) ℂ))
      (GradedCompletion.component (FreeAlgebra.gradedPart ℂ (Fin 2)) d drinfeldAssociator) =
        if d = 0 then 1 else 0 :=
  abelianization_phi d

/-- Exchanging the two variables inverts the Drinfeld associator: `Φ_KZ(B, A) Φ_KZ(A, B) = 1`. -/
theorem map_swap_drinfeldAssociator_mul :
    GradedCompletion.map
        (FreeAlgebra.lift ℂ fun i : Fin 2 => FreeAlgebra.ι ℂ (Equiv.swap 0 1 i))
        lift_swap_mem_gradedPart drinfeldAssociator * drinfeldAssociator = 1 :=
  map_swap_phi_mul_phi

end KZ
