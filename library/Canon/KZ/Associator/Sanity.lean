import Canon.KZ.Associator
import Canon.KZ.ReducedEquation.Sanity
import Canon.Lemmas.KZAssociator.Values
import Canon.Lemmas.KZAssociator.DegreeThree
import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Tests for the Knizhnik–Zamolodchikov associator

The associator is the ratio of the two normalised solutions of the reduced equation at every
point of the domain, whichever normalised solutions are taken, so that it depends neither on the
point `1 / 2` nor on any choice; it is the only series that connects the two solutions. Its
terms of degree at most three are computed, with the value `1 / 24` of the source's
normalisation in degree two and coefficients of words of length three; its image in the
commutative power series is `1`, and exchanging the two variables inverts it.
-/

namespace KZ

open KZAssociator

/-- The associator is the ratio `kzPhi` of the two series solutions of the lemma library in the
two letters. -/
theorem phi_eq_kzPhi_letter : phi = kzPhi (letter (0 : Fin 2)) (letter 1) := by
  rw [phi, exists_isSolutionAtZero.choose_spec.1.eq_kzG0 half_mem_lens,
    exists_isSolutionAtOne.choose_spec.1.eq_kzG1 half_mem_lens]
  exact inverse_kzG1_mul_kzG0 _ _ half_mem_lens

/-- The associator is the ratio of the two normalised solutions at every point of the domain,
whichever normalised solutions are taken. -/
theorem phi_eq_inverse_mul {G₀ G₁ : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))}
    (h₀ : IsSolutionAtZero G₀) (h₁ : IsSolutionAtOne G₁) {z : ℂ} (hz : z ∈ lens) :
    phi = Ring.inverse (G₁ z) * G₀ z := by
  rw [phi_eq_kzPhi_letter, h₀.eq_kzG0 hz, h₁.eq_kzG1 hz]
  exact (inverse_kzG1_mul_kzG0 _ _ hz).symm

/-- A solution normalised at `0` and a solution normalised at `1` differ, at every point of the
domain, by the associator as a right factor. -/
theorem IsSolutionAtZero.eq_mul_phi
    {G₀ G₁ : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))}
    (h₀ : IsSolutionAtZero G₀) (h₁ : IsSolutionAtOne G₁) {z : ℂ} (hz : z ∈ lens) :
    G₀ z = G₁ z * phi := by
  rw [phi_eq_kzPhi_letter, h₀.eq_kzG0 hz, h₁.eq_kzG1 hz]
  exact kzG0_eq_kzG1_mul_kzPhi _ _ hz

/-- The associator begins with `1`. -/
theorem component_zero_phi :
    GradedCompletion.component (FreeAlgebra.gradedPart ℂ (Fin 2)) 0 phi = 1 := by
  rw [phi_eq_kzPhi_letter]
  exact component_zero_kzPhi _ _

/-- The associator has no term of degree one. -/
theorem component_one_phi :
    GradedCompletion.component (FreeAlgebra.gradedPart ℂ (Fin 2)) 1 phi = 0 := by
  rw [phi_eq_kzPhi_letter]
  exact component_one_kzPhi _ _

/-- The term of degree two of the associator is `-ζ(2) [A, B]` with `ζ(2) = π ^ 2 / 6`. -/
theorem component_two_phi :
    GradedCompletion.component (FreeAlgebra.gradedPart ℂ (Fin 2)) 2 phi =
      -((Real.pi ^ 2 / 6 : ℝ) : ℂ) • (FreeAlgebra.ι ℂ (0 : Fin 2) * FreeAlgebra.ι ℂ (1 : Fin 2) -
        FreeAlgebra.ι ℂ (1 : Fin 2) * FreeAlgebra.ι ℂ (0 : Fin 2)) := by
  rw [phi_eq_kzPhi_letter]
  exact component_two_kzPhi _ _

/-- The coefficients of the two words of length two with distinct letters in the associator:
`-ζ(2)` for `A B` and `ζ(2)` for `B A`. -/
theorem wordCoeff_phi :
    wordCoeff (FreeMonoid.of 0 * FreeMonoid.of 1) phi = -((Real.pi ^ 2 / 6 : ℝ) : ℂ) ∧
      wordCoeff (FreeMonoid.of 1 * FreeMonoid.of 0) phi = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by
  have hb : ∀ i j : Fin 2, FreeAlgebra.ι ℂ i * FreeAlgebra.ι ℂ j =
      FreeAlgebra.basisFreeMonoid ℂ (Fin 2) (FreeMonoid.of i * FreeMonoid.of j) := fun i j => by
    rw [FreeAlgebra.basisFreeMonoid_apply, map_mul, FreeMonoid.lift_eval_of,
      FreeMonoid.lift_eval_of]
  have hl : ∀ i j : Fin 2, (FreeMonoid.of i * FreeMonoid.of j).length = 2 := fun i j => by
    rw [FreeMonoid.length_mul, FreeMonoid.length_of, FreeMonoid.length_of]
  have hne : FreeMonoid.of (1 : Fin 2) * FreeMonoid.of 0 ≠ FreeMonoid.of 0 * FreeMonoid.of 1 := by
    intro e
    have h2 := congrArg FreeMonoid.toList e
    simp [FreeMonoid.toList_mul, FreeMonoid.toList_of] at h2
  classical
  constructor
  · rw [wordCoeff, hl, component_two_phi, hb, hb, map_smul, map_sub, Module.Basis.repr_self,
      Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.single_eq_same,
      Finsupp.single_apply, if_neg hne, sub_zero, smul_eq_mul, mul_one]
  · rw [wordCoeff, hl, component_two_phi, hb, hb, map_smul, map_sub, Module.Basis.repr_self,
      Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.single_eq_same,
      Finsupp.single_apply, if_neg hne.symm, zero_sub, smul_eq_mul, mul_neg, mul_one, neg_neg]

/-- The associator is not trivial. -/
theorem phi_ne_one : phi ≠ 1 := fun h => by
  have h2 := component_two_phi
  rw [h, GradedCompletion.component_one, if_neg (by norm_num)] at h2
  have h3 : ((Real.pi ^ 2 / 6 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (div_pos (pow_pos Real.pi_pos 2) (by norm_num : (0 : ℝ) < 6)).ne'
  rcases smul_eq_zero.1 h2.symm with h4 | h4
  · exact h3 (neg_eq_zero.1 h4)
  · exact ι_mul_ι_sub_ne_zero (by decide : (0 : Fin 2) ≠ 1) h4

/-- The image of the associator in the commutative power series is `1`: the algebra map that
sends the two noncommuting variables to the variables of the polynomial ring sends the
constant term of the associator to `1` and each of its terms of positive degree to `0`. -/
theorem abelianization_phi (d : ℕ) :
    FreeAlgebra.lift ℂ (fun i : Fin 2 => (MvPolynomial.X i : MvPolynomial (Fin 2) ℂ))
      (GradedCompletion.component (FreeAlgebra.gradedPart ℂ (Fin 2)) d phi) =
        if d = 0 then 1 else 0 := by
  rw [phi_eq_kzPhi_letter]
  exact apply_component_kzPhi_of_commute _ (letter 0) (letter 1) (mul_comm _ _) d

/-- The term of degree three of the associator is `-ζ(3) [A + B, [A, B]]`; it changes sign when
the two variables are replaced by their opposites. -/
theorem component_three_phi :
    GradedCompletion.component (FreeAlgebra.gradedPart ℂ (Fin 2)) 3 phi =
      -riemannZeta 3 •
        ((FreeAlgebra.ι ℂ (0 : Fin 2) + FreeAlgebra.ι ℂ (1 : Fin 2)) *
            (FreeAlgebra.ι ℂ (0 : Fin 2) * FreeAlgebra.ι ℂ (1 : Fin 2) -
              FreeAlgebra.ι ℂ (1 : Fin 2) * FreeAlgebra.ι ℂ (0 : Fin 2)) -
          (FreeAlgebra.ι ℂ (0 : Fin 2) * FreeAlgebra.ι ℂ (1 : Fin 2) -
              FreeAlgebra.ι ℂ (1 : Fin 2) * FreeAlgebra.ι ℂ (0 : Fin 2)) *
            (FreeAlgebra.ι ℂ (0 : Fin 2) + FreeAlgebra.ι ℂ (1 : Fin 2))) := by
  rw [phi_eq_kzPhi_letter]
  rw [component_three_kzPhi, li3_one]
  show _ • (_ * (_ * _ - _ * _) - (_ * _ - _ * _) * _ + (_ * (_ * _ - _ * _) - (_ * _ - _ * _) * _))
    = _
  simp only [letter]
  noncomm_ring

/-- The associator is the only series `Φ` with `G₀(z) = G₁(z) Φ` at a point `z` of the domain,
for a solution `G₀` normalised at `0` and a solution `G₁` normalised at `1`. -/
theorem eq_phi_of_eq_mul {G₀ G₁ : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))}
    (h₀ : IsSolutionAtZero G₀) (h₁ : IsSolutionAtOne G₁) {z : ℂ} (hz : z ∈ lens)
    {Φ : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))} (h : G₀ z = G₁ z * Φ) :
    Φ = phi := by
  rw [phi_eq_inverse_mul h₀ h₁ hz, h, ← mul_assoc, h₁.eq_kzG1 hz,
    inverse_mul (component_zero_kzG1 _ _ z), one_mul]

/-- In the source's normalisation, `A = a / (2 π i)` and `B = b / (2 π i)`, the term of degree
two of the associator is `(1 / 24) [a, b]`: the factor `(2 π i)⁻²` turns `-ζ(2)` into `1 / 24`. -/
theorem inv_two_pi_I_sq_smul_component_two_phi :
    ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ 2 •
        GradedCompletion.component (FreeAlgebra.gradedPart ℂ (Fin 2)) 2 phi =
      (1 / 24 : ℂ) • (FreeAlgebra.ι ℂ (0 : Fin 2) * FreeAlgebra.ι ℂ (1 : Fin 2) -
        FreeAlgebra.ι ℂ (1 : Fin 2) * FreeAlgebra.ι ℂ (0 : Fin 2)) := by
  rw [component_two_phi, smul_smul]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  push_cast
  field_simp
  linear_combination (-24 : ℂ) * hI

/-- The coefficients of four words of length three in the associator: `-ζ(3)` for `A A B`,
`2 ζ(3)` for `A B A`, `ζ(3)` for `A B B` and `0` for `A A A`. -/
theorem wordCoeff_phi_three :
    wordCoeff (FreeMonoid.of 0 * FreeMonoid.of 0 * FreeMonoid.of 1) phi = -riemannZeta 3 ∧
      wordCoeff (FreeMonoid.of 0 * FreeMonoid.of 1 * FreeMonoid.of 0) phi = 2 * riemannZeta 3 ∧
      wordCoeff (FreeMonoid.of 0 * FreeMonoid.of 1 * FreeMonoid.of 1) phi = riemannZeta 3 ∧
      wordCoeff (FreeMonoid.of 0 * FreeMonoid.of 0 * FreeMonoid.of 0) phi = 0 := by
  have hb : ∀ i j k : Fin 2, FreeAlgebra.ι ℂ i * FreeAlgebra.ι ℂ j * FreeAlgebra.ι ℂ k =
      FreeAlgebra.basisFreeMonoid ℂ (Fin 2)
        (FreeMonoid.of i * FreeMonoid.of j * FreeMonoid.of k) := fun i j k => by
    rw [FreeAlgebra.basisFreeMonoid_apply, map_mul, map_mul, FreeMonoid.lift_eval_of,
      FreeMonoid.lift_eval_of, FreeMonoid.lift_eval_of]
  have hl : ∀ i j k : Fin 2,
      (FreeMonoid.of i * FreeMonoid.of j * FreeMonoid.of k).length = 3 := fun i j k => by
    rw [FreeMonoid.length_mul, FreeMonoid.length_mul, FreeMonoid.length_of, FreeMonoid.length_of,
      FreeMonoid.length_of]
  have key : GradedCompletion.component (FreeAlgebra.gradedPart ℂ (Fin 2)) 3 phi =
      -riemannZeta 3 • (FreeAlgebra.basisFreeMonoid ℂ (Fin 2)
          (FreeMonoid.of 0 * FreeMonoid.of 0 * FreeMonoid.of 1) -
        (2 : ℂ) • FreeAlgebra.basisFreeMonoid ℂ (Fin 2)
          (FreeMonoid.of 0 * FreeMonoid.of 1 * FreeMonoid.of 0) +
        FreeAlgebra.basisFreeMonoid ℂ (Fin 2)
          (FreeMonoid.of 1 * FreeMonoid.of 0 * FreeMonoid.of 0) -
        FreeAlgebra.basisFreeMonoid ℂ (Fin 2)
          (FreeMonoid.of 0 * FreeMonoid.of 1 * FreeMonoid.of 1) +
        (2 : ℂ) • FreeAlgebra.basisFreeMonoid ℂ (Fin 2)
          (FreeMonoid.of 1 * FreeMonoid.of 0 * FreeMonoid.of 1) -
        FreeAlgebra.basisFreeMonoid ℂ (Fin 2)
          (FreeMonoid.of 1 * FreeMonoid.of 1 * FreeMonoid.of 0)) := by
    rw [component_three_phi, ← hb, ← hb, ← hb, ← hb, ← hb, ← hb]
    congr 1
    simp only [two_smul]
    noncomm_ring
  have hw : ∀ i j k i' j' k' : Fin 2,
      FreeMonoid.of i * FreeMonoid.of j * FreeMonoid.of k =
        FreeMonoid.of i' * FreeMonoid.of j' * FreeMonoid.of k' ↔ i = i' ∧ j = j' ∧ k = k' := by
    intro i j k i' j' k'
    rw [← FreeMonoid.toList.injective.eq_iff]
    simp [FreeMonoid.toList_mul, FreeMonoid.toList_of]
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [wordCoeff, hl, key]
    simp [hw]
  · rw [wordCoeff, hl, key]
    simp [hw]
    ring
  · rw [wordCoeff, hl, key]
    simp [hw]
  · rw [wordCoeff, hl, key]
    simp [hw]

/-- The algebra map of the free algebra that exchanges the two variables respects the degrees. -/
theorem lift_swap_mem_gradedPart (d : ℕ) (a : FreeAlgebra ℂ (Fin 2))
    (ha : a ∈ FreeAlgebra.gradedPart ℂ (Fin 2) d) :
    FreeAlgebra.lift ℂ (fun i : Fin 2 => FreeAlgebra.ι ℂ (Equiv.swap 0 1 i)) a ∈
      FreeAlgebra.gradedPart ℂ (Fin 2) d := by
  have h1 : (Submodule.span ℂ (Set.range (FreeAlgebra.ι ℂ (X := Fin 2)))).map
      (FreeAlgebra.lift ℂ fun i : Fin 2 => FreeAlgebra.ι ℂ (Equiv.swap 0 1 i)).toLinearMap ≤
      Submodule.span ℂ (Set.range (FreeAlgebra.ι ℂ)) := by
    rw [Submodule.map_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨Equiv.swap 0 1 i, by simp⟩
  have h2 := Submodule.mem_map_of_mem
    (f := (FreeAlgebra.lift ℂ fun i : Fin 2 => FreeAlgebra.ι ℂ (Equiv.swap 0 1 i)).toLinearMap) ha
  rw [FreeAlgebra.gradedPart, Submodule.map_pow] at h2
  exact pow_le_pow_left' h1 d h2

/-- Exchanging the two variables inverts the associator, `φ(B, A) φ(A, B) = 1`: the map induced
on the formal series by the algebra map that exchanges `A` and `B` sends the associator to its
inverse. -/
theorem map_swap_phi_mul_phi :
    GradedCompletion.map
        (FreeAlgebra.lift ℂ fun i : Fin 2 => FreeAlgebra.ι ℂ (Equiv.swap 0 1 i))
        lift_swap_mem_gradedPart phi * phi = 1 := by
  have e : phi = kzPhi (letter 0) (letter 1) := phi_eq_kzPhi_letter
  have e0 : mapPart (FreeAlgebra.lift ℂ fun i : Fin 2 => FreeAlgebra.ι ℂ (Equiv.swap 0 1 i))
      lift_swap_mem_gradedPart 1 (letter 0) = letter 1 :=
    Subtype.ext (by simp [mapPart, letter])
  have e1 : mapPart (FreeAlgebra.lift ℂ fun i : Fin 2 => FreeAlgebra.ι ℂ (Equiv.swap 0 1 i))
      lift_swap_mem_gradedPart 1 (letter 1) = letter 0 :=
    Subtype.ext (by simp [mapPart, letter])
  rw [e, map_kzPhi _ lift_swap_mem_gradedPart (letter 0) (letter 1), e0, e1]
  exact kzPhi_swap_mul (letter 0) (letter 1)

end KZ
