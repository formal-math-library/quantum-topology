import Canon.QuantumGroup.QuantumAffineQCharacter

/-!
# The variables of the ring of q-characters

The ring `QCharacterRing I` is the ring of Laurent polynomials in the variables `Y_{i,a}`: a ring
homomorphism from it to a commutative ring is the same as a choice of an invertible element for
every variable.

## Main statement

* `Checks.CharacterRingVariables.existsUnique_ringHom`: the invertible values of the variables
  determine a ring homomorphism and are arbitrary.
-/

open QuantumGroup.QuantumAffine

namespace Checks.CharacterRingVariables

/-- For every choice of invertible elements `y (i, a)` of a commutative ring there is exactly one
ring homomorphism from the ring of q-characters that takes each variable `Y_{i,a}` to
`y (i, a)`. -/
theorem existsUnique_ringHom {I R : Type*} [CommRing R] (y : I × ℂˣ → Rˣ) :
    ∃! φ : QCharacterRing I →+* R,
      ∀ x, φ (AddMonoidAlgebra.single (Finsupp.single x 1) 1) = y x := by
  classical
  let g : (I × ℂˣ →₀ ℤ) →+ Additive Rˣ :=
    Finsupp.liftAddHom fun x => zmultiplesHom _ (Additive.ofMul (y x))
  let φ : QCharacterRing I →ₐ[ℤ] R := AddMonoidAlgebra.lift ℤ R (I × ℂˣ →₀ ℤ)
    ((Units.coeHom R).comp (AddMonoidHom.toMultiplicativeLeft g))
  refine ⟨φ, fun x => ?_, fun ψ hψ => ?_⟩
  · simp [φ, g]
  · refine AddMonoidAlgebra.ringHom_ext' (RingHom.ext_int _ _)
      (Finsupp.mulHom_ext' fun x => MonoidHom.ext_mint ?_)
    simpa [φ, g] using hψ x

end Checks.CharacterRingVariables
