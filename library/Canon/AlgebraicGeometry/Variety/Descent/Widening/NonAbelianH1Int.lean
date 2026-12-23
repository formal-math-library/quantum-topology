import Canon.AlgebraicGeometry.Variety.Descent
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

namespace NonAbelianH1Widening

/-- The trivial action of the infinite cyclic group
`Multiplicative ℤ` on `ℤˣ`: `n • x = x`.

See more: Milne, Introduction to Shimura varieties, p. 53 (pdf p. 53), prose.
Catalogue: nt-def-non-abelian-galois-cohomology. -/
abbrev trivialAction : MulDistribMulAction (Multiplicative ℤ) ℤˣ where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_mul _ _ _ := rfl
  smul_one _ := rfl

attribute [local instance] trivialAction

/-- The widened instance, fact (1): the sign character `n ↦ (-1)ⁿ` of the discrete group `ℤ`,
a continuous crossed homomorphism `ℤ → ℤˣ` for the trivial action. The group `ℤ` is not compact
(`not_compactSpace_int`), so it is no Galois group, which the source assumes.

See more: Milne, Introduction to Shimura varieties, p. 53 (pdf p. 53), prose.
Catalogue: nt-def-non-abelian-galois-cohomology. -/
def signInt : ContinuousCrossedHom (Multiplicative ℤ) ℤˣ where
  toFun n := (-1) ^ Multiplicative.toAdd n
  map_mul' σ τ := by
    change (-1 : ℤˣ) ^ Multiplicative.toAdd (σ * τ) =
      (-1) ^ Multiplicative.toAdd σ * (-1) ^ Multiplicative.toAdd τ
    rw [toAdd_mul, zpow_add]
  isLocallyConstant' := IsLocallyConstant.of_discrete _

/-- The widened instance is in earnest: the class of `signInt` in `H¹(ℤ, ℤˣ)`, for the trivial
action, is not the
distinguished element, so `NonAbelianH1 (Multiplicative ℤ) ℤˣ` has two points at least.

See more: Milne, Introduction to Shimura varieties, p. 53 (pdf p. 53), prose.
Catalogue: nt-def-non-abelian-galois-cohomology. -/
theorem mk_signInt_ne_one :
    @Ne (NonAbelianH1 (Multiplicative ℤ) ℤˣ) (Quotient.mk _ signInt) 1 := fun h => by
  obtain ⟨α, hα⟩ : (1 : ContinuousCrossedHom (Multiplicative ℤ) ℤˣ).Cohomologous signInt :=
    Quotient.exact h.symm
  have h1 : signInt.toFun (Multiplicative.ofAdd 1) = α⁻¹ * 1 * α := hα _
  have h2 : signInt.toFun (Multiplicative.ofAdd 1) = -1 := by
    change (-1 : ℤˣ) ^ (1 : ℤ) = -1
    rw [zpow_one]
  rw [h2, mul_one, inv_mul_cancel] at h1
  exact absurd h1 (by decide)

/-- The dropped assumption fails at the widened instance, fact (2): the discrete group `ℤ` is
not compact, while `Gal(ℚᵃ/ℚ)` with its Krull topology is (`compactSpace_gal_rat`).

See more: Milne, Introduction to Shimura varieties, p. 53 (pdf p. 53), prose.
Catalogue: nt-def-non-abelian-galois-cohomology. -/
theorem not_compactSpace_int : ¬ CompactSpace (Multiplicative ℤ) := fun _ => by
  have : Infinite (Multiplicative ℤ) :=
    Infinite.of_injective Multiplicative.ofAdd Multiplicative.ofAdd.injective
  have : Finite (Multiplicative ℤ) := finite_of_compact_of_discrete
  exact not_finite (Multiplicative ℤ)

section PrintedCase

attribute [local instance high] AlgebraicClosure.instAlgebra

/-- The source's assumption holds in the printed case: `Gal(ℚᵃ/ℚ)`, with the Krull topology, is
compact.

See more: Milne, Introduction to Shimura varieties, p. 53 (pdf p. 53), prose.
Catalogue: nt-def-non-abelian-galois-cohomology. -/
theorem compactSpace_gal_rat :
    CompactSpace (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :=
  have : IsGalois ℚ (AlgebraicClosure ℚ) := IsAlgClosure.isGalois _ _
  inferInstance

end PrintedCase

end NonAbelianH1Widening
