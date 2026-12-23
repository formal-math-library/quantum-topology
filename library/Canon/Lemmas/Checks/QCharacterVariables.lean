/-
The monomials of the ring of q-characters.
-/
import Canon.QuantumGroup.QuantumAffineQCharacter

/-!
# The monomials of the ring of q-characters

The ring `QuantumGroup.QuantumAffine.QCharacterRing I` is the group ring of the exponent vectors of
monomials. The elements `yVariable x` are units, and the monomial with the exponents `m` in these
variables is `AddMonoidAlgebra.single m 1`. That the variables are free is
`Checks.CharacterRingVariables.existsUnique_ringHom`.

## Main result

* `prod_zpow_eq_single`: the monomial of an exponent vector.
-/

noncomputable section

namespace Checks.QCharacterVariables

open QuantumGroup.QuantumAffine

variable {I : Type*}

/-- The monomials, as a homomorphism from the group of exponent vectors. -/
def monomialHom (I : Type*) : Multiplicative (I × ℂˣ →₀ ℤ) →* (QCharacterRing I)ˣ :=
  (AddMonoidAlgebra.of ℤ (I × ℂˣ →₀ ℤ)).toHomUnits

/-- The variable `Y_{i,a}`, a unit of the ring. -/
def yVariable (x : I × ℂˣ) : (QCharacterRing I)ˣ :=
  monomialHom I (.ofAdd (Finsupp.single x 1))

/-- A monomial is the product of its variables. -/
theorem prod_zpow_eq_monomialHom (m : I × ℂˣ →₀ ℤ) :
    (m.prod fun x n => yVariable x ^ n) = monomialHom I (.ofAdd m) := by
  induction m using Finsupp.induction_linear with
  | zero => rw [Finsupp.prod_zero_index, ofAdd_zero, map_one]
  | add f g hf hg =>
    rw [Finsupp.prod_add_index' (fun _ => zpow_zero _) fun _ _ _ => zpow_add _ _ _, hf, hg,
      ofAdd_add, map_mul]
  | single x n =>
    rw [Finsupp.prod_single_index (zpow_zero _), yVariable, ← map_zpow, ← ofAdd_zsmul,
      Finsupp.smul_single_one]

/-- The monomial with the exponents `m` in the variables is `AddMonoidAlgebra.single m 1`. -/
theorem prod_zpow_eq_single (m : I × ℂˣ →₀ ℤ) :
    ((m.prod fun x n => yVariable x ^ n : (QCharacterRing I)ˣ) : QCharacterRing I) =
      AddMonoidAlgebra.single m 1 := by
  rw [prod_zpow_eq_monomialHom]
  rfl

end Checks.QCharacterVariables
