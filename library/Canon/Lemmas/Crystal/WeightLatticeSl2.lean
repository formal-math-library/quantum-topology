/-
The weight lattice of `𝔰𝔩₂`.
-/
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Canon.Crystal.WeightLattice
import Canon.Lemmas.QuantumGroup.CartanExamples

/-!
# The weight lattice of `𝔰𝔩₂`

The weight lattice `ℤ` of the Cartan datum of type `A₁`, for use in examples and tests: the simple
root is `2`, the fundamental weight is `1`, and the simple coroot pairs a weight with itself.

## Main definitions

* `QuantumGroup.WeightLattice.sl2`: the weight lattice `ℤ` of `𝔰𝔩₂`.
-/

namespace QuantumGroup

namespace WeightLattice

open CartanDatum

-- `Canon/Crystal/WeightLattice/Sanity.lean` states this definition too, with the same body, as
-- its tests did from the start. The two are to stay identical and are never imported together.
/-- The weight lattice `ℤ` of `𝔰𝔩₂`: the simple root is `2`, the fundamental weight is `1`, the
simple coroot pairs a weight with itself, and the form is `(a, b) = a * b / 2`. -/
noncomputable def sl2 : WeightLattice (typeA 1) ℤ where
  free := inferInstance
  root _ := 2
  fundamental _ := 1
  coroot _ := AddMonoidHom.id ℤ
  form := zmultiplesHom (ℤ →+ ℚ) (zmultiplesHom ℚ (1 / 2))
  form_root_self i := by
    have hd : (typeA 1).d i = 1 := rfl
    rw [hd]
    simp
  coroot_eq i lam := by
    simp
    ring
  coroot_root i j := by
    fin_cases i
    fin_cases j
    rfl
  coroot_fundamental_self _ := rfl
  coroot_fundamental_of_ne i j hj := absurd (Subsingleton.elim j i) hj

end WeightLattice

end QuantumGroup
