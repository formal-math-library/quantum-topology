/-
Two weight lattices for examples and counter-examples.
-/
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Canon.Crystal.WeightLattice
import Canon.Lemmas.QuantumGroup.CartanExamples

/-!
# Two weight lattices

The weight lattice `ℤ` of `𝔰𝔩₂` and the weight lattices of a Cartan datum without indices, for
the examples and counter-examples of the notions built on a weight lattice, such as the
integrable highest weight modules and their crystals.

## Main definitions

* `QuantumGroup.WeightLattice.typeAOne`: the weight lattice `ℤ` of the Cartan datum of type `A₁`.
* `QuantumGroup.WeightLattice.ofIsEmpty`: every free abelian group is a weight lattice of a
  Cartan datum without indices.
-/

namespace QuantumGroup

namespace WeightLattice

open CartanDatum

/-- The weight lattice `ℤ` of `𝔰𝔩₂`, for the Cartan datum of type `A₁`: the simple root is `2`,
the fundamental weight is `1`, the simple coroot pairs a weight with itself, and the form is
`(a, b) = a * b / 2`. -/
noncomputable def typeAOne : WeightLattice (typeA 1) ℤ where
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

/-- On the weight lattice `ℤ` of `𝔰𝔩₂` the simple coroot takes the value `m` on the weight
`m`. -/
theorem typeAOne_coroot_apply (i : Fin 1) (m : ℤ) : typeAOne.coroot i m = m :=
  rfl

/-- The dominant weights of the weight lattice `ℤ` of `𝔰𝔩₂` are the natural numbers. -/
theorem typeAOne_isDominant_iff (m : ℤ) : typeAOne.IsDominant m ↔ 0 ≤ m :=
  ⟨fun h => h 0, fun h _ => h⟩

/-- For a Cartan datum without indices every free abelian group is a weight lattice, with the
form zero: there are no simple roots, coroots or fundamental weights. -/
def ofIsEmpty {I : Type*} [IsEmpty I] (C : CartanDatum I) (P : Type*) [AddCommGroup P]
    [Module.Free ℤ P] : WeightLattice C P where
  free := inferInstance
  root := isEmptyElim
  fundamental := isEmptyElim
  coroot := isEmptyElim
  form := 0
  form_root_self := isEmptyElim
  coroot_eq := isEmptyElim
  coroot_root := isEmptyElim
  coroot_fundamental_self := isEmptyElim
  coroot_fundamental_of_ne := isEmptyElim

/-- For a Cartan datum without indices every weight is dominant. -/
theorem ofIsEmpty_isDominant {I : Type*} [IsEmpty I] (C : CartanDatum I) (P : Type*)
    [AddCommGroup P] [Module.Free ℤ P] (lam : P) : (ofIsEmpty C P).IsDominant lam :=
  isEmptyElim

end WeightLattice

end QuantumGroup
