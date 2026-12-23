/-
First properties of the weight lattices of a Cartan datum.
-/
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Canon.Crystal.WeightLattice

/-!
# Weight lattices of a Cartan datum: first properties

* `QuantumGroup.WeightLattice.form_root`: `(α_i, λ) = d i * ⟨h_i, λ⟩`.
* `QuantumGroup.WeightLattice.linearIndependent_root`: the simple roots of a weight lattice are
  linearly independent over `ℤ`, because the form pairs them with the fundamental weights by a
  diagonal matrix with nonzero entries.
-/

namespace QuantumGroup

namespace WeightLattice

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P] (W : WeightLattice C P)

/-- The form of a simple root and a weight: `(α_i, λ) = d i * ⟨h_i, λ⟩`. -/
theorem form_root (i : I) (lam : P) :
    W.form (W.root i) lam = (C.d i : ℚ) * (W.coroot i lam : ℚ) := by
  have h := W.coroot_eq i lam
  have hd : (C.d i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (C.d_pos i).ne'
  rw [W.form_root_self] at h
  rw [h]
  field_simp

/-- The form of a simple root and a fundamental weight: `(α_i, Λ_j) = d i` for `i = j` and `0`
otherwise. -/
theorem form_root_fundamental [DecidableEq I] (i j : I) :
    W.form (W.root i) (W.fundamental j) = if i = j then (C.d i : ℚ) else 0 := by
  rw [W.form_root]
  by_cases h : i = j
  · rw [if_pos h, h, W.coroot_fundamental_self, Int.cast_one, mul_one]
  · rw [if_neg h, W.coroot_fundamental_of_ne j i h, Int.cast_zero, mul_zero]

/-- The simple roots of a weight lattice are linearly independent over `ℤ`. -/
theorem linearIndependent_root : LinearIndependent ℤ W.root := by
  classical
  rw [linearIndependent_iff']
  intro s g hg j hj
  have h1 := congrArg (fun x => W.form x (W.fundamental j)) hg
  simp only [map_sum, map_zsmul, AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply,
    W.form_root_fundamental] at h1
  rw [map_zero, AddMonoidHom.zero_apply, Finset.sum_eq_single j] at h1
  · rw [if_pos rfl, zsmul_eq_mul] at h1
    have hd : (C.d j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (C.d_pos j).ne'
    exact_mod_cast (mul_eq_zero.mp h1).resolve_right hd
  · intro i _ hij
    rw [if_neg hij, smul_zero]
  · intro h
    exact absurd hj h

end WeightLattice

end QuantumGroup
