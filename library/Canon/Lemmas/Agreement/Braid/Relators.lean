/-
Properties of the set of Artin relators.
-/
import Canon.Lemmas.Braid.Perm

/-!
# The Artin relators

Both families of relators equate two positive words of the same length, and neither family
contains the commutator of two adjacent letters: the permutations of two adjacent
generators do not commute.

## Main results

* `RefAgreement.Braid.exponentSum_artinRelators`: every relator has exponent sum zero.
* `RefAgreement.Braid.adjacent_commutator_notMem_artinRelators`: the adjacent commutator is not a
  relator.
-/

namespace RefAgreement.Braid

/-- Every relator has exponent sum zero: its two sides are words of the same length. -/
theorem exponentSum_artinRelators {n : ℕ} {r : FreeGroup (Fin (n - 1))}
    (hr : r ∈ _root_.Braid.artinRelators n) :
    FreeGroup.lift (fun _ : Fin (n - 1) => Multiplicative.ofAdd (1 : ℤ)) r = 1 := by
  rcases hr with ⟨i, j, -, rfl⟩ | ⟨i, j, -, rfl⟩ <;>
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_cancel]

/-- The commutator of two adjacent letters is not a relator. -/
theorem adjacent_commutator_notMem_artinRelators {n : ℕ} {i j : Fin (n - 1)}
    (hij : i.val + 1 = j.val) :
    FreeGroup.of i * FreeGroup.of j * (FreeGroup.of j * FreeGroup.of i)⁻¹ ∉
      _root_.Braid.artinRelators n := by
  intro hmem
  have h := congrArg (_root_.Braid.BraidGroup.toPerm n)
    (_root_.Braid.BraidGroup.mk_eq_one_of_mem hmem)
  simp only [map_mul, map_inv, map_one, mul_inv_eq_one, _root_.Braid.BraidGroup.mk_of] at h
  have h' := congrArg (fun p : Equiv.Perm (Fin n) => (p ⟨i.val, by omega⟩).val) h
  simp only [Equiv.Perm.mul_apply, _root_.Braid.BraidGroup.toPerm_σ_apply_left] at h'
  rw [_root_.Braid.BraidGroup.toPerm_σ_apply_of_ne j ⟨i.val, by omega⟩ (by simp; omega)
    (by simp; omega), _root_.Braid.BraidGroup.toPerm_σ_apply_left,
    show (⟨i.val + 1, by omega⟩ : Fin n) = ⟨j.val, by omega⟩ from Fin.ext hij,
    _root_.Braid.BraidGroup.toPerm_σ_apply_left] at h'
  simp only at h'
  omega

end RefAgreement.Braid
