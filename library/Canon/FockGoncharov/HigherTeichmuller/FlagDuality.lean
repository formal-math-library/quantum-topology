/-
Duality and relative position of complete flags.
-/
import Canon.FockGoncharov.HigherTeichmuller.Flag

/-!
# Duality and relative position of flags

The involution `g ↦ (gᵀ)⁻¹` of `PGL_m`, outer for `m ≥ 3`, carries a complete flag of `K^m` to its dual flag,
whose members are the annihilators of those of the flag, and the Weyl group `S_m` measures the
relative position of two flags.

## Main definitions

* `FockGoncharov.contragredient`: the contragredient involution of `PGL_m(K)`.
* `FockGoncharov.IsDualFlag F F'`: `F'` is the dual flag of `F`.
* `FockGoncharov.HasRelativePosition F F' w`: the flags are in relative position `w`.
-/

open scoped MatrixGroups
open Matrix

namespace FockGoncharov

variable {K : Type*} [Field K] {m : ℕ}

/-- The inverse transpose of an invertible matrix, as a homomorphism. -/
def contragredientGL : GL (Fin m) K →* GL (Fin m) K where
  toFun g :=
    { val := ((g⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ
      inv := (g : Matrix (Fin m) (Fin m) K)ᵀ
      val_inv := by rw [← transpose_mul, Units.mul_inv, transpose_one]
      inv_val := by rw [← transpose_mul, Units.inv_mul, transpose_one] }
  map_one' := Units.ext (by simp)
  map_mul' g h := Units.ext (by simp [transpose_mul, _root_.mul_inv_rev])

/-- The **contragredient involution** `g ↦ (gᵀ)⁻¹` of `PGL_m(K)`.  It is an outer automorphism for
`m ≥ 3` and an inner one for `m = 2`.

See more: goncharov-shen-donaldson-thomas-trasnsformations p.5
Convention: it is the involution `*` of the source followed by a fixed inner automorphism, so the two have the same effect on local systems up to isomorphism. -/
def contragredient : PGL(m, K) →* PGL(m, K) :=
  ProjGenLinGroup.lift (ProjGenLinGroup.mk.comp contragredientGL) <| by
    ext u
    refine (ProjGenLinGroup.mk_eq_one).2 ?_
    rw [GeneralLinearGroup.center_eq_range_scalar]
    refine ⟨u⁻¹, Units.ext ?_⟩
    show (Matrix.scalar (Fin m) ((u⁻¹ : Kˣ) : K)) =
      (((GeneralLinearGroup.scalar (Fin m) u)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ
    rw [← map_inv, GeneralLinearGroup.coe_scalar]
    simp

/-- `F'` is the **dual flag** of `F`: for `a + b = m` the `b`-dimensional member of `F'` is the
annihilator of the `a`-dimensional member of `F` in the pairing `∑ i, v i * φ i`.

See more: goncharov-shen-donaldson-thomas-trasnsformations p.81
See more: goncharov-shen-donaldson-thomas-trasnsformations p.5
Convention: the dual space of K^m is K^m by the standard pairing; a relation between flags, satisfied by exactly one F' for each F. -/
def IsDualFlag (F F' : Flag K m) : Prop :=
  ∀ i j : Fin m, (i : ℕ) + j + 1 < m → flagFrame F i ⬝ᵥ flagFrame F' j = 0

/-- The flags `F` and `F'` are in **relative position** `w`: some invertible matrix has the
property that the first `a` of its columns span the `a`-dimensional member of `F` and its columns
`w 0, …, w (a - 1)` span that of `F'`, for every `a`.  The flags are opposite for the longest
element `Fin.revPerm`.

See more: goncharov-shen-donaldson-thomas-trasnsformations p.5
See more: fock-goncharov-moduli-local-systems p.107
Convention: the Bruhat position; w is read as the list of the indices of the common basis that give the second flag, so the reversed pair has position w⁻¹. -/
def HasRelativePosition (F F' : Flag K m) (w : Equiv.Perm (Fin m)) : Prop :=
  ∃ g g' : GL (Fin m) K, QuotientGroup.mk g = F ∧ QuotientGroup.mk g' = F' ∧
    (g' : Matrix (Fin m) (Fin m) K) = (g : Matrix (Fin m) (Fin m) K).submatrix id w

end FockGoncharov
