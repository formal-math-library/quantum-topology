import Canon.AlgebraicGeometry.Perverse.LocalMonodromy
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.PrimeField

/-!
# The stalk of an Artin–Schreier sheaf is a line

For a separably closed field `L` of characteristic `p` and `a ∈ L`, the functions `φ` on the roots
of `y^p - y = a` with `φ(y + i) = ψ(i) φ(y)` form a line, and an automorphism `σ` of `L` that fixes
`a` acts on it by `ψ(y - σ y)`.
-/

noncomputable section

namespace ComplementaryLemmas.ArtinSchreier

open Module

variable {E L : Type*} [Field E] [Field L] {p : ℕ} [CharP L p] (ψ : AddChar (ZMod p) E) {a : L}

variable (L) in
/-- The value of `ψ` at a natural number depends on its image in `L` only. -/
theorem addChar_eq_of_natCast_eq {i j : ℕ} (h : (i : L) = j) : ψ i = ψ j := by
  rw [(ZMod.natCast_eq_natCast_iff i j p).2 ((CharP.natCast_eq_natCast L p).1 h)]

variable [Fact p.Prime]

/-- Two roots of `y^p - y = a` differ by an element of `𝔽_p`. -/
theorem exists_eq_add_natCast (y z : {y : L // y ^ p - y = a}) : ∃ i : ℕ, (z : L) = y + i := by
  have h : ((z : L) - y) ^ p = z - y := by
    rw [sub_pow_char]
    linear_combination z.2 - y.2
  let _ : Algebra (ZMod p) L := ZMod.algebra L p
  obtain ⟨i, hi⟩ := (Subfield.bot_eq_of_zMod_algebra (K := L) p).le
    ((Subfield.mem_bot_iff_pow_eq_self L p).2 h)
  refine ⟨i.val, ?_⟩
  rw [← sub_eq_iff_eq_add', ← hi]
  conv_lhs => rw [← ZMod.natCast_zmod_val i, map_natCast]

/-- `y^p - y = a` has a root in a separably closed field. -/
theorem nonempty_root [IsSepClosed L] (a : L) : Nonempty {y : L // y ^ p - y = a} := by
  obtain ⟨y, hy⟩ := IsSepClosed.exists_root_C_mul_X_pow_add_C_mul_X_add_C' (k := L) p p 1 (-1) (-a)
    dvd_rfl (Fact.out : p.Prime).two_le (neg_ne_zero.2 one_ne_zero)
  exact ⟨y, by linear_combination hy⟩

/-- Evaluation at a root identifies the stalk with the coefficients. -/
def stalkEquiv (y : {y : L // y ^ p - y = a}) : stalk ψ a ≃ₗ[E] E where
  toFun φ := φ.1 y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := ⟨fun z => ψ (exists_eq_add_natCast y z).choose * c, fun i z w h => by
    have hz := (exists_eq_add_natCast y z).choose_spec
    have hw := (exists_eq_add_natCast y w).choose_spec
    show ψ _ * c = ψ i * (ψ _ * c)
    rw [← mul_assoc, ← AddChar.map_add_eq_mul, ← Nat.cast_add]
    congr 1
    refine addChar_eq_of_natCast_eq L ψ ?_
    rw [Nat.cast_add]
    linear_combination hz - hw + h⟩
  left_inv φ := by
    ext z
    exact (φ.2 _ y z (exists_eq_add_natCast y z).choose_spec).symm
  right_inv c := by
    have hy := (exists_eq_add_natCast y y).choose_spec
    show ψ _ * c = c
    rw [addChar_eq_of_natCast_eq L ψ (j := 0) (by
      rw [Nat.cast_zero]; linear_combination -hy), Nat.cast_zero, AddChar.map_zero_eq_one, one_mul]

/-- The stalk of an Artin–Schreier sheaf at a geometric point is a line. -/
theorem finrank_stalk [IsSepClosed L] (a : L) : finrank E (stalk ψ a) = 1 := by
  obtain ⟨y⟩ := nonempty_root (p := p) a
  rw [(stalkEquiv ψ y).finrank_eq, finrank_self]

variable {H : Type*} [Group H] [MulSemiringAction H L] (ha : ∀ σ : H, σ • a = a)

/-- If `σ y = y - i` then `σ` acts on the stalk by `ψ(i)`. -/
theorem representation_apply {σ : H} {i : ℕ} (y : {y : L // y ^ p - y = a})
    (hy : σ • (y : L) = y - i) (φ : stalk ψ a) : representation ψ ha σ φ = ψ i • φ := by
  ext z
  refine φ.2 i z ⟨σ⁻¹ • (z : L), _⟩ ?_
  obtain ⟨j, hj⟩ := exists_eq_add_natCast y z
  show σ⁻¹ • (z : L) = z + i
  have h (n : ℕ) : σ • (n : L) = n := map_natCast (MulSemiringAction.toRingHom H L σ) n
  rw [inv_smul_eq_iff, smul_add, hj, smul_add, h, h, hy]
  ring

end ComplementaryLemmas.ArtinSchreier
