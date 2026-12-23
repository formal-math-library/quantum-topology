/-
The crossing of one cable over all the others, as a power of the product of the generators.
-/
import Canon.Lemmas.Braid.BlockCrossing
import Canon.Lemmas.Braid.Torus

/-!
# The cabled generator of the torus braids

For a family `s` that satisfies the braid relations, the crossing `ArtinFamily.blockProd s a b` of
a cable of `a` strands with a cable of `b` strands is, up to the full twist of the first `b`
strands, the `b`-th power of the ascending product of all the generators.  With `a = (m - 1) b`
this is the cable of the product of the generators on `m` strands.

* `Garside.ArtinFamily.halfTwist_sq_mul_blockProd`: `D_b ^ 2 * X_{a, b+1} =
  (s 0 * ⋯ * s (a + b - 1)) ^ (b + 1)`.
-/

namespace Garside

variable {G : Type*} [Group G] {s : ℕ → G} {M : ℕ}

/-- A descending run from `s (a + b)` is the descending product of the family moved by `a`. -/
theorem descFrom_eq_descProd_shift (s : ℕ → G) (a b : ℕ) :
    descFrom s (a + b) (b + 1) = _root_.ArtinFamily.descProd (_root_.ArtinFamily.shift a s) (b + 1) := by
  induction b with
  | zero => simp [descFrom, _root_.ArtinFamily.descProd_succ]
  | succ b ih =>
    rw [_root_.ArtinFamily.descProd_succ, _root_.ArtinFamily.shift_apply, ← ih,
      ← Nat.add_assoc, descFrom_succ_eq_mul s (a + b) (by omega)]

/-- **The crossing of two cables as a power of the product of the generators**: the full twist of
the first `b + 1` strands times the crossing of a cable of `a` strands with a cable of `b + 1`
strands is the `(b + 1)`-st power of the product `s 0 * ⋯ * s (a + b - 1)`. -/
theorem ArtinFamily.halfTwist_sq_mul_blockProd (h : ArtinFamily s M) (b : ℕ) {a : ℕ}
    (hab : a + b ≤ M) :
    halfTwist s b ^ 2 * _root_.ArtinFamily.blockProd s a (b + 1) =
      ascProd s (a + b) ^ (b + 1) := by
  induction a with
  | zero =>
    rw [_root_.ArtinFamily.blockProd_zero_left, mul_one, Nat.zero_add,
      h.ascProd_pow_succ_eq (by omega)]
  | succ a ih =>
    rw [_root_.ArtinFamily.blockProd_succ_left, ← mul_assoc, ih (by omega),
      ← descFrom_eq_descProd_shift, show a + 1 + b = a + b + 1 by omega,
      h.ascProd_succ_pow (by omega) (by omega)]

end Garside
