import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.Data.Nat.Dist

/-!
# The short presentation of the Birman–Wenzl algebra

Birman and Wenzl's normalisation of the Kauffman relations is `g + g⁻¹ = m (1 + e)`, with
`g e = l⁻¹ e` and `e g' ^ ±1 e = l ^ ±1 e` for neighbouring crossings `g`, `g'`.  These relations,
with those of the braid group, present the algebra when `m` is invertible; the long list of
relations is that of `BMWAlgebraB`.

## Main definitions

* `BMWShortAlgebra R l m n`: the presented algebra, with `Ring` and `Algebra R` structures.
-/

namespace BMWShortAlgebra

/-- The letters: for each pair of neighbouring strands the crossing (`0`), its inverse (`1`) and
the cup over a cap (`2`). -/
abbrev Letter (n : ℕ) : Type := Fin 3 × Fin (n - 1)

variable (R : Type*) [CommRing R]

/-- The defining relations, between elements of the free algebra on the letters: `g i` and
`g' i` are inverse to each other; the braid relations hold; `g i + g' i = m (1 + e i)`;
`g i e i = e i g i = l⁻¹ e i`; and for neighbours `e i g j e i = l e i` and
`e i g' j e i = l⁻¹ e i`. -/
def Rel (l m : Rˣ) (n : ℕ) (x y : FreeAlgebra R (Letter n)) : Prop :=
  (∃ i : Fin (n - 1), x = FreeAlgebra.ι R (0, i) * FreeAlgebra.ι R (1, i) ∧ y = 1) ∨
  (∃ i : Fin (n - 1), x = FreeAlgebra.ι R (1, i) * FreeAlgebra.ι R (0, i) ∧ y = 1) ∨
  (∃ i j : Fin (n - 1), Nat.dist i.val j.val = 1 ∧
    x = FreeAlgebra.ι R (0, i) * FreeAlgebra.ι R (0, j) * FreeAlgebra.ι R (0, i) ∧
    y = FreeAlgebra.ι R (0, j) * FreeAlgebra.ι R (0, i) * FreeAlgebra.ι R (0, j)) ∨
  (∃ i j : Fin (n - 1), 2 ≤ Nat.dist i.val j.val ∧
    x = FreeAlgebra.ι R (0, i) * FreeAlgebra.ι R (0, j) ∧
    y = FreeAlgebra.ι R (0, j) * FreeAlgebra.ι R (0, i)) ∨
  (∃ i : Fin (n - 1), x = FreeAlgebra.ι R (0, i) + FreeAlgebra.ι R (1, i) ∧
    y = (m : R) • (1 + FreeAlgebra.ι R (2, i))) ∨
  (∃ i : Fin (n - 1), x = FreeAlgebra.ι R (0, i) * FreeAlgebra.ι R (2, i) ∧
    y = ((l⁻¹ : Rˣ) : R) • FreeAlgebra.ι R (2, i)) ∨
  (∃ i : Fin (n - 1), x = FreeAlgebra.ι R (2, i) * FreeAlgebra.ι R (0, i) ∧
    y = ((l⁻¹ : Rˣ) : R) • FreeAlgebra.ι R (2, i)) ∨
  (∃ i j : Fin (n - 1), Nat.dist i.val j.val = 1 ∧
    x = FreeAlgebra.ι R (2, i) * FreeAlgebra.ι R (0, j) * FreeAlgebra.ι R (2, i) ∧
    y = (l : R) • FreeAlgebra.ι R (2, i)) ∨
  (∃ i j : Fin (n - 1), Nat.dist i.val j.val = 1 ∧
    x = FreeAlgebra.ι R (2, i) * FreeAlgebra.ι R (1, j) * FreeAlgebra.ι R (2, i) ∧
    y = ((l⁻¹ : Rˣ) : R) • FreeAlgebra.ι R (2, i))

end BMWShortAlgebra

/-- The algebra `BMW_n(l, m)` in the Birman–Wenzl normalisation, for units `l`, `m` of a
commutative ring `R`.  For complex numbers and `1 ≤ n` it is the algebra of tangles of the source,
with the skein relation and the relation for a curl: `BMWShortAlgebra.existsUnique_skeinEquiv`.  It
is the `R`-algebra presented by generators `g i`, their inverses and `e i`, `i : Fin (n - 1)`, with
the relations

* `g i * g j * g i = g j * g i * g j` when `i` and `j` differ by one, and `g i * g j = g j * g i`
  when they differ by at least two;
* `g i + (g i)⁻¹ = m (1 + e i)` and `g i * e i = e i * g i = l⁻¹ e i`;
* `e i * g j * e i = l e i` and `e i * (g j)⁻¹ * e i = l⁻¹ e i` when `i`, `j` differ by one.

If `l` or `m` is zero, then so is the source's algebra, except for `m = 0` and `l ^ 2 = -1`:
`BMWShortAlgebra.SkeinAlgebra.subsingleton_bmw`.

See more: ohtsuki-problems-invariants p.97
Convention: the source's tangle relations are read on the generators, as Birman and Wenzl do; indices start at `0`; `l` and `m` are units; for `n ≤ 1` there is no generator and the algebra is `R`. -/
def BMWShortAlgebra (R : Type*) [CommRing R] (l m : Rˣ) (n : ℕ) : Type _ :=
  RingQuot (BMWShortAlgebra.Rel R l m n)
deriving Ring, Algebra R

namespace BMWShortAlgebra

variable {R : Type*} [CommRing R] (l m : Rˣ) {n : ℕ}

/-- The class of an element of the free algebra on the letters. -/
def mk : FreeAlgebra R (Letter n) →ₐ[R] BMWShortAlgebra R l m n :=
  RingQuot.mkAlgHom R (Rel R l m n)

/-- The crossing generator `g i` of the algebra, as a unit: the class of its letter, whose inverse
is the class of the letter of the inverse. -/
def g (i : Fin (n - 1)) : (BMWShortAlgebra R l m n)ˣ where
  val := mk l m (FreeAlgebra.ι R (0, i))
  inv := mk l m (FreeAlgebra.ι R (1, i))
  val_inv := by
    rw [← map_mul, ← map_one (mk l m (n := n))]
    exact RingQuot.mkAlgHom_rel R (Or.inl ⟨i, rfl, rfl⟩)
  inv_val := by
    rw [← map_mul, ← map_one (mk l m (n := n))]
    exact RingQuot.mkAlgHom_rel R (Or.inr (Or.inl ⟨i, rfl, rfl⟩))

/-- The generator `e i` of the algebra: the class of its letter. -/
def e (i : Fin (n - 1)) : BMWShortAlgebra R l m n :=
  mk l m (FreeAlgebra.ι R (2, i))

end BMWShortAlgebra
