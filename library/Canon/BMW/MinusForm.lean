import Canon.Lemmas.Braid.Basic
import Mathlib.Algebra.RingQuot
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Data.Nat.Dist

/-!
# The Birman–Wenzl–Murakami algebra with the skein relation `g - g⁻¹ = z (e - 1)`

Goodman and Hauschild present the Birman–Wenzl–Murakami algebra `W_n` over a commutative ring
`R`, for a unit `λ` and elements `δ`, `z` of `R`, by generators `g i`, their inverses, and `e i`,
one of each for every pair of neighbouring strands.  The crossings `g i` satisfy the braid
relations, so the Artin generators of the braid group can be sent to them.

## Main definitions

* `BWMAlgebra R lam δ z n`: the algebra `W_n`, with its `Ring` and `Algebra R` structures.
* `BWMAlgebra.g`, `BWMAlgebra.e`: its generators; `g i` is a unit.
* `BWMAlgebra.ofBraid`: the homomorphism from the braid group on `n` strands to the units of
  `W_n` that sends `σ i` to `g i`.

The plus form `g + g⁻¹ = z (1 + e)` of Birman and Wenzl is `BMWAlgebraB`; the two forms are
compared in the tests of this file.
-/

namespace BWMAlgebra

/-- The letters of the presentation of the Birman–Wenzl–Murakami algebra on `n` strands, three
for each pair `i`, `i + 1` of neighbouring strands: `Sum.inl i` for the crossing `g i`,
`Sum.inr (Sum.inl i)` for its inverse and `Sum.inr (Sum.inr i)` for the cup over a cap `e i`. -/
abbrev Letter (n : ℕ) : Type :=
  Fin (n - 1) ⊕ Fin (n - 1) ⊕ Fin (n - 1)

variable (R : Type*) [CommRing R]

/-- The letter `g i` in the free algebra. -/
def freeG (n : ℕ) (i : Fin (n - 1)) : FreeAlgebra R (Letter n) :=
  FreeAlgebra.ι R (Sum.inl i)

/-- The letter for the inverse of `g i` in the free algebra. -/
def freeGInv (n : ℕ) (i : Fin (n - 1)) : FreeAlgebra R (Letter n) :=
  FreeAlgebra.ι R (Sum.inr (Sum.inl i))

/-- The letter `e i` in the free algebra. -/
def freeE (n : ℕ) (i : Fin (n - 1)) : FreeAlgebra R (Letter n) :=
  FreeAlgebra.ι R (Sum.inr (Sum.inr i))

/-- The defining relations (1) to (7) of the Birman–Wenzl–Murakami algebra on `n` strands, in
the order of the source, between elements of the free algebra on the letters.  Two indices at
distance one are neighbours `i`, `i ± 1`. -/
def Rel (lam : Rˣ) (δ z : R) (n : ℕ) (x y : FreeAlgebra R (Letter n)) : Prop :=
  (∃ i, x = freeG R n i * freeGInv R n i ∧ y = 1) ∨
  (∃ i, x = freeGInv R n i * freeG R n i ∧ y = 1) ∨
  (∃ i, x = freeE R n i * freeE R n i ∧ y = δ • freeE R n i) ∨
  (∃ i j : Fin (n - 1), i.val + 1 = j.val ∧
    x = freeG R n i * freeG R n j * freeG R n i ∧ y = freeG R n j * freeG R n i * freeG R n j) ∨
  (∃ i j : Fin (n - 1), 2 ≤ Nat.dist i.val j.val ∧
    x = freeG R n i * freeG R n j ∧ y = freeG R n j * freeG R n i) ∨
  (∃ i j : Fin (n - 1), 2 ≤ Nat.dist i.val j.val ∧
    x = freeG R n i * freeE R n j ∧ y = freeE R n j * freeG R n i) ∨
  (∃ i j : Fin (n - 1), 2 ≤ Nat.dist i.val j.val ∧
    x = freeE R n i * freeE R n j ∧ y = freeE R n j * freeE R n i) ∨
  (∃ i j : Fin (n - 1), Nat.dist i.val j.val = 1 ∧
    x = freeE R n i * freeE R n j * freeE R n i ∧ y = freeE R n i) ∨
  (∃ i j : Fin (n - 1), Nat.dist i.val j.val = 1 ∧
    x = freeG R n i * freeG R n j * freeE R n i ∧ y = freeE R n j * freeE R n i) ∨
  (∃ i j : Fin (n - 1), Nat.dist i.val j.val = 1 ∧
    x = freeE R n i * freeG R n j * freeG R n i ∧ y = freeE R n i * freeE R n j) ∨
  (∃ i, x = freeG R n i - freeGInv R n i ∧ y = z • (freeE R n i - 1)) ∨
  (∃ i, x = freeG R n i * freeE R n i ∧ y = ((lam⁻¹ : Rˣ) : R) • freeE R n i) ∨
  (∃ i, x = freeE R n i * freeG R n i ∧ y = ((lam⁻¹ : Rˣ) : R) • freeE R n i) ∨
  (∃ i j : Fin (n - 1), Nat.dist i.val j.val = 1 ∧
    x = freeE R n i * freeG R n j * freeE R n i ∧ y = (lam : R) • freeE R n i)

namespace Rel

variable {R} {lam : Rˣ} {δ z : R} {n : ℕ}

/-- Relation (1): the letter `g i` times the letter for its inverse is related to `1`. -/
theorem g_mul_gInv (i : Fin (n - 1)) : Rel R lam δ z n (freeG R n i * freeGInv R n i) 1 :=
  Or.inl ⟨i, rfl, rfl⟩

/-- Relation (1): the letter for the inverse of `g i` times the letter `g i` is related to
`1`. -/
theorem gInv_mul_g (i : Fin (n - 1)) : Rel R lam δ z n (freeGInv R n i * freeG R n i) 1 :=
  Or.inr (Or.inl ⟨i, rfl, rfl⟩)

/-- Relation (2), the idempotent relation. -/
theorem e_mul_e (i : Fin (n - 1)) : Rel R lam δ z n (freeE R n i * freeE R n i) (δ • freeE R n i) :=
  Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl⟩))

/-- Relation (3), the braid relation for `j = i + 1`. -/
theorem braid (i j : Fin (n - 1)) (h : i.val + 1 = j.val) :
    Rel R lam δ z n (freeG R n i * freeG R n j * freeG R n i)
      (freeG R n j * freeG R n i * freeG R n j) :=
  Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, h, rfl, rfl⟩)))

/-- Relation (3): distant crossings commute. -/
theorem g_comm (i j : Fin (n - 1)) (h : 2 ≤ Nat.dist i.val j.val) :
    Rel R lam δ z n (freeG R n i * freeG R n j) (freeG R n j * freeG R n i) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, h, rfl, rfl⟩))))

/-- Relation (4): a crossing commutes with a distant `e j`. -/
theorem g_e_comm (i j : Fin (n - 1)) (h : 2 ≤ Nat.dist i.val j.val) :
    Rel R lam δ z n (freeG R n i * freeE R n j) (freeE R n j * freeG R n i) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, h, rfl, rfl⟩)))))

/-- Relation (4): distant `e i`, `e j` commute. -/
theorem e_comm (i j : Fin (n - 1)) (h : 2 ≤ Nat.dist i.val j.val) :
    Rel R lam δ z n (freeE R n i * freeE R n j) (freeE R n j * freeE R n i) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, h, rfl, rfl⟩))))))

/-- Relation (5), the first tangle relation. -/
theorem e_e_e (i j : Fin (n - 1)) (h : Nat.dist i.val j.val = 1) :
    Rel R lam δ z n (freeE R n i * freeE R n j * freeE R n i) (freeE R n i) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, h, rfl, rfl⟩)))))))

/-- Relation (5), the second tangle relation. -/
theorem g_g_e (i j : Fin (n - 1)) (h : Nat.dist i.val j.val = 1) :
    Rel R lam δ z n (freeG R n i * freeG R n j * freeE R n i) (freeE R n j * freeE R n i) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl ⟨i, j, h, rfl, rfl⟩))))))))

/-- Relation (5), the third tangle relation. -/
theorem e_g_g (i j : Fin (n - 1)) (h : Nat.dist i.val j.val = 1) :
    Rel R lam δ z n (freeE R n i * freeG R n j * freeG R n i) (freeE R n i * freeE R n j) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl ⟨i, j, h, rfl, rfl⟩)))))))))

/-- Relation (6), the Kauffman skein relation. -/
theorem skein (i : Fin (n - 1)) :
    Rel R lam δ z n (freeG R n i - freeGInv R n i) (z • (freeE R n i - 1)) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl ⟨i, rfl, rfl⟩))))))))))

/-- Relation (7), untwisting on the left. -/
theorem g_mul_e (i : Fin (n - 1)) :
    Rel R lam δ z n (freeG R n i * freeE R n i) (((lam⁻¹ : Rˣ) : R) • freeE R n i) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl ⟨i, rfl, rfl⟩)))))))))))

/-- Relation (7), untwisting on the right. -/
theorem e_mul_g (i : Fin (n - 1)) :
    Rel R lam δ z n (freeE R n i * freeG R n i) (((lam⁻¹ : Rˣ) : R) • freeE R n i) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inl ⟨i, rfl, rfl⟩))))))))))))

/-- Relation (7), untwisting between neighbours. -/
theorem e_g_e (i j : Fin (n - 1)) (h : Nat.dist i.val j.val = 1) :
    Rel R lam δ z n (freeE R n i * freeG R n j * freeE R n i) ((lam : R) • freeE R n i) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr ⟨i, j, h, rfl, rfl⟩))))))))))))

end Rel

end BWMAlgebra

/-- The Birman–Wenzl–Murakami algebra `W_n` on `n` strands over a commutative ring `R`, with
parameters a unit `λ` and elements `δ`, `z` of `R`: the `R`-algebra generated by elements `g i`,
their inverses and elements `e i`, for `i : Fin (n - 1)`, subject to the relations

* `e i * e i = δ e i`;
* `g i * g j * g i = g j * g i * g j` for `j = i + 1`, and `g i * g j = g j * g i`,
  `g i * e j = e j * g i`, `e i * e j = e j * e i` when `i` and `j` differ by at least two;
* for `i` and `j` that differ by one: `e i * e j * e i = e i`, `g i * g j * e i = e j * e i` and
  `e i * g j * g i = e i * e j`;
* the skein relation `g i - (g i)⁻¹ = z (e i - 1)`;
* `g i * e i = e i * g i = λ⁻¹ e i`, and `e i * g j * e i = λ e i` for `i` and `j` that differ
  by one.

The source assumes moreover that `δ` is invertible and that `λ⁻¹ - λ = z (δ - 1)`; the
presentation does not need it, and without the second condition the `e i` are killed by
`λ⁻¹ - λ - z (δ - 1)`.

See more: goodman-hauschild-affine-bmw p.15
Convention: indices start at `0`, so `g i`, `e i` are the source's `g_{i+1}`, `e_{i+1}`; `δ`, `z` are any elements of `R` (the source: `δ` invertible, `λ⁻¹ - λ = z (δ - 1)`); for `n ≤ 1` there is no generator and the algebra is `R`. -/
def BWMAlgebra (R : Type*) [CommRing R] (lam : Rˣ) (δ z : R) (n : ℕ) : Type _ :=
  RingQuot (BWMAlgebra.Rel R lam δ z n)
deriving Ring, Algebra R

namespace BWMAlgebra

variable {R : Type*} [CommRing R] (lam : Rˣ) (δ z : R) {n : ℕ}

/-- The class of an element of the free algebra on the letters. -/
def mk : FreeAlgebra R (Letter n) →ₐ[R] BWMAlgebra R lam δ z n :=
  RingQuot.mkAlgHom R (Rel R lam δ z n)

/-- The crossing generator `g i` of the Birman–Wenzl–Murakami algebra, as a unit: the class of
the letter `g i`, whose inverse is the class of the letter for the inverse.

See more: goodman-hauschild-affine-bmw p.15
Convention: indices start at `0`, so `g i` is the source's `g_{i+1}`, with `g i * e i = λ⁻¹ e i`. -/
def g (i : Fin (n - 1)) : (BWMAlgebra R lam δ z n)ˣ where
  val := mk lam δ z (freeG R n i)
  inv := mk lam δ z (freeGInv R n i)
  val_inv := by
    have h := RingQuot.mkAlgHom_rel R (Rel.g_mul_gInv (lam := lam) (δ := δ) (z := z) i)
    rwa [map_mul, map_one] at h
  inv_val := by
    have h := RingQuot.mkAlgHom_rel R (Rel.gInv_mul_g (lam := lam) (δ := δ) (z := z) i)
    rwa [map_mul, map_one] at h

/-- The generator `e i` of the Birman–Wenzl–Murakami algebra: the class of the letter `e i`.

See more: goodman-hauschild-affine-bmw p.15
Convention: indices start at `0`, so `e i` is the source's `e_{i+1}`, with `e i * e i = δ e i`. -/
def e (i : Fin (n - 1)) : BWMAlgebra R lam δ z n :=
  mk lam δ z (freeE R n i)

/-- Distant crossing generators commute. -/
theorem g_mul_g_comm (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val) :
    g lam δ z i * g lam δ z j = g lam δ z j * g lam δ z i := by
  refine Units.ext ?_
  have hd : 2 ≤ Nat.dist i.val j.val := by rw [Nat.dist_eq_sub_of_le (by omega)]; omega
  have hr := RingQuot.mkAlgHom_rel R (Rel.g_comm (lam := lam) (δ := δ) (z := z) i j hd)
  rwa [map_mul, map_mul] at hr

/-- Neighbouring crossing generators satisfy the braid relation. -/
theorem g_mul_g_mul_g (i j : Fin (n - 1)) (h : i.val + 1 = j.val) :
    g lam δ z i * g lam δ z j * g lam δ z i = g lam δ z j * g lam δ z i * g lam δ z j := by
  refine Units.ext ?_
  have hr := RingQuot.mkAlgHom_rel R (Rel.braid (lam := lam) (δ := δ) (z := z) i j h)
  rwa [map_mul, map_mul, map_mul, map_mul] at hr

/-- The homomorphism `ψ` from the braid group on `n` strands to the group of units of the
Birman–Wenzl–Murakami algebra `W_n` that sends each Artin generator `σ i` to the crossing
generator `g i`.  It exists because the `g i` are units that satisfy the braid relations.

See more: goodman-hauschild-affine-bmw p.15
See more: goodman-hauschild-affine-bmw p.37
Convention: both families of generators are numbered from `0`, so `σ i ↦ g i` is the source's `σ_{i+1} ↦ g_{i+1}`; for `n = 0`, outside the source's range, the braid group is trivial and so is the map, as for `n = 1`. -/
def ofBraid (n : ℕ) : Braid.BraidGroup n →* (BWMAlgebra R lam δ z n)ˣ :=
  Braid.BraidGroup.lift (fun i => g lam δ z i) (g_mul_g_comm lam δ z) (g_mul_g_mul_g lam δ z)

end BWMAlgebra
