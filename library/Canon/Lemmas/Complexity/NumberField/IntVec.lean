import Canon.Lemmas.Complexity.PolyTime.Pi
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Coordinate vectors with integer entries

An element of a number field `K` with a basis `b` over `ℚ` is, up to a positive integer factor, a
combination of the basis with integer coefficients. This file writes such a combination as a
family of pairs of natural numbers, the pair `(p, m)` standing for the integer `p - m`
(`Complexity.IntVec`), and gives the operations on these families that compute sums, opposites
and products in `K`.

The product of two basis vectors has rational coordinates. A multiplication table
(`Complexity.MulTable`) holds a positive integer `den` and integers, each again a pair of natural
numbers, such that `den * (b i * b j)` is the combination of the basis with these integers as
coefficients; every basis has one (`Complexity.MulTable.exists_isTableOf`). The product of
families along the table (`Complexity.IntVec.mul`) then has the value `den` times the product of
the values (`Complexity.IntVec.val_mul`).
-/

namespace Complexity

/-- A family of `n` integers, each written as a pair `(p, m)` of natural numbers that stands for
`p - m`. -/
abbrev IntVec (n : ℕ) : Type :=
  Fin n → ℕ × ℕ

/-- A multiplication table for `n` basis vectors: a denominator, and for each pair of basis
vectors and each basis vector the positive and the negative part of an integer. -/
structure MulTable (n : ℕ) where
  /-- The common denominator of the coordinates of the products of basis vectors. -/
  den : ℕ
  /-- The positive parts of the numerators. -/
  pos : Fin n → Fin n → Fin n → ℕ
  /-- The negative parts of the numerators. -/
  neg : Fin n → Fin n → Fin n → ℕ

variable {n : ℕ} {K : Type*} [Field K] [Algebra ℚ K]

/-- The table `T` is a multiplication table of the basis `b`: its denominator is positive, and
the denominator times the product of two basis vectors is the combination of the basis with the
integers of the table as coefficients. -/
def MulTable.IsTableOf (T : MulTable n) (b : Module.Basis (Fin n) ℚ K) : Prop :=
  0 < T.den ∧ ∀ i j, (T.den : K) * (b i * b j) =
    ∑ k, ((T.pos i j k : K) - (T.neg i j k : K)) * b k

/-- The sum of all the natural numbers of a table. -/
def MulTable.total (T : MulTable n) : ℕ :=
  ∑ i, ∑ j, ∑ k, (T.pos i j k + T.neg i j k)

/-- **Every basis has a multiplication table**: the denominator is the product of the
denominators of the coordinates of the products of two basis vectors. -/
theorem MulTable.exists_isTableOf (b : Module.Basis (Fin n) ℚ K) :
    ∃ T : MulTable n, T.IsTableOf b := by
  classical
  let c : Fin n → Fin n → Fin n → ℚ := fun i j k => b.repr (b i * b j) k
  let d : ℕ := ∏ i, ∏ j, ∏ k, (c i j k).den
  have hd : 0 < d := Finset.prod_pos fun i _ => Finset.prod_pos fun j _ =>
    Finset.prod_pos fun k _ => (c i j k).den_pos
  have hdvd : ∀ i j k, (c i j k).den ∣ d := fun i j k =>
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ k)).trans
      ((Finset.dvd_prod_of_mem (fun j => ∏ k, (c i j k).den) (Finset.mem_univ j)).trans
        (Finset.dvd_prod_of_mem (fun i => ∏ j, ∏ k, (c i j k).den) (Finset.mem_univ i)))
  let Z : Fin n → Fin n → Fin n → ℤ := fun i j k => (c i j k).num * ((d / (c i j k).den : ℕ) : ℤ)
  have hZ : ∀ i j k, (Z i j k : ℚ) = d * c i j k := by
    intro i j k
    obtain ⟨e, he⟩ := hdvd i j k
    have h₁ : d / (c i j k).den = e := by
      rw [he]
      exact Nat.mul_div_cancel_left _ (c i j k).den_pos
    have h₃ : (d : ℚ) = (c i j k).den * e := by rw [he]; push_cast; ring
    simp only [Z, h₁]
    push_cast
    rw [h₃, mul_right_comm, Rat.den_mul_eq_num]
  refine ⟨⟨d, fun i j k => (Z i j k).toNat, fun i j k => (-Z i j k).toNat⟩, hd, fun i j => ?_⟩
  have h1 : ∀ k, (((Z i j k).toNat : K) - ((-Z i j k).toNat : K)) = ((Z i j k : ℤ) : K) := by
    intro k
    have h := congrArg (Int.cast : ℤ → K) (Int.toNat_sub_toNat_neg (Z i j k))
    push_cast at h
    exact h
  conv_lhs => rw [← b.sum_repr (b i * b j)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h1, Algebra.smul_def, ← mul_assoc]
  congr 1
  have h := congrArg (algebraMap ℚ K) (hZ i j k)
  rw [map_mul, map_natCast, map_intCast] at h
  exact h.symm

namespace IntVec

/-- The element of `K` that a family of integers writes in the basis `b`. -/
noncomputable def val (b : Module.Basis (Fin n) ℚ K) (a : IntVec n) : K :=
  ∑ i, (((a i).1 : K) - ((a i).2 : K)) * b i

/-- The sum of two families of integers. -/
def add (a c : IntVec n) : IntVec n :=
  fun i => ((a i).1 + (c i).1, (a i).2 + (c i).2)

/-- The opposite of a family of integers. -/
def neg (a : IntVec n) : IntVec n :=
  fun i => ((a i).2, (a i).1)

/-- The multiple of a family of integers by a natural number. -/
def smul (k : ℕ) (a : IntVec n) : IntVec n :=
  fun i => (k * (a i).1, k * (a i).2)

/-- The family with one entry `p` at the place `i₀` and zero elsewhere. -/
def single (i₀ : Fin n) (p : ℕ × ℕ) : IntVec n :=
  fun i => if i = i₀ then p else (0, 0)

/-- The product of two families of integers along a multiplication table. -/
def mul (T : MulTable n) (a c : IntVec n) : IntVec n :=
  fun k =>
    (∑ i, ∑ j, (((a i).1 * (c j).1 + (a i).2 * (c j).2) * T.pos i j k +
        ((a i).1 * (c j).2 + (a i).2 * (c j).1) * T.neg i j k),
      ∑ i, ∑ j, (((a i).1 * (c j).1 + (a i).2 * (c j).2) * T.neg i j k +
        ((a i).1 * (c j).2 + (a i).2 * (c j).1) * T.pos i j k))

/-- The sum of all the natural numbers of a family. -/
def mass (a : IntVec n) : ℕ :=
  ∑ i, ((a i).1 + (a i).2)

variable (b : Module.Basis (Fin n) ℚ K)

/-- The value of a sum is the sum of the values. -/
theorem val_add (a c : IntVec n) : val b (add a c) = val b a + val b c := by
  simp only [val, add, Nat.cast_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The value of the opposite is the opposite of the value. -/
theorem val_neg (a : IntVec n) : val b (neg a) = -val b a := by
  simp only [val, neg, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The value of a multiple is the multiple of the value. -/
theorem val_smul (k : ℕ) (a : IntVec n) : val b (smul k a) = k * val b a := by
  simp only [val, smul, Nat.cast_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The value of a family with one entry. -/
theorem val_single (i₀ : Fin n) (p : ℕ × ℕ) :
    val b (single i₀ p) = ((p.1 : K) - (p.2 : K)) * b i₀ := by
  rw [val, Finset.sum_eq_single i₀]
  · simp [single]
  · intro i _ hi
    simp [single, hi]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- **The value of a product.** Along a multiplication table of the basis, the product of two
families has the value: denominator of the table times the product of the values. -/
theorem val_mul {T : MulTable n} (hT : T.IsTableOf b) (a c : IntVec n) :
    val b (mul T a c) = T.den * (val b a * val b c) := by
  have h : ∀ i j, (((a i).1 : K) - (a i).2) * b i * ((((c j).1 : K) - (c j).2) * b j) * T.den =
      ∑ k, (((a i).1 : K) - (a i).2) * (((c j).1 : K) - (c j).2) *
        ((T.pos i j k : K) - (T.neg i j k : K)) * b k := by
    intro i j
    have e := hT.2 i j
    calc (((a i).1 : K) - (a i).2) * b i * ((((c j).1 : K) - (c j).2) * b j) * T.den
        = (((a i).1 : K) - (a i).2) * (((c j).1 : K) - (c j).2) * ((T.den : K) * (b i * b j)) := by
          ring
      _ = _ := by
          rw [e, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
  have h' : (T.den : K) * (val b a * val b c) =
      ∑ k, ∑ i, ∑ j, (((a i).1 : K) - (a i).2) * (((c j).1 : K) - (c j).2) *
        ((T.pos i j k : K) - (T.neg i j k : K)) * b k := by
    rw [mul_comm, val, val, Finset.sum_mul_sum, Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => h i j
  rw [h', val]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [mul, Nat.cast_sum, Nat.cast_add, Nat.cast_mul, ← Finset.sum_sub_distrib,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The coordinates of the value of a family of integers are its integers. -/
theorem repr_val (a : IntVec n) (i : Fin n) :
    b.repr (val b a) i = ((a i).1 : ℚ) - ((a i).2 : ℚ) := by
  have h : val b a = ∑ i, (((a i).1 : ℚ) - ((a i).2 : ℚ)) • b i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, map_sub, map_natCast, map_natCast]
  rw [h, b.repr_sum_self]

/-- The sum of the absolute values of a family of integers. -/
def absSum (a : IntVec n) : ℕ :=
  ∑ i, (((a i).1 - (a i).2) + ((a i).2 - (a i).1))

/-- The value of a family of integers is zero exactly when the sum of the absolute values of
the integers is zero. -/
theorem val_eq_zero_iff (a : IntVec n) : val b a = 0 ↔ absSum a = 0 := by
  constructor
  · intro h
    refine Finset.sum_eq_zero fun i _ => ?_
    have e := repr_val b a i
    rw [h, map_zero, Finsupp.zero_apply] at e
    have e' : (a i).1 = (a i).2 := by exact_mod_cast (sub_eq_zero.1 e.symm)
    omega
  · intro h
    refine Finset.sum_eq_zero fun i _ => ?_
    have e := Finset.sum_eq_zero_iff.1 h i (Finset.mem_univ i)
    have e' : (a i).1 = (a i).2 := by omega
    rw [e', sub_self, zero_mul]

/-- The mass of a sum is the sum of the masses. -/
theorem mass_add (a c : IntVec n) : mass (add a c) = mass a + mass c := by
  simp only [mass, add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The two numbers at a place of a family add up to at most its mass. -/
theorem add_le_mass (a : IntVec n) (i : Fin n) : (a i).1 + (a i).2 ≤ mass a :=
  Finset.single_le_sum (f := fun i => (a i).1 + (a i).2) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)

/-- The mass of a product along a table is at most the total of the table times the product of
the masses. -/
theorem mass_mul_le (T : MulTable n) (a c : IntVec n) :
    mass (mul T a c) ≤ T.total * (mass a * mass c) := by
  have h : mass (mul T a c) =
      ∑ i, ∑ j, ∑ k, ((a i).1 + (a i).2) * ((c j).1 + (c j).2) * (T.pos i j k + T.neg i j k) := by
    simp only [mass, mul, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [h, MulTable.total, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Nat.mul_comm (T.pos i j k + T.neg i j k)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (add_le_mass a i) (add_le_mass c j))

end IntVec

end Complexity
