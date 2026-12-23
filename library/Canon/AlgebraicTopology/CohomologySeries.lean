import Canon.AlgebraicTopology.CohomologyRing
import Canon.Lemmas.Algebra.GradedSeries
import Mathlib.Data.ZMod.Basic

/-!
# The ring of formal cohomology series of a space

For a topological space `B`, a formal cohomology series is a formal infinite sum
`a 0 + a 1 + a 2 + ⋯` with one term `a i` in each singular cohomology group `H^i(B; ℤ/2)`.  These
series are added term by term, and multiplied like power series, by the cup product: the term of
degree `n` of a product collects the cup products `a i ⌣ b j` with `i + j = n`.  They form a
commutative ring `H^∞(B; ℤ/2)`.

## Main definitions

* `AlgebraicTopology.CohomologySeries B`: the formal cohomology series of `B`, as sequences.
* `AlgebraicTopology.CohomologySeries.commRing`: the ring structure of `H^∞(B; ℤ/2)`.
-/

universe u

open DirectSum

namespace AlgebraicTopology

variable (B : Type u) [TopologicalSpace B]

/-- The formal cohomology series of a topological space `B`: the sequences `a 0, a 1, a 2, …`
with `a i` in the singular cohomology group `H^i(B; ℤ/2)`, one term for every `i ≥ 0`, read as
the formal infinite sums `a 0 + a 1 + a 2 + ⋯`.  They make up the Cartesian product of the groups
`H^i(B; ℤ/2)`. -/
def CohomologySeries : Type u :=
  ∀ i : ℕ, singularCohomologyB (ZMod 2) B (ZMod 2) i

namespace CohomologySeries

/-- Formal cohomology series are added term by term: the additive group of the Cartesian product
of the groups `H^i(B; ℤ/2)`. -/
noncomputable instance : AddCommGroup (CohomologySeries B) :=
  inferInstanceAs (AddCommGroup (∀ i : ℕ, singularCohomologyB (ZMod 2) B (ZMod 2) i))

variable {B}

/-- A cohomology class of degree `i` as a class of degree `j`, when the degrees `i` and `j` are
equal. -/
def castDeg {i j : ℕ} (h : i = j) (x : singularCohomologyB (ZMod 2) B (ZMod 2) i) :
    singularCohomologyB (ZMod 2) B (ZMod 2) j :=
  h ▸ x

/-- The product of two formal cohomology series: its term of degree `n` is the sum, over the
pairs `(i, j)` with `i + j = n`, of the cup products of the term of degree `i` of the first
series and the term of degree `j` of the second, a class of degree `i + j = n`. -/
noncomputable def mul (a b : CohomologySeries B) : CohomologySeries B := fun n =>
  ∑ p ∈ (Finset.antidiagonal n).attach,
    castDeg (Finset.mem_antidiagonal.mp p.2)
      (cupProductB (LinearMap.mul (ZMod 2) (ZMod 2)) (a p.1.1) (b p.1.2))

/-- The formal cohomology series with the single term `x` in the degree `i`: its terms of the
other degrees are zero. -/
noncomputable def single (i : ℕ) (x : singularCohomologyB (ZMod 2) B (ZMod 2) i) :
    CohomologySeries B :=
  Pi.single (M := fun i : ℕ => singularCohomologyB (ZMod 2) B (ZMod 2) i) i x

/-- The unit formal cohomology series: its term of degree `0` is the class of the cocycle that
takes every point of `B` to `1`, and its terms of positive degree are zero. -/
noncomputable def one : CohomologySeries B :=
  single 0 (Submodule.Quotient.mk ⟨fun _ => 1, const_mem_singularCocycles_zero 1⟩)

theorem of_castDeg {i j : ℕ} (h : i = j) (x : singularCohomologyB (ZMod 2) B (ZMod 2) i) :
    DirectSum.of (fun n : ℕ => singularCohomologyB (ZMod 2) B (ZMod 2) n) j (castDeg h x) =
      DirectSum.of (fun n : ℕ => singularCohomologyB (ZMod 2) B (ZMod 2) n) i x := by
  subst h
  rfl

/-- In the direct sum of the cohomology groups modulo 2, homogeneous elements commute. -/
theorem of_mul_of_comm {i j : ℕ} (x : singularCohomologyB (ZMod 2) B (ZMod 2) i)
    (y : singularCohomologyB (ZMod 2) B (ZMod 2) j) :
    DirectSum.of (fun n : ℕ => singularCohomologyB (ZMod 2) B (ZMod 2) n) i x *
        DirectSum.of (fun n : ℕ => singularCohomologyB (ZMod 2) B (ZMod 2) n) j y =
      DirectSum.of (fun n : ℕ => singularCohomologyB (ZMod 2) B (ZMod 2) n) j y *
        DirectSum.of (fun n : ℕ => singularCohomologyB (ZMod 2) B (ZMod 2) n) i x := by
  rw [DirectSum.of_mul_of, DirectSum.of_mul_of]
  refine DirectSum.of_eq_of_gradedMonoid_eq ?_
  have h := gradedMonoid_mk_cupProductB_comm (LinearMap.mul (ZMod 2) (ZMod 2)) x y
  have hs : ((-1 : ℤ) ^ (i * j)) •
      cupProductB (LinearMap.mul (ZMod 2) (ZMod 2)).flip y x =
      cupProductB (LinearMap.mul (ZMod 2) (ZMod 2)) y x := by
    rw [LinearMap.flip_mul]
    rcases neg_one_pow_eq_or ℤ (i * j) with h1 | h1
    · rw [h1, one_smul]
    · rw [h1, neg_smul, one_smul, ZModModule.neg_eq_self]
  rw [hs] at h
  exact h

/-- The power series of a product of formal cohomology series is the product of their power
series. -/
theorem toPowerSeries_mul (a b : CohomologySeries B) :
    GradedSeries.toPowerSeries (mul a b) =
      GradedSeries.toPowerSeries a * GradedSeries.toPowerSeries b :=
  GradedSeries.toPowerSeries_mul a b (mul a b) fun n =>
    GradedSeries.of_sum_attach (Finset.antidiagonal n) n a b _ fun p => by
      rw [of_castDeg, DirectSum.of_mul_of]
      rfl

/-- The power series of the unit formal cohomology series is `1`. -/
theorem toPowerSeries_one :
    GradedSeries.toPowerSeries (one : CohomologySeries B) = 1 :=
  GradedSeries.toPowerSeries_single_zero_one

theorem toPowerSeries_add (a b : CohomologySeries B) :
    GradedSeries.toPowerSeries (a + b) =
      GradedSeries.toPowerSeries a + GradedSeries.toPowerSeries b :=
  GradedSeries.toPowerSeries_add a b

theorem toPowerSeries_zero : GradedSeries.toPowerSeries (0 : CohomologySeries B) = 0 :=
  GradedSeries.toPowerSeries_zero

theorem toPowerSeries_comm (a b : CohomologySeries B) :
    GradedSeries.toPowerSeries a * GradedSeries.toPowerSeries b =
      GradedSeries.toPowerSeries b * GradedSeries.toPowerSeries a :=
  GradedSeries.toPowerSeries_mul_comm (fun _ _ x y => of_mul_of_comm x y) a b

protected theorem mul_assoc (a b c : CohomologySeries B) : mul (mul a b) c = mul a (mul b c) :=
  GradedSeries.toPowerSeries_injective (by
    rw [toPowerSeries_mul, toPowerSeries_mul, toPowerSeries_mul, toPowerSeries_mul, mul_assoc])

protected theorem one_mul (a : CohomologySeries B) : mul one a = a :=
  GradedSeries.toPowerSeries_injective (by rw [toPowerSeries_mul, toPowerSeries_one, one_mul])

protected theorem mul_one (a : CohomologySeries B) : mul a one = a :=
  GradedSeries.toPowerSeries_injective (by rw [toPowerSeries_mul, toPowerSeries_one, mul_one])

protected theorem mul_add (a b c : CohomologySeries B) : mul a (b + c) = mul a b + mul a c :=
  GradedSeries.toPowerSeries_injective (by
    rw [toPowerSeries_mul, toPowerSeries_add, toPowerSeries_add,
      toPowerSeries_mul, toPowerSeries_mul, mul_add])

protected theorem add_mul (a b c : CohomologySeries B) : mul (a + b) c = mul a c + mul b c :=
  GradedSeries.toPowerSeries_injective (by
    rw [toPowerSeries_mul, toPowerSeries_add, toPowerSeries_add,
      toPowerSeries_mul, toPowerSeries_mul, add_mul])

protected theorem zero_mul (a : CohomologySeries B) : mul 0 a = 0 :=
  GradedSeries.toPowerSeries_injective (by
    rw [toPowerSeries_mul, toPowerSeries_zero, zero_mul])

protected theorem mul_zero (a : CohomologySeries B) : mul a 0 = 0 :=
  GradedSeries.toPowerSeries_injective (by
    rw [toPowerSeries_mul, toPowerSeries_zero, mul_zero])

protected theorem mul_comm (a b : CohomologySeries B) : mul a b = mul b a :=
  GradedSeries.toPowerSeries_injective (by
    rw [toPowerSeries_mul, toPowerSeries_mul, toPowerSeries_comm])

/-- The **ring of formal cohomology series** `H^∞(B; ℤ/2)` of a topological space `B`.  Its
elements are the formal infinite sums `a 0 + a 1 + a 2 + ⋯` with one term `a i` in each singular
cohomology group `H^i(B; ℤ/2)`, `i ≥ 0`; its additive group is the Cartesian product of these
groups, with the addition term by term.  The product of two series has in degree `n` the sum
`∑ a i ⌣ b j` of the cup products over the pairs with `i + j = n`, and the unit is the class in
degree `0` of the cocycle with the constant value `1`.  This product is associative and, the
coefficients being taken modulo 2, commutative.

See more: standard textbooks
Convention: a formal sum is the sequence of its terms, a function on the natural numbers; the cup product is `cupProductB` for the multiplication of ℤ/2, given on cocycles by the front face and back face formula. -/
noncomputable instance commRing : CommRing (CohomologySeries B) where
  __ := (inferInstance : AddCommGroup (CohomologySeries B))
  mul := mul
  one := one
  mul_assoc := CohomologySeries.mul_assoc
  one_mul := CohomologySeries.one_mul
  mul_one := CohomologySeries.mul_one
  left_distrib := CohomologySeries.mul_add
  right_distrib := CohomologySeries.add_mul
  zero_mul := CohomologySeries.zero_mul
  mul_zero := CohomologySeries.mul_zero
  mul_comm := CohomologySeries.mul_comm

end CohomologySeries

end AlgebraicTopology
