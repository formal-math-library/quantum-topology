import Mathlib.Algebra.DirectSum.Ring
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Sequences of homogeneous elements of a graded ring as power series

Let `A` be a ring graded by the natural numbers, in the form of a graded multiplication on the
family of its homogeneous components.  A sequence `a 0, a 1, a 2, …` of homogeneous elements,
`a i` of degree `i`, is the formal sum `a 0 + a 1 + a 2 + ⋯`.  Such formal sums are multiplied by
collecting the products `a i * b j` with `i + j = n` in the degree `n`.  The laws of this product
are those of the ring of power series over the direct sum `⨁ i, A i`: the sequence `a` goes to
the power series with the coefficients `a i`, and this is injective and takes the product of
formal sums to the product of power series.

## Main statements

* `GradedSeries.toPowerSeries`: the power series of a sequence of homogeneous elements.
* `GradedSeries.toPowerSeries_injective`: a sequence is determined by its power series.
* `GradedSeries.toPowerSeries_mul`: a sequence whose term of degree `n` is the sum of the
  products `a i * b j` with `i + j = n` goes to the product of the power series of `a` and `b`.
* `GradedSeries.toPowerSeries_single_zero_one`: the sequence with the unit in degree `0` and
  zero elsewhere goes to the power series `1`.
* `GradedSeries.toPowerSeries_mul_comm`: if homogeneous elements commute, then so do the power
  series of sequences.
-/

open DirectSum

namespace GradedSeries

variable {A : ℕ → Type*} [∀ i, AddCommMonoid (A i)] [DirectSum.GSemiring A]

/-- The power series over the direct sum `⨁ i, A i` of a sequence of homogeneous elements: its
coefficient of degree `n` is the term `a n` of the sequence. -/
noncomputable def toPowerSeries (a : ∀ i, A i) : PowerSeries (⨁ i, A i) :=
  PowerSeries.mk fun n => DirectSum.of A n (a n)

/-- The coefficient of degree `n` of the power series of a sequence `a` of homogeneous elements is
the element `a n`, seen in the direct sum. -/
theorem coeff_toPowerSeries (a : ∀ i, A i) (n : ℕ) :
    PowerSeries.coeff n (toPowerSeries a) = DirectSum.of A n (a n) :=
  PowerSeries.coeff_mk n _

/-- A sequence of homogeneous elements is determined by its power series. -/
theorem toPowerSeries_injective : Function.Injective (toPowerSeries (A := A)) := by
  intro a b h
  funext n
  have hn := congrArg (PowerSeries.coeff n) h
  rw [coeff_toPowerSeries, coeff_toPowerSeries] at hn
  exact DirectSum.of_injective n hn

/-- The zero sequence goes to the power series `0`. -/
theorem toPowerSeries_zero : toPowerSeries (0 : ∀ i, A i) = 0 := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_toPowerSeries, Pi.zero_apply, map_zero, map_zero]

/-- The power series of a sum of two sequences of homogeneous elements is the sum of their power
series. -/
theorem toPowerSeries_add (a b : ∀ i, A i) :
    toPowerSeries (a + b) = toPowerSeries a + toPowerSeries b := by
  refine PowerSeries.ext fun n => ?_
  rw [map_add, coeff_toPowerSeries, coeff_toPowerSeries, coeff_toPowerSeries, Pi.add_apply,
    map_add]

/-- A sum over a finite set `s` of pairs of degrees of elements of degree `n`, the element of
the pair `(i, j)` having the same image in the direct sum as the product of `a i` and `b j`, goes
to the sum of these products. -/
theorem of_sum_attach (s : Finset (ℕ × ℕ)) (n : ℕ) (a b : ∀ i, A i) (f : s → A n)
    (hf : ∀ p : s, DirectSum.of A n (f p) =
      DirectSum.of A p.1.1 (a p.1.1) * DirectSum.of A p.1.2 (b p.1.2)) :
    DirectSum.of A n (∑ p ∈ s.attach, f p) =
      ∑ p ∈ s, DirectSum.of A p.1 (a p.1) * DirectSum.of A p.2 (b p.2) := by
  rw [map_sum, ← Finset.sum_attach s]
  exact Finset.sum_congr rfl fun p _ => hf p

/-- A sequence `c` whose term of degree `n` is the sum of the products of `a i` and `b j` over
the pairs with `i + j = n` goes to the product of the power series of `a` and of `b`. -/
theorem toPowerSeries_mul (a b c : ∀ i, A i)
    (h : ∀ n, DirectSum.of A n (c n) =
      ∑ p ∈ Finset.antidiagonal n, DirectSum.of A p.1 (a p.1) * DirectSum.of A p.2 (b p.2)) :
    toPowerSeries c = toPowerSeries a * toPowerSeries b := by
  refine PowerSeries.ext fun n => ?_
  rw [PowerSeries.coeff_mul, coeff_toPowerSeries, h]
  simp only [coeff_toPowerSeries]

/-- The sequence with the unit in degree `0` and zero in the other degrees goes to the power
series `1`. -/
theorem toPowerSeries_single_zero_one :
    toPowerSeries (Pi.single 0 GradedMonoid.GOne.one : ∀ i, A i) = 1 := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_toPowerSeries, PowerSeries.coeff_one]
  cases n with
  | zero => rw [Pi.single_eq_same, if_pos rfl, DirectSum.one_def]
  | succ n => rw [Pi.single_eq_of_ne (Nat.succ_ne_zero n), map_zero, if_neg (Nat.succ_ne_zero n)]

/-- The power series of a sequence concentrated in degree `0` is a constant. -/
theorem toPowerSeries_single_zero (x : A 0) :
    toPowerSeries (Pi.single 0 x : ∀ i, A i) = PowerSeries.C (DirectSum.of A 0 x) := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_toPowerSeries, PowerSeries.coeff_C]
  cases n with
  | zero => rw [Pi.single_eq_same, if_pos rfl]
  | succ n => rw [Pi.single_eq_of_ne (Nat.succ_ne_zero n), map_zero, if_neg (Nat.succ_ne_zero n)]

/-- If the homogeneous elements commute in the direct sum, then the power series of sequences of
homogeneous elements commute. -/
theorem toPowerSeries_mul_comm
    (h : ∀ (i j : ℕ) (x : A i) (y : A j),
      DirectSum.of A i x * DirectSum.of A j y = DirectSum.of A j y * DirectSum.of A i x)
    (a b : ∀ i, A i) : toPowerSeries a * toPowerSeries b = toPowerSeries b * toPowerSeries a := by
  refine PowerSeries.ext fun n => ?_
  have key := Finset.Nat.sum_antidiagonal_swap (n := n) (M := ⨁ i, A i) (f := fun p =>
    PowerSeries.coeff p.1 (toPowerSeries b) * PowerSeries.coeff p.2 (toPowerSeries a))
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← key]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Prod.fst_swap, Prod.snd_swap, coeff_toPowerSeries, coeff_toPowerSeries]
  exact h _ _ _ _

end GradedSeries
