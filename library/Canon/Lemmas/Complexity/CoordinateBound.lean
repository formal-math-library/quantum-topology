import Canon.Complexity.Encoding
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Size
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# The size of the coordinates of a sum of products

Let `K` be a ring that is a rational vector space with a basis `b` indexed by `Fin n`, for
instance a number field with a basis over `ℚ`.  The word `Complexity.coordinateCode b x` writes
the numerators and denominators of the coordinates of `x` in binary, so its length is governed
by the sizes of these integers.  This file bounds them for an element that is given as a sum of
products of elements taken from a fixed finite set: the length of the word is then linear in the
number of factors and in the binary logarithm of the number of terms.

The bookkeeping is done by the predicate `Complexity.CoordBounded b M k A x`: every coordinate
of `x` is a fraction `a / M ^ k` with `a` an integer of absolute value at most `A`.

## Main results

* `Complexity.CoordBounded.sum`, `Complexity.CoordBounded.mul`,
  `Complexity.CoordBounded.list_prod`: sums of `m` terms multiply the bound `A` by `m`; a product
  adds the exponents `k`, plus one, and multiplies the bounds, times a constant of the basis; a
  product of `L` elements that are bounded with exponent `1` is bounded with exponent `2 * L + 1`
  by the `L`-th power of a constant.
* `Complexity.exists_coordBounded`: the elements of a finite set are bounded with exponent `1`
  for a common `M` and a common `A`.
* `Complexity.CoordBounded.length_coordinateCode_le`: the length of the word of a bounded
  element.
-/

namespace Complexity

open Computability

variable {n : ℕ} {K : Type*} [Ring K] [Algebra ℚ K] {b : Module.Basis (Fin n) ℚ K}
  {M k l A A' G : ℕ} {x y : K}

/-- Every coordinate of `x` in the basis `b` is a fraction `a / M ^ k` whose numerator `a` is an
integer of absolute value at most `A`. -/
def CoordBounded (b : Module.Basis (Fin n) ℚ K) (M k A : ℕ) (x : K) : Prop :=
  ∀ i, ∃ a : ℤ, b.repr x i * (M : ℚ) ^ k = a ∧ a.natAbs ≤ A

/-- A bound on the numerators may be enlarged. -/
theorem CoordBounded.mono (h : CoordBounded b M k A x) (hA : A ≤ A') : CoordBounded b M k A' x :=
  fun i => (h i).imp fun _ ha => ⟨ha.1, ha.2.trans hA⟩

/-- The numerators of a sum are the sums of the numerators. -/
theorem CoordBounded.add (hx : CoordBounded b M k A x) (hy : CoordBounded b M k A' y) :
    CoordBounded b M k (A + A') (x + y) := by
  intro i
  obtain ⟨a, ha, ha'⟩ := hx i
  obtain ⟨c, hc, hc'⟩ := hy i
  refine ⟨a + c, ?_, (Int.natAbs_add_le a c).trans (add_le_add ha' hc')⟩
  rw [map_add, Finsupp.add_apply, add_mul, ha, hc, Int.cast_add]

/-- A sum of `m` elements whose numerators are at most `A` has numerators at most `m * A`, with
the same denominator. -/
theorem CoordBounded.sum {ι : Type*} {S : Finset ι} {f : ι → K}
    (h : ∀ j ∈ S, CoordBounded b M k A (f j)) :
    CoordBounded b M k (S.card * A) (∑ j ∈ S, f j) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact fun i => ⟨0, by simp, by simp⟩
  | insert j S hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    exact ((h j (Finset.mem_insert_self j S)).add
      (ih fun j' hj' => h j' (Finset.mem_insert_of_mem hj'))).mono (le_of_eq (by ring))

/-- The coordinates of a product: if the products of two basis vectors have numerators at most
`G` over the denominator `M`, then the product of two elements with denominators `M ^ k` and
`M ^ l` has denominator `M ^ (k + l + 1)`, and its numerators are at most `n ^ 2` times the
product of `G` and the two bounds. -/
theorem CoordBounded.mul (hx : CoordBounded b M k A x)
    (hG : ∀ j l, CoordBounded b M 1 G (b j * b l)) (hy : CoordBounded b M l A' y) :
    CoordBounded b M (k + l + 1) (n * n * (A * A' * G)) (x * y) := by
  have hxy : x * y = ∑ p : Fin n × Fin n, (b.repr x p.1 * b.repr y p.2) • (b p.1 * b p.2) := by
    calc x * y = (∑ j, b.repr x j • b j) * ∑ j, b.repr y j • b j := by
          rw [b.sum_repr, b.sum_repr]
      _ = _ := by
          rw [Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
            smul_mul_smul_comm _ _ _ _
  have hcard : (Finset.univ : Finset (Fin n × Fin n)).card = n * n := by simp
  rw [hxy, ← hcard]
  refine CoordBounded.sum fun p _ i => ?_
  obtain ⟨a, ha, ha'⟩ := hx p.1
  obtain ⟨c, hc, hc'⟩ := hy p.2
  obtain ⟨g, hg, hg'⟩ := hG p.1 p.2 i
  refine ⟨a * c * g, ?_, ?_⟩
  · rw [map_smul, Finsupp.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_mul, ← ha, ← hc, ← hg]
    ring
  · rw [Int.natAbs_mul, Int.natAbs_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul ha' hc') hg'

/-- A product of `L` elements, each with numerators at most `A` over the denominator `M`, has
denominator `M ^ (2 * L + 1)` and numerators at most `(n ^ 2 * A * G) ^ L * A`, where `G` bounds
the numerators of the products of two basis vectors and `A` those of `1`. -/
theorem CoordBounded.list_prod (hG : ∀ j l, CoordBounded b M 1 G (b j * b l))
    (h1 : CoordBounded b M 1 A 1) (w : List K) (hw : ∀ f ∈ w, CoordBounded b M 1 A f) :
    CoordBounded b M (2 * w.length + 1) ((n * n * (A * G)) ^ w.length * A) w.prod := by
  induction w with
  | nil => simpa using h1
  | cons f w ih =>
    have h := (hw f List.mem_cons_self).mul hG (ih fun g hg => hw g (List.mem_cons_of_mem f hg))
    have e : 2 * (f :: w).length + 1 = 1 + (2 * w.length + 1) + 1 := by
      rw [List.length_cons]
      ring
    rw [List.prod_cons, e]
    exact h.mono (le_of_eq (by rw [List.length_cons]; ring))

/-- A coordinate that is a fraction with denominator `M ^ k` has, in lowest terms, a denominator
at most `M ^ k`. -/
theorem CoordBounded.den_le (hM : 0 < M) (h : CoordBounded b M k A x) (i : Fin n) :
    (b.repr x i).den ≤ M ^ k := by
  obtain ⟨a, ha, -⟩ := h i
  have hq : b.repr x i = Rat.divInt a ((M ^ k : ℕ) : ℤ) := by
    rw [Rat.divInt_eq_div, eq_div_iff (by positivity)]
    exact_mod_cast ha
  have hd := Rat.den_dvd a ((M ^ k : ℕ) : ℤ)
  rw [← hq] at hd
  exact Nat.le_of_dvd (pow_pos hM k) (Int.natCast_dvd_natCast.1 hd)

/-- A coordinate that is a fraction with numerator of absolute value at most `A` has, in lowest
terms, a numerator of absolute value at most `A`. -/
theorem CoordBounded.natAbs_num_le (hM : 0 < M) (h : CoordBounded b M k A x) (i : Fin n) :
    (b.repr x i).num.natAbs ≤ A := by
  obtain ⟨a, ha, ha'⟩ := h i
  have hMk : ((M ^ k : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (pow_pos hM k).ne'
  have hq : b.repr x i = Rat.divInt a ((M ^ k : ℕ) : ℤ) := by
    rw [Rat.divInt_eq_div, eq_div_iff (by positivity)]
    exact_mod_cast ha
  have hn := Rat.num_dvd a hMk
  rw [← hq] at hn
  by_cases h0 : a = 0
  · have hz : b.repr x i = 0 := by rw [hq, h0, Rat.zero_divInt]
    rw [hz]
    exact Nat.zero_le A
  · exact (Int.natAbs_le_of_dvd_ne_zero hn h0).trans ha'

/-- The elements of a finite set have coordinates with a common denominator `M` and numerators
bounded by a common `A`. -/
theorem exists_coordBounded (b : Module.Basis (Fin n) ℚ K) (F : Finset K) :
    ∃ M A : ℕ, 0 < M ∧ ∀ x ∈ F, CoordBounded b M 1 A x := by
  refine ⟨∏ x ∈ F, ∏ i, (b.repr x i).den,
    ∑ x ∈ F, ∑ i, (b.repr x i).num.natAbs * ∏ x ∈ F, ∏ i, (b.repr x i).den,
    Finset.prod_pos fun x _ => Finset.prod_pos fun i _ => (b.repr x i).den_pos, fun x hx i => ?_⟩
  obtain ⟨c, hc⟩ : (b.repr x i).den ∣ ∏ x ∈ F, ∏ i, (b.repr x i).den :=
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans
      (Finset.dvd_prod_of_mem (fun x => ∏ i, (b.repr x i).den) hx)
  have hpos : 0 < ∏ x ∈ F, ∏ i, (b.repr x i).den :=
    Finset.prod_pos fun x _ => Finset.prod_pos fun i _ => (b.repr x i).den_pos
  have hcle : c ≤ ∏ x ∈ F, ∏ i, (b.repr x i).den :=
    Nat.le_of_dvd hpos (Dvd.intro_left _ hc.symm)
  refine ⟨(b.repr x i).num * c, ?_, ?_⟩
  · rw [pow_one, hc, Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num, Int.cast_mul, Int.cast_natCast]
  · rw [Int.natAbs_mul, Int.natAbs_natCast]
    calc (b.repr x i).num.natAbs * c
        ≤ (b.repr x i).num.natAbs * ∏ x ∈ F, ∏ i, (b.repr x i).den := Nat.mul_le_mul_left _ hcle
      _ ≤ ∑ i, (b.repr x i).num.natAbs * ∏ x ∈ F, ∏ i, (b.repr x i).den :=
        Finset.single_le_sum (f := fun i => (b.repr x i).num.natAbs *
          ∏ x ∈ F, ∏ i, (b.repr x i).den) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      _ ≤ _ := Finset.single_le_sum (f := fun x => ∑ i, (b.repr x i).num.natAbs *
          ∏ x ∈ F, ∏ i, (b.repr x i).den) (fun _ _ => Nat.zero_le _) hx

/-- The binary numeral of a number below `2 ^ e` has at most `e + 1` digits. -/
theorem length_binaryNat_le {m e : ℕ} (h : m < 2 ^ e) : (binaryNat m).length ≤ e + 1 := by
  unfold binaryNat
  split_ifs with h0
  · simp
  · rw [List.length_reverse, List.length_map, Nat.size_eq_bits_len]
    exact (Nat.size_le.2 h).trans (Nat.le_succ e)

/-- The word of a list of integers of absolute value below `2 ^ e` has at most `e + 3` letters
for each member: a sign bit, at most `e + 1` digits and a comma. -/
theorem length_intListCode_le {e : ℕ} (l : List ℤ) (h : ∀ z ∈ l, z.natAbs < 2 ^ e) :
    (intListCode l).length ≤ l.length * (e + 3) := by
  induction l with
  | nil => simp [intListCode]
  | cons z l ih =>
    have hz := length_binaryNat_le (h z List.mem_cons_self)
    have hl := ih fun z' hz' => h z' (List.mem_cons_of_mem z hz')
    simp only [intListCode, List.flatMap_cons, List.length_append, binaryInt, List.length_cons,
      List.length_nil, Nat.succ_mul] at hl ⊢
    omega

/-- The word that writes an element whose coordinates are fractions with denominator `M ^ k`
below `2 ^ e` and numerators of absolute value at most `A`, also below `2 ^ e`, has at most
`2 * n * (e + 3)` letters. -/
theorem CoordBounded.length_coordinateCode_le {e : ℕ} (hM : 0 < M) (h : CoordBounded b M k A x)
    (hA : A < 2 ^ e) (hk : M ^ k < 2 ^ e) : (coordinateCode b x).length ≤ 2 * n * (e + 3) := by
  have hlen : (coordinateList b x).length = 2 * n := by
    simp [coordinateList, List.length_flatMap, mul_comm]
  rw [coordinateCode, ← hlen]
  refine length_intListCode_le _ fun z hz => ?_
  simp only [coordinateList, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
    List.not_mem_nil, or_false] at hz
  obtain ⟨i, rfl | rfl⟩ := hz
  · exact (h.natAbs_num_le hM i).trans_lt hA
  · rw [Int.natAbs_natCast]
    exact (h.den_le hM i).trans_lt hk

end Complexity
