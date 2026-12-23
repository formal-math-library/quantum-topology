/-
The basis of the algebra of a slice, in terms of states, monomials and exterior generators.
-/
import Canon.BorderedKnot.SliceAlgebra.GeneratingInterval
import Canon.Lemmas.ComparisonTheorems.SliceAlgebra.CloseEnough

/-!
# The basis of pure elements

`BorderedKnot.SliceAlgebra` has the pure elements for a basis, and records the monomial of a pure
element by twice its weight.  Here a basis element is named by two states, the exponents of a
monomial in the variables `U_j` and a set of exterior generators.

## Main definitions

* `ComparisonTheorems.SliceAlgebra.pureElement`: the basis element with given data, or zero.
-/

namespace ComparisonTheorems.SliceAlgebra

open BorderedKnot MvPolynomial

variable {m k : ℕ} {S : Finset ℕ} {x y : IdemState m k} {e : Finset.Icc 1 m →₀ ℕ} {T : Finset ℕ}

/-- Twice the weight `w^{x,y} + e` of `φ^{x,y}(U^e)`. -/
def doubledWeight (x y : IdemState m k) (e : Finset.Icc 1 m →₀ ℕ) (t : ℕ) : ℕ :=
  if ht : t ∈ Finset.Icc 1 m then ((weight x t : ℤ) - weight y t).natAbs + 2 * e ⟨t, ht⟩ else 0

theorem countFrom_eq_weight (x : IdemState m k) (t : ℕ) :
    SliceState.countFrom x.1 t = weight x t := rfl

theorem weight_eq_of_notMem (x y : IdemState m k) {t : ℕ} (ht : t ∉ Finset.Icc 1 m) :
    weight x t = weight y t := by
  rw [Finset.mem_Icc, not_and_or, not_le, not_le, Nat.lt_one_iff] at ht
  rcases ht with rfl | ht
  · simp [weight, x.card, y.card]
  · exact Nat.cast_injective (R := ℤ) ((SliceState.countFrom_of_bound x.le ht).trans
      (SliceState.countFrom_of_bound y.le ht).symm)

theorem abs_countFrom_sub_le (x y : IdemState m k) (e : Finset.Icc 1 m →₀ ℕ) (t : ℕ) :
    |SliceState.countFrom x.1 t - SliceState.countFrom y.1 t| ≤ doubledWeight x y e t := by
  simp only [countFrom_eq_weight, doubledWeight]
  split_ifs with ht
  · push_cast
    omega
  · simp [weight_eq_of_notMem x y ht]

theorem even_doubledWeight_sub (x y : IdemState m k) (e : Finset.Icc 1 m →₀ ℕ) (t : ℕ) :
    Even ((doubledWeight x y e t : ℤ) -
      (SliceState.countFrom x.1 t - SliceState.countFrom y.1 t)) := by
  simp only [countFrom_eq_weight, doubledWeight]
  rw [Int.even_iff]
  split_ifs with ht
  · omega
  · simp [weight_eq_of_notMem x y ht]

theorem doubledWeight_of_outside (x y : IdemState m k) (e : Finset.Icc 1 m →₀ ℕ) (t : ℕ)
    (ht : t = 0 ∨ m < t) : doubledWeight x y e t = 0 :=
  dif_neg fun h => by
    rw [Finset.mem_Icc] at h
    omega

theorem intervalMonomial_dvd {i j : ℕ} (h : ∀ t : Finset.Icc 1 m, i + 1 ≤ t → t ≤ j → e t ≠ 0) :
    intervalMonomial m i j ∣ monomial e 1 := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  exact (Finset.prod_dvd_prod_of_dvd _ _ fun t ht => dvd_pow_self _
    (h t (Finset.mem_filter.1 ht).2.1 (Finset.mem_filter.1 ht).2.2)).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))

theorem IsPure.not_vanishes (h : IsPure S x y e T) :
    ¬ SliceState.Vanishes m x.1 y.1 (doubledWeight x y e) := fun hv => by
  rcases SliceState.vanishes_iff_generating.1 hv with hc | ⟨i, j, hij, hjm, hi, hj, ht, hw⟩
  · exact hc ((close_iff_orderEmbOfFin x.card y.card).2 h.1)
  · have hw' : ∀ t, i < t → t ≤ j → weight x t = weight y t := fun t h1 h2 =>
      Nat.cast_injective (R := ℤ) (hw t h1 h2).1
    refine h.2.1 i j ⟨h.1, hij, hjm, hi, hj, ht, fun t h1 h2 => ?_⟩
      (intervalMonomial_dvd fun t h1 h2 h0 => ?_)
    · simp [relativeWeight, hw' t h1 h2]
    · have h3 := (hw t h1 h2).2
      rw [doubledWeight, dif_pos t.2, hw' t h1 h2, h0] at h3
      simp at h3

/-- The pure element of `BorderedKnot.SliceAlgebra` with given data. -/
def IsPure.toPureElement (h : IsPure S x y e T) : PureElement m k S where
  left := x
  right := y
  weight := doubledWeight x y e
  gens := T
  min_le := abs_countFrom_sub_le x y e
  parity := even_doubledWeight_sub x y e
  support := doubledWeight_of_outside x y e
  gens_subset := h.2.2
  not_vanishes := h.not_vanishes

open Classical in
/-- The element `(x, y, U^e, T)` of the basis of `BorderedKnot.SliceAlgebra`, or zero if these are
not the data of a pure element.

See more: ozsvath-szabo-kauffman-states-bordered p.33
Convention: the value is zero if the data are not those of a pure element. -/
noncomputable def pureElement (S : Finset ℕ) (x y : IdemState m k) (e : Finset.Icc 1 m →₀ ℕ)
    (T : Finset ℕ) : BorderedKnot.SliceAlgebra m k S :=
  if h : IsPure S x y e T then BorderedKnot.SliceAlgebra.basisElem h.toPureElement else 0

end ComparisonTheorems.SliceAlgebra
