/-
Tests of the basis of pure elements of the algebra of a slice.
-/
import Canon.BorderedKnot.SliceAlgebra.PureBasis
import Canon.Lemmas.ComparisonTheorems.SliceAlgebra.ExtendedHomomorphism
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Tests of the basis of pure elements

The elements `pureElement S x y e T` multiply as the data say, their differential trades the exterior
generators for variables, those with pure data form a basis, and the generators of the algebra are
sums of them.
-/

namespace ComparisonTheorems.SliceAlgebra.PureBasisSanity

open BorderedKnot BorderedKnot.SliceAlgebra MvPolynomial

variable {m k : ℕ} {S : Finset ℕ}

/-- An element with given data is zero exactly when they are not the data of a pure element. -/
theorem pureElement_eq_zero_iff (x y : IdemState m k) (e : Finset.Icc 1 m →₀ ℕ) (T : Finset ℕ) :
    pureElement S x y e T = 0 ↔ ¬ IsPure S x y e T := by
  unfold pureElement
  split_ifs with h
  · simp only [h, not_true_eq_false, iff_false]
    exact Finsupp.single_ne_zero.2 one_ne_zero
  · simp [h]

/-- The product of two elements with data unites the exterior generators and multiplies the
monomials with `g^{x,y,z}`; it is zero when the two share an exterior generator. -/
theorem pureElement_mul (x y z : IdemState m k) (e f : Finset.Icc 1 m →₀ ℕ)
    {T T' : Finset ℕ} (hT : T ⊆ S ∩ Finset.Icc 1 m) (hT' : T' ⊆ S ∩ Finset.Icc 1 m) :
    pureElement S x y e T * pureElement S y z f T' =
      if Disjoint T T' then pureElement S x z (e + f + productExponent x y z) (T ∪ T') else 0 :=
  pureElement_mul_pureElement x y z e f hT hT'

/-- The product is zero when the states in the middle differ. -/
theorem pureElement_mul_of_ne {x y y' z : IdemState m k} (h : y ≠ y') (e f : Finset.Icc 1 m →₀ ℕ)
    {T T' : Finset ℕ} (hT : T ⊆ S ∩ Finset.Icc 1 m) (hT' : T' ⊆ S ∩ Finset.Icc 1 m) :
    pureElement S x y e T * pureElement S y' z f T' = 0 :=
  pureElement_mul_pureElement_of_ne h e f hT hT'

/-- The differential trades each exterior generator `C_j` for the variable `U_j`. -/
theorem differential_pureElement_eq_sum (x y : IdemState m k) (e : Finset.Icc 1 m →₀ ℕ)
    {T : Finset ℕ} (hT : T ⊆ S ∩ Finset.Icc 1 m) :
    BorderedKnot.SliceAlgebra.differential (pureElement S x y e T) =
      ∑ j ∈ Finset.univ.filter fun j : Finset.Icc 1 m => (j : ℕ) ∈ T,
        pureElement S x y (e + Finsupp.single j 1) (T.erase j) :=
  differential_pureElement x y e hT

/-- The data of pure elements are those of the pure elements of `BorderedKnot.SliceAlgebra`, which
record twice the weight. -/
theorem isPure_iff_exists_pureElement (x y : IdemState m k) (e : Finset.Icc 1 m →₀ ℕ)
    (T : Finset ℕ) : IsPure S x y e T ↔ ∃ q : PureElement m k S, q.left = x ∧ q.right = y ∧
      q.gens = T ∧ ∀ t : Finset.Icc 1 m, (q.weight t : ℚ) = 2 * (relativeWeight x y t + e t) := by
  have h : ∀ t : Finset.Icc 1 m, (doubledWeight x y e t : ℚ) = 2 * (relativeWeight x y t + e t) :=
    fun t => by
      rw [doubledWeight, dif_pos t.2, relativeWeight]
      push_cast [Nat.cast_natAbs]
      ring
  refine ⟨fun hp => ⟨hp.toPureElement, rfl, rfl, rfl, h⟩, ?_⟩
  rintro ⟨q, rfl, rfl, rfl, hq⟩
  have h' : doubledWeight q.left q.right e = q.weight := funext fun t => by
    by_cases ht : t ∈ Finset.Icc 1 m
    · exact_mod_cast (h ⟨t, ht⟩).trans (hq ⟨t, ht⟩).symm
    · have h0 : t = 0 ∨ m < t := by
        rw [Finset.mem_Icc] at ht
        omega
      rw [doubledWeight_of_outside _ _ _ _ h0, q.support t h0]
  rw [isPure_iff q.gens_subset, h']
  exact q.not_vanishes

/-- The elements with the data of pure elements are a basis of `BorderedKnot.SliceAlgebra`. -/
theorem exists_basis_pureElement (m k : ℕ) (S : Finset ℕ) :
    ∃ b : Module.Basis (PureElement m k S) (ZMod 2) (BorderedKnot.SliceAlgebra m k S), ∀ q, ∃ e,
      IsPure S q.left q.right e q.gens ∧ b q = pureElement S q.left q.right e q.gens := by
  refine ⟨Finsupp.basisSingleOne (R := ZMod 2) (ι := PureElement m k S), fun q => ⟨exponents q, ?_⟩⟩
  have h : IsPure S q.left q.right (exponents q) q.gens := by
    rw [isPure_iff q.gens_subset, doubledWeight_exponents]
    exact q.not_vanishes
  refine ⟨h, (congrFun Finsupp.coe_basisSingleOne q).trans ?_⟩
  rw [← monomialValue_eq _ _ _ q.gens_subset, monomialValue, doubledWeight_exponents,
    PureElement.ofData_self]
  rfl

/-- The state `{0}` of a slice with one point. -/
def leftState : IdemState 1 1 := ⟨{0}, by decide⟩

/-- The state `{1}` of a slice with one point. -/
def rightState : IdemState 1 1 := ⟨{1}, by decide⟩

/-- The index `1` of the only variable for a slice with one point. -/
def one : Finset.Icc 1 1 := ⟨1, by decide⟩

/-- All data at the states of a slice with one point and one occupied interval are pure. -/
theorem isPure_one (x y : IdemState 1 1) (e : Finset.Icc 1 1 →₀ ℕ) : IsPure S x y e ∅ := by
  refine ⟨fun i => ?_, fun i j h => ?_, Finset.empty_subset _⟩
  · have h1 := x.le _ (Finset.orderEmbOfFin_mem x.1 x.card i)
    have h2 := y.le _ (Finset.orderEmbOfFin_mem y.1 y.card i)
    rw [abs_le]
    omega
  · exfalso
    obtain ⟨-, h1, h2, h3, h4, -, h5⟩ := h
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    have h6 := h5 1 le_rfl le_rfl
    have key : ∀ x y : IdemState 1 1, weight x 1 = weight y 1 → 0 ∈ x.1 ∩ y.1 ∨ 1 ∈ x.1 ∩ y.1 := by
      decide
    refine (key x y ?_).elim h3 h4
    rw [relativeWeight, div_eq_zero_iff, or_iff_left two_ne_zero, abs_eq_zero, sub_eq_zero] at h6
    exact_mod_cast h6

/-- In `B(1, 1)` the right shift followed by the left shift is the variable `U_1`, which is not
zero. -/
theorem pureElement_leftState_mul : pureElement S leftState rightState 0 ∅ *
    pureElement S rightState leftState 0 ∅ =
      pureElement S leftState leftState (Finsupp.single one 1) ∅ ∧
    pureElement S leftState leftState (Finsupp.single one 1) ∅ ≠ 0 := by
  refine ⟨?_, fun h => (pureElement_eq_zero_iff _ _ _ _).1 h (isPure_one _ _ _)⟩
  rw [pureElement_mul _ _ _ _ _ (Finset.empty_subset _) (Finset.empty_subset _),
    if_pos (Finset.disjoint_empty_left _)]
  congr 1
  ext i
  obtain rfl : i = one := Subtype.ext (by have := Finset.mem_Icc.1 i.2; simp only [one]; omega)
  have h := productExponent_apply leftState rightState leftState one
  have h1 : weight leftState 1 = 0 := by decide
  have h2 : weight rightState 1 = 1 := by decide
  have h3 : (productExponent leftState rightState leftState one : ℚ) = 1 := by
    rw [h]
    norm_num [relativeWeight, h1, h2, one]
  simpa using h3

/-- The state `{a}` of a slice with two points. -/
def stateOfTwo (a : Fin 3) : IdemState 2 1 := ⟨{(a : ℕ)}, by revert a; decide⟩

/-- Between the far states `{0}` and `{2}` nothing is left. -/
theorem pureElement_far (e : Finset.Icc 1 2 →₀ ℕ) (T : Finset ℕ) :
    pureElement S (stateOfTwo 0) (stateOfTwo 2) e T = 0 := by
  refine (pureElement_eq_zero_iff _ _ _ _).2 fun h => ?_
  have h1 := h.1 0
  have h2 : ∀ a, (stateOfTwo a).1.orderEmbOfFin (stateOfTwo a).card 0 = a := fun a =>
    Finset.mem_singleton.1 (Finset.orderEmbOfFin_mem (stateOfTwo a).1 (stateOfTwo a).card 0)
  rw [h2, h2] at h1
  norm_num at h1

/-- At the state `{0}` of a slice with two points the variable `U_2` is zero and `U_1` is not. -/
theorem pureElement_generatingInterval :
    pureElement S (stateOfTwo 0) (stateOfTwo 0) (Finsupp.single ⟨2, by decide⟩ 1) ∅ = 0 ∧
      pureElement S (stateOfTwo 0) (stateOfTwo 0) (Finsupp.single ⟨1, by decide⟩ 1) ∅ ≠ 0 := by
  constructor
  · refine (pureElement_eq_zero_iff _ _ _ _).2 fun h => h.2.1 1 2
      ⟨h.1, by norm_num, le_rfl, by decide, by decide, fun t h1 h2 => by omega, fun t _ _ => ?_⟩ ?_
    · simp [relativeWeight]
    · refine intervalMonomial_dvd fun t h1 h2 => ?_
      have ht : t = ⟨2, by decide⟩ := Subtype.ext (le_antisymm h2 h1)
      simp [ht]
  · refine fun h => (pureElement_eq_zero_iff _ _ _ _).1 h ⟨fun i => by simp, fun i j h h' => ?_,
      Finset.empty_subset _⟩
    obtain ⟨-, h1, h2, h3, -⟩ := h
    have h4 : i ≠ 0 := fun h0 => h3 (by rw [h0]; decide)
    have h5 : (X ⟨2, by decide⟩ : VarRing 2) ∣ monomial (Finsupp.single ⟨1, by decide⟩ 1) 1 :=
      (Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, show i + 1 ≤ 2 by omega,
        show 2 ≤ j by omega⟩)).trans h'
    simpa using X_dvd_monomial.1 h5

end ComparisonTheorems.SliceAlgebra.PureBasisSanity
