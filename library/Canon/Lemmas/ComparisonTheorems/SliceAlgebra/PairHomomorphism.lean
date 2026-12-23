/-
From the algebra of pairs of states to the algebra of a slice.
-/
import Canon.Lemmas.ComparisonTheorems.SliceAlgebra.AdmissibleData
import Canon.Lemmas.ComparisonTheorems.SliceAlgebra.Generators
import Canon.Lemmas.ComparisonTheorems.SliceAlgebra.RelationIdeal
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# From `B_0(m, k)` and `B(m, k)` to the algebra of a slice

The monomial `φ^{x,y}(U^e)` of `B_0(m, k)` is sent to the pure element with the same states and the
same weight, or to zero when its weight vanishes.  This defines a ring homomorphism, which kills the
ideal of relations and so factors through `B(m, k)`.

## Main definitions

* `ComparisonTheorems.SliceAlgebra.monomialValue`: the element of the algebra of a slice with given data.
* `ComparisonTheorems.SliceAlgebra.pairHom`: the homomorphism from `B_0(m, k)`.
* `ComparisonTheorems.SliceAlgebra.reducedHom`: the homomorphism from `B(m, k)`.

## Main results

* `ComparisonTheorems.SliceAlgebra.isPure_iff`: pure data are the data whose weight does not vanish.
* `ComparisonTheorems.SliceAlgebra.differential_reducedHom`: the image of `B(m, k)` consists of cycles.
-/

namespace ComparisonTheorems.SliceAlgebra

open BorderedKnot BorderedKnot.SliceState BorderedKnot.SliceAlgebra MvPolynomial

variable {m k : ℕ} {S : Finset ℕ}

/-- The doubled weight of `φ^{x,y}(U^e)` is admissible. -/
theorem isAdmissible_doubledWeight (x y : IdemState m k) (e : Finset.Icc 1 m →₀ ℕ) {T : Finset ℕ}
    (hT : T ⊆ S ∩ Finset.Icc 1 m) : IsAdmissible S x y (doubledWeight x y e) T where
  min_le := abs_countFrom_sub_le x y e
  parity := even_doubledWeight_sub x y e
  support := doubledWeight_of_outside x y e
  gens_subset := hT

/-- Doubled weights of monomials at consecutive pairs of states add up to the one of their
product. -/
theorem doubledWeight_add (x y z : IdemState m k) (e f : Finset.Icc 1 m →₀ ℕ) (t : ℕ) :
    doubledWeight x y e t + doubledWeight y z f t =
      doubledWeight x z (e + f + productExponent x y z) t := by
  unfold doubledWeight
  split_ifs with ht
  · have h := two_mul_productExponent x y z ⟨t, ht⟩
    simp only [countFrom_eq_weight, abs_eq_max_neg] at h
    simp only [Finsupp.add_apply]
    omega
  · rfl

/-- The data of a monomial are pure exactly when its doubled weight does not vanish. -/
theorem isPure_iff {x y : IdemState m k} {e : Finset.Icc 1 m →₀ ℕ} {T : Finset ℕ}
    (hT : T ⊆ S ∩ Finset.Icc 1 m) :
    IsPure S x y e T ↔ ¬ Vanishes m x.1 y.1 (doubledWeight x y e) := by
  refine ⟨IsPure.not_vanishes, fun h => ?_⟩
  have hc : Close x.1 y.1 := by_contra fun hc => h (Or.inl hc)
  refine ⟨(close_iff_orderEmbOfFin x.card y.card).1 hc, fun i j hij hdvd => h (Or.inr ?_), hT⟩
  obtain ⟨-, h1, h2, h3, h4, -, h5⟩ := hij
  refine ⟨i, j, h1, h2, h3, h4, fun t ht ht' => ?_⟩
  have hw : countFrom x.1 t = countFrom y.1 t := by
    have := h5 t ht ht'
    rw [relativeWeight, div_eq_zero_iff, or_iff_left two_ne_zero, abs_eq_zero, sub_eq_zero] at this
    rw [countFrom_eq_weight, countFrom_eq_weight]
    exact_mod_cast this
  refine ⟨hw, ?_⟩
  have htm : t ∈ Finset.Icc 1 m := Finset.mem_Icc.2 ⟨by omega, ht'.trans h2⟩
  have hX : (X ⟨t, htm⟩ : VarRing m) ∣ monomial e 1 :=
    (Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ht, ht'⟩)).trans hdvd
  have := (X_dvd_monomial.1 hX).resolve_left one_ne_zero
  rw [doubledWeight, dif_pos htm]
  omega

/-- The element of the algebra of a slice with the states `x`, `y`, the monomial `U^e` and the
exterior generators `C_j`, `j ∈ T`. -/
noncomputable def monomialValue (S : Finset ℕ) (x y : IdemState m k) (e : Finset.Icc 1 m →₀ ℕ)
    (T : Finset ℕ) : SliceAlgebra m k S :=
  ofOption (PureElement.ofData x y (doubledWeight x y e) T)

/-- The value of a monomial is its pure element, or zero when its data are not pure. -/
theorem monomialValue_eq (x y : IdemState m k) (e : Finset.Icc 1 m →₀ ℕ) {T : Finset ℕ}
    (hT : T ⊆ S ∩ Finset.Icc 1 m) : monomialValue S x y e T = pureElement S x y e T := by
  unfold monomialValue pureElement
  split_ifs with h
  · exact congrArg ofOption (PureElement.ofData_self h.toPureElement)
  · rw [isPure_iff hT, not_not] at h
    rw [(isAdmissible_doubledWeight x y e hT).ofData_eq_none_iff.2 h]
    rfl

/-- The product of two elements given by data of pure elements, in terms of monomials. -/
theorem pureElement_mul_pureElement (x y z : IdemState m k) (e f : Finset.Icc 1 m →₀ ℕ)
    {T T' : Finset ℕ} (hT : T ⊆ S ∩ Finset.Icc 1 m) (hT' : T' ⊆ S ∩ Finset.Icc 1 m) :
    pureElement S x y e T * pureElement S y z f T' =
      if Disjoint T T' then pureElement S x z (e + f + productExponent x y z) (T ∪ T') else 0 := by
  rw [← monomialValue_eq x y e hT, ← monomialValue_eq y z f hT',
    ← monomialValue_eq x z _ (Finset.union_subset hT hT'), monomialValue, monomialValue,
    ofData_mul_ofData (isAdmissible_doubledWeight x y e hT) (isAdmissible_doubledWeight y z f hT')]
  simp only [doubledWeight_add]
  rfl

/-- Elements given by data whose states do not meet have product zero. -/
theorem pureElement_mul_pureElement_of_ne {x y y' z : IdemState m k} (h : y ≠ y')
    (e f : Finset.Icc 1 m →₀ ℕ) {T T' : Finset ℕ} (hT : T ⊆ S ∩ Finset.Icc 1 m)
    (hT' : T' ⊆ S ∩ Finset.Icc 1 m) :
    pureElement S x y e T * pureElement S y' z f T' = 0 := by
  rw [← monomialValue_eq x y e hT, ← monomialValue_eq y' z f hT']
  exact ofData_mul_ofData_of_ne _ _ _ _ h

/-- The differential of an element given by data of a pure element, in terms of monomials. -/
theorem differential_pureElement (x y : IdemState m k) (e : Finset.Icc 1 m →₀ ℕ) {T : Finset ℕ}
    (hT : T ⊆ S ∩ Finset.Icc 1 m) :
    BorderedKnot.SliceAlgebra.differential (pureElement S x y e T) =
      ∑ j ∈ Finset.univ.filter fun j : Finset.Icc 1 m => (j : ℕ) ∈ T,
        pureElement S x y (e + Finsupp.single j 1) (T.erase j) := by
  rw [← monomialValue_eq x y e hT, monomialValue,
    differential_ofData (isAdmissible_doubledWeight x y e hT)]
  refine Finset.sum_bij' (fun j hj => ⟨j, (Finset.mem_inter.1 (hT hj)).2⟩) (fun j _ => (j : ℕ))
    ?_ ?_ ?_ ?_ ?_
  · exact fun j hj => Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩
  · exact fun j hj => (Finset.mem_filter.1 hj).2
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl
  · intro j hj
    rw [← monomialValue_eq _ _ _ ((Finset.erase_subset _ _).trans hT), monomialValue]
    congr 2
    funext t
    simp only [SlicePure.raise, doubledWeight]
    have hj' := (Finset.mem_inter.1 (hT hj)).2
    split_ifs with h1 h2 h2
    · subst h2
      simp
      omega
    · have : (⟨j, hj'⟩ : Finset.Icc 1 m) ≠ ⟨t, h1⟩ := fun e => h2 (congrArg Subtype.val e).symm
      simp [Finsupp.single_eq_of_ne' this]
    · exact absurd (h2 ▸ hj') h1
    · rfl

/-- The linear map that sends the monomial `U^e` to the value of `φ^{x,y}(U^e)`. -/
noncomputable def entryHom (S : Finset ℕ) (x y : IdemState m k) :
    VarRing m →ₗ[ZMod 2] SliceAlgebra m k S :=
  (basisMonomials (Finset.Icc 1 m) (ZMod 2)).constr (ZMod 2) fun e => monomialValue S x y e ∅

/-- The value of `entryHom` on a monomial. -/
theorem entryHom_monomial (x y : IdemState m k) (e : Finset.Icc 1 m →₀ ℕ) :
    entryHom S x y (monomial e 1) = monomialValue S x y e ∅ := by
  have := (basisMonomials (Finset.Icc 1 m) (ZMod 2)).constr_basis (ZMod 2)
    (fun e => monomialValue S x y e ∅) e
  rwa [coe_basisMonomials] at this

/-- A property of polynomials over the field with two elements that is additive holds for all when
it holds for the monomials. -/
theorem varRing_induction {motive : VarRing m → Prop} (p : VarRing m) (zero : motive 0)
    (add : ∀ p q, motive p → motive q → motive (p + q)) (monomial : ∀ e, motive (monomial e 1)) :
    motive p := by
  have h01 : ∀ r : ZMod 2, r = 0 ∨ r = 1 := by decide
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => exact add p q hp hq
  | monomial e r =>
    rcases h01 r with rfl | rfl
    · rwa [MvPolynomial.monomial_zero]
    · exact monomial e

/-- Values at consecutive pairs of states multiply like the elements of `B_0(m, k)`. -/
theorem entryHom_mul (x y z : IdemState m k) (p q : VarRing m) :
    entryHom S x y p * entryHom S y z q =
      entryHom S x z (p * q * monomial (productExponent x y z) 1) := by
  induction p using varRing_induction with
  | zero => simp
  | add p p' hp hp' => simp only [map_add, add_mul, hp, hp']
  | monomial e =>
    induction q using varRing_induction with
    | zero => simp
    | add q q' hq hq' => simp only [map_add, mul_add, add_mul, hq, hq']
    | monomial f =>
      rw [monomial_mul, monomial_mul, mul_one, mul_one, entryHom_monomial, entryHom_monomial,
        entryHom_monomial, monomialValue, monomialValue,
        ofData_mul_ofData (isAdmissible_doubledWeight x y e (Finset.empty_subset _))
          (isAdmissible_doubledWeight y z f (Finset.empty_subset _)),
        if_pos (Finset.disjoint_empty_left _)]
      simp only [doubledWeight_add, Finset.empty_union]
      rfl

/-- Values at pairs of states that do not meet have product zero. -/
theorem entryHom_mul_of_ne {x y y' z : IdemState m k} (h : y ≠ y') (p q : VarRing m) :
    entryHom S x y p * entryHom S y' z q = 0 := by
  induction p using varRing_induction with
  | zero => simp
  | add p p' hp hp' => simp only [map_add, add_mul, hp, hp', add_zero]
  | monomial e =>
    induction q using varRing_induction with
    | zero => simp
    | add q q' hq hq' => simp only [map_add, mul_add, hq, hq', add_zero]
    | monomial f =>
      rw [entryHom_monomial, entryHom_monomial]
      exact ofData_mul_ofData_of_ne _ _ _ _ h

/-- Everything between far states has the value zero. -/
theorem entryHom_eq_zero_of_not_close {x y : IdemState m k} (h : ¬ Close x.1 y.1)
    (p : VarRing m) : entryHom S x y p = 0 := by
  induction p using varRing_induction with
  | zero => simp
  | add p p' hp hp' => rw [map_add, hp, hp', add_zero]
  | monomial e =>
    rw [entryHom_monomial, monomialValue, (isAdmissible_doubledWeight x y e
      (Finset.empty_subset _)).ofData_eq_none_iff.2 (Or.inl h)]
    rfl

/-- The homomorphism from `B_0(m, k)` that sends `φ^{x,y}(U^e)` to its value. -/
noncomputable def pairHom (m k : ℕ) (S : Finset ℕ) : PairSum m k →+* SliceAlgebra m k S where
  toFun a := ∑ x, ∑ y, entryHom S x y (a x y)
  map_zero' := by simp [PairSum.zero_apply]
  map_add' a b := by simp [PairSum.add_apply, Finset.sum_add_distrib]
  map_one' := by
    simp only [PairSum.one_apply, apply_ite (entryHom S _ _), map_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    rw [one_def]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [show (1 : VarRing m) = monomial 0 1 from rfl, entryHom_monomial, monomialValue]
    have : doubledWeight x x 0 = fun _ => 0 := funext fun t => by simp [doubledWeight]
    rw [this]
    exact congrArg ofOption (PureElement.ofData_self (.idem x))
  map_mul' a b := by
    have h : ∀ x y, entryHom S x y (a x y) * ∑ y', ∑ z, entryHom S y' z (b y' z) =
        ∑ z, entryHom S x z (a x y * b y z * monomial (productExponent x y z) 1) := fun x y => by
      rw [Finset.mul_sum, Finset.sum_eq_single y]
      · simp only [Finset.mul_sum, entryHom_mul]
      · intro y' _ hy'
        simp only [Finset.mul_sum, entryHom_mul_of_ne hy'.symm, Finset.sum_const_zero]
      · simp
    simp only [PairSum.mul_apply, map_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul, Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => (h x y).symm

/-- The value of `pairHom` is the sum of the values of the parts at the pairs of states. -/
theorem pairHom_apply (a : PairSum m k) :
    pairHom m k S a = ∑ x, ∑ y, entryHom S x y (a x y) := rfl

/-- On an element with a part at one pair of states only, `pairHom` is `entryHom`. -/
theorem pairHom_phi (x y : IdemState m k) (p : VarRing m) :
    pairHom m k S (phi x y p) = entryHom S x y p := by
  rw [pairHom_apply, Finset.sum_eq_single x, Finset.sum_eq_single y]
  · simp [phi_apply]
  · intro y' _ hy'
    simp [phi_apply, hy']
  · simp
  · intro x' _ hx'
    simp [phi_apply, hx']
  · simp

/-- Two right shifts of one element in a row lead to a far state. -/
theorem not_close_of_shifts {x y z : IdemState m k} {i : ℕ}
    (h1 : i - 1 ∈ x.1 ∧ i ∉ x.1 ∧ y.1 = insert i (x.1.erase (i - 1)))
    (h2 : i ∈ y.1 ∧ i + 1 ∉ y.1 ∧ z.1 = insert (i + 1) (y.1.erase i)) : ¬ Close x.1 z.1 := by
  intro hc
  have h := (hc i).2
  have hx := countFrom_eq_succ_add_ind x.1 i
  rw [h2.2.2, countFrom_move h2.1 h2.2.1, h1.2.2, countFrom_move h1.1 h1.2.1] at h
  simp only [ind, h1.2.1, if_false] at hx
  split_ifs at h <;> omega

/-- An element all of whose parts sit at far states is sent to zero. -/
theorem pairHom_eq_zero {a : PairSum m k} (h : ∀ x y, a x y ≠ 0 → ¬ Close x.1 y.1) :
    pairHom m k S a = 0 := by
  rw [pairHom_apply]
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  by_cases h0 : a x y = 0
  · rw [h0, map_zero]
  · exact entryHom_eq_zero_of_not_close (h x y h0) _

/-- The homomorphism kills the generators of the ideal of relations. -/
theorem pairHom_relation (a : PairSum m k)
    (h : a ∈ {a | ∃ i j : Finset.Icc 1 m, (j : ℕ) = i + 1 ∧
        (a = leftShift j * leftShift i ∨ a = rightShift i * rightShift j)} ∪
      {a | ∃ (x : IdemState m k) (j : Finset.Icc 1 m),
        (j : ℕ) - 1 ∉ x.1 ∧ (j : ℕ) ∉ x.1 ∧ a = phi x x 1 * varU j}) :
    pairHom m k S a = 0 := by
  rcases h with ⟨i, j, hij, rfl | rfl⟩ | ⟨x, j, h, h', rfl⟩
  · refine pairHom_eq_zero fun x z hxz hc => ?_
    obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hxz
    have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul hy)
    have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul hy)
    rw [leftShift_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at h1 h2
    refine not_close_of_shifts h2.1 ?_ hc.symm
    simpa [hij] using h1.1
  · refine pairHom_eq_zero fun x z hxz hc => ?_
    obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hxz
    have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul hy)
    have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul hy)
    rw [rightShift_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at h1 h2
    refine not_close_of_shifts h1.1 ?_ hc
    simpa [hij] using h2.1
  · rw [phi_mul_varU, pairHom_phi,
      show (X j : VarRing m) = monomial (Finsupp.single j 1) 1 from rfl, entryHom_monomial,
      monomialValue,
      (isAdmissible_doubledWeight x x _ (Finset.empty_subset _)).ofData_eq_none_iff.2]
    · rfl
    · have hj := Finset.mem_Icc.1 j.2
      refine Or.inr ⟨(j : ℕ) - 1, j, by omega, hj.2, fun a => h (Finset.mem_inter.1 a).1,
        fun a => h' (Finset.mem_inter.1 a).1, fun t h1 h2 => ⟨rfl, ?_⟩⟩
      obtain rfl : t = j := by omega
      simp [doubledWeight]

/-- The homomorphism from `B(m, k)` that sends the class of `φ^{x,y}(U^e)` to its value. -/
noncomputable def reducedHom (m k : ℕ) (S : Finset ℕ) : ReducedAlgebra m k →+* SliceAlgebra m k S :=
  RingCon.lift _ (pairHom m k S) (span_ringCon_le_ker _ pairHom_relation)

/-- On the class of an element of `B_0(m, k)`, `reducedHom` is `pairHom`. -/
theorem reducedHom_toReduced (a : PairSum m k) :
    reducedHom m k S (toReduced a) = pairHom m k S a :=
  RingCon.lift_mk' _ _

/-- The image of `B(m, k)` consists of cycles. -/
theorem differential_reducedHom (b : ReducedAlgebra m k) :
    BorderedKnot.SliceAlgebra.differential (reducedHom m k S b) = 0 := by
  obtain ⟨b, rfl⟩ := RingCon.mk'_surjective (relationIdeal m k).ringCon b
  have h : ∀ (x y : IdemState m k) (p : VarRing m),
      BorderedKnot.SliceAlgebra.differential (entryHom S x y p) = 0 := fun x y p => by
    induction p using varRing_induction with
    | zero => simp
    | add p p' hp hp' => rw [map_add, map_add, hp, hp', add_zero]
    | monomial e =>
      rw [entryHom_monomial, monomialValue, differential_ofData (isAdmissible_doubledWeight x y e
        (Finset.empty_subset _)), Finset.sum_empty]
  rw [reducedHom_toReduced, pairHom_apply]
  simp only [map_sum, h, Finset.sum_const_zero]

end ComparisonTheorems.SliceAlgebra
