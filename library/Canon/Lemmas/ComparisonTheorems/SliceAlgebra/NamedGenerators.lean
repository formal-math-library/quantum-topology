/-
The generators of the algebra of a slice are those of the quotient of Ozsváth and Szabó.
-/
import Canon.Lemmas.BorderedKnot.SliceAlgebraGenerators
import Canon.Lemmas.ComparisonTheorems.SliceAlgebra.Presentation

/-!
# Generators of the algebra of a slice

The algebra on the basis of pure elements is isomorphic to the quotient of Ozsváth and Szabó.  The
isomorphism takes the idempotents, the shifts, the variables and the exterior generators of one to
those of the other.

## Main results

* `ComparisonTheorems.SliceAlgebra.exists_ringEquiv_generators`
-/

namespace ComparisonTheorems.SliceAlgebra

open BorderedKnot BorderedKnot.SliceAlgebra MvPolynomial

variable {m k : ℕ} {S : Finset ℕ} {x y : IdemState m k}

/-- The doubled weight of a monomial in terms of the relative weight of its states. -/
theorem doubledWeight_eq {e : Finset.Icc 1 m →₀ ℕ} {W : ℕ → ℕ}
    (h : ∀ i : Finset.Icc 1 m, (W i : ℚ) = 2 * relativeWeight x y i + 2 * e i)
    (h0 : ∀ t ∉ Finset.Icc 1 m, W t = 0) : doubledWeight x y e = W := by
  funext t
  unfold doubledWeight
  split_ifs with ht
  · have := h ⟨t, ht⟩
    rw [relativeWeight, mul_div_cancel₀ _ two_ne_zero] at this
    have e' : ((((weight x t : ℤ) - weight y t).natAbs : ℕ) : ℚ) =
        |(weight x t : ℚ) - weight y t| := by
      rw [Nat.cast_natAbs]
      push_cast
      rfl
    rw [← e'] at this
    exact_mod_cast this.symm
  · exact (h0 t ht).symm

/-- The value of `φ^{x,y}(U^e)` by its total weights. -/
theorem entryHom_monomial_eq_pureOf {e : Finset.Icc 1 m →₀ ℕ} {T : ℕ → ℤ} {W : ℕ → ℕ}
    (hT : ∀ t, T t = W t)
    (h : ∀ i : Finset.Icc 1 m, (W i : ℚ) = 2 * relativeWeight x y i + 2 * e i)
    (h0 : ∀ t ∉ Finset.Icc 1 m, W t = 0) :
    entryHom S x y (monomial e 1) = pureOf x y T ∅ := by
  rw [entryHom_monomial, monomialValue, doubledWeight_eq h h0,
    pureOf_eq x y T W ∅ fun t => by simp [hT]]

/-- The class in `B(m, k, S)` of an element of `B_0(m, k)`. -/
noncomputable abbrev ofPair (S : Finset ℕ) (a : PairSum m k) : (ExtendedAlgebra m k S).carrier :=
  toExterior (AddMonoidAlgebra.single 0 (toReduced a))

/-- The class of a sum. -/
theorem extendedHom_ofPair_sum {ι : Type*} (s : Finset ι) (a : ι → PairSum m k) :
    extendedHom m k S (ofPair S (∑ i ∈ s, a i)) = ∑ i ∈ s, extendedHom m k S (ofPair S (a i)) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp [ofPair]
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.sum_cons, ← ih, ofPair, map_add, AddMonoidAlgebra.single_add,
      map_add, map_add]

/-- The values of `φ^{x,y}(1)` and `φ^{y,x}(1)` if `y` is `x` with `j` in the place of `j - 1`. -/
theorem entryHom_shift {j : Finset.Icc 1 m} (h : (j : ℕ) - 1 ∈ x.1 ∧ (j : ℕ) ∉ x.1 ∧
    y.1 = insert (j : ℕ) (x.1.erase (j - 1))) :
    entryHom S x y 1 = pureOf x y (Pi.single (j : ℕ) 1) ∅ ∧
      entryHom S y x 1 = pureOf y x (Pi.single (j : ℕ) 1) ∅ := by
  have hT : ∀ t, (Pi.single (j : ℕ) 1 : ℕ → ℤ) t = ((if t = j then 1 else 0 : ℕ) : ℤ) := fun t => by
    rw [Pi.single_apply]
    split_ifs <;> rfl
  have h0 : ∀ t ∉ Finset.Icc 1 m, (if t = (j : ℕ) then 1 else 0 : ℕ) = 0 := fun t ht =>
    if_neg (ne_of_mem_of_not_mem j.2 ht).symm
  constructor <;> refine entryHom_monomial_eq_pureOf (e := 0) hT (fun i => ?_) h0
  · rw [(relativeWeight_shift h i).1]
    simp only [Subtype.ext_iff]
    split_ifs <;> simp
  · rw [(relativeWeight_shift h i).2]
    simp only [Subtype.ext_iff]
    split_ifs <;> simp

open Classical in
/-- **The generators of the algebra of a slice.**  The quotient `B(m, k, S)` of Ozsváth and Szabó is
isomorphic to `BorderedKnot.SliceAlgebra m k S` as a differential algebra.  The isomorphism takes
their idempotents `I_x`, shifts `R_j` and `L_j`, variables `U_j` and exterior generators `C_j` to
the elements of these names. -/
theorem exists_ringEquiv_generators (m k : ℕ) (S : Finset ℕ) :
    ∃ Φ : (ExtendedAlgebra m k S).carrier ≃+* BorderedKnot.SliceAlgebra m k S,
      (∀ a, Φ ((ExtendedAlgebra m k S).d a) = BorderedKnot.SliceAlgebra.differential (Φ a)) ∧
      (∀ x, Φ (ofPair S (phi x x 1)) = idempotent x) ∧
      (∀ j : Finset.Icc 1 m, Φ (ofPair S (rightShift j)) = BorderedKnot.SliceAlgebra.rightShift j ∧
        Φ (ofPair S (leftShift j)) = BorderedKnot.SliceAlgebra.leftShift j ∧
        Φ (ofPair S (varU j)) = BorderedKnot.SliceAlgebra.varU j) ∧
      ∀ j : GenIndex m S, Φ (toExterior (varC j)) = genC j.1 := by
  refine ⟨.ofBijective (extendedHom m k S) (extendedHom_bijective m k S), extendedHom_differential,
    fun x => (extendedHom_phi x x 1).trans ?_, fun j => ⟨?_, ?_, ?_⟩, fun j =>
      (extendedHom_varC j).trans (genC_eq_sum _).symm⟩
  · refine (entryHom_monomial_eq_pureOf (e := 0) (T := 0) (W := 0) (fun _ => rfl)
      (fun i => by simp [relativeWeight_self]) fun _ _ => rfl).trans ?_
    exact (pureOf_eq x x 0 _ ∅ fun _ => rfl).trans
      (congrArg ofOption (PureElement.ofData_self (.idem x)))
  · rw [rightShift, RingEquiv.ofBijective_apply, extendedHom_ofPair_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [extendedHom_ofPair_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hj := (Finset.mem_Icc.1 j.2).1
    simp only [hj, true_and]
    split_ifs with h
    · exact (extendedHom_phi x y 1).trans (entryHom_shift h).1
    · simp [ofPair]
  · rw [leftShift, RingEquiv.ofBijective_apply, extendedHom_ofPair_sum,
      BorderedKnot.SliceAlgebra.leftShift, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [extendedHom_ofPair_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hj := (Finset.mem_Icc.1 j.2).1
    simp only [hj, true_and]
    split_ifs with h
    · exact (extendedHom_phi y x 1).trans (entryHom_shift h).2
    · simp [ofPair]
  · rw [varU, RingEquiv.ofBijective_apply, extendedHom_ofPair_sum]
    refine Finset.sum_congr rfl fun x _ => (extendedHom_phi x x _).trans
      (entryHom_monomial_eq_pureOf (W := fun t => if t = j then 2 else 0) (fun t => ?_)
        (fun i => ?_) fun t ht => if_neg (ne_of_mem_of_not_mem j.2 ht).symm)
    · rw [Pi.single_apply]
      split_ifs <;> rfl
    · rw [relativeWeight_self, Finsupp.single_apply]
      simp only [Subtype.ext_iff, eq_comm (a := (j : ℕ))]
      split_ifs <;> simp

end ComparisonTheorems.SliceAlgebra
