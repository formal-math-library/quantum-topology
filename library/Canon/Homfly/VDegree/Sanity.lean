/-
Tests for the lowest and highest v-degree.
-/
import Canon.Homfly.VDegree
import Mathlib.Tactic.NormNum

/-!
# Tests for the `v`-degrees

The two degrees are the extremes of the exponents `i` of the monomials `v^i z^j` with non-zero
coefficient; the values on monomials, on sums with several columns and on the polynomial of the
`(3, 5)` torus knot tell `v` from `z` and the bottom from the top.
-/

namespace Homfly.VDegreeSanity

open LaurentPolynomial

/-- The monomial `v^i z^j`. -/
noncomputable def mono (i j : ℤ) : LaurentPolynomial (LaurentPolynomial ℤ) := C (T i) * T j

theorem coeff_mono (c : ℤ) (i j i' j' : ℤ) :
    (((c : LaurentPolynomial (LaurentPolynomial ℤ)) * mono i j).coeff j').coeff i' =
      if i = i' ∧ j = j' then c else 0 := by
  have h : (c : LaurentPolynomial (LaurentPolynomial ℤ)) * mono i j =
      AddMonoidAlgebra.single j (AddMonoidAlgebra.single i c) := by
    rw [mono, ← mul_assoc, ← map_intCast (C : LaurentPolynomial ℤ →+* _) c, ← map_mul,
      ← single_eq_C_mul_T, ← map_intCast (C : ℤ →+* LaurentPolynomial ℤ) c, ← single_eq_C_mul_T]
    rfl
  rw [h, AddMonoidAlgebra.coeff_single]
  rcases eq_or_ne j j' with rfl | hj
  · rw [Finsupp.single_eq_same, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    simp
  · rw [Finsupp.single_eq_of_ne hj.symm, if_neg fun e => hj e.2]
    simp

/-- The lowest degree is `i` exactly when a monomial `v^i z^j` occurs and none with a smaller
power of `v` does. -/
theorem lowestVDegree_eq_coe_iff (p : LaurentPolynomial (LaurentPolynomial ℤ)) (i : ℤ) :
    lowestVDegree p = i ↔
      (∃ j, (p.coeff j).coeff i ≠ 0) ∧ ∀ i' j, (p.coeff j).coeff i' ≠ 0 → i ≤ i' := by
  rw [lowestVDegree]
  constructor
  · intro h
    refine ⟨?_, fun i' j h' => ?_⟩
    · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 (Finset.mem_of_min h)
      exact ⟨j, Finsupp.mem_support_iff.1 hj⟩
    · refine Finset.min_le_of_eq ?_ h
      refine Finset.mem_biUnion.2 ⟨j, Finsupp.mem_support_iff.2 ?_, Finsupp.mem_support_iff.2 h'⟩
      intro e; exact h' (by rw [e]; rfl)
  · rintro ⟨⟨j, hj⟩, hmin⟩
    apply le_antisymm
    · refine Finset.min_le ?_
      refine Finset.mem_biUnion.2 ⟨j, Finsupp.mem_support_iff.2 ?_, Finsupp.mem_support_iff.2 hj⟩
      intro e; exact hj (by rw [e]; rfl)
    · refine Finset.le_min fun a ha => ?_
      obtain ⟨b, -, hb⟩ := Finset.mem_biUnion.1 ha
      exact WithTop.coe_le_coe.2 (hmin a b (Finsupp.mem_support_iff.1 hb))

/-- The highest degree is `i` exactly when a monomial `v^i z^j` occurs and none with a greater
power of `v` does. -/
theorem highestVDegree_eq_coe_iff (p : LaurentPolynomial (LaurentPolynomial ℤ)) (i : ℤ) :
    highestVDegree p = i ↔
      (∃ j, (p.coeff j).coeff i ≠ 0) ∧ ∀ i' j, (p.coeff j).coeff i' ≠ 0 → i' ≤ i := by
  rw [highestVDegree]
  constructor
  · intro h
    refine ⟨?_, fun i' j h' => ?_⟩
    · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 (Finset.mem_of_max h)
      exact ⟨j, Finsupp.mem_support_iff.1 hj⟩
    · refine Finset.le_max_of_eq ?_ h
      refine Finset.mem_biUnion.2 ⟨j, Finsupp.mem_support_iff.2 ?_, Finsupp.mem_support_iff.2 h'⟩
      intro e; exact h' (by rw [e]; rfl)
  · rintro ⟨⟨j, hj⟩, hmax⟩
    apply le_antisymm
    · refine Finset.max_le fun a ha => ?_
      obtain ⟨b, -, hb⟩ := Finset.mem_biUnion.1 ha
      exact WithBot.coe_le_coe.2 (hmax a b (Finsupp.mem_support_iff.1 hb))
    · refine Finset.le_max ?_
      refine Finset.mem_biUnion.2 ⟨j, Finsupp.mem_support_iff.2 ?_, Finsupp.mem_support_iff.2 hj⟩
      intro e; exact hj (by rw [e]; rfl)

/-- The zero polynomial has no degree: the adjoined top and bottom. -/
theorem vDegree_zero : lowestVDegree 0 = ⊤ ∧ highestVDegree 0 = ⊥ := by
  simp [lowestVDegree, highestVDegree, vExponents]

/-- A monomial `v^i z^j` has both degrees `i`, whatever the power of `z`. -/
theorem vDegree_mono (i j : ℤ) :
    lowestVDegree (mono i j) = i ∧ highestVDegree (mono i j) = i := by
  have h : ∀ i' j', ((mono i j).coeff j').coeff i' = if i = i' ∧ j = j' then 1 else 0 := by
    intro i' j'
    have := coeff_mono 1 i j i' j'
    rwa [Int.cast_one, one_mul] at this
  constructor
  · rw [lowestVDegree_eq_coe_iff]
    exact ⟨⟨j, by simp [h]⟩, fun i' j' h' => by rw [h] at h'; split_ifs at h' with e <;> omega⟩
  · rw [highestVDegree_eq_coe_iff]
    exact ⟨⟨j, by simp [h]⟩, fun i' j' h' => by rw [h] at h'; split_ifs at h' with e <;> omega⟩

/-- The unit `1` has both degrees `0`. -/
theorem vDegree_one : lowestVDegree 1 = (0 : ℤ) ∧ highestVDegree 1 = (0 : ℤ) := by
  simpa [mono] using vDegree_mono 0 0

/-- The polynomial `(z⁸ + 8z⁶ + 21z⁴ + 21z² + 7)v⁸ - (z⁶ + 7z⁴ + 14z² + 8)v¹⁰ + (z² + 2)v¹²` of
the `(3, 5)` torus knot has the lowest `v`-degree `8` and the highest `12`. -/
theorem vDegree_torusThreeFive :
    let P := (mono 8 8 + (8 : ℤ) * mono 8 6 + (21 : ℤ) * mono 8 4 + (21 : ℤ) * mono 8 2 +
      (7 : ℤ) * mono 8 0) - (mono 10 6 + (7 : ℤ) * mono 10 4 + (14 : ℤ) * mono 10 2 +
      (8 : ℤ) * mono 10 0) + (mono 12 2 + (2 : ℤ) * mono 12 0)
    lowestVDegree P = (8 : ℤ) ∧ highestVDegree P = (12 : ℤ) := by
  intro P
  have h : ∀ i j, (P.coeff j).coeff i =
      ((((if (8:ℤ) = i ∧ (8:ℤ) = j then (1:ℤ) else 0) + if (8:ℤ) = i ∧ (6:ℤ) = j then 8 else 0) +
          if (8:ℤ) = i ∧ (4:ℤ) = j then 21 else 0) + (if (8:ℤ) = i ∧ (2:ℤ) = j then 21 else 0) +
          if (8:ℤ) = i ∧ (0:ℤ) = j then 7 else 0) -
      ((((if (10:ℤ) = i ∧ (6:ℤ) = j then 1 else 0) + if (10:ℤ) = i ∧ (4:ℤ) = j then 7 else 0) +
          if (10:ℤ) = i ∧ (2:ℤ) = j then 14 else 0) + if (10:ℤ) = i ∧ (0:ℤ) = j then 8 else 0) +
      ((if (12:ℤ) = i ∧ (2:ℤ) = j then 1 else 0) + if (12:ℤ) = i ∧ (0:ℤ) = j then 2 else 0) := by
    intro i j
    have h1 : ∀ a b, ((mono a b).coeff j).coeff i = if a = i ∧ b = j then (1:ℤ) else 0 := by
      intro a b
      have := coeff_mono 1 a b i j
      rwa [Int.cast_one, one_mul] at this
    simp only [P, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.add_apply,
      Finsupp.sub_apply, coeff_mono, h1]
  constructor
  · rw [lowestVDegree_eq_coe_iff]
    refine ⟨⟨8, by rw [h]; norm_num⟩, fun i j h' => ?_⟩
    rw [h] at h'
    by_contra hi
    exact h' (by simp [show (8:ℤ) ≠ i by omega, show (10:ℤ) ≠ i by omega, show (12:ℤ) ≠ i by omega])
  · rw [highestVDegree_eq_coe_iff]
    refine ⟨⟨2, by rw [h]; norm_num⟩, fun i j h' => ?_⟩
    rw [h] at h'
    by_contra hi
    exact h' (by simp [show (8:ℤ) ≠ i by omega, show (10:ℤ) ≠ i by omega, show (12:ℤ) ≠ i by omega])

end Homfly.VDegreeSanity
