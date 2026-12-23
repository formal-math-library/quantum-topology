/-
Tests for sorting signs and wedge products of lists.
-/
import Canon.FieldTheory.BVBFV.GradedWedge
import Canon.Lemmas.Manifold.WedgeAlgebra.Pointwise
import Canon.CategoryTheory.Monoidal.Symmetric.Commutative

/-!
# Tests for `BVBFV.sortingSign` and `BVBFV.wedgeValue`

* two factors cost `(-1) ^ (p q)` exactly when out of order; a cycle of three odd ones costs none;
* the sign is the Koszul sign of the permutation, for two factors;
* the wedge of two one-forms is the antisymmetrised product, in the order of the list;
* a product of the wrong degree has value zero.
-/

namespace BVBFV

noncomputable section

/-- Two factors out of order cost the Koszul sign. -/
theorem sortingSign_swap (p q : ℤ) :
    sortingSign [(p, 1), (q, (0 : ℕ))] = (p * q).negOnePow := by
  simp [sortingSign, sortingParity]

/-- Two factors in order cost nothing. -/
theorem sortingSign_sorted (p q : ℤ) :
    sortingSign [(p, 0), (q, (1 : ℕ))] = 1 := by
  simp [sortingSign, sortingParity]

/-- The cyclic permutation of three odd factors is even. -/
theorem sortingSign_cycle :
    sortingSign [((1 : ℤ), 2), ((1 : ℤ), (0 : ℕ)), ((1 : ℤ), 1)] = 1 := by
  simp [sortingSign, sortingParity]
  rfl

/-- An odd factor passes an even one for free, the reversed triple of odd ones changes sign. -/
theorem sortingSign_triples :
    sortingSign [((1 : ℤ), 1), ((2 : ℤ), (0 : ℕ))] = 1 ∧
      sortingSign [((1 : ℤ), 2), ((1 : ℤ), (1 : ℕ)), ((1 : ℤ), 0)] = -1 := by
  refine ⟨?_, ?_⟩ <;> simp [sortingSign, sortingParity, Int.negOnePow_even]
  rfl

/-- The sign agrees with the library's Koszul sign of a transposition of two factors. -/
theorem sortingSign_eq_koszulSign (k : Fin 2 → ℤ) :
    sortingSign [(k 1, 1), (k 0, (0 : ℕ))] = (Equiv.swap (0 : Fin 2) 1).koszulSign k := by
  simp [sortingSign, sortingParity, Equiv.Perm.koszulSign, Fin.sum_univ_two]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The wedge of two one-forms, in the order of the list. -/
theorem wedgeValue_two_oneForms (a b : V [⋀^Fin 1]→L[ℝ] ℝ) (v w : V) :
    wedgeValue [⟨1, a⟩, ⟨1, b⟩] ![v, w] = a ![v] * b ![w] - a ![w] * b ![v] := by
  have hp : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [wedgeValue, dif_pos (show degreeSum [(⟨1, a⟩ : HomForm V), ⟨1, b⟩] = 2 from rfl)]
  show Manifold.wedgeAt a (Manifold.wedgeAt b (ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) 1))
    (fun i => ![v, w] (Fin.cast _ i)) = _
  rw [Manifold.WedgeAlgebra.wedgeAt_apply]
  show _ • ∑ σ : Equiv.Perm (Fin 2), _ = _
  rw [hp, Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Manifold.WedgeAlgebra.wedgeAt_apply, Manifold.WedgeAlgebra.altSum]
  simp
  ring_nf
  congr 1 <;> congr 1 <;> congr 1 <;> funext i <;> fin_cases i <;> rfl

/-- A product of the wrong degree has value zero. -/
theorem wedgeValue_of_ne {l : List (HomForm V)} {N : ℕ} (h : degreeSum l ≠ N) (w : Fin N → V) :
    wedgeValue l w = 0 :=
  dif_neg h

/-- The empty product is one. -/
theorem wedgeValue_empty_list (w : Fin 0 → V) : wedgeValue ([] : List (HomForm V)) w = 1 := by
  simp [wedgeValue, degreeSum, wedgeList]
  rfl

end

end BVBFV
