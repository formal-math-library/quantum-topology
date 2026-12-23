import Canon.Khovanov.KnightMove
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Knight-move decompositions and Poincaré series

A bigraded vector space has a decomposition into a pawn move at `s` and knight moves exactly when
its Poincaré series is `q ^ s * (q + q⁻¹) + f * (1 + t * q ^ 4)` for a Laurent polynomial `f` in
`t` and `q` with natural numbers as coefficients (Manolescu and Marengon, Section 1.1).  Here
`t ^ h * q ^ j` is the element `(h, j)` of the exponents `ℤ × ℤ`.

* `Checks.KnightMove.isKnightMoveDecomposable_iff_exists_laurent`
-/

open AddMonoidAlgebra KhovanovB Module

namespace Checks.KnightMove

/-- The monomial `t ^ h * q ^ j`. -/
noncomputable abbrev monomial (h j : ℤ) : AddMonoidAlgebra ℕ (ℤ × ℤ) :=
  single (h, j) 1

/-- The Poincaré series of the sum of a pawn move and of knight moves. -/
theorem sum_knightMoveBidegree {n : ℕ} (s : ℤ) (a : Fin n → ℤ × ℤ) :
    ∑ x, single (knightMoveBidegree s a x) (1 : ℕ) =
      monomial 0 s * (monomial 0 1 + monomial 0 (-1)) +
        (∑ k, single (a k) 1) * (1 + monomial 1 4) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_mul]
  congr 1
  · simp [knightMoveBidegree, mul_add, single_mul_single, add_comm, sub_eq_add_neg]
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp [knightMoveBidegree, mul_add, single_mul_single, ← Prod.zero_eq_mk]

/-- The number of lines in each bidegree. -/
theorem coeff_sum_single {ι : Type*} [Fintype ι] (d : ι → ℤ × ℤ) (p : ℤ × ℤ) :
    (∑ x, single (d x) (1 : ℕ)).coeff p = Fintype.card {x // d x = p} := by
  classical
  rw [coeff_sum, Finsupp.finsetSum_apply, Fintype.card_subtype, Finset.card_filter]
  exact Finset.sum_congr rfl fun x _ => by simp [Finsupp.single_apply]

/-- Every Laurent polynomial with natural numbers as coefficients is a finite sum of monomials. -/
theorem exists_eq_sum_single (f : AddMonoidAlgebra ℕ (ℤ × ℤ)) :
    ∃ (n : ℕ) (a : Fin n → ℤ × ℤ), f = ∑ k, single (a k) 1 := by
  suffices h : ∃ l : List (ℤ × ℤ), f = (l.map fun p => single p 1).sum by
    obtain ⟨l, rfl⟩ := h
    exact ⟨l.length, l.get, (Fin.sum_univ_fun_getElem l fun p => single p 1).symm⟩
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨[], rfl⟩
  | add f g hf hg =>
    obtain ⟨l, rfl⟩ := hf
    obtain ⟨m, rfl⟩ := hg
    exact ⟨l ++ m, by simp⟩
  | single p k => exact ⟨List.replicate k p, by simp [smul_single]⟩

/-- **The Knight Move Conjecture in terms of Poincaré series.**  A bigraded vector space is
knight-move decomposable at `s` exactly when each of its parts is finite-dimensional and its
Poincaré series is `q ^ s * (q + q⁻¹) + f * (1 + t * q ^ 4)` with natural coefficients in `f`. -/
theorem isKnightMoveDecomposable_iff_exists_laurent (F : Type*) [Field F] (s : ℤ)
    (V : ℤ → ℤ → Type*) [∀ h j, AddCommGroup (V h j)] [∀ h j, Module F (V h j)] :
    IsKnightMoveDecomposable F s V ↔ (∀ h j, Module.Finite F (V h j)) ∧
      ∃ f P : AddMonoidAlgebra ℕ (ℤ × ℤ), (∀ h j, P.coeff (h, j) = finrank F (V h j)) ∧
        P = monomial 0 s * (monomial 0 1 + monomial 0 (-1)) + f * (1 + monomial 1 4) := by
  constructor
  · rintro ⟨n, a, e⟩
    refine ⟨fun h j => Module.Finite.equiv (e h j).some.symm, ∑ k, single (a k) 1, _, fun h j => ?_,
      sum_knightMoveBidegree s a⟩
    rw [coeff_sum_single, (e h j).some.finrank_eq, finrank_fintype_fun_eq_card]
  · rintro ⟨hV, f, P, hP, rfl⟩
    obtain ⟨n, a, rfl⟩ := exists_eq_sum_single f
    refine ⟨n, a, fun h j => ⟨have := hV h j; LinearEquiv.ofFinrankEq _ _ ?_⟩⟩
    rw [← hP, ← sum_knightMoveBidegree, coeff_sum_single, finrank_fintype_fun_eq_card]

end Checks.KnightMove
