import Canon.Algebra.Lie.SLTwoTriple.Kostant
import Canon.Lemmas.ComplementaryLemmas.PrincipalTriple.Diagonal
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Polynomial.Module.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap

/-!
# The matrices commuting with a given matrix

Over a field the square matrices of size `n` that commute with a given one form a space of dimension
at least `n` (Frobenius): the space of vectors is a sum of quotient rings of the polynomial ring,
and multiplication in these rings commutes with the matrix.  For the nilpotent Jordan block, with
ones just above the diagonal, the dimension is `n`, so the block is a principal nilpotent.

## Main results

* `ComplementaryLemmas.card_le_finrank_ker_ad`: the bound.
* `ComplementaryLemmas.isPrincipalNilpotent_jordanBlock`: the Jordan block is a principal nilpotent.
-/

open Polynomial Module

namespace ComplementaryLemmas

attribute [local instance 100] LieRing.ofAssociativeRing

section Frobenius

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- A space with an endomorphism has an injective linear map to the endomorphisms that commute with
it. -/
theorem exists_injective_commute (f : End K V) :
    ∃ T : V →ₗ[K] End K V, Function.Injective T ∧ ∀ x, f ∘ₗ T x = T x ∘ₗ f := by
  obtain ⟨ι, _, p, -, e, ⟨φ₀⟩⟩ := Module.equiv_directSum_of_isTorsion
    (Module.AEval.isTorsion_of_finiteDimensional K V f)
  classical
  let φ : AEval' f ≃ₗ[K[X]] ∀ i, K[X] ⧸ Ideal.span {p i ^ e i} :=
    φ₀.trans (DirectSum.linearEquivFunOnFintype K[X] ι _)
  let t : V → V → V := fun x z ↦ (AEval'.of f).symm (φ.symm (φ (AEval'.of f x) * φ (AEval'.of f z)))
  have hof : ∀ (c : K) (x : V), φ (AEval'.of f (c • x)) = C c • φ (AEval'.of f x) := fun c x ↦ by
    rw [map_smul, ← map_smul φ, ← Polynomial.algebraMap_eq, algebraMap_smul]
  have hsymm : ∀ (c : K) (m : ∀ i, K[X] ⧸ Ideal.span {p i ^ e i}),
      (AEval'.of f).symm (φ.symm (C c • m)) = c • (AEval'.of f).symm (φ.symm m) := fun c m ↦ by
    rw [map_smul φ.symm, ← Polynomial.algebraMap_eq, algebraMap_smul, map_smul]
  let T : V →ₗ[K] End K V := LinearMap.mk₂ K t
    (fun x x' z ↦ by simp only [t, map_add, add_mul])
    (fun c x z ↦ by simp only [t, hof, smul_mul_assoc, hsymm])
    (fun x z z' ↦ by simp only [t, map_add, mul_add])
    (fun c x z ↦ by simp only [t, hof, mul_smul_comm, hsymm])
  refine ⟨T, fun x x' h ↦ ?_, fun x ↦ LinearMap.ext fun z ↦ ?_⟩
  · have h' := LinearMap.congr_fun h ((AEval'.of f).symm (φ.symm 1))
    simpa [T, t] using h'
  · change f (t x z) = t x (f z)
    simp only [t]
    rw [← AEval'.X_smul_of, map_smul φ, mul_smul_comm, map_smul φ.symm, AEval'.of_symm_X_smul]

end Frobenius

variable {K : Type*} [Field K]

/-- The matrices that commute with a given matrix of size `n` form a space of dimension at least
`n`. -/
theorem card_le_finrank_ker_ad {n : Type*} [Fintype n] [DecidableEq n] (y : Matrix n n K) :
    Fintype.card n ≤ finrank K (LinearMap.ker (LieAlgebra.ad K (Matrix n n K) y)) := by
  obtain ⟨T, hT, hc⟩ := exists_injective_commute (Matrix.toLin' y)
  let L : (n → K) →ₗ[K] LinearMap.ker (LieAlgebra.ad K (Matrix n n K) y) :=
    (LinearMap.toMatrix'.toLinearMap ∘ₗ T).codRestrict _ fun x ↦ by
      rw [LinearMap.mem_ker, LieAlgebra.ad_apply, Ring.lie_def, sub_eq_zero]
      have h := congrArg LinearMap.toMatrix' (hc x)
      rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin'] at h
  have hL : Function.Injective L := fun x x' h ↦
    hT (LinearMap.toMatrix'.injective (congrArg Subtype.val h))
  have := LinearMap.finrank_le_finrank_of_injective hL
  rwa [finrank_fintype_fun_eq_card] at this

section Jordan

variable (K) in
/-- The nilpotent Jordan block, with ones just above the diagonal. -/
def jordanBlock (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
  Matrix.of fun i j ↦ if (i : ℕ) + 1 = j then 1 else 0

variable {m : ℕ}

theorem jordanBlock_apply (i j : Fin (m + 1)) :
    jordanBlock K m i j = if (i : ℕ) + 1 = j then 1 else 0 := rfl

/-- The Jordan block is the sum of the matrix units just above the diagonal. -/
theorem sum_single_castSucc_succ :
    ∑ i : Fin m, Matrix.single i.castSucc i.succ (1 : K) = jordanBlock K m := by
  ext a b
  rw [Matrix.sum_apply, jordanBlock_apply]
  split_ifs with h
  · have ha : (a : ℕ) < m := by omega
    rw [Finset.sum_eq_single ⟨a, ha⟩, Matrix.single_apply, if_pos]
    · exact ⟨Fin.ext rfl, Fin.ext h⟩
    · rintro i - hi
      rw [Matrix.single_apply, if_neg]
      rintro ⟨rfl, -⟩
      exact hi (Fin.ext rfl)
    · simp
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Matrix.single_apply, if_neg]
    rintro ⟨rfl, rfl⟩
    exact h rfl

/-- The bracket of the Jordan block with a diagonal matrix that gives it back. -/
theorem lie_diagonal_jordanBlock :
    ⁅Matrix.diagonal fun i : Fin (m + 1) ↦ -((i : ℕ) : K), jordanBlock K m⁆ = jordanBlock K m := by
  ext i j
  rw [lie_diagonal_apply, jordanBlock_apply]
  split_ifs with h
  · rw [← h, Nat.cast_add, Nat.cast_one]
    ring
  · rw [mul_zero]

theorem isNilpotent_jordanBlock : IsNilpotent (jordanBlock K m) := by
  have ht : (jordanBlock K m).BlockTriangular id := fun i j h ↦ by
    rw [jordanBlock_apply, if_neg]
    have : (j : ℕ) < i := h
    omega
  refine ⟨m + 1, ?_⟩
  have h := Matrix.aeval_self_charpoly (jordanBlock K m)
  rw [Matrix.charpoly_of_isUpperTriangular _ ht] at h
  simpa [jordanBlock_apply] using h

/-- The matrices that commute with the Jordan block are determined by their first row. -/
theorem finrank_ker_ad_jordanBlock_le : finrank K (LinearMap.ker
    (LieAlgebra.ad K (Matrix (Fin (m + 1)) (Fin (m + 1)) K) (jordanBlock K m))) ≤ m + 1 := by
  let R : Matrix (Fin (m + 1)) (Fin (m + 1)) K →ₗ[K] Fin (m + 1) → K := LinearMap.proj 0
  have hR : Function.Injective (R ∘ₗ (LinearMap.ker
      (LieAlgebra.ad K (Matrix (Fin (m + 1)) (Fin (m + 1)) K) (jordanBlock K m))).subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨A, hA⟩ h0
    rw [LinearMap.mem_ker, LieAlgebra.ad_apply, Ring.lie_def, sub_eq_zero] at hA
    refine Subtype.ext (funext fun i ↦ ?_)
    change A i = 0
    induction i using Fin.induction with
    | zero => exact h0
    | succ i ih =>
      funext j
      have h := congrFun (congrFun hA i.castSucc) j
      rw [Matrix.mul_apply, Matrix.mul_apply, ih, Finset.sum_eq_single i.succ, jordanBlock_apply,
        if_pos (show (i.castSucc : ℕ) + 1 = i.succ from rfl), one_mul] at h
      · rw [h]
        simp
      · intro k _ hk
        rw [jordanBlock_apply, if_neg, zero_mul]
        exact fun h ↦ hk (Fin.ext h.symm)
      · simp
  simpa using LinearMap.finrank_le_finrank_of_injective hR

/-- The nilpotent Jordan block is a principal nilpotent of the Lie algebra of square matrices. -/
theorem isPrincipalNilpotent_jordanBlock :
    LieAlgebra.IsPrincipalNilpotent K (jordanBlock K m) := by
  refine ⟨LieAlgebra.ad_nilpotent_of_nilpotent isNilpotent_jordanBlock, ?_, fun y ↦ ?_⟩
  · rw [← lie_diagonal_jordanBlock]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
  · refine finrank_ker_ad_jordanBlock_le.trans ?_
    simpa using card_le_finrank_ker_ad y

end Jordan

end ComplementaryLemmas
