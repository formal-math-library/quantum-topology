import Canon.Algebra.RestrictsToSum
import Mathlib.Data.Matrix.Block

/-!
# Restrictions that are direct sums, in matrices

The restriction of a matrix representation is the direct sum of a family of matrix representations
when a change of basis makes all its matrices block diagonal, with the family for the blocks.

## Main results

* `AlgHom.restrictsToSum_iff_blockDiagonal'`
-/

open Matrix

namespace AlgHom

/-- **Direct sums of matrix representations are block diagonal.**  The representation `σ` restricts
along `f` to the direct sum of the representations `ρ ν` exactly when a change of basis takes each
matrix `σ (f x)` to the block diagonal matrix with the blocks `ρ ν x`. -/
theorem restrictsToSum_iff_blockDiagonal' {R A B p ι : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [Semiring B] [Algebra R B] [Fintype p] [DecidableEq p] [Fintype ι]
    [DecidableEq ι] {n : ι → Type*} [∀ ν, Fintype (n ν)] [∀ ν, DecidableEq (n ν)] {f : A →ₐ[R] B}
    {σ : B →ₐ[R] Matrix p p R} {ρ : ∀ ν, A →ₐ[R] Matrix (n ν) (n ν) R} :
    f.RestrictsToSum σ ρ ↔ ∃ (P : Matrix p (Σ ν, n ν) R) (Q : Matrix (Σ ν, n ν) p R),
      P * Q = 1 ∧ Q * P = 1 ∧ ∀ x, Q * σ (f x) * P = blockDiagonal' fun ν => ρ ν x := by
  let c : ((Σ ν, n ν) → R) ≃ₗ[R] ∀ ν, n ν → R := LinearEquiv.piCurry R fun _ _ => R
  have hblock (x : A) (v : (Σ ν, n ν) → R) (ν : ι) :
      c (blockDiagonal' (fun ν => ρ ν x) *ᵥ v) ν = ρ ν x *ᵥ c v ν := by
    funext i
    show (blockDiagonal' _ *ᵥ v) ⟨ν, i⟩ = (ρ ν x *ᵥ fun j => v ⟨ν, j⟩) i
    simp only [mulVec, dotProduct, Fintype.sum_sigma]
    rw [Finset.sum_eq_single ν]
    · simp [blockDiagonal'_apply_eq]
    · exact fun ν' _ h => Finset.sum_eq_zero fun j _ => by
        rw [blockDiagonal'_apply_ne _ _ _ h.symm, zero_mul]
    · simp
  constructor
  · rintro ⟨e, he⟩
    let E := e.trans c.symm
    refine ⟨LinearMap.toMatrix' E.symm.toLinearMap, LinearMap.toMatrix' E.toLinearMap, ?_, ?_,
      fun x => toLin'.injective (LinearMap.ext fun v => c.injective (funext fun ν => ?_))⟩
    · rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe]
      simp
    · rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe]
      simp
    · rw [toLin'_apply, toLin'_apply, hblock, ← mulVec_mulVec, ← mulVec_mulVec,
        LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
      show c (c.symm (e (σ (f x) *ᵥ e.symm (c v)))) ν = _
      rw [LinearEquiv.apply_symm_apply]
      exact (he _ _ _).trans (by rw [LinearEquiv.apply_symm_apply])
  · rintro ⟨P, Q, hPQ, hQP, h⟩
    let E : (p → R) ≃ₗ[R] (Σ ν, n ν) → R := .ofLinearMap (toLin' Q) (toLin' P)
      (by rw [← toLin'_mul, hQP, toLin'_one]) (by rw [← toLin'_mul, hPQ, toLin'_one])
    refine ⟨E.trans c, fun x v ν => ?_⟩
    show c (Q *ᵥ (σ (f x) *ᵥ v)) ν = ρ ν x *ᵥ c (Q *ᵥ v) ν
    rw [← hblock, ← h x, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc (Q * σ (f x)), hPQ,
      Matrix.mul_one]

end AlgHom
