import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.GLTwoFrobenius
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# The points of `GL₂` as matrices

The points of `GL₂` over a `k`-algebra are the invertible matrices. If `k` has characteristic `p`,
then the Frobenius endomorphism for `q = p ^ f` raises the entries of the matrices to the power `q`.

## Main definitions

* `ComplementaryLemmas.GLTwoFrobenius.pointsEquiv`: the isomorphism from the invertible matrices to the
  points.

## Main results

* `ComplementaryLemmas.GLTwoFrobenius.pointsMap_pointsEquiv`: it is natural.
* `ComplementaryLemmas.GLTwoFrobenius.pointsEnd_pointsEquiv`: it commutes with Frobenius.
-/

noncomputable section

open HopfAlgebra HopfPoint Matrix

namespace ComplementaryLemmas.GLTwoFrobenius

variable (k : Type) [Field k] (R : Type) [CommRing R] [Algebra k R]

/-- The matrix of a point of `GL₂`. -/
def matrixHom : Points k (GLTwo k) R →* GL (Fin 2) R :=
  MonoidHom.toHomUnits (M := Matrix (Fin 2) (Fin 2) R)
    { toFun u := Matrix.of fun i j ↦ u.val.ofConv (GLTwo.x i j)
      map_one' := by
        ext i j
        rw [Matrix.of_apply, HopfPoint.one_apply, GLTwo.counit_x, Matrix.one_apply]
        split_ifs <;> simp
      map_mul' u v := by
        ext i j
        rw [Matrix.of_apply, Units.val_mul, AlgHom.convMul_def, Matrix.mul_apply]
        simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, GLTwo.comul_x, map_sum,
          Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul, Matrix.of_apply] }

/-- The points of `GL₂` over a `k`-algebra are the invertible matrices. -/
def pointsEquiv : GL (Fin 2) R ≃* Points k (GLTwo k) R :=
  (MulEquiv.ofBijective (matrixHom k R) (by
    constructor
    · intro u v h
      exact Units.ext (WithConv.ofConv_injective (GLTwo.algHom_ext fun i j ↦
        congrArg (fun g : GL (Fin 2) R ↦ g.val i j) h))
    · intro M
      have hM : IsUnit (M.val 0 0 * M.val 1 1 - M.val 0 1 * M.val 1 0) := by
        rw [← Matrix.det_fin_two]
        exact (Matrix.isUnit_iff_isUnit_det _).1 M.isUnit
      exact ⟨Points.ofAlgHom k (GLTwo k) (GLTwo.lift M.val hM),
        Units.ext (Matrix.ext fun i j ↦ GLTwo.lift_x _ hM i j)⟩)).symm

variable {k R}

/-- The entries of the point of a matrix. -/
theorem pointsEquiv_x (g : GL (Fin 2) R) (i j : Fin 2) :
    (pointsEquiv k R g).val.ofConv (GLTwo.x i j) = g i j :=
  congrArg (fun g : GL (Fin 2) R ↦ g.val i j) ((pointsEquiv k R).symm_apply_apply g)

/-- The point of a matrix is natural. -/
theorem pointsMap_pointsEquiv {S : Type} [CommRing S] [Algebra k S] (φ : R →ₐ[k] S)
    (g : GL (Fin 2) R) : pointsMap k (GLTwo k) φ (pointsEquiv k R g) =
      pointsEquiv k S (GeneralLinearGroup.map (φ : R →+* S) g) := by
  refine (pointsEquiv k S).symm.injective (Units.ext (Matrix.ext fun i j ↦ ?_))
  rw [MulEquiv.symm_apply_apply]
  exact congrArg φ (pointsEquiv_x g i j)

/-- The Frobenius endomorphism raises the matrix entries of a point to the power `q`. -/
theorem pointsEnd_pointsEquiv (p f : ℕ) [Fact p.Prime] [CharP k p] (g : GL (Fin 2) k) :
    pointsEnd (frobenius k p f) k (pointsEquiv k k g) =
      pointsEquiv k k (GeneralLinearGroup.map (iterateFrobenius k p f) g) := by
  refine (pointsEquiv k k).symm.injective (Units.ext (Matrix.ext fun i j ↦ ?_))
  rw [MulEquiv.symm_apply_apply]
  change (pointsEquiv k k g).val.ofConv (frobenius k p f (GLTwo.x i j)) = iterateFrobenius k p f _
  rw [frobenius_x, map_pow, pointsEquiv_x, iterateFrobenius_def]

end ComplementaryLemmas.GLTwoFrobenius
