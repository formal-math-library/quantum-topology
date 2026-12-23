/-
Conjugation by a diagonal phase on the operators of the plane.
-/
import Canon.Lemmas.ConformalNet.SmallNets
import Mathlib.Algebra.Star.UnitaryStarAlgAut

/-!
# Conjugation by a phase

Conjugation by `diag(1, i)` is an automorphism of the operators on `ℂ²` that fixes the diagonal ones
and does not commute with transposition. So natural transformations of transposed operators are
told apart from families that are natural in orientation preserving maps only.

## Main definitions

* `FieldTheoryResults.ConformalNets.PhaseConjugation.phaseHom`: this automorphism.
-/

noncomputable section

namespace FieldTheoryResults.ConformalNets.PhaseConjugation

open VonNeumannAlgebra VonNeumannAlgebra.Plane ConformalNet ConformalNet.SmallNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- The unitary `diag(1, i)`. -/
def phase : unitary (Space →L[ℂ] Space) :=
  ⟨op (Matrix.diagonal ![1, Complex.I]), by
    have h : Matrix.diagonal ![1, Complex.I] ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) :=
      Unitary.mem_iff.2 ⟨by ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.star_eq_conjTranspose, Matrix.mul_apply],
        by ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.star_eq_conjTranspose, Matrix.mul_apply]⟩
    exact Unitary.map_mem op h⟩

/-- Conjugation by `diag(1, i)`. -/
def phaseConj : (Space →L[ℂ] Space) ≃⋆ₐ[ℂ] (Space →L[ℂ] Space) :=
  Unitary.conjStarAlgAut ℂ _ phase

/-- Conjugation by `diag(1, i)` as a normal automorphism of all operators. -/
def phaseHom : NormalStarAlgHom planeAlg.alg planeAlg.alg where
  toStarAlgHom :=
    { toFun := fun x => ⟨phaseConj x.1, mem_allOperators (H := Space) _⟩
      map_one' := Subtype.ext (map_one phaseConj)
      map_mul' := fun x y => Subtype.ext (map_mul phaseConj x.1 y.1)
      map_zero' := Subtype.ext (map_zero phaseConj)
      map_add' := fun x y => Subtype.ext (map_add phaseConj x.1 y.1)
      commutes' := fun c => Subtype.ext (AlgHomClass.commutes phaseConj c)
      map_star' := fun x => Subtype.ext (map_star phaseConj x.1) }
  isNormal := isNormalMap_of_finiteDimensional (H := Space) (K := Space)
    (phaseConj.toAlgEquiv.toLinearMap.comp
      (allOperators Space).toStarSubalgebra.subtype.toAlgHom.toLinearMap)
    fun x => (NonUnitalStarAlgHom.norm_apply_le phaseConj x.1)

/-- It is bijective. -/
theorem bijective_phaseHom : Function.Bijective phaseHom.toStarAlgHom :=
  ⟨fun _ _ h => Subtype.ext (phaseConj.injective (congrArg Subtype.val h)),
    fun y => ⟨⟨phaseConj.symm y.1, mem_allOperators (H := Space) _⟩,
      Subtype.ext (phaseConj.apply_symm_apply y.1)⟩⟩

/-- It fixes the diagonal operators. -/
theorem phaseConj_of_mem_diag {x : Space →L[ℂ] Space} (hx : x ∈ diag) : phaseConj x = x := by
  obtain ⟨h01, h10⟩ := mem_diag_iff.1 hx
  refine mat_injective ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phaseConj, phase, mat_mul, mat_star, Matrix.mul_apply, h01, h10, mul_right_comm _ (mat x 1 1)]

/-- It does not commute with transposition. -/
theorem phaseConj_transpose_lift_ne : phaseConj (transpose lift) ≠ transpose (phaseConj lift) := by
  intro h
  have h' := congrFun (congrFun (congrArg mat h) 1) 0
  simp [phaseConj, phase, mat_mul, mat_star, Matrix.mul_apply, lift, transpose, transposeOp] at h'
  norm_num [Complex.ext_iff] at h'

end FieldTheoryResults.ConformalNets.PhaseConjugation

end
