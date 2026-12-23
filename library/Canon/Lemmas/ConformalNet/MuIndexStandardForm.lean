import Canon.ConformalNet.MuIndex
import Canon.Lemmas.VonNeumann.MinimalIndexTransport
import Canon.Lemmas.VonNeumann.StandardForm.Uniqueness

/-!
# The μ-index does not depend on the standard form

The unitary between two standard forms of the algebra of the upper half carries the actions of
every pair of mirrored intervals to one another, so each standard form gives the infimum.

## Main results

* `ConformalNet.Net.muIndex_eq`: every standard form computes the μ-index.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

namespace Net

variable (A : Net)

/-- A unitary that intertwines the two actions carries mirrored actions to mirrored actions. -/
theorem image_mirroredActions {S S' : StandardForm (A.alg upperHalf).alg}
    (U : S.space ≃ₗᵢ[ℂ] S'.space) (hU : ∀ x v, U (S.rep x v) = S'.rep x (U v))
    (hR : ∀ y v, U ((S.right y).unop v) = (S'.right y).unop (U v)) {J : Interval}
    (j : Interval.Emb J upperHalf) :
    U.conjStarAlgEquiv '' A.mirroredActions S j = A.mirroredActions S' j := by
  simp only [mirroredActions, Set.image_union, ← Set.range_comp]
  congr 2 <;> funext x <;> ext v
  · show U (S.rep (A.map j x) (U.symm v)) = S'.rep (A.map j x) v
    rw [hU, U.apply_symm_apply]
  · show U ((S.right (A.map j x)).unop (U.symm v)) = (S'.right (A.map j x)).unop v
    rw [hR, U.apply_symm_apply]

/-- Every standard form of the algebra of the upper half computes the μ-index. -/
theorem muIndex_eq (S : StandardForm (A.alg upperHalf).alg) :
    A.muIndex = minimalIndex
      (generated (A.mirroredActions S (Interval.Emb.incl (I := upperMiddle) (J := upperHalf)
        (by norm_num [upperMiddle, upperHalf]) (by norm_num [upperMiddle, upperHalf]))))
      (generated
        (A.mirroredActions S (Interval.Emb.incl (I := upperLeft) (J := upperHalf)
          (by norm_num [upperLeft, upperHalf]) (by norm_num [upperLeft, upperHalf])) ∪
        A.mirroredActions S (Interval.Emb.incl (I := upperRight) (J := upperHalf)
          (by norm_num [upperRight, upperHalf])
          (by norm_num [upperRight, upperHalf])))).commutant := by
  refine le_antisymm (iInf_le _ S) (le_iInf fun S' => le_of_eq ?_)
  obtain ⟨U, hU, -, hR, -⟩ := S.exists_unitary S'
  refine (minimalIndex_eq_of_unitary U (fun T => mem_commutant_conjStarAlgEquiv U ?_ T)
    fun T => ?_).symm
  · intro T'
    rw [← A.image_mirroredActions U hU hR, ← A.image_mirroredActions U hU hR, ← Set.image_union]
    exact mem_generated_image_conjStarAlgEquiv U _ T'
  · rw [← A.image_mirroredActions U hU hR]
    exact mem_generated_image_conjStarAlgEquiv U _ T

end Net

end ConformalNet
