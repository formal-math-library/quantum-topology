/-
The commutants of the two halves of the circle on a vertical fusion.
-/
import Canon.Lemmas.ConformalNet.CentralElement
import Canon.Lemmas.VonNeumann.ConnesFusion.Commutation
import Canon.Lemmas.VonNeumann.UnitaryTransfer
import Canon.FieldTheoryResults.ConformalNets.Composition

/-!
# The commutants of the two halves on a vertical fusion

If on two sectors the algebras of the upper and the lower half of the circle are the commutants of
each other, they are so on a vertical fusion of the two.

## Main results

* `Supplements.VerticalFusion.centralizer_fused`
-/

open VonNeumannAlgebra ConformalNet FieldTheoryResults.ConformalNets

noncomputable section

namespace Supplements.VerticalFusion

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

open BiInterval (standard isUpper_standard isLower_standard_reverse)

variable {A B : Net} {D E F : BicolouredNet A B} {S : StandardForm (E.alg standard).alg}
  {H : Sector D E} {K : Sector E F} {L : Sector D F}
  {R : RelativeTensorProduct S H.toBimodule K.toBimodule}
  {U : R.toBimodule.space ≃ₗᵢ[ℂ] L.space}

/-- The right action of the bimodule of a sector has the operators of the lower half as values. -/
theorem range_right (H : Sector D E) : (Set.range fun y => (H.toBimodule.right y).unop) =
    Set.range (H.lower standard.reverse isLower_standard_reverse) :=
  (E.map_flip_surjective standard).range_comp (H.lower standard.reverse isLower_standard_reverse)

/-- A unitary of bimodules carries the commutant of the left action to that of the other one. -/
theorem centralizer_left_of_isBimoduleUnitary {M N : VonNeumannAlgCat.{0}}
    {X Y : Bimodule M.alg N.alg} {U : X.space ≃ₗᵢ[ℂ] Y.space} (hU : IsBimoduleUnitary X Y U)
    (h : Set.centralizer (Set.range X.left) = Set.range fun y => (X.right y).unop) :
    Set.centralizer (Set.range Y.left) = Set.range fun y => (Y.right y).unop := by
  have hl : Y.left = U.conjStarAlgEquiv ∘ X.left :=
    funext fun x => ContinuousLinearMap.ext fun v =>
      (congrArg _ (U.apply_symm_apply v).symm).trans (hU.1 x _).symm
  have hr : (fun y => (Y.right y).unop) = U.conjStarAlgEquiv ∘ fun y => (X.right y).unop :=
    funext fun y => ContinuousLinearMap.ext fun v =>
      (congrArg _ (U.apply_symm_apply v).symm).trans (hU.2 y _).symm
  rw [hl, hr, Set.range_comp, Set.range_comp, ← U.image_centralizer, h]

/-- **On a vertical fusion the algebras of the two halves are the commutants of each other**, if on
the two sectors they are. -/
theorem centralizer_fused (hU : IsBimoduleUnitary R.toBimodule L.toBimodule U)
    (hH : Set.centralizer (Set.range (H.lower standard.reverse isLower_standard_reverse)) =
      Set.range (H.upper standard isUpper_standard))
    (hK : Set.centralizer (Set.range (K.upper standard isUpper_standard)) =
      Set.range (K.lower standard.reverse isLower_standard_reverse)) :
    Set.centralizer (Set.range (L.upper standard isUpper_standard)) =
        Set.range (L.lower standard.reverse isLower_standard_reverse) ∧
      Set.centralizer (Set.range (L.lower standard.reverse isLower_standard_reverse)) =
        Set.range (L.upper standard isUpper_standard) := by
  rw [← range_right] at hH hK ⊢
  have h := centralizer_left_of_isBimoduleUnitary hU
    (ConnesFusion.centralizer_left R hH.subset hK.subset)
  have h' : Set.centralizer (Set.range fun y => (L.toBimodule.right y).unop) =
      Set.range L.toBimodule.left := by
    rw [← h]
    exact IsNormalMap.centralizer_centralizer_range _ L.toBimodule.left_normal
  exact ⟨h, h'⟩

end Supplements.VerticalFusion
