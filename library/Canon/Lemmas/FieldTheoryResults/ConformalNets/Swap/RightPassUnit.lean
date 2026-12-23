/-
The right identity pass at a right identity sector.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.PassRight

/-!
# The right identity pass at a right identity sector

At a right identity sector the pass moves the upper vector only, by the quasi-identity and the
twists, so it is a vertical composite with an identity.

## Main results

* `FieldTheoryResults.ConformalNets.IsRightPass.apply_rightUnit`: the pass is a vertical composite with an
  identity.
-/

open VonNeumannAlgebra ConformalNet ConformalNet.BiInterval

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

variable {O : Operations} {A B : FiniteNet} {E : Defect A B}
  {U₀ : (O.middle B).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity B)).sector.space}
  {u' : (O.standard (O.comp E (Defect.identity B))).space ≃ₗᵢ[ℂ]
    (O.rightUnit (O.comp E (Defect.identity B))).sector.space}
  {v : (O.standard (O.comp E (Defect.identity B))).space ≃ₗᵢ[ℂ] (O.rightUnit E).sector.space}
  {P : (O.vertical (O.whiskerRight (O.rightUnit E) (Defect.identity B))
      (O.rightUnit E)).sector.space ≃ₗᵢ[ℂ]
    (O.vertical (O.rightUnit (O.comp E (Defect.identity B))) (O.rightUnit E)).sector.space}

/-- **The pass at a right identity sector is a vertical composite with an identity**: it moves the
upper vector only, by the quasi-identity and the two twists. -/
theorem IsRightPass.apply_rightUnit (h : IsRightPass O (O.rightUnit E) U₀ u' v P)
    (hu : ∀ y w, u' (((O.standard (O.comp E (Defect.identity B))).right y).unop w) =
      ((O.rightUnit (O.comp E (Defect.identity B))).sector.toBimodule.right y).unop (u' w))
    (hv : ∀ n w, v ((O.standard (O.comp E (Defect.identity B))).rep n w) =
      (O.rightUnit E).sector.toBimodule.left n (v w))
    {Q : (O.rightUnit E).sector.space ≃ₗᵢ[ℂ]
      (O.whiskerRight (O.rightUnit E) (Defect.identity B)).sector.space}
    (hQ : IsSecondUnit (X := (O.rightUnit E).sector.firstBimodule)
      (Y := (O.vacuum (Defect.identity B)).sector.secondBimodule) U₀
      (O.rightFusion (O.rightUnit E) (Defect.identity B)).product
      (O.rightFusion (O.rightUnit E) (Defect.identity B)).iso Q)
    (ξ : (O.standard (O.comp E (Defect.identity B))).boundedVectors
      (O.whiskerRight (O.rightUnit E) (Defect.identity B)).sector.toBimodule)
    (ξ' : (O.standard (O.comp E (Defect.identity B))).boundedVectors
      (O.rightUnit (O.comp E (Defect.identity B))).sector.toBimodule)
    (hξ : ∀ w, ξ'.1 w = u' (v.symm (Q.symm (ξ.1 w)))) (y : (O.rightUnit E).sector.space) :
    P ((O.verticalFusion (O.whiskerRight (O.rightUnit E) (Defect.identity B)) (O.rightUnit E)).iso
        ((O.verticalFusion (O.whiskerRight (O.rightUnit E) (Defect.identity B))
          (O.rightUnit E)).product.tmul ξ y)) =
      (O.verticalFusion (O.rightUnit (O.comp E (Defect.identity B))) (O.rightUnit E)).iso
        ((O.verticalFusion (O.rightUnit (O.comp E (Defect.identity B)))
          (O.rightUnit E)).product.tmul ξ' y) := by
  obtain ⟨Q', Υ₁, Υ₂, hQ', h₁, h₂, hP⟩ := h
  obtain rfl := hQ.unique hQ'
  obtain ⟨z, rfl⟩ := v.surjective y
  let S := O.standard (O.comp E (Defect.identity B))
  let n := S.coord (X := (O.rightUnit (O.comp E (Defect.identity B))).sector.toBimodule) u' hu ξ'
  have hn : ∀ w, u' (S.rep n w) = ξ'.1 w := fun w =>
    S.apply_coord (X := (O.rightUnit (O.comp E (Defect.identity B))).sector.toBimodule) u' hu ξ' w
  have e : (O.rightUnit E).sector.toBimodule.left n (v z) = Q.symm (ξ.1 z) := by
    refine (hv n z).symm.trans (Eq.trans ?_ (v.apply_symm_apply _))
    exact congrArg v (u'.injective ((hn z).trans (hξ z)))
  refine (congrArg P (h₂ ξ z).symm).trans ?_
  refine (congrArg (fun t => P (Υ₂ t)) (Q.apply_symm_apply (ξ.1 z)).symm).trans ?_
  exact (hP _).trans ((congrArg Υ₁ e.symm).trans (h₁ ξ' n (v z) hn))

end FieldTheoryResults.ConformalNets

end
