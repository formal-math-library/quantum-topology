/-
The left identity pass at a left identity sector.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.ExpandedTwist
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.Pass

/-!
# The left identity pass at a left identity sector

At a left identity sector the pass does not move the lower factor: it is the vertical composite
with one unitary of the whiskered identity sector, read back from the two twists and the
quasi-identity. Where the identity sector is twisted by an element of its defect, this unitary is
the twist of the composite after that element, pulled back along the collapse.

## Main results

* `FieldTheoryResults.ConformalNets.IsLeftPass.apply_leftUnit`: the pass is a vertical composite with an
  identity.
* `FieldTheoryResults.ConformalNets.IsExpandedTwist.apply_moved`: the value of that unitary.
-/

open VonNeumannAlgebra ConformalNet ConformalNet.BiInterval

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

variable {O : Operations} {A B : FiniteNet} {E : Defect A B}
  {U₀ : (O.middle A).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity A)).sector.space}
  {u' : (O.standard (O.comp (Defect.identity A) E)).space ≃ₗᵢ[ℂ]
    (O.leftUnit (O.comp (Defect.identity A) E)).sector.space}
  {v : (O.standard (O.comp (Defect.identity A) E)).space ≃ₗᵢ[ℂ] (O.leftUnit E).sector.space}
  {P : (O.vertical (O.whiskerLeft (Defect.identity A) (O.leftUnit E))
      (O.leftUnit E)).sector.space ≃ₗᵢ[ℂ]
    (O.vertical (O.leftUnit (O.comp (Defect.identity A) E)) (O.leftUnit E)).sector.space}

/-- **The pass at a left identity sector is a vertical composite with an identity**: it moves the
upper vector only, by the quasi-identity and the two twists. -/
theorem IsLeftPass.apply_leftUnit (h : IsLeftPass O (O.leftUnit E) U₀ u' v P)
    (hU₀ : ∀ y w, U₀ (((O.middle A).right y).unop w) =
      ((O.vacuum (Defect.identity A)).sector.firstBimodule.right y).unop (U₀ w))
    (hu : ∀ y w, u' (((O.standard (O.comp (Defect.identity A) E)).right y).unop w) =
      ((O.leftUnit (O.comp (Defect.identity A) E)).sector.toBimodule.right y).unop (u' w))
    (hv : ∀ n w, v ((O.standard (O.comp (Defect.identity A) E)).rep n w) =
      (O.leftUnit E).sector.toBimodule.left n (v w))
    {Q : (O.leftUnit E).sector.space ≃ₗᵢ[ℂ]
      (O.whiskerLeft (Defect.identity A) (O.leftUnit E)).sector.space}
    (hQ : IsFirstUnit (X := (O.vacuum (Defect.identity A)).sector.firstBimodule)
      (Y := (O.leftUnit E).sector.secondBimodule) U₀
      (O.leftFusion (Defect.identity A) (O.leftUnit E)).product
      (O.leftFusion (Defect.identity A) (O.leftUnit E)).iso Q)
    (ξ : (O.standard (O.comp (Defect.identity A) E)).boundedVectors
      (O.whiskerLeft (Defect.identity A) (O.leftUnit E)).sector.toBimodule)
    (ξ' : (O.standard (O.comp (Defect.identity A) E)).boundedVectors
      (O.leftUnit (O.comp (Defect.identity A) E)).sector.toBimodule)
    (hξ : ∀ w, ξ'.1 w = u' (v.symm (Q.symm (ξ.1 w)))) (y : (O.leftUnit E).sector.space) :
    P ((O.verticalFusion (O.whiskerLeft (Defect.identity A) (O.leftUnit E)) (O.leftUnit E)).iso
        ((O.verticalFusion (O.whiskerLeft (Defect.identity A) (O.leftUnit E))
          (O.leftUnit E)).product.tmul ξ y)) =
      (O.verticalFusion (O.leftUnit (O.comp (Defect.identity A) E)) (O.leftUnit E)).iso
        ((O.verticalFusion (O.leftUnit (O.comp (Defect.identity A) E))
          (O.leftUnit E)).product.tmul ξ' y) := by
  obtain ⟨Q', Υ₁, Υ₂, hQ', h₁, h₂, hP⟩ := h
  obtain rfl := hQ.unique hQ' hU₀
  obtain ⟨z, rfl⟩ := v.surjective y
  let S := O.standard (O.comp (Defect.identity A) E)
  let n := S.coord (X := (O.leftUnit (O.comp (Defect.identity A) E)).sector.toBimodule) u' hu ξ'
  have hn : ∀ w, u' (S.rep n w) = ξ'.1 w := fun w =>
    S.apply_coord (X := (O.leftUnit (O.comp (Defect.identity A) E)).sector.toBimodule) u' hu ξ' w
  have e : (O.leftUnit E).sector.toBimodule.left n (v z) = Q.symm (ξ.1 z) := by
    refine (hv n z).symm.trans (Eq.trans ?_ (v.apply_symm_apply _))
    exact congrArg v (u'.injective ((hn z).trans (hξ z)))
  refine (congrArg P (h₂ ξ z).symm).trans ?_
  refine (congrArg (fun t => P (Υ₂ t)) (Q.apply_symm_apply (ξ.1 z)).symm).trans ?_
  exact (hP _).trans ((congrArg Υ₁ e.symm).trans (h₁ ξ' n (v z) hn))

/-- **An element moves through the expanded twist by the collapse**: the second twist carries it to
the first twist moved by its image. -/
theorem IsExpandedTwist.apply_moved {u : (O.standard E).space ≃ₗᵢ[ℂ] (O.leftUnit E).sector.space}
    {α : NormalStarAlgHom ((O.comp (Defect.identity A) E).net.alg standard).alg
      (E.net.alg standard).alg}
    {p : O.VacuumPresentation (Defect.identity A) E} (h : IsExpandedTwist O U₀ p u v)
    (hU₀ : ∀ y w, U₀ (((O.middle A).right y).unop w) =
      ((O.vacuum (Defect.identity A)).sector.firstBimodule.right y).unop (U₀ w))
    (hv : ∀ n w, v ((O.standard (O.comp (Defect.identity A) E)).rep n w) =
      (O.leftUnit E).sector.toBimodule.left n (v w))
    (hu : ∀ x w, u ((O.standard E).rep (α x) w) =
      (O.leftUnit E).sector.toBimodule.left x (u w))
    {Q : (O.vacuum E).sector.space ≃ₗᵢ[ℂ]
      (O.vacuum (O.comp (Defect.identity A) E)).sector.space}
    (hQ : IsFirstUnit (X := (O.vacuum (Defect.identity A)).sector.firstBimodule)
      (Y := (O.vacuum E).sector.secondBimodule) U₀ p.product p.iso Q)
    (m : ((O.comp (Defect.identity A) E).net.alg standard).Elements)
    {z : (O.standard (O.comp (Defect.identity A) E)).space} {w : (O.standard E).space}
    (hz : O.vacuumIso (O.comp (Defect.identity A) E) z = Q (O.vacuumIso E w)) :
    v ((O.standard (O.comp (Defect.identity A) E)).rep m z) = u ((O.standard E).rep (α m) w) := by
  obtain ⟨Q', hQ', hvz⟩ := h
  obtain rfl := hQ.unique hQ' hU₀
  rw [hv, hvz z w hz, hu]

end FieldTheoryResults.ConformalNets

end
