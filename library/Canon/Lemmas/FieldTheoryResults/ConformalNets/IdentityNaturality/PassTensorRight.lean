/-
The right identity pass of tensor products.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.PassRight
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.PassTensor
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.RightExpandedTwist

/-!
# The right identity pass of tensor products

The quasi-identity on the right is a second unit, so here bounded vectors of the first space have to
be tensor products. With the spaces under the pass identified with tensor products, so that gap
units, twists and presentations are tensor products and fusions are compared by interchanges, the
expanded twist and the pass are tensor products of those of the two sectors.

## Main results

* `FieldTheoryResults.ConformalNets.IsRightExpandedTwist.tensor`: expanded twists of tensor products.
* `FieldTheoryResults.ConformalNets.IsRightPass.tensor`: passes of tensor products.
-/

open VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet ConformalNet.BiInterval

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

variable {O : Operations} {A A' A'' B B' B'' : FiniteNet} {D E : Defect A B} {D' E' : Defect A' B'}
  {D'' E'' : Defect A'' B''}
  {U₀ : (O.middle B).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity B)).sector.space}
  {U₀' : (O.middle B').space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity B')).sector.space}
  {U₀'' : (O.middle B'').space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity B'')).sector.space}
  {w₀ : (O.middle B'').space ≃ₗᵢ[ℂ] HilbertTensor (O.middle B).space (O.middle B').space}
  {U : (O.vacuum (Defect.identity B'')).sector.space ≃ₗᵢ[ℂ] HilbertTensor
    (O.vacuum (Defect.identity B)).sector.space (O.vacuum (Defect.identity B')).sector.space}
  (hgap : ∀ z, U (U₀'' z) = map
    (U₀.toContinuousLinearEquiv : _ →L[ℂ] (O.vacuum (Defect.identity B)).sector.space)
    (U₀'.toContinuousLinearEquiv : _ →L[ℂ] (O.vacuum (Defect.identity B')).sector.space) (w₀ z))

include hgap

/-- **The expanded right twist of a tensor product is the tensor product of the expanded twists**,
when the presentations and the first twists are and tensor products of bounded vectors are bounded
vectors. -/
theorem IsRightExpandedTwist.tensor {p : O.VacuumPresentation E (Defect.identity B)}
    {p' : O.VacuumPresentation E' (Defect.identity B')}
    {p'' : O.VacuumPresentation E'' (Defect.identity B'')}
    {u : (O.standard E).space ≃ₗᵢ[ℂ] (O.rightUnit E).sector.space}
    {u' : (O.standard E').space ≃ₗᵢ[ℂ] (O.rightUnit E').sector.space}
    {u'' : (O.standard E'').space ≃ₗᵢ[ℂ] (O.rightUnit E'').sector.space}
    {v : (O.standard (O.comp E (Defect.identity B))).space ≃ₗᵢ[ℂ] (O.rightUnit E).sector.space}
    {v' : (O.standard (O.comp E' (Defect.identity B'))).space ≃ₗᵢ[ℂ] (O.rightUnit E').sector.space}
    {v'' : (O.standard (O.comp E'' (Defect.identity B''))).space ≃ₗᵢ[ℂ]
      (O.rightUnit E'').sector.space}
    (h : IsRightExpandedTwist O U₀ p u v) (h' : IsRightExpandedTwist O U₀' p' u' v')
    (h'' : IsRightExpandedTwist O U₀'' p'' u'' v'')
    {V : (O.vacuum E'').sector.space ≃ₗᵢ[ℂ]
      HilbertTensor (O.vacuum E).sector.space (O.vacuum E').sector.space}
    {w₁ : (O.standard E'').space ≃ₗᵢ[ℂ] HilbertTensor (O.standard E).space (O.standard E').space}
    (hV : ∀ η, V (O.vacuumIso E'' η) = map
      ((O.vacuumIso E).toContinuousLinearEquiv : _ →L[ℂ] (O.vacuum E).sector.space)
      ((O.vacuumIso E').toContinuousLinearEquiv : _ →L[ℂ] (O.vacuum E').sector.space) (w₁ η))
    {Wc : (O.vacuum (O.comp E'' (Defect.identity B''))).sector.space ≃ₗᵢ[ℂ] HilbertTensor
      (O.vacuum (O.comp E (Defect.identity B))).sector.space
      (O.vacuum (O.comp E' (Defect.identity B'))).sector.space}
    {w₂ : (O.standard (O.comp E'' (Defect.identity B''))).space ≃ₗᵢ[ℂ] HilbertTensor
      (O.standard (O.comp E (Defect.identity B))).space
      (O.standard (O.comp E' (Defect.identity B'))).space}
    (hW : ∀ z, Wc (O.vacuumIso (O.comp E'' (Defect.identity B'')) z) = map
      ((O.vacuumIso (O.comp E (Defect.identity B))).toContinuousLinearEquiv :
        _ →L[ℂ] (O.vacuum (O.comp E (Defect.identity B))).sector.space)
      ((O.vacuumIso (O.comp E' (Defect.identity B'))).toContinuousLinearEquiv :
        _ →L[ℂ] (O.vacuum (O.comp E' (Defect.identity B'))).sector.space) (w₂ z))
    (hp : IsHorizontalInterchange p p' p'' w₀ V U Wc (ContinuousLinearMap.id ℂ _))
    (hbdd : ∀ (ξ₁ : (O.middle B).boundedVectors (O.vacuum E).sector.firstBimodule)
      (ξ₂ : (O.middle B').boundedVectors (O.vacuum E').sector.firstBimodule),
      ∃ ξ : (O.middle B'').boundedVectors (O.vacuum E'').sector.firstBimodule,
        ∀ z, V (ξ.1 z) = map ξ₁.1 ξ₂.1 (w₀ z))
    {Ub : (O.rightUnit E'').sector.space ≃ₗᵢ[ℂ]
      HilbertTensor (O.rightUnit E).sector.space (O.rightUnit E').sector.space}
    (hub : ∀ η, Ub (u'' η) = map
      (u.toContinuousLinearEquiv : _ →L[ℂ] (O.rightUnit E).sector.space)
      (u'.toContinuousLinearEquiv : _ →L[ℂ] (O.rightUnit E').sector.space) (w₁ η))
    (z : (O.standard (O.comp E'' (Defect.identity B''))).space) :
    Ub (v'' z) = map (v.toContinuousLinearEquiv : _ →L[ℂ] (O.rightUnit E).sector.space)
      (v'.toContinuousLinearEquiv : _ →L[ℂ] (O.rightUnit E').sector.space) (w₂ z) := by
  obtain ⟨Q, hQ, hv⟩ := h
  obtain ⟨Q', hQ', hv'⟩ := h'
  obtain ⟨Q'', hQ'', hv''⟩ := h''
  refine DFunLike.congr_fun (SectorObj.operator_ext w₂
    (S := Ub.toLinearIsometry.toContinuousLinearMap ∘L
      (v''.toContinuousLinearEquiv : _ →L[ℂ] (O.rightUnit E'').sector.space))
    (T := map (v.toContinuousLinearEquiv : _ →L[ℂ] (O.rightUnit E).sector.space)
      (v'.toContinuousLinearEquiv : _ →L[ℂ] (O.rightUnit E').sector.space) ∘L
        w₂.toLinearIsometry.toContinuousLinearMap) fun a b => ?_) z
  let z₀ := w₂.symm (tensorVector a b)
  let ηa := (O.vacuumIso E).symm (Q.symm (O.vacuumIso _ a))
  let ηb := (O.vacuumIso E').symm (Q'.symm (O.vacuumIso _ b))
  have ha : O.vacuumIso (O.comp E (Defect.identity B)) a = Q (O.vacuumIso E ηa) :=
    ((congrArg Q ((O.vacuumIso E).apply_symm_apply _)).trans (Q.apply_symm_apply _)).symm
  have hb : O.vacuumIso (O.comp E' (Defect.identity B')) b = Q' (O.vacuumIso E' ηb) :=
    ((congrArg Q' ((O.vacuumIso E').apply_symm_apply _)).trans (Q'.apply_symm_apply _)).symm
  let η := w₁.symm (tensorVector ηa ηb)
  have hz : O.vacuumIso (O.comp E'' (Defect.identity B'')) z₀ = Q'' (O.vacuumIso E'' η) := by
    refine Wc.injective ?_
    refine ((hW z₀).trans ?_).trans
      (secondUnit_tensor (R₁ := p.product) (R₂ := p'.product) (R := p''.product)
        (U := V) (V := U) (i₁ := p.iso) (i₂ := p'.iso) (i := p''.iso)
        (Θ := ContinuousLinearMap.id ℂ _) (W := Wc) hp hbdd hgap hQ hQ' hQ'' _).symm
    have hη := (hV η).trans (map_apply_of_eq (a := ηa) (b := ηb) (w₁.apply_symm_apply _))
    refine (map_apply_of_eq (a := a) (b := b) (w₂.apply_symm_apply _)).trans ?_
    refine Eq.trans ?_ (map_apply_of_eq hη).symm
    exact congrArg₂ tensorVector ha hb
  refine ((congrArg Ub (hv'' z₀ η hz)).trans (hub η)).trans ?_
  refine (map_apply_of_eq (a := ηa) (b := ηb) (w₁.apply_symm_apply _)).trans ?_
  refine Eq.trans ?_ (map_apply_of_eq (a := a) (b := b) (w₂.apply_symm_apply _)).symm
  exact congrArg₂ tensorVector (hv a ηa ha).symm (hv' b ηb hb).symm

/-- **The right pass of a tensor product is the tensor product of the passes**, when the twists are
and the fusions are compared by interchanges. -/
theorem IsRightPass.tensor {H : DefectSector D E} {H' : DefectSector D' E'}
    {H'' : DefectSector D'' E''}
    {u : (O.standard D).space ≃ₗᵢ[ℂ] (O.rightUnit D).sector.space}
    {u' : (O.standard D').space ≃ₗᵢ[ℂ] (O.rightUnit D').sector.space}
    {u'' : (O.standard D'').space ≃ₗᵢ[ℂ] (O.rightUnit D'').sector.space}
    {v : (O.standard (O.comp E (Defect.identity B))).space ≃ₗᵢ[ℂ] (O.rightUnit E).sector.space}
    {v' : (O.standard (O.comp E' (Defect.identity B'))).space ≃ₗᵢ[ℂ] (O.rightUnit E').sector.space}
    {v'' : (O.standard (O.comp E'' (Defect.identity B''))).space ≃ₗᵢ[ℂ]
      (O.rightUnit E'').sector.space}
    {P : (O.vertical (O.whiskerRight H (Defect.identity B)) (O.rightUnit E)).sector.space ≃ₗᵢ[ℂ]
      (O.vertical (O.rightUnit D) H).sector.space}
    {P' : (O.vertical (O.whiskerRight H' (Defect.identity B'))
        (O.rightUnit E')).sector.space ≃ₗᵢ[ℂ] (O.vertical (O.rightUnit D') H').sector.space}
    {P'' : (O.vertical (O.whiskerRight H'' (Defect.identity B''))
        (O.rightUnit E'')).sector.space ≃ₗᵢ[ℂ] (O.vertical (O.rightUnit D'') H'').sector.space}
    (h : IsRightPass O H U₀ u v P) (h' : IsRightPass O H' U₀' u' v' P')
    (h'' : IsRightPass O H'' U₀'' u'' v'' P'')
    (hu : ∀ y w, u (((O.standard D).right y).unop w) =
      ((O.rightUnit D).sector.toBimodule.right y).unop (u w))
    (hu' : ∀ y w, u' (((O.standard D').right y).unop w) =
      ((O.rightUnit D').sector.toBimodule.right y).unop (u' w))
    (hu'' : ∀ y w, u'' (((O.standard D'').right y).unop w) =
      ((O.rightUnit D'').sector.toBimodule.right y).unop (u'' w))
    {V : H''.sector.space ≃ₗᵢ[ℂ] HilbertTensor H.sector.space H'.sector.space}
    (hbdd₀ : ∀ (ξ₁ : (O.middle B).boundedVectors H.sector.firstBimodule)
      (ξ₂ : (O.middle B').boundedVectors H'.sector.firstBimodule),
      ∃ ξ : (O.middle B'').boundedVectors H''.sector.firstBimodule,
        ∀ z, V (ξ.1 z) = map ξ₁.1 ξ₂.1 (w₀ z))
    {G₀ G₀' : BicolouredNet A''.net B''.net}
    {L : ConformalNet.Sector G₀ G₀'}
    {Wq : L.space ≃ₗᵢ[ℂ] HilbertTensor (O.whiskerRight H (Defect.identity B)).sector.space
      (O.whiskerRight H' (Defect.identity B')).sector.space}
    {m : (O.whiskerRight H'' (Defect.identity B'')).sector.space →L[ℂ] L.space}
    (hm : IsHorizontalInterchange (O.rightFusion H (Defect.identity B))
      (O.rightFusion H' (Defect.identity B')) (O.rightFusion H'' (Defect.identity B'')) w₀ V U Wq m)
    {w₁ : (O.standard D'').space ≃ₗᵢ[ℂ] HilbertTensor (O.standard D).space (O.standard D').space}
    {Ua : (O.rightUnit D'').sector.space ≃ₗᵢ[ℂ]
      HilbertTensor (O.rightUnit D).sector.space (O.rightUnit D').sector.space}
    (hua : ∀ z, Ua (u'' z) = map
      (u.toContinuousLinearEquiv : _ →L[ℂ] (O.rightUnit D).sector.space)
      (u'.toContinuousLinearEquiv : _ →L[ℂ] (O.rightUnit D').sector.space) (w₁ z))
    {w₂ : (O.standard (O.comp E'' (Defect.identity B''))).space ≃ₗᵢ[ℂ] HilbertTensor
      (O.standard (O.comp E (Defect.identity B))).space
      (O.standard (O.comp E' (Defect.identity B'))).space}
    {Ub : (O.rightUnit E'').sector.space ≃ₗᵢ[ℂ]
      HilbertTensor (O.rightUnit E).sector.space (O.rightUnit E').sector.space}
    (hub : ∀ z, Ub (v'' z) = map
      (v.toContinuousLinearEquiv : _ →L[ℂ] (O.rightUnit E).sector.space)
      (v'.toContinuousLinearEquiv : _ →L[ℂ] (O.rightUnit E').sector.space) (w₂ z))
    {Um : (O.whiskerRight H'' (Defect.identity B'')).sector.space ≃ₗᵢ[ℂ] HilbertTensor
      (O.whiskerRight H (Defect.identity B)).sector.space
      (O.whiskerRight H' (Defect.identity B')).sector.space}
    (hUm : ∀ x, Um x = Wq (m x))
    (hbdd : ∀ (ξ₁ : (O.standard (O.comp E (Defect.identity B))).boundedVectors
        (O.whiskerRight H (Defect.identity B)).sector.toBimodule)
      (ξ₂ : (O.standard (O.comp E' (Defect.identity B'))).boundedVectors
        (O.whiskerRight H' (Defect.identity B')).sector.toBimodule),
      ∃ ξ : (O.standard (O.comp E'' (Defect.identity B''))).boundedVectors
          (O.whiskerRight H'' (Defect.identity B'')).sector.toBimodule,
        ∀ z, Um (ξ.1 z) = map ξ₁.1 ξ₂.1 (w₂ z))
    {L₁ : Type} [NormedAddCommGroup L₁] [InnerProductSpace ℂ L₁]
    {U₁ : L₁ ≃ₗᵢ[ℂ] HilbertTensor (O.vertical (O.rightUnit D) H).sector.space
      (O.vertical (O.rightUnit D') H').sector.space}
    {T₁ : (O.vertical (O.rightUnit D'') H'').sector.space →L[ℂ] L₁}
    (hT₁ : ∀ (ξ₁ : (O.standard D).boundedVectors (O.rightUnit D).sector.toBimodule)
        (ξ₂ : (O.standard D').boundedVectors (O.rightUnit D').sector.toBimodule)
        (ξ : (O.standard D'').boundedVectors (O.rightUnit D'').sector.toBimodule) η₁ η₂,
      (∀ v, Ua (ξ.1 v) = map ξ₁.1 ξ₂.1 (w₁ v)) →
        U₁ (T₁ ((O.verticalFusion (O.rightUnit D'') H'').iso
          ((O.verticalFusion (O.rightUnit D'') H'').product.tmul ξ
            (V.symm (tensorVector η₁ η₂))))) =
          tensorVector ((O.verticalFusion (O.rightUnit D) H).iso
              ((O.verticalFusion (O.rightUnit D) H).product.tmul ξ₁ η₁))
            ((O.verticalFusion (O.rightUnit D') H').iso
              ((O.verticalFusion (O.rightUnit D') H').product.tmul ξ₂ η₂)))
    {L₂ : Type} [NormedAddCommGroup L₂] [InnerProductSpace ℂ L₂]
    {U₂ : L₂ ≃ₗᵢ[ℂ] HilbertTensor
      (O.vertical (O.whiskerRight H (Defect.identity B)) (O.rightUnit E)).sector.space
      (O.vertical (O.whiskerRight H' (Defect.identity B')) (O.rightUnit E')).sector.space}
    {T₂ : (O.vertical (O.whiskerRight H'' (Defect.identity B''))
      (O.rightUnit E'')).sector.space →L[ℂ] L₂}
    (hT₂ : ∀ (ξ₁ : (O.standard (O.comp E (Defect.identity B))).boundedVectors
        (O.whiskerRight H (Defect.identity B)).sector.toBimodule)
      (ξ₂ : (O.standard (O.comp E' (Defect.identity B'))).boundedVectors
        (O.whiskerRight H' (Defect.identity B')).sector.toBimodule)
      (ξ : (O.standard (O.comp E'' (Defect.identity B''))).boundedVectors
        (O.whiskerRight H'' (Defect.identity B'')).sector.toBimodule) η₁ η₂,
      (∀ v, Um (ξ.1 v) = map ξ₁.1 ξ₂.1 (w₂ v)) →
        U₂ (T₂ ((O.verticalFusion (O.whiskerRight H'' (Defect.identity B'')) (O.rightUnit E'')).iso
          ((O.verticalFusion (O.whiskerRight H'' (Defect.identity B''))
            (O.rightUnit E'')).product.tmul ξ (Ub.symm (tensorVector η₁ η₂))))) =
          tensorVector
            ((O.verticalFusion (O.whiskerRight H (Defect.identity B)) (O.rightUnit E)).iso
              ((O.verticalFusion (O.whiskerRight H (Defect.identity B))
                (O.rightUnit E)).product.tmul ξ₁ η₁))
            ((O.verticalFusion (O.whiskerRight H' (Defect.identity B')) (O.rightUnit E')).iso
              ((O.verticalFusion (O.whiskerRight H' (Defect.identity B'))
                (O.rightUnit E')).product.tmul ξ₂ η₂)))
    (z : (O.vertical (O.whiskerRight H'' (Defect.identity B'')) (O.rightUnit E'')).sector.space) :
    U₁ (T₁ (P'' z)) = map
      (P.toContinuousLinearEquiv : _ →L[ℂ] (O.vertical (O.rightUnit D) H).sector.space)
      (P'.toContinuousLinearEquiv : _ →L[ℂ] (O.vertical (O.rightUnit D') H').sector.space)
      (U₂ (T₂ z)) := by
  obtain ⟨Q, Υ₁, Υ₂, hQ, hΥ₁, hΥ₂, e⟩ := h
  obtain ⟨Q', Υ₁', Υ₂', hQ', hΥ₁', hΥ₂', e'⟩ := h'
  obtain ⟨Q'', Υ₁'', Υ₂'', hQ'', hΥ₁'', hΥ₂'', e''⟩ := h''
  obtain ⟨q, rfl⟩ := Υ₂''.surjective z
  obtain ⟨η, rfl⟩ := Q''.surjective q
  have h₀ := secondUnit_tensor
    (R₁ := (O.rightFusion H (Defect.identity B)).product)
    (R₂ := (O.rightFusion H' (Defect.identity B')).product)
    (R := (O.rightFusion H'' (Defect.identity B'')).product)
    (i₁ := (O.rightFusion H (Defect.identity B)).iso)
    (i₂ := (O.rightFusion H' (Defect.identity B')).iso)
    (i := (O.rightFusion H'' (Defect.identity B'')).iso) (U := V) (V := U) (W := Wq) (Θ := m)
    hm hbdd₀ hgap hQ hQ' hQ'' η
  have h₁ := firstUnit_tensor
    (R₁ := (O.verticalFusion (O.rightUnit D) H).product)
    (R₂ := (O.verticalFusion (O.rightUnit D') H').product)
    (R := (O.verticalFusion (O.rightUnit D'') H'').product)
    (i₁ := (O.verticalFusion (O.rightUnit D) H).iso)
    (i₂ := (O.verticalFusion (O.rightUnit D') H').iso)
    (i := (O.verticalFusion (O.rightUnit D'') H'').iso) (U := Ua) (V := V) (W := U₁) (Θ := T₁)
    hT₁ hu hu' hu'' hua hΥ₁ hΥ₁' hΥ₁'' η
  have h₂ := secondUnit_tensor
    (R₁ := (O.verticalFusion (O.whiskerRight H (Defect.identity B)) (O.rightUnit E)).product)
    (R₂ := (O.verticalFusion (O.whiskerRight H' (Defect.identity B')) (O.rightUnit E')).product)
    (R := (O.verticalFusion (O.whiskerRight H'' (Defect.identity B'')) (O.rightUnit E'')).product)
    (i₁ := (O.verticalFusion (O.whiskerRight H (Defect.identity B)) (O.rightUnit E)).iso)
    (i₂ := (O.verticalFusion (O.whiskerRight H' (Defect.identity B')) (O.rightUnit E')).iso)
    (i := (O.verticalFusion (O.whiskerRight H'' (Defect.identity B'')) (O.rightUnit E'')).iso)
    (U := Um) (V := Ub) (W := U₂) (Θ := T₂)
    hT₂ hbdd hub hΥ₂ hΥ₂' hΥ₂'' (Q'' η)
  rw [h₂]
  exact ((congrArg (fun t => U₁ (T₁ t)) (e'' η)).trans h₁).trans
    (map_three_unitaries e e' ((hUm _).trans h₀))

end FieldTheoryResults.ConformalNets

end
