/-
Two intertwiners of sectors have exactly one fusion.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalFunctoriality
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.FusedOperator
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VerticalExistence
import Canon.FieldTheoryResults.ConformalNets.Fused

/-!
# The fusion of two intertwiners

Fusion of sectors is a functor, vertically and horizontally: intertwiners `f` and `g` have exactly
one fusion, the intertwiner that takes `ξ ⊠ η` to `f ξ ⊠ g η`.

## Main results

* `FieldTheoryResults.ConformalNets.VerticalFusion.isFused_iff`,
  `FieldTheoryResults.ConformalNets.HorizontalFusion.isFused_iff`: the formula on elementary vectors.
* `FieldTheoryResults.ConformalNets.VerticalFusion.existsUnique_isFused`,
  `FieldTheoryResults.ConformalNets.HorizontalFusion.existsUnique_isFused`: there is exactly one.
-/

open ConformalNet VonNeumannAlgebra

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {A B C : Net}

/-- A map of sectors is determined by the linear map. -/
private theorem sectorHom_ext {D E : BicolouredNet A B} {H K : Sector D E} {f g : Sector.Hom H K}
    (h : f.toCLM = g.toCLM) : f = g := by
  cases f
  cases g
  cases h
  rfl

section Vertical

variable {D E F : BicolouredNet A B} {S : StandardForm (E.alg BiInterval.standard).alg}
  {H H' : Sector D E} {K K' : Sector E F} {L L' : Sector D F}

/-- **An intertwiner is the vertical fusion of `f` and `g` exactly when it takes `ξ ⊠ η` to
`f ξ ⊠ g η`**, for all bounded vectors `ξ` and all `η`. -/
theorem VerticalFusion.isFused_iff (c : VerticalFusion S H K L) (c' : VerticalFusion S H' K' L')
    (f : Sector.Hom H H') (g : Sector.Hom K K') (h : Sector.Hom L L') :
    c.IsFused c' f g h ↔ ∀ (ξ : S.boundedVectors H.toBimodule) (ξ' : S.boundedVectors H'.toBimodule)
      (η : K.space), (∀ v, ξ'.1 v = f.toCLM (ξ.1 v)) →
        h.toCLM (c.iso (c.product.tmul ξ η)) = c'.iso (c'.product.tmul ξ' (g.toCLM η)) := by
  refine ⟨fun e ξ ξ' η hξ => ?_, fun e => isFusedOperator_of_linear (fun _ => f.comm_lower _ _ _)
    (fun _ => g.comm_upper _ _ _) fun ξ ξ' η hξ => ?_⟩
  · exact (c'.iso.apply_symm_apply _).symm.trans (congrArg c'.iso (e.map_tmul ξ ξ' η hξ))
  · exact (congrArg c'.iso.symm (e ξ ξ' η hξ)).trans (c'.iso.symm_apply_apply _)

/-- **Two intertwiners of sectors have exactly one vertical fusion.** -/
theorem VerticalFusion.existsUnique_isFused (hA : A.IsConformal) (hB : B.IsConformal)
    (hD : D.IsDefect) (hF : F.IsDefect) (c : VerticalFusion S H K L)
    (c' : VerticalFusion S H' K' L') (f : Sector.Hom H H') (g : Sector.Hom K K') :
    ∃! h : Sector.Hom L L', c.IsFused c' f g h := by
  obtain ⟨T, hT⟩ := exists_isFusedOperator c.product c'.product (NormalStarAlgHom.id _)
    (NormalStarAlgHom.id _) Function.bijective_id (isCanonicalUnitary_id S)
    (f := f.toCLM) (g := g.toCLM) (fun _ => f.comm_lower _ _ _) fun _ => g.comm_upper _ _ _
  let T' : L.space →L[ℂ] L'.space :=
    (c'.iso.toContinuousLinearEquiv : c'.product.toBimodule.space →L[ℂ] L'.space) ∘L T ∘L
      (c.iso.symm.toContinuousLinearEquiv : L.space →L[ℂ] c.product.toBimodule.space)
  have hT' : ∀ v, T' (c.iso v) = c'.iso (T v) := fun v =>
    congrArg (fun w => c'.iso (T w)) (c.iso.symm_apply_apply v)
  obtain ⟨h, hh⟩ := Sector.exists_hom hA hB hD hF (H := L) (K := L') ⟨T', fun x =>
    ContinuousLinearMap.ext fun w => by
      obtain ⟨v, rfl⟩ := c.iso.surjective w
      exact (congrArg T' (c.isBimoduleUnitary.1 x v).symm).trans ((hT' _).trans
        ((congrArg c'.iso (DFunLike.congr_fun (hT.comp_left (f.comm_upper _ _ x)) v)).trans
          ((c'.isBimoduleUnitary.1 x _).trans (congrArg _ (hT' v).symm)))), fun y =>
    ContinuousLinearMap.ext fun w => by
      obtain ⟨v, rfl⟩ := c.iso.surjective w
      exact (congrArg T' (c.isBimoduleUnitary.2 y v).symm).trans ((hT' _).trans
        ((congrArg c'.iso (DFunLike.congr_fun (hT.comp_right (g.comm_lower _ _ _)) v)).trans
          ((c'.isBimoduleUnitary.2 y _).trans (congrArg _ (hT' v).symm))))⟩
  refine ⟨h, (c.isFused_iff c' f g h).2 fun ξ ξ' η hξ => ?_, fun h' e => sectorHom_ext ?_⟩
  · exact (DFunLike.congr_fun hh _).trans ((hT' _).trans (congrArg _ (hT.map_tmul ξ ξ' η hξ)))
  · refine ContinuousLinearMap.ext fun w => ?_
    obtain ⟨v, rfl⟩ := c.iso.surjective w
    refine (c'.iso.symm.injective ?_).trans (DFunLike.congr_fun hh _).symm
    exact (DFunLike.congr_fun (IsFusedOperator.unique e hT) v).trans
      ((c'.iso.symm_apply_apply _).symm.trans (congrArg _ (hT' v).symm))

end Vertical

section Horizontal

variable {D₁ E₁ : BicolouredNet A B} {D₂ E₂ : BicolouredNet B C} {F₁ F₂ : BicolouredNet A C}
  {S : StandardForm (B.alg gluingInterval).alg} {φ : BicolouredNet.Fusion D₁ D₂ F₁}
  {ψ : BicolouredNet.Fusion E₁ E₂ F₂} {H H' : Sector D₁ E₁} {K K' : Sector D₂ E₂}
  {L L' : Sector F₁ F₂}

/-- **An intertwiner is the horizontal fusion of `f` and `g` exactly when it takes `ξ ⊠ η` to
`f ξ ⊠ g η`**, for all bounded vectors `ξ` and all `η`. -/
theorem HorizontalFusion.isFused_iff (c : HorizontalFusion S φ ψ H K L)
    (c' : HorizontalFusion S φ ψ H' K' L') (f : Sector.Hom H H') (g : Sector.Hom K K')
    (h : Sector.Hom L L') :
    c.IsFused c' f g h ↔ ∀ (ξ : S.boundedVectors H.firstBimodule)
      (ξ' : S.boundedVectors H'.firstBimodule) (η : K.space), (∀ v, ξ'.1 v = f.toCLM (ξ.1 v)) →
        h.toCLM (c.iso (c.product.tmul ξ η)) = c'.iso (c'.product.tmul ξ' (g.toCLM η)) := by
  refine ⟨fun e ξ ξ' η hξ => ?_, fun e => isFusedOperator_of_linear (fun _ => f.comm_black _ _ _)
    (fun _ => g.comm_white _ _ _) fun ξ ξ' η hξ => ?_⟩
  · exact (c'.iso.apply_symm_apply _).symm.trans (congrArg c'.iso (e.map_tmul ξ ξ' η hξ))
  · exact (congrArg c'.iso.symm (e ξ ξ' η hξ)).trans (c'.iso.symm_apply_apply _)

/-- **Two intertwiners of sectors have exactly one horizontal fusion.** -/
theorem HorizontalFusion.existsUnique_isFused (hA : A.IsConformal) (hC : C.IsConformal)
    (hF₁ : F₁.IsDefect) (hF₂ : F₂.IsDefect) (c : HorizontalFusion S φ ψ H K L)
    (c' : HorizontalFusion S φ ψ H' K' L') (f : Sector.Hom H H') (g : Sector.Hom K K') :
    ∃! h : Sector.Hom L L', c.IsFused c' f g h := by
  obtain ⟨T, hT⟩ := exists_isFusedOperator c.product c'.product (NormalStarAlgHom.id _)
    (NormalStarAlgHom.id _) Function.bijective_id (isCanonicalUnitary_id S)
    (f := f.toCLM) (g := g.toCLM) (fun _ => f.comm_black _ _ _) fun _ => g.comm_white _ _ _
  obtain ⟨h₁, h₂, h₃, h₄⟩ := c.isHorizontalFusionUnitary.halves
  obtain ⟨h₁', h₂', h₃', h₄'⟩ := c'.isHorizontalFusionUnitary.halves
  obtain ⟨h, hh⟩ := exists_horizontalHom hA hC hF₁ hF₂ φ ψ f g ⟨S, c.product⟩ c'.product
    (T := T) (fun ξ ξ' η hξ => hT.map_tmul ξ ξ' η (DFunLike.congr_fun hξ)) c.iso c'.iso h₁ h₂ h₃ h₄
    h₁' h₂' h₃' h₄'
  refine ⟨h, (c.isFused_iff c' f g h).2 fun ξ ξ' η hξ => ?_, fun h' e => sectorHom_ext ?_⟩
  · exact (hh _).trans (congrArg _ (hT.map_tmul ξ ξ' η hξ))
  · refine ContinuousLinearMap.ext fun w => ?_
    obtain ⟨v, rfl⟩ := c.iso.surjective w
    refine (c'.iso.symm.injective ?_).trans (hh v).symm
    exact (DFunLike.congr_fun (IsFusedOperator.unique e hT) v).trans
      (c'.iso.symm_apply_apply _).symm

end Horizontal

end FieldTheoryResults.ConformalNets
