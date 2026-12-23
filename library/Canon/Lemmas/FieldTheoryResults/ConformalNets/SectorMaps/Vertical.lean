/-
Vertical composition of sectors on morphisms.
-/
import Canon.FieldTheoryResults.ConformalNets.Operations
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.FusedOperator
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.Halves

/-!
# Vertical composition on morphisms

For chosen vertical fusions two morphisms of sectors that agree on the middle defect induce exactly
one morphism of the fusions, by the canonical unitary of the middle standard forms; the induced
morphisms compose, and identities induce identities.

## Main results

* `FieldTheoryResults.ConformalNets.IsConnesFusionMap.unique`,
  `FieldTheoryResults.ConformalNets.IsConnesFusionMap.comp`: uniqueness and composites.
* `FieldTheoryResults.ConformalNets.Operations.exists_verticalHom`: the morphism.
* `FieldTheoryResults.ConformalNets.Operations.verticalHom_unique`,
  `FieldTheoryResults.ConformalNets.Operations.isVerticalValue_id`,
  `FieldTheoryResults.ConformalNets.Operations.isVerticalValue_comp`: it is unique and functorial.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

section FusionMaps

variable {M M' M'' N N' N'' P P' P'' : VonNeumannAlgCat.{0}} {S : StandardForm N.alg}
  {S' : StandardForm N'.alg} {S'' : StandardForm N''.alg} {X : Bimodule M.alg N.alg}
  {Y : Bimodule N.alg P.alg} {X' : Bimodule M'.alg N'.alg} {Y' : Bimodule N'.alg P'.alg}
  {X'' : Bimodule M''.alg N''.alg} {Y'' : Bimodule N''.alg P''.alg}
  {R : RelativeTensorProduct S X Y} {R' : RelativeTensorProduct S' X' Y'}
  {R'' : RelativeTensorProduct S'' X'' Y''}
  {L L' L'' : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  [NormedAddCommGroup L'] [InnerProductSpace ℂ L'] [NormedAddCommGroup L'']
  [InnerProductSpace ℂ L''] {U : R.toBimodule.space ≃ₗᵢ[ℂ] L}
  {U' : R'.toBimodule.space ≃ₗᵢ[ℂ] L'} {U'' : R''.toBimodule.space ≃ₗᵢ[ℂ] L''}
  {σ : NormalStarAlgHom N.alg N'.alg} {f : X.space →L[ℂ] X'.space} {g : Y.space →L[ℂ] Y'.space}

/-- A map of Connes fusions is unique. -/
theorem IsConnesFusionMap.unique {T T' : L →L[ℂ] L'}
    (h : IsConnesFusionMap σ R U R' U' f g T) (h' : IsConnesFusionMap σ R U R' U' f g T') :
    T = T' := by
  obtain ⟨W, hT⟩ := h
  obtain ⟨W', hT'⟩ := h'
  obtain rfl := hT.isCanonicalUnitary.unique hT.bijective hT'.isCanonicalUnitary
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨w, rfl⟩ := U.surjective v
  exact U'.symm.injective (DFunLike.congr_fun (hT.unique hT') w)

/-- Maps of Connes fusions compose. -/
theorem IsConnesFusionMap.comp {σ' : NormalStarAlgHom N'.alg N''.alg}
    {f' : X'.space →L[ℂ] X''.space} {g' : Y'.space →L[ℂ] Y''.space} {T : L →L[ℂ] L'}
    {T' : L' →L[ℂ] L''} (h : IsConnesFusionMap σ R U R' U' f g T)
    (h' : IsConnesFusionMap σ' R' U' R'' U'' f' g' T') :
    IsConnesFusionMap (σ'.comp σ) R U R'' U'' (f' ∘L f) (g' ∘L g) (T' ∘L T) := by
  obtain ⟨W, hT⟩ := h
  obtain ⟨W', hT'⟩ := h'
  refine ⟨W.trans W', ?_⟩
  convert hT.comp hT' using 1
  refine ContinuousLinearMap.ext fun v => ?_
  show U''.symm (T' (T (U v))) = U''.symm (T' (U' (U'.symm (T (U v)))))
  rw [U'.apply_symm_apply]

/-- The identity is a map of Connes fusions. -/
theorem isConnesFusionMap_id (R : RelativeTensorProduct S X Y)
    (U : R.toBimodule.space ≃ₗᵢ[ℂ] L) :
    IsConnesFusionMap (NormalStarAlgHom.id N.alg) R U R U (ContinuousLinearMap.id ℂ _)
      (ContinuousLinearMap.id ℂ _) (ContinuousLinearMap.id ℂ L) := by
  refine ⟨LinearIsometryEquiv.refl ℂ _, ?_⟩
  convert isFusedOperator_id R using 1
  exact ContinuousLinearMap.ext U.symm_apply_apply

end FusionMaps

namespace Operations

variable (O : Operations) {A B A' B' A'' B'' : FiniteNet} {D E F : Defect A B}
  {D' E' F' : Defect A' B'} {D'' E'' F'' : Defect A'' B''} {H : DefectSector D E}
  {K : DefectSector E F} {H' : DefectSector D' E'} {K' : DefectSector E' F'}
  {H'' : DefectSector D'' E''} {K'' : DefectSector E'' F''}

/-- A map between two vertical composites is the one induced by `f` and `g`, over the isomorphism
of the middle defects of `g`. -/
abbrev IsVerticalValue (f : SectorHom ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩)
    (g : SectorHom ⟨A, B, E, F, K⟩ ⟨A', B', E', F', K'⟩)
    (T : (O.vertical H K).sector.space →L[ℂ] (O.vertical H' K').sector.space) : Prop :=
  IsConnesFusionMap (M := D.net.alg BiInterval.standard) (M' := D'.net.alg BiInterval.standard)
    (P := F.net.alg BiInterval.standard) (P' := F'.net.alg BiInterval.standard)
    (g.upper.hom BiInterval.standard) (O.verticalFusion H K).product (O.verticalFusion H K).iso
    (O.verticalFusion H' K').product (O.verticalFusion H' K').iso f.toCLM g.toCLM T

/-- **Two morphisms that agree on the middle defect induce one of the vertical composites.** -/
theorem exists_verticalHom (f : SectorHom ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩)
    (g : SectorHom ⟨A, B, E, F, K⟩ ⟨A', B', E', F', K'⟩) (hs : f.src = g.src) (ht : f.tgt = g.tgt)
    (hm : ∀ I x, f.lower.hom I x = g.upper.hom I x) :
    ∃ k : SectorHom ⟨A, B, D, F, O.vertical H K⟩ ⟨A', B', D', F', O.vertical H' K'⟩,
      k.src = f.src ∧ k.tgt = f.tgt ∧ (∀ I x, k.upper.hom I x = f.upper.hom I x) ∧
        (∀ I x, k.lower.hom I x = g.lower.hom I x) ∧ O.IsVerticalValue f g k.toCLM := by
  let σ := g.upper.hom BiInterval.standard
  have hσ : Function.Bijective σ.toStarAlgHom := g.upper.bijective _
  have hf : ∀ n, f.toCLM ∘L (H.sector.toBimodule.right n).unop =
      (H'.sector.toBimodule.right (σ n)).unop ∘L f.toCLM := fun n =>
    (f.comm_right n).trans <| congrArg
      (fun y => (H'.sector.toBimodule.right y).unop ∘L f.toCLM) (hm _ n)
  have hg : ∀ n, g.toCLM ∘L K.sector.toBimodule.left n =
      K'.sector.toBimodule.left (σ n) ∘L g.toCLM := g.comm_left
  obtain ⟨W, hW⟩ := exists_isCanonicalUnitary (O.standard E) (O.standard E') σ hσ
  let c := O.verticalFusion H K
  let c' := O.verticalFusion H' K'
  obtain ⟨T₀, hT₀⟩ := exists_isFusedOperator (W := W) c.product c'.product
    (f.upper.hom BiInterval.standard) (g.lower.hom BiInterval.standard) hσ hW hf hg
  let T : (O.vertical H K).sector.space →L[ℂ] (O.vertical H' K').sector.space :=
    (c'.iso.toContinuousLinearEquiv : c'.product.toBimodule.space →L[ℂ] _) ∘L T₀ ∘L
      (c.iso.symm.toContinuousLinearEquiv : _ →L[ℂ] c.product.toBimodule.space)
  have hT : ∀ v, T (c.iso v) = c'.iso (T₀ v) := fun v =>
    congrArg (fun w => c'.iso (T₀ w)) (c.iso.symm_apply_apply v)
  obtain ⟨hcl, hcr⟩ := c.isBimoduleUnitary
  obtain ⟨hcl', hcr'⟩ := c'.isBimoduleUnitary
  obtain ⟨k, h₁, h₂, h₃, h₄, hk⟩ := exists_sectorHom_of_bimodule
    (H := ⟨A, B, D, F, O.vertical H K⟩) (K := ⟨A', B', D', F', O.vertical H' K'⟩)
    (α := f.src) (β := f.tgt) f.upper
    ⟨g.lower.hom, g.lower.bijective, g.lower.natural,
      fun q x => (g.lower.natural_white q x).trans (by rw [hs]),
      fun q x => (g.lower.natural_black q x).trans (by rw [ht])⟩ T
    (fun x => ContinuousLinearMap.ext fun w => by
      obtain ⟨v, rfl⟩ := c.iso.surjective w
      exact (congrArg T (hcl x v).symm).trans <| (hT _).trans <| (congrArg c'.iso
        (DFunLike.congr_fun (hT₀.comp_left (f.comm_left x)) v)).trans <|
          (hcl' _ _).trans (congrArg _ (hT v).symm))
    (fun y => ContinuousLinearMap.ext fun w => by
      obtain ⟨v, rfl⟩ := c.iso.surjective w
      exact (congrArg T (hcr y v).symm).trans <| (hT _).trans <| (congrArg c'.iso
        (DFunLike.congr_fun (hT₀.comp_right (g.comm_right y)) v)).trans <|
          (hcr' _ _).trans (congrArg _ (hT v).symm))
  refine ⟨k, h₁, h₂, h₃, h₄, W, hσ, hW, hf, hg, fun ξ ξ' η e => ?_⟩
  show c'.iso.symm (k.toCLM (c.iso (c.product.tmul ξ η))) = _
  rw [hk]
  exact (congrArg c'.iso.symm (hT _)).trans
    ((c'.iso.symm_apply_apply _).trans (hT₀.map_tmul ξ ξ' η e))

/-- The morphism of vertical composites is the only one. -/
theorem verticalHom_unique {f : SectorHom ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩}
    {g : SectorHom ⟨A, B, E, F, K⟩ ⟨A', B', E', F', K'⟩}
    {k k' : SectorHom ⟨A, B, D, F, O.vertical H K⟩ ⟨A', B', D', F', O.vertical H' K'⟩}
    (hs : k.src = k'.src) (ht : k.tgt = k'.tgt)
    (hu : ∀ I x, k.upper.hom I x = k'.upper.hom I x)
    (hl : ∀ I x, k.lower.hom I x = k'.lower.hom I x)
    (h : O.IsVerticalValue f g k.toCLM) (h' : O.IsVerticalValue f g k'.toCLM) : k = k' :=
  SectorHom.ext hs ht hu hl (h.unique h')

/-- Identities induce the identity. -/
theorem isVerticalValue_id :
    O.IsVerticalValue (SectorHom.id ⟨A, B, D, E, H⟩) (SectorHom.id ⟨A, B, E, F, K⟩)
      (ContinuousLinearMap.id ℂ (O.vertical H K).sector.space) :=
  isConnesFusionMap_id _ _

/-- Composites induce composites. -/
theorem isVerticalValue_comp {f : SectorHom ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩}
    {g : SectorHom ⟨A, B, E, F, K⟩ ⟨A', B', E', F', K'⟩}
    {f' : SectorHom ⟨A', B', D', E', H'⟩ ⟨A'', B'', D'', E'', H''⟩}
    {g' : SectorHom ⟨A', B', E', F', K'⟩ ⟨A'', B'', E'', F'', K''⟩}
    {T : (O.vertical H K).sector.space →L[ℂ] (O.vertical H' K').sector.space}
    {T' : (O.vertical H' K').sector.space →L[ℂ] (O.vertical H'' K'').sector.space}
    (h : O.IsVerticalValue f g T)
    (h' : O.IsVerticalValue f' g' T') :
    O.IsVerticalValue (f.comp f') (g.comp g') (T' ∘L T) :=
  h.comp h'

end Operations

end FieldTheoryResults.ConformalNets

end
