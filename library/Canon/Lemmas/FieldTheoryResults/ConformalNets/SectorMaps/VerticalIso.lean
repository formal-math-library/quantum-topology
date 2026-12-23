/-
Vertical composites of unitary isomorphisms.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.VerticalCoherence
import Canon.Lemmas.VonNeumann.ConnesFusion.Equivariant

/-!
# Vertical composites of unitary isomorphisms

Two isomorphisms of sectors over the identities that are given by unitaries induce an isomorphism
of their vertical composites over the identities, given by a unitary as well.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.exists_verticalIso`: the isomorphism.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.StandardForm ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

namespace Operations

variable {op : Operations} {A B : FiniteNet} {D E F : Defect A B} {H H' : DefectSector D E}
  {K K' : DefectSector E F}

/-- **The vertical composite of two unitary isomorphisms is one.** -/
theorem exists_verticalIso (f : (⟨A, B, D, E, H⟩ : SectorObj) ≅ ⟨A, B, D, E, H'⟩)
    (g : (⟨A, B, E, F, K⟩ : SectorObj) ≅ ⟨A, B, E, F, K'⟩)
    (hf₁ : SectorObj.upperFunctor.map f.hom = 𝟙 (⟨A, B, D⟩ : DefectObj))
    (hf₂ : SectorObj.lowerFunctor.map f.hom = 𝟙 (⟨A, B, E⟩ : DefectObj))
    (hg₁ : SectorObj.upperFunctor.map g.hom = 𝟙 (⟨A, B, E⟩ : DefectObj))
    (hg₂ : SectorObj.lowerFunctor.map g.hom = 𝟙 (⟨A, B, F⟩ : DefectObj))
    (V : H.sector.space ≃ₗᵢ[ℂ] H'.sector.space) (hV : ∀ v, SectorHom.toCLM f.hom v = V v)
    (W : K.sector.space ≃ₗᵢ[ℂ] K'.sector.space) (hW : ∀ v, SectorHom.toCLM g.hom v = W v) :
    ∃ k : (⟨A, B, D, F, op.vertical H K⟩ : SectorObj) ≅ ⟨A, B, D, F, op.vertical H' K'⟩,
      SectorObj.upperFunctor.map k.hom = 𝟙 (⟨A, B, D⟩ : DefectObj) ∧
      SectorObj.lowerFunctor.map k.hom = 𝟙 (⟨A, B, F⟩ : DefectObj) ∧
      op.IsVerticalValue f.hom g.hom (SectorHom.toCLM k.hom) ∧
      ∃ U : (op.vertical H K).sector.space ≃ₗᵢ[ℂ] (op.vertical H' K').sector.space,
        ∀ v, SectorHom.toCLM k.hom v = U v := by
  have hm : ∀ I x, (SectorHom.lower f.hom).hom I x = (SectorHom.upper g.hom).hom I x := fun I x =>
    (congrArg (fun q : DefectHom _ _ => q.iso.hom I x) hf₂ :).trans
      (congrArg (fun q : DefectHom _ _ => q.iso.hom I x) hg₁ :).symm
  obtain ⟨l, l₁, l₂, l₃, l₄, hl⟩ := op.exists_verticalHom f.hom g.hom
    ((congrArg DefectHom.src hf₁ :).trans (congrArg DefectHom.src hg₁ :).symm)
    ((congrArg DefectHom.tgt hf₁ :).trans (congrArg DefectHom.tgt hg₁ :).symm) hm
  have hu : SectorObj.upperFunctor.map (l : (⟨A, B, D, F, op.vertical H K⟩ : SectorObj) ⟶ _) =
      𝟙 (⟨A, B, D⟩ : DefectObj) :=
    (DefectHom.ext l₁ l₂ l₃).trans hf₁
  have hd : SectorObj.lowerFunctor.map (l : (⟨A, B, D, F, op.vertical H K⟩ : SectorObj) ⟶ _) =
      𝟙 (⟨A, B, F⟩ : DefectObj) :=
    DefectHom.ext (l₁.trans (congrArg DefectHom.src hf₁ :))
      (l₂.trans (congrArg DefectHom.tgt hf₁ :))
      fun I x => (l₄ I x).trans (congrArg (fun q : DefectHom _ _ => q.iso.hom I x) hg₂ :)
  let c := op.verticalFusion H K
  let c' := op.verticalFusion H' K'
  have hVr : ∀ y, (V : H.sector.space →L[ℂ] H'.sector.space) ∘L
        (H.sector.toBimodule.right y).unop =
      (H'.sector.toBimodule.right y).unop ∘L (V : H.sector.space →L[ℂ] H'.sector.space) :=
    fun y => ContinuousLinearMap.ext fun v => (hV _).symm.trans <|
      (DFunLike.congr_fun (SectorHom.comm_right f.hom y) v).trans <| congr_arg₂
        (fun z w => (H'.sector.toBimodule.right z).unop w)
        (congrArg (fun q : DefectHom _ _ => q.iso.hom BiInterval.standard y) hf₂ :) (hV v)
  obtain ⟨e, he⟩ := RelativeTensorProduct.exists_unitary_of_equivariant c.product c'.product V hVr W
    fun n v => (hW _).symm.trans <| (DFunLike.congr_fun (SectorHom.comm_left g.hom n) v).trans <|
      congr_arg₂ (fun z w => K'.sector.toBimodule.left z w)
        (congrArg (fun q : DefectHom _ _ => q.iso.hom BiInterval.standard n) hg₁ :) (hW v)
  have hU : l.toCLM = ((c.iso.symm.trans e).trans c'.iso : _ →L[ℂ] _) := by
    refine ContinuousLinearMap.ext fun w => ?_
    obtain ⟨z, rfl⟩ := c.iso.surjective w
    refine (DFunLike.congr_fun (c.product.ext_tmul (A := l.toCLM ∘L
      (c.iso : c.product.toBimodule.space →L[ℂ] (op.vertical H K).sector.space))
      (B := (c'.iso : c'.product.toBimodule.space →L[ℂ] (op.vertical H' K').sector.space) ∘L
        (e : c.product.toBimodule.space →L[ℂ] c'.product.toBimodule.space)) fun ξ η => ?_) z).trans
      (congrArg (fun x => c'.iso (e x)) (c.iso.symm_apply_apply z).symm)
    show l.toCLM (c.iso (c.product.tmul ξ η)) = c'.iso (e (c.product.tmul ξ η))
    refine (IsVerticalValue.apply hg₁ hl ξ ((op.standard E).boundedVectorsComp
      (X := H.sector.toBimodule) (X' := H'.sector.toBimodule) _ hVr ξ) η
        fun v => (hV _).symm).trans ?_
    exact congrArg c'.iso ((congrArg (c'.product.tmul _) (hW η)).trans (he ξ η).symm)
  obtain ⟨k, k₁, k₂, hk, -⟩ := exists_sectorIso ((c.iso.symm.trans e).trans c'.iso)
    ⟨fun x v => (DFunLike.congr_fun hU _).symm.trans <|
        (DFunLike.congr_fun (SectorHom.comm_left l x) v).trans <| congr_arg₂
          (fun z w => (op.vertical H' K').sector.toBimodule.left z w)
          (congrArg (fun q : DefectHom _ _ => q.iso.hom BiInterval.standard x) hu :)
          (DFunLike.congr_fun hU v),
      fun y v => (DFunLike.congr_fun hU _).symm.trans <|
        (DFunLike.congr_fun (SectorHom.comm_right l y) v).trans <| congr_arg₂
          (fun z w => ((op.vertical H' K').sector.toBimodule.right z).unop w)
          (congrArg (fun q : DefectHom _ _ => q.iso.hom BiInterval.standard y) hd :)
          (DFunLike.congr_fun hU v)⟩
  exact ⟨k, k₁, k₂, (hU.trans (ContinuousLinearMap.ext hk).symm) ▸ hl, _, hk⟩

end Operations

end FieldTheoryResults.ConformalNets

end
