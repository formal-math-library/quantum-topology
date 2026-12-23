/-
The comparison of vertical composites respects exchanging the factors.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.BoundedVectors
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.VerticalSplit
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.CanonicalCells

/-!
# Vertical composites and the exchange

The vertical composite of two exchanges exchanges the factors of a fused product of tensor
products: the canonical unitary over the exchange of the middle algebras exchanges the factors of
the standard forms.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.splitVert_exchange`: the statement.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open SectorObj (upperFunctor lowerFunctor)

namespace Operations

variable (O : Operations) {A B A' B' : FiniteNet} {D E F : Defect A B} {D' E' F' : Defect A' B'}
  {H : DefectSector D E} {K : DefectSector E F} {H' : DefectSector D' E'}
  {K' : DefectSector E' F'}

/-- The operators of the law agree. -/
theorem toCLM_exchange_square
    {t : (O.tensorVertObj H K H' K').sector.sector.space →L[ℂ]
      (O.tensorVertObj H' K' H K).sector.sector.space}
    (v : O.IsVerticalValue (SectorObj.exchange ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩)
      (SectorObj.exchange ⟨A, B, E, F, K⟩ ⟨A', B', E', F', K'⟩) t)
    {Θ} (hΘ : O.IsVerticalSplit H K H' K' Θ) {Θ'} (hΘ' : O.IsVerticalSplit H' K' H K Θ') :
    (SectorObj.exchange ⟨A, B, D, F, O.vertical H K⟩
        ⟨A', B', D', F', O.vertical H' K'⟩).toCLM ∘L Θ = Θ' ∘L t := by
  let G := SectorObj.exchange ⟨A, B, E, F, K⟩ ⟨A', B', E', F', K'⟩
  let H₀ := SectorObj.tensor ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩
  let H₁ := SectorObj.tensor ⟨A', B', D', E', H'⟩ ⟨A, B, D, E, H⟩
  let X : DefectObj := ⟨A, B, E⟩
  let X' : DefectObj := ⟨A', B', E'⟩
  have hlu : lowerFunctor.map (SectorObj.exchange (⟨A, B, D, E, H⟩ : SectorObj)
      ⟨A', B', D', E', H'⟩) = upperFunctor.map G :=
    (SectorObj.lower_exchange (⟨A, B, D, E, H⟩ : SectorObj) ⟨A', B', D', E', H'⟩).trans
      (SectorObj.upper_exchange (⟨A, B, E, F, K⟩ : SectorObj) ⟨A', B', E', F', K'⟩).symm
  have hm : ∀ y, (SectorHom.lower (SectorObj.exchange (⟨A, B, D, E, H⟩ : SectorObj)
      ⟨A', B', D', E', H'⟩)).hom BiInterval.standard y =
      (SectorHom.upper G).hom BiInterval.standard y := fun y =>
    congrArg (fun q : DefectObj.tensor X X' ⟶ DefectObj.tensor X' X =>
      q.iso.hom BiInterval.standard y) hlu
  obtain ⟨W, hW⟩ := exists_isCanonicalUnitary (O.standard (DefectObj.tensor X X').defect)
    (O.standard (DefectObj.tensor X' X).defect) ((SectorHom.upper G).hom BiInterval.standard)
    ((SectorHom.upper G).bijective _)
  have hΦ : IsExchangeMap ((DefectObj.tensorProduct X X').iso BiInterval.standard)
      ((DefectObj.tensorProduct X' X).iso BiInterval.standard)
      ((SectorHom.upper G).hom BiInterval.standard) :=
    by
      have h : upperFunctor.map G = DefectObj.exchange X X' :=
        SectorObj.upper_exchange (⟨A, B, E, F, K⟩ : SectorObj) ⟨A', B', E', F', K'⟩
      have h' := DefectObj.isExchangeMap_exchange X X' BiInterval.standard
      rw [← h] at h'
      exact h'
  refine ext_verticalFusion_tensor
    (U₂ := SectorObj.space ⟨A, B, E, F, K⟩ ⟨A', B', E', F', K'⟩)
    (SectorObj.isTensor ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩)
    (O.isTensorStandard_tensorStandardIso X X')
    (O.verticalFusion H₀.sector (SectorObj.tensor ⟨A, B, E, F, K⟩ ⟨A', B', E', F', K'⟩).sector)
    fun ξ₁ ξ₂ ξ η₁ η₂ hξ => ?_
  obtain ⟨ξ', hξ'⟩ := exists_boundedVector_over (X := H₀.sector.sector.toBimodule)
    (X' := H₁.sector.sector.toBimodule)
    (f := (SectorObj.exchange ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩).toCLM)
    ((SectorHom.upper G).bijective _) hW.right
    (fun n => (SectorHom.comm_right _ n).trans <| congrArg
      (fun y => (H₁.sector.sector.toBimodule.right y).unop ∘L _) (hm n)) ξ
  have hξ₂ := map_exchanged
    (fun a b => (O.isTensorStandard_tensorStandardIso X X').canonicalUnitary_exchange
      ((DefectObj.tensorProduct X X').bijective _) (O.isTensorStandard_tensorStandardIso X' X)
      hΦ hW a b)
    (SectorObj.exchange_apply (H := ⟨A, B, D, E, H⟩) (K := ⟨A', B', D', E', H'⟩)) hξ hξ'
  refine (congrArg (SectorObj.exchange ⟨A, B, D, F, O.vertical H K⟩
    ⟨A', B', D', F', O.vertical H' K'⟩).toCLM (O.verticalSplit_apply hΘ hξ η₁ η₂)).trans ?_
  refine (SectorObj.exchange_apply _ _).trans ?_
  refine (O.verticalSplit_apply hΘ' hξ₂ η₂ η₁).symm.trans (congrArg Θ' ?_)
  exact ((O.verticalValue_apply v hW ξ ξ' hξ' _).trans (congrArg
    (fun η => (O.verticalFusion H₁.sector _).iso
      ((O.verticalFusion H₁.sector _).product.tmul ξ' η))
    (SectorObj.exchange_apply (H := ⟨A, B, E, F, K⟩) (K := ⟨A', B', E', F', K'⟩) η₁ η₂))).symm

/-- Morphisms with the properties of the comparisons and of the composite of the exchanges form a
square with the exchange. -/
theorem exchange_square (t : O.tensorVertObj H K H' K' ⟶ O.tensorVertObj H' K' H K)
    (u : upperFunctor.map t =
      upperFunctor.map (SectorObj.exchange ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩))
    (l : lowerFunctor.map t =
      lowerFunctor.map (SectorObj.exchange ⟨A, B, E, F, K⟩ ⟨A', B', E', F', K'⟩))
    (v : O.IsVerticalValue (SectorObj.exchange ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩)
      (SectorObj.exchange ⟨A, B, E, F, K⟩ ⟨A', B', E', F', K'⟩) t.toCLM)
    (Θ : O.tensorVertObj H K H' K' ⟶
      SectorObj.tensor ⟨A, B, D, F, O.vertical H K⟩ ⟨A', B', D', F', O.vertical H' K'⟩)
    (su : upperFunctor.map Θ = 𝟙 _) (sl : lowerFunctor.map Θ = 𝟙 _)
    (hs : O.IsVerticalSplit H K H' K' Θ.toCLM)
    (Θ' : O.tensorVertObj H' K' H K ⟶
      SectorObj.tensor ⟨A', B', D', F', O.vertical H' K'⟩ ⟨A, B, D, F, O.vertical H K⟩)
    (su' : upperFunctor.map Θ' = 𝟙 _) (sl' : lowerFunctor.map Θ' = 𝟙 _)
    (hs' : O.IsVerticalSplit H' K' H K Θ'.toCLM) :
    Θ ≫ SectorObj.exchange ⟨A, B, D, F, O.vertical H K⟩ ⟨A', B', D', F', O.vertical H' K'⟩ =
      t ≫ Θ' := by
  refine SectorObj.hom_ext ?_ ?_ (O.toCLM_exchange_square v hs hs')
  · exact (upperFunctor.map_comp _ _).trans <| ((congrArg₂ (fun p q => p ≫ q) su
      (SectorObj.upper_exchange _ _)).trans
        ((Category.id_comp _).trans (Category.comp_id _).symm)).trans <|
      ((congrArg₂ (fun p q => p ≫ q) (u.trans (SectorObj.upper_exchange _ _)) su').symm).trans
        (upperFunctor.map_comp _ _).symm
  · exact (lowerFunctor.map_comp _ _).trans <| ((congrArg₂ (fun p q => p ≫ q) sl
      (SectorObj.lower_exchange _ _)).trans
        ((Category.id_comp _).trans (Category.comp_id _).symm)).trans <|
      ((congrArg₂ (fun p q => p ≫ q) (l.trans (SectorObj.lower_exchange _ _)) sl').symm).trans
        (lowerFunctor.map_comp _ _).symm

omit H K H' K'

/-- **The comparison commutes with exchanging the factors.** -/
theorem splitVert_exchange {H K H' K' : SectorObj}
    (e : lowerFunctor.obj H = upperFunctor.obj K) (e' : lowerFunctor.obj H' = upperFunctor.obj K')
    (w : lowerFunctor.map (SectorObj.exchange H H') ≫ eqToHom (tensor_vertComposable e' e) =
      eqToHom (tensor_vertComposable e e') ≫ upperFunctor.map (SectorObj.exchange K K')) :
    O.splitVert e e' ≫ SectorObj.exchange (O.vertObj e) (O.vertObj e') =
      O.vertMap _ _ (SectorObj.exchange H H') (SectorObj.exchange K K') w ≫
        O.splitVert e' e := by
  obtain ⟨A, B, D, E, H⟩ := H
  obtain ⟨A₀, B₀, E₀, F, K⟩ := K
  obtain ⟨A', B', D', E', H'⟩ := H'
  obtain ⟨A₀', B₀', E₀', F', K'⟩ := K'
  cases e
  cases e'
  obtain ⟨u, l, v⟩ := O.vertMap_spec (SectorObj.exchange ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩)
    (SectorObj.exchange ⟨A, B, E, F, K⟩ ⟨A', B', E', F', K'⟩) w
  obtain ⟨su, sl, hs⟩ := O.splitVert_spec H K H' K'
  obtain ⟨su', sl', hs'⟩ := O.splitVert_spec H' K' H K
  exact O.exchange_square _ u l v _ su sl hs _ su' sl' hs'

end Operations

end FieldTheoryResults.ConformalNets
