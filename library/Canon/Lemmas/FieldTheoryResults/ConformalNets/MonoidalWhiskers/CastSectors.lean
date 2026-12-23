/-
Sectors seen from equal nets on the white side.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.Vacuum

/-!
# Sectors seen from equal nets

A sector whose white net equals a given one is a sector on that net, between the two defects seen
from it, and so are morphisms of sectors. The tensor product of two sectors seen from equal nets is
still a tensor product, and the morphisms of the constraints act on it as before.

## Main definitions

* `FieldTheoryResults.ConformalNets.castSectorObj`, `FieldTheoryResults.ConformalNets.castSectorHom`: sectors and
  morphisms seen from equal nets.
* `FieldTheoryResults.ConformalNets.castSectorSpace`: the identification of a tensor product.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

open SectorObj (upperFunctor lowerFunctor)

variable {H H' H'' : SectorObj} {P P' P'' : FiniteNet}

/-- A sector seen from an equal net on the white side. -/
def castSector (e : P = H.src) :
    DefectSector (castSrc (Y := upperFunctor.obj H) e) (castSrc (Y := lowerFunctor.obj H) e) := by
  subst e
  exact H.sector

/-- A sector seen from an equal net, an object of the category of sectors. -/
abbrev castSectorObj (e : P = H.src) : SectorObj :=
  ⟨P, H.tgt, castSrc (Y := upperFunctor.obj H) e, castSrc (Y := lowerFunctor.obj H) e,
    castSector e⟩

/-- A morphism of sectors seen from equal nets. -/
def castSectorHom (e : P = H.src) (e' : P' = H'.src) (φ : P ⟶ P') (f : H ⟶ H')
    (w : φ ≫ eqToHom e' = eqToHom e ≫ f.src) : castSectorObj e ⟶ castSectorObj e' := by
  subst e e'
  obtain rfl : φ = f.src := (Category.comp_id φ).symm.trans (w.trans (Category.id_comp _))
  exact f

/-- Its upper defect is that of the morphism, seen from the equal nets. -/
theorem upper_castSectorHom (e : P = H.src) (e' : P' = H'.src) (φ : P ⟶ P') (f : H ⟶ H')
    (w : φ ≫ eqToHom e' = eqToHom e ≫ f.src) :
    upperFunctor.map (castSectorHom e e' φ f w) =
      castHom (Y := upperFunctor.obj H) (Y' := upperFunctor.obj H') e e' φ (upperFunctor.map f)
        w := by
  subst e e'
  obtain rfl : φ = f.src := (Category.comp_id φ).symm.trans (w.trans (Category.id_comp _))
  rfl

/-- Its lower defect is that of the morphism, seen from the equal nets. -/
theorem lower_castSectorHom (e : P = H.src) (e' : P' = H'.src) (φ : P ⟶ P') (f : H ⟶ H')
    (w : φ ≫ eqToHom e' = eqToHom e ≫ f.src) :
    lowerFunctor.map (castSectorHom e e' φ f w) =
      castHom (Y := lowerFunctor.obj H) (Y' := lowerFunctor.obj H') e e' φ (lowerFunctor.map f)
        w := by
  subst e e'
  obtain rfl : φ = f.src := (Category.comp_id φ).symm.trans (w.trans (Category.id_comp _))
  rfl

/-- Seeing an identity from equal nets gives the identity. -/
theorem castSectorHom_id (e : P = H.src)
    (w : 𝟙 P ≫ eqToHom e = eqToHom e ≫ SectorHom.src (𝟙 H)) :
    castSectorHom e e (𝟙 P) (𝟙 H) w = 𝟙 (castSectorObj e) := by
  subst e
  rfl

/-- Seeing morphisms from equal nets respects composition. -/
theorem castSectorHom_comp (e : P = H.src) (e' : P' = H'.src) (e'' : P'' = H''.src) (φ : P ⟶ P')
    (φ' : P' ⟶ P'') (f : H ⟶ H') (f' : H' ⟶ H'') (w : φ ≫ eqToHom e' = eqToHom e ≫ f.src)
    (w' : φ' ≫ eqToHom e'' = eqToHom e' ≫ f'.src)
    (w'' : (φ ≫ φ') ≫ eqToHom e'' = eqToHom e ≫ (f ≫ f').src) :
    castSectorHom e e'' (φ ≫ φ') (f ≫ f') w'' =
      castSectorHom e e' φ f w ≫ castSectorHom e' e'' φ' f' w' := by
  subst e e' e''
  obtain rfl : φ = f.src := (Category.comp_id φ).symm.trans (w.trans (Category.id_comp _))
  obtain rfl : φ' = f'.src := (Category.comp_id φ').symm.trans (w'.trans (Category.id_comp _))
  rfl

/-- A morphism seen from the nets it has is itself. -/
theorem castSectorHom_self (f : H ⟶ H')
    (w : f.src ≫ eqToHom (rfl : H'.src = H'.src) = eqToHom (rfl : H.src = H.src) ≫ f.src) :
    castSectorHom rfl rfl f.src f w = f :=
  rfl

/-- The white net of a tensor product of two sectors seen from equal nets. -/
theorem tensor_castable (e : P = H.src) (e' : P' = H'.src) :
    P.tensor P' = (SectorObj.tensor H H').src :=
  congrArg₂ FiniteNet.tensor e e'

/-- The identification of a tensor product of sectors seen from equal nets. -/
def castSectorSpace (e : P = H.src) (e' : P' = H'.src) :
    (castSectorObj (tensor_castable e e')).sector.sector.space ≃ₗᵢ[ℂ]
      HilbertTensor (castSectorObj e).sector.sector.space
        (castSectorObj e').sector.sector.space := by
  subst e e'
  exact SectorObj.space H H'

/-- For the nets the sectors have it is the identification of their tensor product. -/
theorem castSectorSpace_self (H H' : SectorObj) :
    castSectorSpace (H := H) (H' := H') rfl rfl = SectorObj.space H H' :=
  rfl

/-- It is still a tensor product of sectors. -/
theorem isTensor_castSectorSpace (e : P = H.src) (e' : P' = H'.src) :
    Sector.IsTensor (castTensorProduct (Y := upperFunctor.obj H) (Y' := upperFunctor.obj H') e e')
      (castTensorProduct (Y := lowerFunctor.obj H) (Y' := lowerFunctor.obj H') e e')
      (castSectorObj e).sector.sector (castSectorObj e').sector.sector
      (castSectorObj (tensor_castable e e')).sector.sector (castSectorSpace e e') := by
  subst e e'
  exact SectorObj.isTensor H H'

/-- Tensor products of morphisms seen from equal nets are tensor products of their maps. -/
theorem isTensorOperator_castSectorHom {H₂ H₂' : SectorObj} {P₂ P₂' : FiniteNet} (e : P = H.src)
    (e' : P' = H'.src) (e₂ : P₂ = H₂.src) (e₂' : P₂' = H₂'.src) (φ : P ⟶ P₂) (φ' : P' ⟶ P₂')
    (χ : P.tensor P' ⟶ P₂.tensor P₂') (f : H ⟶ H₂) (f' : H' ⟶ H₂')
    (w : φ ≫ eqToHom e₂ = eqToHom e ≫ f.src) (w' : φ' ≫ eqToHom e₂' = eqToHom e' ≫ f'.src)
    (w'' : χ ≫ eqToHom (tensor_castable e₂ e₂') =
      eqToHom (tensor_castable e e') ≫ (SectorObj.tensorMap f f').src) :
    IsTensorOperator (castSectorSpace e e') (castSectorSpace e₂ e₂')
      (castSectorHom e e₂ φ f w).toCLM (castSectorHom e' e₂' φ' f' w').toCLM
      (castSectorHom (tensor_castable e e') (tensor_castable e₂ e₂') χ
        (SectorObj.tensorMap f f') w'').toCLM := by
  subst e e' e₂ e₂'
  obtain rfl : φ = f.src := (Category.comp_id φ).symm.trans (w.trans (Category.id_comp _))
  obtain rfl : φ' = f'.src := (Category.comp_id φ').symm.trans (w'.trans (Category.id_comp _))
  obtain rfl : χ = (SectorObj.tensorMap f f').src :=
    (Category.comp_id χ).symm.trans (w''.trans (Category.id_comp _))
  exact (SectorObj.exists_tensorMap f f').choose_spec.2.2

/-- The exchange seen from equal nets exchanges the vectors. -/
theorem castSectorHom_exchange_apply (e : P = H.src) (e' : P' = H'.src)
    (χ : P.tensor P' ⟶ P'.tensor P)
    (w : χ ≫ eqToHom (tensor_castable e' e) =
      eqToHom (tensor_castable e e') ≫ (SectorObj.exchange H H').src)
    (a : (castSectorObj e).sector.sector.space) (b : (castSectorObj e').sector.sector.space) :
    (castSectorHom (tensor_castable e e') (tensor_castable e' e) χ (SectorObj.exchange H H')
        w).toCLM ((castSectorSpace e e').symm (tensorVector a b)) =
      (castSectorSpace e' e).symm (tensorVector b a) := by
  subst e e'
  obtain rfl : χ = (SectorObj.exchange H H').src :=
    (Category.comp_id χ).symm.trans (w.trans (Category.id_comp _))
  refine (congrArg (fun k => SectorHom.toCLM k _)
    (castSectorHom_self (SectorObj.exchange H H') w)).trans ?_
  rw [castSectorSpace_self H H', castSectorSpace_self H' H]
  exact SectorObj.exchange_apply (H := H) (K := H') a b

/-- The reassociation seen from equal nets moves the brackets of vectors. -/
theorem castSectorHom_reassociation_apply (e : P = H.src) (e' : P' = H'.src) (e'' : P'' = H''.src)
    (χ : (P.tensor P').tensor P'' ⟶ P.tensor (P'.tensor P''))
    (w : χ ≫ eqToHom (tensor_castable e (tensor_castable e' e'')) =
      eqToHom (tensor_castable (tensor_castable e e') e'') ≫
        (SectorObj.reassociation H H' H'').src)
    (a : (castSectorObj e).sector.sector.space) (b : (castSectorObj e').sector.sector.space)
    (c : (castSectorObj e'').sector.sector.space) :
    (castSectorHom (tensor_castable (tensor_castable e e') e'')
        (tensor_castable e (tensor_castable e' e'')) χ (SectorObj.reassociation H H' H'') w).toCLM
      ((castSectorSpace (tensor_castable e e') e'').symm
        (tensorVector ((castSectorSpace e e').symm (tensorVector a b)) c)) =
      (castSectorSpace e (tensor_castable e' e'')).symm
        (tensorVector a ((castSectorSpace e' e'').symm (tensorVector b c))) := by
  subst e e' e''
  obtain rfl : χ = (SectorObj.reassociation H H' H'').src :=
    (Category.comp_id χ).symm.trans (w.trans (Category.id_comp _))
  refine (congrArg (fun k => SectorHom.toCLM k _)
    (castSectorHom_self (SectorObj.reassociation H H' H'') w)).trans ?_
  rw [castSectorSpace_self H H', castSectorSpace_self H' H'']
  exact SectorObj.reassociation_apply (H := H) (K := H') (L := H'') a b c

/-- The removal seen from equal nets removes the line. -/
theorem castSectorHom_removal_apply (e : P = H.src) (χ : P.tensor FiniteNet.trivial ⟶ P)
    (w : χ ≫ eqToHom e = eqToHom (tensor_castable (H' := SectorObj.unit) e rfl) ≫
      (SectorObj.removal H).src)
    (a : (castSectorObj e).sector.sector.space) (z : SectorObj.unit.sector.sector.space) :
    (castSectorHom (tensor_castable (H' := SectorObj.unit) e rfl) e χ (SectorObj.removal H)
        w).toCLM ((castSectorSpace (H' := SectorObj.unit) e rfl).symm (tensorVector a z)) =
      SectorObj.unitSpace z • a := by
  subst e
  obtain rfl : χ = (SectorObj.removal H).src :=
    (Category.comp_id χ).symm.trans (w.trans (Category.id_comp _))
  exact SectorObj.removal_apply a z

end FieldTheoryResults.ConformalNets
