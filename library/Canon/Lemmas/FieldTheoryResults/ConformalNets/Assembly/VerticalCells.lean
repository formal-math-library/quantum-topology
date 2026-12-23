/-
The unitors and the associator of vertical composition at every sector.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.VerticalAssoc
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.VerticalPairs
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.VerticalUnit
import Canon.FieldTheoryResults.Dicategory.Data

/-!
# Unitors and associator on the category of sectors

The unitors and the associator of Connes fusion are families over the objects of the category of
sectors and its composable pairs. They lie over identities and are natural for vertical
composition of morphisms.

## Main definitions

* `FieldTheoryResults.ConformalNets.Operations.topIdIso`, `FieldTheoryResults.ConformalNets.Operations.bottomIdIso`,
  `FieldTheoryResults.ConformalNets.Operations.vassocIso`: the families.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.topIdIso_natural`,
  `FieldTheoryResults.ConformalNets.Operations.bottomIdIso_natural`,
  `FieldTheoryResults.ConformalNets.Operations.vassocIso_natural`: they are natural.
-/

noncomputable section

open CategoryTheory ConformalNet VonNeumannAlgebra

namespace FieldTheoryResults.ConformalNets.Operations

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open SectorObj (upperFunctor lowerFunctor)

variable (O : Operations)

/-- The vacuum sector of the upper defect ends where the sector starts. -/
theorem topId_above : ∀ h : SectorObj,
    lowerFunctor.obj (O.vacuumFunctor.obj (upperFunctor.obj h)) = upperFunctor.obj h
  | ⟨_, _, _, _, _⟩ => rfl

/-- The vacuum sector of the lower defect starts where the sector ends. -/
theorem bottomId_below : ∀ h : SectorObj,
    lowerFunctor.obj h = upperFunctor.obj (O.vacuumFunctor.obj (lowerFunctor.obj h))
  | ⟨_, _, _, _, _⟩ => rfl

/-- **The top identity at a sector.** -/
def topIdIso : ∀ h : SectorObj, O.vertObj (O.topId_above h) ≅ h
  | ⟨_, _, _, _, H⟩ => (O.exists_isTopUnit H).choose

/-- **The bottom identity at a sector.** -/
def bottomIdIso : ∀ h : SectorObj, O.vertObj (O.bottomId_below h) ≅ h
  | ⟨_, _, _, _, H⟩ => (O.exists_isBottomUnit H).choose

/-- **The vertical associator at three sectors.** -/
def vassocIso : ∀ (h k l : SectorObj) (e : lowerFunctor.obj h = upperFunctor.obj k)
    (e' : lowerFunctor.obj k = upperFunctor.obj l),
    O.vertObj (K := l) ((O.lower_vertObj e).trans e') ≅
      O.vertObj (H := h) (e.trans (O.upper_vertObj e').symm)
  | ⟨_, _, _, _, H⟩, ⟨_, _, _, _, K⟩, ⟨_, _, _, _, L⟩, rfl, rfl =>
    (O.exists_isAssociatorIso H K L).choose

/-- The top identity lies over identities. -/
theorem topIdIso_boundary : ∀ h : SectorObj,
    IsEqToHom (upperFunctor.map (O.topIdIso h).hom) ∧
      IsEqToHom (lowerFunctor.map (O.topIdIso h).hom)
  | ⟨_, _, _, _, H⟩ => ⟨⟨rfl, (O.exists_isTopUnit H).choose_spec.1⟩,
    ⟨rfl, (O.exists_isTopUnit H).choose_spec.2.1⟩⟩

/-- The bottom identity lies over identities. -/
theorem bottomIdIso_boundary : ∀ h : SectorObj,
    IsEqToHom (upperFunctor.map (O.bottomIdIso h).hom) ∧
      IsEqToHom (lowerFunctor.map (O.bottomIdIso h).hom)
  | ⟨_, _, _, _, H⟩ => ⟨⟨rfl, (O.exists_isBottomUnit H).choose_spec.1⟩,
    ⟨rfl, (O.exists_isBottomUnit H).choose_spec.2.1⟩⟩

/-- The associator lies over identities. -/
theorem vassocIso_boundary : ∀ (h k l : SectorObj) (e : lowerFunctor.obj h = upperFunctor.obj k)
    (e' : lowerFunctor.obj k = upperFunctor.obj l),
    IsEqToHom (upperFunctor.map (O.vassocIso h k l e e').hom) ∧
      IsEqToHom (lowerFunctor.map (O.vassocIso h k l e e').hom)
  | ⟨_, _, _, _, H⟩, ⟨_, _, _, _, K⟩, ⟨_, _, _, _, L⟩, rfl, rfl =>
    ⟨⟨rfl, (O.exists_isAssociatorIso H K L).choose_spec.1⟩,
      ⟨rfl, (O.exists_isAssociatorIso H K L).choose_spec.2.1⟩⟩

/-- **The top identity is natural.** -/
theorem topIdIso_natural {h h' : SectorObj} (f : h ⟶ h')
    (w : lowerFunctor.map (O.vacuumFunctor.map (upperFunctor.map f)) ≫ eqToHom (O.topId_above h') =
      eqToHom (O.topId_above h) ≫ upperFunctor.map f) :
    O.vertMap (O.topId_above h) (O.topId_above h') (O.vacuumFunctor.map (upperFunctor.map f)) f w ≫
        (O.topIdIso h').hom = (O.topIdIso h).hom ≫ f := by
  obtain ⟨A, B, D, E, H⟩ := h
  obtain ⟨A', B', D', E', H'⟩ := h'
  let d : (⟨A, B, D⟩ : DefectObj) ⟶ ⟨A', B', D'⟩ := upperFunctor.map f
  obtain ⟨hu, hl, hv⟩ := O.vertMap_spec (H := O.vacuum D) (K := H) (H' := O.vacuum D') (K' := H')
    (O.vacuumFunctor.map (X := ⟨A, B, D⟩) (Y := ⟨A', B', D'⟩) d) f w
  exact (O.exists_isTopUnit H).choose_spec.natural (O.exists_isTopUnit H').choose_spec f
    (O.isVacuumMap_vacuumFunctor (X := ⟨A, B, D⟩) (Y := ⟨A', B', D'⟩) d)
    (hu.trans (O.exists_vacuumHom (X := ⟨A, B, D⟩) (Y := ⟨A', B', D'⟩) d).choose_spec.1) hl hv

/-- **The bottom identity is natural.** -/
theorem bottomIdIso_natural {h h' : SectorObj} (f : h ⟶ h')
    (w : lowerFunctor.map f ≫ eqToHom (O.bottomId_below h') = eqToHom (O.bottomId_below h) ≫
      upperFunctor.map (O.vacuumFunctor.map (lowerFunctor.map f))) :
    O.vertMap (O.bottomId_below h) (O.bottomId_below h') f
        (O.vacuumFunctor.map (lowerFunctor.map f)) w ≫ (O.bottomIdIso h').hom =
      (O.bottomIdIso h).hom ≫ f := by
  obtain ⟨A, B, D, E, H⟩ := h
  obtain ⟨A', B', D', E', H'⟩ := h'
  let d : (⟨A, B, E⟩ : DefectObj) ⟶ ⟨A', B', E'⟩ := lowerFunctor.map f
  obtain ⟨hu, hl, hv⟩ := O.vertMap_spec (H := H) (K := O.vacuum E) (H' := H') (K' := O.vacuum E')
    f (O.vacuumFunctor.map (X := ⟨A, B, E⟩) (Y := ⟨A', B', E'⟩) d) w
  exact (O.exists_isBottomUnit H).choose_spec.natural (O.exists_isBottomUnit H').choose_spec f
    (O.exists_vacuumHom (X := ⟨A, B, E⟩) (Y := ⟨A', B', E'⟩) d).choose_spec.1
    (O.isVacuumMap_vacuumFunctor (X := ⟨A, B, E⟩) (Y := ⟨A', B', E'⟩) d) hu
    (hl.trans (O.exists_vacuumHom (X := ⟨A, B, E⟩) (Y := ⟨A', B', E'⟩) d).choose_spec.2.1) hv

/-- **The associator is natural.** -/
theorem vassocIso_natural {h k l h' k' l' : SectorObj}
    (e₁ : lowerFunctor.obj h = upperFunctor.obj k) (e₂ : lowerFunctor.obj k = upperFunctor.obj l)
    (e₁' : lowerFunctor.obj h' = upperFunctor.obj k')
    (e₂' : lowerFunctor.obj k' = upperFunctor.obj l') (f : h ⟶ h') (g : k ⟶ k') (m : l ⟶ l')
    (w₁ : lowerFunctor.map f ≫ eqToHom e₁' = eqToHom e₁ ≫ upperFunctor.map g)
    (w₂ : lowerFunctor.map g ≫ eqToHom e₂' = eqToHom e₂ ≫ upperFunctor.map m)
    (w₃ : lowerFunctor.map (O.vertMap e₁ e₁' f g w₁) ≫
        eqToHom ((O.lower_vertObj e₁').trans e₂') =
      eqToHom ((O.lower_vertObj e₁).trans e₂) ≫ upperFunctor.map m)
    (w₄ : lowerFunctor.map f ≫ eqToHom (e₁'.trans (O.upper_vertObj e₂').symm) =
      eqToHom (e₁.trans (O.upper_vertObj e₂).symm) ≫
        upperFunctor.map (O.vertMap e₂ e₂' g m w₂)) :
    O.vertMap ((O.lower_vertObj e₁).trans e₂) ((O.lower_vertObj e₁').trans e₂')
        (O.vertMap e₁ e₁' f g w₁) m w₃ ≫ (O.vassocIso h' k' l' e₁' e₂').hom =
      (O.vassocIso h k l e₁ e₂).hom ≫ O.vertMap (e₁.trans (O.upper_vertObj e₂).symm)
        (e₁'.trans (O.upper_vertObj e₂').symm) f (O.vertMap e₂ e₂' g m w₂) w₄ := by
  obtain ⟨A, B, D, E, H⟩ := h
  obtain ⟨A₀, B₀, E₀, F, K⟩ := k
  obtain ⟨A₁, B₁, F₁, G, L⟩ := l
  obtain ⟨A', B', D', E', H'⟩ := h'
  obtain ⟨A₀', B₀', E₀', F', K'⟩ := k'
  obtain ⟨A₁', B₁', F₁', G', L'⟩ := l'
  cases e₁
  cases e₂
  cases e₁'
  cases e₂'
  obtain ⟨u₁, l₁, v₁⟩ := O.vertMap_spec (H := H) (K := K) (H' := H') (K' := K') f g w₁
  obtain ⟨u₂, l₂, v₂⟩ := O.vertMap_spec (H := K) (K := L) (H' := K') (K' := L') g m w₂
  obtain ⟨u₃, l₃, v₃⟩ := O.vertMap_spec (H := O.vertical H K) (K := L) (H' := O.vertical H' K')
    (K' := L') _ m w₃
  obtain ⟨u₄, l₄, v₄⟩ := O.vertMap_spec (H := H) (K := O.vertical K L) (H' := H')
    (K' := O.vertical K' L') f _ w₄
  exact (O.exists_isAssociatorIso H K L).choose_spec.natural
    (O.exists_isAssociatorIso H' K' L').choose_spec v₁ v₃ v₂
    (fun x => congrArg (fun q : DefectHom _ _ => q.iso.hom BiInterval.standard x) u₂) v₄
    (u₃.trans (u₁.trans u₄.symm)) (l₃.trans (l₂.symm.trans l₄.symm))

end FieldTheoryResults.ConformalNets.Operations

end
