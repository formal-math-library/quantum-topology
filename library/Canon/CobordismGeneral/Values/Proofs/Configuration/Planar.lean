import Canon.CobordismGeneral.Values.Proofs.Cap.Unique
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CornerClasses

/-!
# Units on the old data of a pair, for diagrams in two directions

In an injectively fibrant diagram on two directions, the components of maps out of the old data of
a cancelling pair with a unit configuration are, among those with invertible regular boxes, the
components whose corner has a unit.  Duals of objects are not used, so this applies to the last
two directions of a target in any number of directions.

## Main definitions

* `CobordismGeneral.Values.unitConfigurations`, `regularConfigurations`: the components.
* `CobordismGeneral.Values.oldCornerMap`: restriction from the old data to the corner.

## Main results

* `CobordismGeneral.Values.unitConfigurations_inter_regularConfigurations`
* `CobordismGeneral.Values.π₀_mk_postcomp_mem_unitConfigurations`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HomotopicalAlgebra CobordismLow
open CobordismLow.DimensionTwo.DualPart
open SSet.modelCategoryQuillen
open Canon (mapSpace)

noncomputable section

namespace CobordismGeneral.Values

variable {Z Z' : Local.Diagram 2}

/-- The components of maps out of the old data of a pair with a unit configuration among their
maps. -/
def unitConfigurations (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)) :
    Set (SSet.π₀ (mapSpace (Local.part Local.pairOld).toDiagram Z)) :=
  {c | ∃ o, SSet.π₀.mk o = c ∧ IsUnitConfiguration o hZ}

/-- The components of maps out of the old data of a pair all of whose maps have both regular boxes
invertible. -/
def regularConfigurations (Z : Local.Diagram 2) :
    Set (SSet.π₀ (mapSpace (Local.part Local.pairOld).toDiagram Z)) :=
  {c | ∀ o, SSet.π₀.mk o = c → (oldLeftBox o).IsIso ∧ (oldRightBox o).IsIso}

/-- At the model of a target in two directions these are its `Local.adjunctionClasses`. -/
theorem unitConfigurations_model {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (hC : IsSymmetricMonoidalComplete C) :
    unitConfigurations (Local.isSymmetricMonoidalComplete_curry_model hC) =
      Local.adjunctionClasses hC :=
  rfl

/-- At the model of a target in two directions these are its `Local.regularClasses`. -/
theorem regularConfigurations_model (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) :
    regularConfigurations (Local.model C) = Local.regularClasses C :=
  rfl

/-- Restriction of maps out of the old data to the corner. -/
abbrev oldCornerMap (Z : Local.Diagram 2) :
    mapSpace (Local.part Local.pairOld).toDiagram Z ⟶
      mapSpace (Local.part Local.pairCorner).toDiagram Z :=
  mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono Local.pairCorner_le_old)) Z

/-- **Among regular data those with a unit are those with a unit in the corner.** -/
theorem unitConfigurations_inter_regularConfigurations (hF : Canon.IsInjectivelyFibrant Z)
    (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)) :
    unitConfigurations hZ ∩ regularConfigurations Z =
      SSet.mapπ₀ (oldCornerMap Z) ⁻¹' unitCorners hZ ∩ regularConfigurations Z := by
  refine Set.ext fun c ↦ ⟨?_, ?_⟩
  · rintro ⟨⟨o, rfl, ho⟩, hc⟩
    exact ⟨⟨oldCorner o, (SSet.mapπ₀_mk _ _).symm, ho.corner⟩, hc⟩
  · rintro ⟨hcap, hc⟩
    obtain ⟨o, rfl⟩ := SSet.π₀.mk_surjective c
    obtain ⟨o', ho', hu⟩ := hcap
    rw [SSet.mapπ₀_mk] at ho'
    let p := oldCornerMap Z
    have := Canon.mapSpace.kanComplex hF (X := (Local.part Local.pairCorner).toDiagram)
    have : Fibration p := Canon.mapSpace.fibration_precomp _ hF
    let hK : IsSegalSpace
        (constSimplicialSpace (mapSpace (Local.part Local.pairCorner).toDiagram Z)) :=
      isSegalSpace_const _
    obtain ⟨i⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := hK) (p := ⟨p.app _ o⟩) (q := ⟨o'⟩) ho'.symm
    obtain ⟨g, -, hg, he⟩ := exists_constSpace_arrow_lift p (HoPoint.arrow i.hom) o rfl
    have hg' : p.app (op ⦋0⦌) g.tgt = o' := congrArg HoArrow.tgt hg
    exact ⟨⟨g.tgt, he, .of_corner hF (hc _ he).1 (hc _ he).2
      (by rw [show oldCorner g.tgt = o' from hg']; exact hu)⟩, hc⟩

/-- Maps of diagrams keep the components with a unit. -/
theorem π₀_mk_postcomp_mem_unitConfigurations
    {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)} (φ : Z ⟶ Z')
    (hZ' : IsSymmetricMonoidalComplete (Functor.curry.obj Z'))
    {o : (mapSpace (Local.part Local.pairOld).toDiagram Z) _⦋0⦌}
    (ho : SSet.π₀.mk o ∈ unitConfigurations hZ) :
    SSet.π₀.mk ((mapSpace.postcomp _ φ).app (op ⦋0⦌) o) ∈ unitConfigurations hZ' := by
  obtain ⟨o', e, h⟩ := ho
  exact ⟨_, (SSet.mapπ₀_mk _ o').symm.trans
    ((congrArg (SSet.mapπ₀ (mapSpace.postcomp _ φ)) e).trans (SSet.mapπ₀_mk _ o)),
    h.postcomp φ hZ'⟩

end CobordismGeneral.Values
