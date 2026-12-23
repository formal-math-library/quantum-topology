import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.FunctorialKoszulBaseChange
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.KoszulFunctor

/-!
# Base change of the Koszul duals of an equivariant graded module

Along a map of finite sets with nonempty source the Koszul dual of an equivariant graded module
over a cartesian bundle is extended by base change.

## Main results

* `DerivedGeometry.SupportConditions.EquivariantGraded.isBaseChangeMap_gradedActionMap`.
-/

universe u

open CategoryTheory

namespace DerivedGeometry.SupportConditions

namespace NerveModule

variable {U : FintypeCat.{0} ⥤ CommRingCat.{u}}

/-- A transition map of a cartesian module out of a nonempty set is a base change map. -/
theorem IsCartesian.isBaseChangeMap_transition {M : NerveModule U} (hM : IsCartesian M)
    {S T : FintypeCat.{0}} (f : S ⟶ T) (hS : Nonempty S) :
    (U.map f).hom.IsBaseChangeMap (transition M f) := by
  obtain ⟨s⟩ := hS
  have hb := hM.bijective_liftAddHom f s
  let e : (ModuleCat.extendScalars (U.map f).hom).obj ((eval U S).obj M) ≃+ (eval U T).obj M :=
    AddEquiv.ofBijective _ hb
  refine (ModuleCat.isBaseChangeMap_tmul (U.map f).hom ((eval U S).obj M)).of_addEquiv
    (RingEquiv.refl _) (RingEquiv.refl _) (fun _ => rfl) (AddEquiv.refl _) e (fun _ _ => rfl)
    (fun r z => ModuleCat.liftAddHom_smul ((restriction U f).app M) r z) fun x => ?_
  exact (one_smul _ (transition M f x)).symm.trans
    (ModuleCat.liftAddHom_tmul ((restriction U f).app M) 1 x).symm

end NerveModule

namespace EquivariantGraded

open NerveModule

variable {U : FintypeCat.{0} ⥤ CommRingCat.{u}} {E : NerveModule U} (M : EquivariantGraded E)

/-- **The Koszul duals of an equivariant graded module are extended by base change.** -/
theorem isBaseChangeMap_gradedActionMap (hE : IsCartesian E) {S T : FintypeCat.{0}} (f : S ⟶ T)
    (hS : Nonempty S) (hT : Nonempty T) :
    (U.map f).hom.IsBaseChangeMap (M.gradedActionMap f hS hT).carrierMap.toAddMonoidHom :=
  (M.gradedActionMap f hS hT).isBaseChangeMap_carrierMap
    (hE.isBaseChangeMap_transition f hS) fun m => (M.isCartesian m).isBaseChangeMap_transition f hS

end EquivariantGraded

end DerivedGeometry.SupportConditions
