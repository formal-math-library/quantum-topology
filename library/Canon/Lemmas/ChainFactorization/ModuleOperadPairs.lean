import Canon.ChainFactorization.HigherCentre.LeftModules
import Canon.Lemmas.Checks.ChainFactorization.ModuleEnvelope
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CoherentNerveDiscrete
import Canon.Lemmas.InfinityCat.NerveFullSubcategory
import Canon.Lemmas.SSet.NerveCocartesianEdge

/-!
# The left module operad inside its envelope

The families with one point in each member, inside the symmetric monoidal envelope of the left
module operad, are the left module operad of the pairs `(⟨n⟩, S)`.

## Main result

* `ChainFactorization.exists_isEquivalence_moduleOperad`: the equivalence, over pointed finite sets.
-/

universe u

open CategoryTheory InfinityCat SSet

noncomputable section

namespace ChainFactorization

namespace ModuleFamily

/-- The families with one point in each member. -/
abbrev isUnary : ObjectProperty ModuleFamily.{u} := fun X => Function.Bijective X.index

/-- An object of the left module operad, as the family of its points. -/
def ofPair : leftModuleOperad.Pair ⥤ isUnary.{u}.FullSubcategory where
  obj x := ⟨⟨x.1, x, id⟩, Function.bijective_id⟩
  map f := ObjectProperty.homMk ⟨(f, f.map), fun _ => Option.map_id'.symm ▸ rfl⟩

instance : ofPair.{u}.Faithful :=
  ⟨fun h => congrArg (fun φ => φ.hom.1.1) h⟩

instance : ofPair.{u}.Full :=
  ⟨fun g => ⟨g.hom.1.1, ObjectProperty.hom_ext _ (Subtype.ext (Prod.ext rfl
    (funext fun i => ((g.hom.2 i).trans (Option.map_id' ▸ rfl)).symm)))⟩⟩

instance : ofPair.{u}.EssSurj :=
  ⟨fun X => by
    let e := Equiv.ofBijective X.obj.index X.property
    have h : 𝟙 X.obj.points ≫ 𝟙 X.obj.points = 𝟙 _ := Category.comp_id _
    exact ⟨X.obj.points, ⟨{
      hom := ObjectProperty.homMk
        ⟨(leftModuleOperad.Pair.Hom.id _, fun i => some (e i)), fun _ => rfl⟩
      inv := ObjectProperty.homMk
        ⟨(leftModuleOperad.Pair.Hom.id _, fun i => some (e.symm i)),
          fun i => congrArg some (e.symm_apply_apply i)⟩
      hom_inv_id := ObjectProperty.hom_ext _ (Subtype.ext (Prod.ext h
        (funext fun i => congrArg some (e.symm_apply_apply i))))
      inv_hom_id := ObjectProperty.hom_ext _ (Subtype.ext (Prod.ext h
        (funext fun i => congrArg some (e.apply_symm_apply i)))) }⟩⟩⟩

instance : ofPair.{u}.IsEquivalence where

end ModuleFamily

attribute [local instance] uliftCategory in
/-- The families with one point in each member are the left module operad: the two are equivalent
over pointed finite sets. -/
theorem exists_isEquivalence_moduleOperad :
    ∃ e : SSet.uliftFunctor.{u}.obj (nerve leftModuleOperad.Pair) ⟶ (moduleOperad.{u} : SSet.{u}),
      IsEquivalence e ∧ e ≫ moduleOperad.proj ≫ nfinIso.hom = lmPointed := by
  let E : ULift.{u} leftModuleOperad.Pair ≌ ModuleFamily.isUnary.{u}.FullSubcategory :=
    ULift.equivalence.symm.trans ModuleFamily.ofPair.asEquivalence
  exact ⟨_, (CoherentNerve.isEquivalence_nerveMap E).iso_comp_iso
    ⟨nerveULiftInv _, nerveULiftHom _, nerveULiftInv_hom _, rfl⟩
    ⟨nerveToFull _, fullToNerve _, nerveToFull_fullToNerve _, fullToNerve_nerveToFull _⟩, rfl⟩

end ChainFactorization
