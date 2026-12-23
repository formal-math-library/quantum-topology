/-
Units and counits of twisted standard sectors on composable pairs.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.TwistingUnitBraided
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.TwistingEnds
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.VerticalPairs
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalSectors.Pairs

/-!
# Units and counits on composable pairs

Twisted standard sectors on top of their inverses and the inverses on top of the sectors are
functors into composable pairs. Followed by vertical composition the unit and the counit are
isomorphisms to the vertical identities of the upper, resp. lower, defects, natural in the defect,
and they satisfy the triangle equations with the associator and the unitors.

## Main definitions

* `FieldTheoryResults.ConformalNets.Operations.Twisting.unitIso`,
  `FieldTheoryResults.ConformalNets.Operations.Twisting.counitIso`: the two isomorphisms.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.Twisting.triangle`,
  `FieldTheoryResults.ConformalNets.Operations.Twisting.triangle_inverse`: the triangle equations.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

open SectorObj (upperFunctor lowerFunctor)

namespace Operations.Twisting

variable {O : Operations} (T : O.Twisting)

/-- A sector lies on top of its inverse. -/
theorem functor_inverseFunctor :
    T.functor ⋙ lowerFunctor = T.inverseFunctor ⋙ upperFunctor :=
  T.functor_lower.trans T.inverseFunctor_upper.symm

/-- An inverse lies on top of its sector. -/
theorem inverseFunctor_functor :
    T.inverseFunctor ⋙ lowerFunctor = T.functor ⋙ upperFunctor :=
  T.inverseFunctor_lower.trans T.functor_upper.symm

/-- The sectors on top of their inverses. -/
abbrev unitPairs : DefectObj ⥤ SectorPairs :=
  StrictPullback.lift T.functor T.inverseFunctor T.functor_inverseFunctor

/-- The inverses on top of their sectors. -/
abbrev counitPairs : DefectObj ⥤ SectorPairs :=
  StrictPullback.lift T.inverseFunctor T.functor T.inverseFunctor_functor

/-- The unit is natural on composites. -/
theorem unitIso_natural {X Y : DefectObj} (f : X ⟶ Y) :
    (T.unitPairs ⋙ O.vertFunctor).map f ≫ (T.unit Y.defect).hom =
      (T.unit X.defect).hom ≫ (T.functor ⋙ upperFunctor ⋙ O.vacuumFunctor).map f := by
  obtain ⟨hu, hl, hv⟩ := O.vertMap_spec (T.functor.map f) (T.inverseFunctor.map f)
    (T.unitPairs.map f).w
  exact (T.unit_natural f (hu.trans (T.functor_map_spec f).1)
    (hl.trans (T.inverseFunctor_map_spec f).2.1) hv).trans (congrArg
      (fun q => (T.unit X.defect).hom ≫ O.vacuumFunctor.map q) (T.functor_map_spec f).1.symm)

/-- The counit is natural on composites. -/
theorem counitIso_natural {X Y : DefectObj} (f : X ⟶ Y) :
    (T.counitPairs ⋙ O.vertFunctor).map f ≫ (T.counit Y.defect).hom =
      (T.counit X.defect).hom ≫ (T.functor ⋙ lowerFunctor ⋙ O.vacuumFunctor).map f := by
  obtain ⟨hu, hl, hv⟩ := O.vertMap_spec (T.inverseFunctor.map f) (T.functor.map f)
    (T.counitPairs.map f).w
  exact (T.counit_natural f (hu.trans (T.inverseFunctor_map_spec f).1)
    (hl.trans (T.functor_map_spec f).2.1) hv).trans (congrArg
      (fun q => (T.counit X.defect).hom ≫ O.vacuumFunctor.map q) (T.functor_map_spec f).2.1.symm)

/-- **The unit as an isomorphism of functors.** -/
def unitIso : T.unitPairs ⋙ O.vertFunctor ≅ T.functor ⋙ upperFunctor ⋙ O.vacuumFunctor :=
  NatIso.ofComponents (fun X => T.unit X.defect) fun f => T.unitIso_natural f

/-- **The counit as an isomorphism of functors.** -/
def counitIso : T.counitPairs ⋙ O.vertFunctor ≅ T.functor ⋙ lowerFunctor ⋙ O.vacuumFunctor :=
  NatIso.ofComponents (fun X => T.counit X.defect) fun f => T.counitIso_natural f

/-- **The first triangle equation**, for the values of vertical composition. -/
theorem triangle {A B : FiniteNet} (D : Defect A B) {a t b}
    (ha : O.IsAssociatorIso (T.sector D) (T.inverse D) (T.sector D) a)
    (ht : O.IsTopUnit (T.sector D) t) (hb : O.IsBottomUnit (T.sector D) b)
    (w : lowerFunctor.map (T.unit D).hom ≫ eqToHom rfl =
      eqToHom rfl ≫ upperFunctor.map (𝟙 (T.obj ⟨A, B, D⟩)))
    (w' : lowerFunctor.map (𝟙 (T.obj ⟨A, B, D⟩)) ≫ eqToHom rfl =
      eqToHom rfl ≫ upperFunctor.map (T.counit D).hom) :
    a.hom ≫ O.vertMap rfl rfl (𝟙 (T.obj ⟨A, B, D⟩)) (T.counit D).hom w' ≫ b.hom =
      O.vertMap rfl rfl (T.unit D).hom (𝟙 (T.obj ⟨A, B, D⟩)) w ≫ t.hom := by
  obtain ⟨hku, hkl, hk⟩ := O.vertMap_spec _ _ w
  obtain ⟨hlu, hll, hl⟩ := O.vertMap_spec _ _ w'
  exact IsTwistUnit.triangle (T.collapse_bijective D) (T.isUpperTwist D) (T.isLowerTwist D)
    (T.isTwistUnit D) (T.isTwistCounit D) ha ht hb (hku.trans (T.isTwistUnit D).1) hkl hk
    hlu (hll.trans (T.isTwistCounit D).2.1) hl

/-- **The second triangle equation**, for the values of vertical composition. -/
theorem triangle_inverse {A B : FiniteNet} (D : Defect A B) {a t b}
    (ha : O.IsAssociatorIso (T.inverse D) (T.sector D) (T.inverse D) a)
    (ht : O.IsTopUnit (T.inverse D) t) (hb : O.IsBottomUnit (T.inverse D) b)
    (w : lowerFunctor.map (T.counit D).hom ≫ eqToHom rfl =
      eqToHom rfl ≫ upperFunctor.map (𝟙 (T.inverseObj ⟨A, B, D⟩)))
    (w' : lowerFunctor.map (𝟙 (T.inverseObj ⟨A, B, D⟩)) ≫ eqToHom rfl =
      eqToHom rfl ≫ upperFunctor.map (T.unit D).hom) :
    a.hom ≫ O.vertMap rfl rfl (𝟙 (T.inverseObj ⟨A, B, D⟩)) (T.unit D).hom w' ≫ b.hom =
      O.vertMap rfl rfl (T.counit D).hom (𝟙 (T.inverseObj ⟨A, B, D⟩)) w ≫ t.hom := by
  obtain ⟨hku, hkl, hk⟩ := O.vertMap_spec _ _ w
  obtain ⟨hlu, hll, hl⟩ := O.vertMap_spec _ _ w'
  exact IsTwistUnit.triangle_inverse (T.collapse_bijective D) (T.isUpperTwist D) (T.isLowerTwist D)
    (T.isTwistUnit D) (T.isTwistCounit D) ha ht hb (hku.trans (T.isTwistCounit D).1) hkl hk
    hlu (hll.trans (T.isTwistUnit D).2.1) hl

end Operations.Twisting

end FieldTheoryResults.ConformalNets

end
