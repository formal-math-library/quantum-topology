import Canon.ClassicalLanglands.DModule.DirectImage
import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.InverseImageRing
import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.Restriction

/-!
# Modules over the inverse image of the differential operators along an open immersion

Since `j⁻¹D_Y = D_V` for an open immersion `j : V ⟶ Y`, modules over either are the same, and the
pushforward of `j⁻¹D_Y`-modules to `D_Y`-modules is right adjoint to restriction.

## Main definitions

* `ClassicalLanglands.toGermModules`, `ClassicalLanglands.toOperatorModules`: the equivalence.
* `ClassicalLanglands.restrictAlongPushforwardIso`: restricting along a map of sheaves of rings
  and pushing forward is one pushforward.
* `ClassicalLanglands.restrictGermModulesAdjunction`: restriction to `j⁻¹D_Y`-modules is left
  adjoint to the pushforward.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands

/-- Modules over a sheaf of rings as modules over another one along a map. -/
abbrev restrictAlong {T : TopCat.{u}} {A B : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}
    (φ : A ⟶ B) : SheafOfModules.{u} B ⥤ SheafOfModules.{u} A :=
  SheafOfModules.pushforward.{u} (F := 𝟭 (Opens T)) φ

/-- Along an isomorphism of sheaves of rings the two pushforwards of modules are adjoint. -/
def pushforwardIsoAdjunction {T : TopCat.{u}}
    {A B : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} (e : A ≅ B) :
    restrictAlong e.hom ⊣ restrictAlong e.inv :=
  SheafOfModules.pushforwardPushforwardAdj Adjunction.id e.hom e.inv
    (NatTrans.ext <| funext fun U => (B.obj.map_id U).trans
      (congrArg (fun φ : B ⟶ B => φ.hom.app U) e.inv_hom_id).symm)
    (NatTrans.ext <| funext fun U => (congrArg (e.hom.hom.app U ≫ ·)
      ((congrArg (e.inv.hom.app U ≫ ·) (A.obj.map_id U)).trans (Category.comp_id _))).trans
        (congrArg (fun φ : A ⟶ A => φ.hom.app U) e.hom_inv_id))

/-- A map of sheaves of rings as a map into the pushforward along the identity. -/
def toPushforwardId {T : TopCat.{u}} {A B : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}
    (φ : A ⟶ B) : A ⟶ ((Opens.map (𝟙 T)).sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology T) (Opens.grothendieckTopology T)).obj B :=
  φ

/-- Restriction of modules along a map is their pushforward along the identity. -/
def restrictAlongIso {T : TopCat.{u}} {A B : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}
    (φ : A ⟶ B) : restrictAlong φ ≅ SheafOfModules.pushforward.{u} (F := Opens.map (𝟙 T))
      (J := Opens.grothendieckTopology T) (K := Opens.grothendieckTopology T)
      (toPushforwardId φ) :=
  Iso.refl _

instance isIso_unit_pushforwardIsoAdjunction {T : TopCat.{u}}
    {A B : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} (e : A ≅ B) :
    IsIso (pushforwardIsoAdjunction e).unit := by
  suffices ∀ M, IsIso ((pushforwardIsoAdjunction e).unit.app M) from NatIso.isIso_of_isIso_app _
  intro M
  have (W : (Opens T)ᵒᵖ) : IsIso (((pushforwardIsoAdjunction e).unit.app M).val.app W) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact ConcreteCategory.bijective_of_isIso (M.val.presheaf.map (𝟙 W))
  have : IsIso ((SheafOfModules.forget _).map ((pushforwardIsoAdjunction e).unit.app M)) :=
    (PresheafOfModules.isoMk (fun W => asIso (((pushforwardIsoAdjunction e).unit.app M).val.app W))
      fun {_ _} i => ((pushforwardIsoAdjunction e).unit.app M).val.naturality i).isIso_hom
  exact isIso_of_reflects_iso _ (SheafOfModules.forget _)

/-- Restricting modules along a map of sheaves of rings and pushing them forward is one
pushforward. -/
def restrictAlongPushforwardIso {S T : TopCat.{u}} (g : S ⟶ T)
    {A B : Sheaf (Opens.grothendieckTopology S) RingCat.{u}}
    {C : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} (φ : A ⟶ B)
    (ψ : C ⟶ ((Opens.map g).sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology T) (Opens.grothendieckTopology S)).obj A)
    (χ : C ⟶ ((Opens.map g).sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology T) (Opens.grothendieckTopology S)).obj B)
    (h : ∀ (W : (Opens T)ᵒᵖ) (r : C.obj.obj W),
      φ.hom.app ((Opens.map g).op.obj W) (ψ.hom.app W r) = χ.hom.app W r) :
    restrictAlong φ ⋙ SheafOfModules.pushforward.{u} ψ ≅ SheafOfModules.pushforward.{u} χ :=
  letI := Functor.isContinuous_comp (Opens.map g) (𝟭 _)
    (Opens.grothendieckTopology T) (Opens.grothendieckTopology S) (Opens.grothendieckTopology S)
  SheafOfModules.pushforwardComp _ _ ≪≫ SheafOfModules.pushforwardCongr
    (ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun W =>
      RingCat.hom_ext (RingHom.ext fun r => h W r))

variable {k : Type u} [CommRing k] {V Y : Over (Spec (CommRingCat.of k))} (j : V ⟶ Y)
  [IsOpenImmersion j.left]

/-- The germs of operators, as a map into the pushforward along the identity. -/
def operatorsGermsHom : differentialOperatorSheaf V ⟶
    ((Opens.map (𝟙 V.left.toTopCat)).sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology V.left.toTopCat)
      (Opens.grothendieckTopology V.left.toTopCat)).obj
      (inverseImageRing j.left.base (differentialOperatorSheaf Y).obj) :=
  toPushforwardId (operatorsGermsIso j).hom

/-- `D_V`-modules as `j⁻¹D_Y`-modules. -/
def toGermModules : SheafOfModules.{u} (differentialOperatorSheaf V) ⥤
    SheafOfModules.{u} (inverseImageRing j.left.base (differentialOperatorSheaf Y).obj) :=
  restrictAlong (operatorsGermsIso j).inv

/-- `j⁻¹D_Y`-modules as `D_V`-modules. -/
def toOperatorModules :
    SheafOfModules.{u} (inverseImageRing j.left.base (differentialOperatorSheaf Y).obj) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf V) :=
  restrictAlong (operatorsGermsIso j).hom

instance additive_toGermModules : (toGermModules j).Additive where
  map_add := rfl

instance additive_toOperatorModules : (toOperatorModules j).Additive where
  map_add := rfl

/-- The two descriptions are inverse. -/
def toOperatorModulesAdjunction : toOperatorModules j ⊣ toGermModules j :=
  pushforwardIsoAdjunction (operatorsGermsIso j)

/-- The two descriptions are inverse, the other way. -/
def toGermModulesAdjunction : toGermModules j ⊣ toOperatorModules j :=
  pushforwardIsoAdjunction (operatorsGermsIso j).symm

/-- The germs pushforward is the other description. -/
def toOperatorModulesIso :
    toOperatorModules j ≅ SheafOfModules.pushforward.{u}
      (F := Opens.map (𝟙 V.left.toTopCat)) (J := Opens.grothendieckTopology V.left.toTopCat)
      (K := Opens.grothendieckTopology V.left.toTopCat) (operatorsGermsHom j) :=
  restrictAlongIso (operatorsGermsIso j).hom

instance isLeftAdjoint_toGermModules : (toGermModules j).IsLeftAdjoint :=
  (toGermModulesAdjunction j).isLeftAdjoint

instance isRightAdjoint_toGermModules : (toGermModules j).IsRightAdjoint :=
  (toOperatorModulesAdjunction j).isRightAdjoint

instance isLeftAdjoint_toOperatorModules : (toOperatorModules j).IsLeftAdjoint :=
  (toOperatorModulesAdjunction j).isLeftAdjoint

instance isRightAdjoint_toOperatorModules : (toOperatorModules j).IsRightAdjoint :=
  (toGermModulesAdjunction j).isRightAdjoint

/-- Pushing `j⁻¹D_Y`-modules to `Y` is pushing `D_V`-modules. -/
def pushforwardModulesOpenIso :
    toOperatorModules j ⋙ pushforwardDModules j ≅ pushforwardModules j :=
  restrictAlongPushforwardIso j.left.base (operatorsGermsIso j).hom (pullOperatorsHom j)
    (operatorsToPushforward j) fun W r =>
      operatorsGerms_pullOperators j (j.left.image_preimage_le W.unop) r

/-- Restriction to `j⁻¹D_Y`-modules is left adjoint to their pushforward. -/
def restrictGermModulesAdjunction :
    restrictDModules j ⋙ toGermModules j ⊣ pushforwardModules j :=
  ((restrictDModulesAdjunction j).comp (toGermModulesAdjunction j)).ofNatIsoRight
    (pushforwardModulesOpenIso j)

end ClassicalLanglands
