import Canon.Lemmas.ClassicalLanglands.SixOperations.StalkInverseImage
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageModules

/-!
# Inverse image of rings along a composite

For `f : X ⟶ Y` and `g : Y ⟶ Z` the sheaves of rings `f⁻¹g⁻¹P` and `(gf)⁻¹P` are isomorphic by
the values of germs, compatibly with the units, so the direct image of modules along `gf` is the
composite of those along `f` and `g`.

* `ClassicalLanglands.inverseImageRingCompIso`: `f⁻¹g⁻¹P ≅ (gf)⁻¹P`.
* `ClassicalLanglands.inverseImagePushforwardCompIso`: `(gf)_* ≅ g_* f_*` on modules.
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite

namespace ClassicalLanglands

variable {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)

section

variable (P : TopCat.Presheaf RingCat.{u} Z) (U : Opens X)

/-- The values of a family of germs of `g⁻¹P`. -/
def germsCompHom :
    germSubring f (inverseImageRing g P).obj U →+* germSubring (f ≫ g) P U :=
  RingHom.codRestrict
    (RingHom.pi fun x : U => (inverseImageStalkEquiv g P (f x.1)).toRingHom.comp
      ((Pi.evalRingHom _ x).comp (germSubring f (inverseImageRing g P).obj U).subtype))
    _ fun s x hx => by
    obtain ⟨W, V, t, hxW, hU, hV, he⟩ := s.2 x hx
    obtain ⟨W', V', r, hxW', hW'V, hW', he'⟩ := (t : germSubring g P V).2 (f x) (hV hxW)
    refine ⟨W ⊓ (Opens.map f).obj W', V', r, ⟨hxW, hxW'⟩, inf_le_left.trans hU,
      fun y hy => hW' hy.2, fun y hy => ?_⟩
    exact ((congrArg (inverseImageStalkEquiv g P (f y)) (he y hy.1)).trans
      (inverseImageStalkEquiv_germ g P (f y) (hV hy.1) t)).trans (he' (f y) hy.2)

theorem bijective_germsCompHom : Function.Bijective (germsCompHom f g P U) := by
  refine ⟨fun s t h => Subtype.ext (funext fun x => (inverseImageStalkEquiv g P (f x.1)).injective
    (congrArg (fun s : germSubring (f ≫ g) P U => s.1 x) h)), fun s => ?_⟩
  refine ⟨⟨fun x => (inverseImageStalkEquiv g P (f x.1)).symm (s.1 x), fun x hx => ?_⟩,
    Subtype.ext (funext fun x => (inverseImageStalkEquiv g P (f x.1)).apply_symm_apply _)⟩
  obtain ⟨W, V, r, hxW, hU, hV, he⟩ := s.2 x hx
  exact ⟨W, (Opens.map g).obj V, toGerms le_rfl r, hxW, hU, hV, fun y hy =>
    (congrArg (inverseImageStalkEquiv g P (f y)).symm (he y hy)).trans
      (inverseImageStalkEquiv_symm_germ g P (f y) le_rfl (hV hy) r)⟩

end

/-- `f⁻¹g⁻¹P ≅ (gf)⁻¹P`. -/
def inverseImageRingCompIso (P : TopCat.Presheaf RingCat.{u} Z) :
    inverseImageRing f (inverseImageRing g P).obj ≅ inverseImageRing (f ≫ g) P :=
  ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun U => (RingEquiv.ofBijective _ (bijective_germsCompHom f g P U.unop)).toRingCatIso)
    fun _ => RingCat.hom_ext (RingHom.ext fun _ => rfl))

lemma inverseImageRingUnit_comp (P : TopCat.Presheaf RingCat.{u} Z) (V : Opens Z)
    (r : P.obj (op V)) :
    (inverseImageRingCompIso f g P).hom.hom.app (op ((Opens.map f).obj ((Opens.map g).obj V)))
        (((inverseImageRingUnit f (inverseImageRing g P).obj).app (op ((Opens.map g).obj V))).hom
          (((inverseImageRingUnit g P).app (op V)).hom r)) =
      ((inverseImageRingUnit (f ≫ g) P).app (op V)).hom r :=
  Subtype.ext (funext fun x => inverseImageStalkEquiv_germ g P (f x.1) x.2 (toGerms le_rfl r))

variable (R : Sheaf (Opens.grothendieckTopology Z) RingCat.{u})

/-- Restriction of scalars from `(gf)⁻¹R` to `f⁻¹g⁻¹R`. -/
abbrev restrictScalarsComp : SheafOfModules.{u} (inverseImageRing (f ≫ g) R.obj) ⥤
    SheafOfModules.{u} (inverseImageRing f (inverseImageRing g R.obj).obj) :=
  SheafOfModules.pushforward.{u} (F := 𝟭 (Opens X)) (inverseImageRingCompIso f g R.obj).hom

section

variable {C : Type*} [Category* C] {J : GrothendieckTopology C} {S T : Sheaf J RingCat.{u}}

/-- The first condition of `SheafOfModules.pushforwardPushforwardEquivalence` for an isomorphism
of sheaves of rings on one site. -/
private def CounitLaw (e : S ≅ T) : Prop :=
  letI : (CategoryTheory.Equivalence.refl (C := C)).functor.IsContinuous J J :=
    inferInstanceAs ((𝟭 C).IsContinuous J J)
  letI : (CategoryTheory.Equivalence.refl (C := C)).inverse.IsContinuous J J :=
    inferInstanceAs ((𝟭 C).IsContinuous J J)
  let φ : S ⟶ ((CategoryTheory.Equivalence.refl (C := C)).functor.sheafPushforwardContinuous
    RingCat.{u} J J).obj T := e.hom
  let ψ : T ⟶ ((CategoryTheory.Equivalence.refl (C := C)).inverse.sheafPushforwardContinuous
    RingCat.{u} J J).obj S := e.inv
  Functor.whiskerRight (NatTrans.op (CategoryTheory.Equivalence.refl (C := C)).counit) T.obj =
    ψ.hom ≫ (CategoryTheory.Equivalence.refl (C := C)).inverse.op.whiskerLeft φ.hom

/-- The second condition. -/
private def UnitLaw (e : S ≅ T) : Prop :=
  letI : (CategoryTheory.Equivalence.refl (C := C)).functor.IsContinuous J J :=
    inferInstanceAs ((𝟭 C).IsContinuous J J)
  letI : (CategoryTheory.Equivalence.refl (C := C)).inverse.IsContinuous J J :=
    inferInstanceAs ((𝟭 C).IsContinuous J J)
  let φ : S ⟶ ((CategoryTheory.Equivalence.refl (C := C)).functor.sheafPushforwardContinuous
    RingCat.{u} J J).obj T := e.hom
  let ψ : T ⟶ ((CategoryTheory.Equivalence.refl (C := C)).inverse.sheafPushforwardContinuous
    RingCat.{u} J J).obj S := e.inv
  φ.hom ≫ (CategoryTheory.Equivalence.refl (C := C)).functor.op.whiskerLeft ψ.hom ≫
    Functor.whiskerRight (NatTrans.op (CategoryTheory.Equivalence.refl (C := C)).unit) S.obj =
      𝟙 S.obj

private lemma counitLaw (e : S ≅ T) : CounitLaw e := by
  refine NatTrans.ext (funext fun U => ?_)
  exact (T.obj.map_id U).trans (congrArg (fun h => h.hom.app U) e.inv_hom_id).symm

private lemma unitLaw (e : S ≅ T) : UnitLaw e := by
  refine NatTrans.ext (funext fun U => ?_)
  exact (congrArg (fun h => e.hom.hom.app U ≫ e.inv.hom.app U ≫ h) (S.obj.map_id U)).trans
    ((congrArg (fun h => e.hom.hom.app U ≫ h) (Category.comp_id _)).trans
      (congrArg (fun h => h.hom.app U) e.hom_inv_id))

end

/-- Restriction of scalars along `f⁻¹g⁻¹R ≅ (gf)⁻¹R` is an equivalence. -/
def restrictScalarsCompEquivalence :
    SheafOfModules.{u} (inverseImageRing (f ≫ g) R.obj) ≌
      SheafOfModules.{u} (inverseImageRing f (inverseImageRing g R.obj).obj) :=
  letI : (CategoryTheory.Equivalence.refl (C := Opens X)).functor.IsContinuous
      (Opens.grothendieckTopology X) (Opens.grothendieckTopology X) :=
    inferInstanceAs ((𝟭 (Opens X)).IsContinuous _ _)
  letI : (CategoryTheory.Equivalence.refl (C := Opens X)).inverse.IsContinuous
      (Opens.grothendieckTopology X) (Opens.grothendieckTopology X) :=
    inferInstanceAs ((𝟭 (Opens X)).IsContinuous _ _)
  SheafOfModules.pushforwardPushforwardEquivalence CategoryTheory.Equivalence.refl
    (inverseImageRingCompIso f g R.obj).hom (inverseImageRingCompIso f g R.obj).inv
    (counitLaw (inverseImageRingCompIso f g R.obj)) (unitLaw (inverseImageRingCompIso f g R.obj))

instance : (restrictScalarsComp f g R).IsEquivalence :=
  inferInstanceAs (restrictScalarsCompEquivalence f g R).functor.IsEquivalence

instance : (restrictScalarsComp f g R).Additive where
  map_add := rfl

/-- A scalar acts on the sections over the preimage of an open through either unit. -/
lemma inverseImageRingUnit_comp_smul (M : SheafOfModules.{u} (inverseImageRing (f ≫ g) R.obj))
    (V : (Opens Z)ᵒᵖ) (r : R.obj.obj V)
    (m : M.val.obj (op ((Opens.map f).obj ((Opens.map g).obj V.unop)))) :
    ((inverseImageRingCompIso f g R.obj).hom.hom.app
        (op ((Opens.map f).obj ((Opens.map g).obj V.unop)))
      (((inverseImageRingUnit f (inverseImageRing g R.obj).obj).app
        (op ((Opens.map g).obj V.unop))).hom (((inverseImageRingUnit g R.obj).app V).hom r))) • m =
      (show (inverseImageRing (f ≫ g) R.obj).obj.obj
        (op ((Opens.map f).obj ((Opens.map g).obj V.unop)))
        from ((inverseImageRingUnit (f ≫ g) R.obj).app V).hom r) • m :=
  congrArg (· • m) (inverseImageRingUnit_comp f g R.obj V.unop r)

/-- The direct image along a composite is the composite of the direct images. -/
def inverseImagePushforwardCompIso :
    inverseImagePushforward (f ≫ g) R ≅
      restrictScalarsComp f g R ⋙ inverseImagePushforward f (inverseImageRing g R.obj) ⋙
        inverseImagePushforward g R :=
  NatIso.ofComponents (fun M =>
    { hom := ⟨PresheafOfModules.homMk
          { app := fun V => AddCommGrpCat.ofHom (AddMonoidHom.id
            (M.val.obj (op ((Opens.map f).obj ((Opens.map g).obj V.unop)))))
            naturality := fun _ _ _ => rfl }
        fun V r m => (inverseImageRingUnit_comp_smul f g R M V r m).symm⟩
      inv := ⟨PresheafOfModules.homMk
          { app := fun V => AddCommGrpCat.ofHom (AddMonoidHom.id
            (M.val.obj (op ((Opens.map f).obj ((Opens.map g).obj V.unop)))))
            naturality := fun _ _ _ => rfl }
        fun V r m => inverseImageRingUnit_comp_smul f g R M V r m⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }) fun _ => rfl

end ClassicalLanglands
