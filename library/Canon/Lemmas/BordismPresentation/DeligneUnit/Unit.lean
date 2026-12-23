/-
The unitors of the Deligne product.
-/
import Canon.Lemmas.DeligneMonoidal.Pentagonator
import Canon.Lemmas.BordismPresentation.DeligneUnit.UnitObject

/-!
# The unitors of the Deligne product

`DeligneUnit.leftHom` sends `1 ⊠ y` to `y` and `DeligneUnit.rightHom` sends `y ⊠ 1` to `y`,
for the unit category with morphisms in any universe; with the functors `y ↦ 1 ⊠ y` and
`y ↦ y ⊠ 1` they form adjoint equivalences of homomorphisms whose cells are identities on pure
tensors.
-/

universe v u

open CategoryTheory Bicategory Limits TensorCat
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory.FinSemisimpleLinCat CategoryTheory.FinSemisimpleLinCat.Deligne

namespace BordismPresentation.DeligneUnit

variable {k : Type} [Field k] [IsAlgClosed k] {C C' : FinSemisimpleLinCat.{0, v, u} k}

/-- The family `y ↦ y ⊠ 1`. -/
noncomputable abbrev pureRight (C : FinSemisimpleLinCat.{0, v, u} k) :
    C.carrier ⥤ (prodObj C (unitCat k)).carrier :=
  tens (𝟭 C.carrier) ((Functor.const C.carrier).obj (one k))

/-- The family `y ↦ y ⊠ 1` is dense. -/
theorem denseRight (C : FinSemisimpleLinCat.{0, v, u} k) : IsLinearDense k (pureRight C) := by
  have hd := DeligneSum.isLinearDense_prod (C := C.carrier) (D := (unitCat.{v, u} k).carrier)
    (IsLinearDense.id (k := k) (C := C.carrier)) (isLinearDense_one k)
  intro E _ _ _ F G _ _ _ _
  refine ⟨fun α β h => hd.ext fun ⟨y, ⟨⟨⟩⟩⟩ => congrArg (fun t => NatTrans.app t y) h, fun τ => ?_⟩
  refine ⟨hd.lift { app := fun p => τ.app p.1, naturality := ?_ }, ?_⟩
  · rintro ⟨y, ⟨⟨⟩⟩⟩ ⟨y', ⟨⟨⟩⟩⟩ f
    have e : (DeligneSum.box k C.carrier (unitCat k).carrier).map
        (((𝟭 C.carrier).prod
          (Functor.fromPUnit (Deligne.Line.pt : Line.{v, u} k) ⋙ FinSum.embedding _)).map f) =
        (pureRight C).map f.1 :=
      congrArg (DeligneSum.box k C.carrier (unitCat k).carrier).map
        (Prod.ext rfl ((FinSum.embedding (Line.{v, u} k)).map_id Deligne.Line.pt))
    exact ((congrArg (fun t => F.map t ≫ _) e).trans (τ.naturality f.1)).trans
      (congrArg (fun t => _ ≫ G.map t) e).symm
  · ext y
    exact hd.lift_app _ (y, ⟨⟨⟩⟩)

/-- The functor of the line which sends the point to the identity and a scalar `a` to `a • 𝟙`. -/
noncomputable def lineAct (C : FinSemisimpleLinCat.{0, v, u} k) :
    Line.{v, u} k ⥤ C.carrier ⥤ C.carrier where
  obj _ := 𝟭 C.carrier
  map a := a.down • 𝟙 (𝟭 C.carrier)
  map_id _ := one_smul k _
  map_comp a b := by
    rw [Linear.smul_comp, Category.id_comp, smul_smul]
    rfl

instance lineAct_additive (C : FinSemisimpleLinCat.{0, v, u} k) : (lineAct C).Additive where
  map_add {_ _ a b} := add_smul a.down b.down _

instance lineAct_linear (C : FinSemisimpleLinCat.{0, v, u} k) : (lineAct C).Linear k where
  map_smul a r := mul_smul r a.down _

/-- The bilinear action `(a, y) ↦ a y` of the unit category. -/
noncomputable abbrev actBilin (C : FinSemisimpleLinCat.{0, v, u} k) :
    (unitCat k).carrier ⥤ C.carrier ⥤ C.carrier :=
  FinSum.lift (lineAct C)

instance actBilin_bilinear (C : FinSemisimpleLinCat.{0, v, u} k) :
    IsBilinearCurried k (actBilin C) :=
  isBilinearCurried_of_single _ (fun _ => inferInstanceAs (𝟭 C.carrier).Additive)
    (fun _ => inferInstanceAs ((𝟭 C.carrier).Linear k))

/-- The left unitor `1 ⊠ y ↦ y`. -/
noncomputable def leftHom (C : FinSemisimpleLinCat.{0, v, u} k) : prodObj (unitCat k) C ⟶ C :=
  extendHom (actBilin C)

/-- The right unitor `y ⊠ 1 ↦ y`. -/
noncomputable def rightHom (C : FinSemisimpleLinCat.{0, v, u} k) : prodObj C (unitCat k) ⟶ C :=
  extendHom (actBilin C).flip

/-- The inverse left unitor `y ↦ 1 ⊠ y`. -/
noncomputable def leftInvHom (C : FinSemisimpleLinCat.{0, v, u} k) :
    C ⟶ prodObj (unitCat k) C where
  functor := (DeligneSum.boxCurried k (unitCat k).carrier C.carrier).obj (one k)
  additive := IsBilinearCurried.additive_obj (k := k) _ _
  linear := IsBilinearCurried.linear_obj (k := k) _ _

/-- The inverse right unitor `y ↦ y ⊠ 1`. -/
noncomputable def rightInvHom (C : FinSemisimpleLinCat.{0, v, u} k) :
    C ⟶ prodObj C (unitCat k) where
  functor := (DeligneSum.boxCurried k C.carrier (unitCat k).carrier).flip.obj (one k)
  additive := IsBilinearCurried.additive_obj (k := k) _ _
  linear := IsBilinearCurried.linear_obj (k := k) _ _

instance leftHom_additive : (leftHom C).functor.Additive := Hom.additive _

instance leftHom_linear : (leftHom C).functor.Linear k := Hom.linear _

instance rightHom_additive : (rightHom C).functor.Additive := Hom.additive _

instance rightHom_linear : (rightHom C).functor.Linear k := Hom.linear _

instance leftInvHom_additive : (leftInvHom C).functor.Additive := Hom.additive _

instance leftInvHom_linear : (leftInvHom C).functor.Linear k := Hom.linear _

instance rightInvHom_additive : (rightInvHom C).functor.Additive := Hom.additive _

instance rightInvHom_linear : (rightInvHom C).functor.Linear k := Hom.linear _

variable {I : Type u} [Category.{v} I]

/-- The left unitor on a pure tensor of a morphism. -/
theorem leftHom_map_box {y y' : C} (g : y ⟶ y') :
    (leftHom C).functor.map
        ((DeligneSum.box k (unitCat k).carrier C.carrier).map (Prod.mkHom (𝟙 (one k)) g)) = g := by
  refine (DeligneSum.extend_map_box (actBilin C) (𝟙 (one k)) g).trans ?_
  rw [(actBilin C).map_id]
  exact Category.id_comp _

/-- The right unitor on a pure tensor of a morphism. -/
theorem rightHom_map_box {y y' : C} (g : y ⟶ y') :
    (rightHom C).functor.map
        ((DeligneSum.box k C.carrier (unitCat k).carrier).map (Prod.mkHom g (𝟙 (one k)))) = g := by
  refine (DeligneSum.extend_map_box (actBilin C).flip g (𝟙 (one k))).trans ?_
  rw [((actBilin C).flip.obj y').map_id]
  exact Category.comp_id _

instance mapsToLeftHom (P : I ⥤ C.carrier) :
    MapsTo (leftHom C) (tens ((Functor.const I).obj (one k)) P) P :=
  ⟨CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f =>
    (leftHom_map_box (P.map f)).trans ((Category.id_comp _).trans (Category.comp_id _)).symm⟩

instance mapsToRightHom (P : I ⥤ C.carrier) :
    MapsTo (rightHom C) (tens P ((Functor.const I).obj (one k))) P :=
  ⟨CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f =>
    (rightHom_map_box (P.map f)).trans ((Category.id_comp _).trans (Category.comp_id _)).symm⟩

instance mapsToLeftInvHom (P : I ⥤ C.carrier) :
    MapsTo (leftInvHom C) P (tens ((Functor.const I).obj (one k)) P) :=
  ⟨rfl⟩

instance mapsToRightInvHom (P : I ⥤ C.carrier) :
    MapsTo (rightInvHom C) P (tens P ((Functor.const I).obj (one k))) :=
  ⟨rfl⟩

/-- The naturality cell of the left unitor. -/
noncomputable def leftNatIso (f : C ⟶ C') :
    tensorHom (𝟙 (unitCat k)) f ≫ leftHom C' ≅ leftHom C ≫ f :=
  pureIso (denseLeft C) _ _

/-- The naturality cell of the inverse left unitor. -/
noncomputable def leftInvNatIso (f : C ⟶ C') :
    f ≫ leftInvHom C' ≅ leftInvHom C ≫ tensorHom (𝟙 (unitCat k)) f :=
  pureIso IsLinearDense.id _ _

/-- The naturality cell of the right unitor. -/
noncomputable def rightNatIso (f : C ⟶ C') :
    tensorHom f (𝟙 (unitCat k)) ≫ rightHom C' ≅ rightHom C ≫ f :=
  pureIso (denseRight C) _ _

/-- The naturality cell of the inverse right unitor. -/
noncomputable def rightInvNatIso (f : C ⟶ C') :
    f ≫ rightInvHom C' ≅ rightInvHom C ≫ tensorHom f (𝟙 (unitCat k)) :=
  pureIso IsLinearDense.id _ _

variable (C) in
/-- The unit of the left unitor. -/
noncomputable def leftUnit : 𝟙 (prodObj (unitCat k) C) ≅ leftHom C ≫ leftInvHom C :=
  pureIso (denseLeft C) _ _

variable (C) in
/-- The counit of the left unitor. -/
noncomputable def leftCounit : leftInvHom C ≫ leftHom C ≅ 𝟙 C :=
  pureIso IsLinearDense.id _ _

variable (C) in
/-- The unit of the right unitor. -/
noncomputable def rightUnit : 𝟙 (prodObj C (unitCat k)) ≅ rightHom C ≫ rightInvHom C :=
  pureIso (denseRight C) _ _

variable (C) in
/-- The counit of the right unitor. -/
noncomputable def rightCounit : rightInvHom C ≫ rightHom C ≅ 𝟙 C :=
  pureIso IsLinearDense.id _ _

variable (P : I ⥤ C.carrier)

theorem eqAlong_leftNatIso (f : C ⟶ C') :
    EqAlong (tens ((Functor.const I).obj (one k)) P) (leftNatIso f).hom := fun i =>
  eqAlong_pureIso (denseLeft C) _ _ (P.obj i)

theorem eqAlong_leftInvNatIso (f : C ⟶ C') : EqAlong P (leftInvNatIso f).hom := fun i =>
  eqAlong_pureIso IsLinearDense.id _ _ (P.obj i)

theorem eqAlong_rightNatIso (f : C ⟶ C') :
    EqAlong (tens P ((Functor.const I).obj (one k))) (rightNatIso f).hom := fun i =>
  eqAlong_pureIso (denseRight C) _ _ (P.obj i)

theorem eqAlong_rightInvNatIso (f : C ⟶ C') : EqAlong P (rightInvNatIso f).hom := fun i =>
  eqAlong_pureIso IsLinearDense.id _ _ (P.obj i)

theorem eqAlong_leftUnit :
    EqAlong (tens ((Functor.const I).obj (one k)) P) (leftUnit C).hom := fun i =>
  eqAlong_pureIso (denseLeft C) _ _ (P.obj i)

theorem eqAlong_leftCounit : EqAlong P (leftCounit C).hom := fun i =>
  eqAlong_pureIso IsLinearDense.id _ _ (P.obj i)

theorem eqAlong_rightUnit :
    EqAlong (tens P ((Functor.const I).obj (one k))) (rightUnit C).hom := fun i =>
  eqAlong_pureIso (denseRight C) _ _ (P.obj i)

theorem eqAlong_rightCounit : EqAlong P (rightCounit C).hom := fun i =>
  eqAlong_pureIso IsLinearDense.id _ _ (P.obj i)

theorem leftNatIso_app (f : C ⟶ C') (y : C) :
    NatTrans.app (leftNatIso f).hom
        ((DeligneSum.box k (unitCat k).carrier C.carrier).obj (one k, y)) = 𝟙 _ := by
  obtain ⟨_, e⟩ := eqAlong_pureIso (denseLeft C)
    (tensorHom (𝟙 (unitCat k)) f ≫ leftHom C') (leftHom C ≫ f) y
  exact e

theorem leftInvNatIso_app (f : C ⟶ C') (y : C) :
    NatTrans.app (leftInvNatIso f).hom y = 𝟙 _ := by
  obtain ⟨_, e⟩ := eqAlong_pureIso (IsLinearDense.id (k := k) (C := C.carrier))
    (f ≫ leftInvHom C') (leftInvHom C ≫ tensorHom (𝟙 (unitCat k)) f) y
  exact e

theorem rightNatIso_app (f : C ⟶ C') (y : C) :
    NatTrans.app (rightNatIso f).hom
        ((DeligneSum.box k C.carrier (unitCat k).carrier).obj (y, one k)) = 𝟙 _ := by
  obtain ⟨_, e⟩ := eqAlong_pureIso (denseRight C)
    (tensorHom f (𝟙 (unitCat k)) ≫ rightHom C') (rightHom C ≫ f) y
  exact e

theorem rightInvNatIso_app (f : C ⟶ C') (y : C) :
    NatTrans.app (rightInvNatIso f).hom y = 𝟙 _ := by
  obtain ⟨_, e⟩ := eqAlong_pureIso (IsLinearDense.id (k := k) (C := C.carrier))
    (f ≫ rightInvHom C') (rightInvHom C ≫ tensorHom f (𝟙 (unitCat k))) y
  exact e

section Naturality

variable {f g : C ⟶ C'} (η : f ⟶ g)

theorem leftNatIso_naturality :
    tensorHom₂ (𝟙 (𝟙 (unitCat k))) η ▷ leftHom C' ≫ (leftNatIso g).hom =
      (leftNatIso f).hom ≫ leftHom C ◁ η := by
  refine cell_ext (denseLeft C) fun y => ?_
  change (leftHom C').functor.map (NatTrans.app (tensorHom₂ (𝟙 (𝟙 (unitCat k))) η)
      ((DeligneSum.box k (unitCat k).carrier C.carrier).obj (one k, y))) ≫
    NatTrans.app (leftNatIso g).hom
        ((DeligneSum.box k (unitCat k).carrier C.carrier).obj (one k, y)) =
      NatTrans.app (leftNatIso f).hom
          ((DeligneSum.box k (unitCat k).carrier C.carrier).obj (one k, y)) ≫
        NatTrans.app η y
  rw [leftNatIso_app, leftNatIso_app]
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  exact (congrArg (leftHom C').functor.map (tensorHom₂_app (C := unitCat k) (C' := unitCat k)
      (F := 𝟙 (unitCat k)) (F' := 𝟙 (unitCat k)) (𝟙 _) η (one k) y)).trans
    (leftHom_map_box _)

theorem leftInvNatIso_naturality :
    η ▷ leftInvHom C' ≫ (leftInvNatIso g).hom =
      (leftInvNatIso f).hom ≫ leftInvHom C ◁ tensorHom₂ (𝟙 (𝟙 (unitCat k))) η := by
  refine cell_ext IsLinearDense.id fun y => ?_
  change (leftInvHom C').functor.map (NatTrans.app η y) ≫ NatTrans.app (leftInvNatIso g).hom y =
    NatTrans.app (leftInvNatIso f).hom y ≫ NatTrans.app (tensorHom₂ (𝟙 (𝟙 (unitCat k))) η)
      ((DeligneSum.box k (unitCat k).carrier C.carrier).obj (one k, y))
  rw [leftInvNatIso_app, leftInvNatIso_app]
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  exact (tensorHom₂_app (C := unitCat k) (C' := unitCat k)
      (F := 𝟙 (unitCat k)) (F' := 𝟙 (unitCat k)) (𝟙 _) η (one k) y).symm

theorem rightNatIso_naturality :
    tensorHom₂ η (𝟙 (𝟙 (unitCat k))) ▷ rightHom C' ≫ (rightNatIso g).hom =
      (rightNatIso f).hom ≫ rightHom C ◁ η := by
  refine cell_ext (denseRight C) fun y => ?_
  change (rightHom C').functor.map (NatTrans.app (tensorHom₂ η (𝟙 (𝟙 (unitCat k))))
      ((DeligneSum.box k C.carrier (unitCat k).carrier).obj (y, one k))) ≫
    NatTrans.app (rightNatIso g).hom
        ((DeligneSum.box k C.carrier (unitCat k).carrier).obj (y, one k)) =
      NatTrans.app (rightNatIso f).hom
          ((DeligneSum.box k C.carrier (unitCat k).carrier).obj (y, one k)) ≫
        NatTrans.app η y
  rw [rightNatIso_app, rightNatIso_app]
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  exact (congrArg (rightHom C').functor.map (tensorHom₂_app (D := unitCat k) (D' := unitCat k)
      (G := 𝟙 (unitCat k)) (G' := 𝟙 (unitCat k)) η (𝟙 _) y (one k))).trans
    (rightHom_map_box _)

theorem rightInvNatIso_naturality :
    η ▷ rightInvHom C' ≫ (rightInvNatIso g).hom =
      (rightInvNatIso f).hom ≫ rightInvHom C ◁ tensorHom₂ η (𝟙 (𝟙 (unitCat k))) := by
  refine cell_ext IsLinearDense.id fun y => ?_
  change (rightInvHom C').functor.map (NatTrans.app η y) ≫ NatTrans.app (rightInvNatIso g).hom y =
    NatTrans.app (rightInvNatIso f).hom y ≫ NatTrans.app (tensorHom₂ η (𝟙 (𝟙 (unitCat k))))
      ((DeligneSum.box k C.carrier (unitCat k).carrier).obj (y, one k))
  rw [rightInvNatIso_app, rightInvNatIso_app]
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  exact (tensorHom₂_app (D := unitCat k) (D' := unitCat k)
      (G := 𝟙 (unitCat k)) (G' := 𝟙 (unitCat k)) η (𝟙 _) y (one k)).symm

end Naturality

end BordismPresentation.DeligneUnit
