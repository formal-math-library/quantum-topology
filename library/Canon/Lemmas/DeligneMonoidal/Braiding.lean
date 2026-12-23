/-
The braiding of the Deligne product.
-/
import Canon.Lemmas.DeligneMonoidal.Pentagonator
import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric

/-!
# The exchange of the factors of a Deligne product

`Deligne.braidHom` sends `x ⊠ y` to `y ⊠ x`.  It is its own inverse on pure tensors, so it gives
a braiding, an adjoint equivalence between `⊠` and the opposite product, whose unit and counit
are identities there.
-/

universe w v u

open CategoryTheory Bicategory Limits TensorCat
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.FinSemisimpleLinCat.Deligne

variable {k : Type w} [Field k] [IsAlgClosed k] {C D C' D' : FinSemisimpleLinCat.{w, v, u} k}

variable (C D) in
/-- The exchange `C ⊠ D ⟶ D ⊠ C` of the factors. -/
noncomputable def braidHom : prodObj C D ⟶ prodObj D C :=
  extendHom (DeligneSum.boxCurried k D.carrier C.carrier).flip

instance braidHom_additive : (braidHom C D).functor.Additive := Hom.additive _

instance braidHom_linear : (braidHom C D).functor.Linear k := Hom.linear _

variable {x x' : C} {y y' : D}

/-- The exchange on a pure tensor of morphisms. -/
theorem braidHom_map_box (f : x ⟶ x') (g : y ⟶ y') :
    (braidHom C D).functor.map ((DeligneSum.box k C.carrier D.carrier).map (Prod.mkHom f g)) =
      (DeligneSum.box k D.carrier C.carrier).map (Prod.mkHom g f) := by
  refine (DeligneSum.extend_map_box (DeligneSum.boxCurried k D.carrier C.carrier).flip f g).trans ?_
  change (DeligneSum.box k D.carrier C.carrier).map (Prod.mkHom (𝟙 y) f) ≫
      (DeligneSum.box k D.carrier C.carrier).map (Prod.mkHom g (𝟙 x')) = _
  rw [← Functor.map_comp]
  simp

variable {I : Type u} [Category.{v} I]

instance mapsToBraidHom (P : I ⥤ C.carrier) (Q : I ⥤ D.carrier) :
    MapsTo (braidHom C D) (tens P Q) (tens Q P) :=
  ⟨CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f =>
    (braidHom_map_box (P.map f) (Q.map f)).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm⟩

/-- The naturality cell of the exchange. -/
noncomputable def braidNatIso (f : C ⟶ C') (g : D ⟶ D') :
    tensorHom f g ≫ braidHom C' D' ≅ braidHom C D ≫ tensorHom g f :=
  pureIso dense₂ _ _

variable (C D) in
/-- The unit `𝟙 ≅ b ≫ b⁻¹` of the exchange. -/
noncomputable def braidUnit : 𝟙 (prodObj C D) ≅ braidHom C D ≫ braidHom D C :=
  pureIso dense₂ _ _

variable (C D) in
/-- The counit `b⁻¹ ≫ b ≅ 𝟙` of the exchange. -/
noncomputable def braidCounit : braidHom D C ≫ braidHom C D ≅ 𝟙 (prodObj D C) :=
  pureIso dense₂ _ _

theorem eqAlong_braidNatIso (f : C ⟶ C') (g : D ⟶ D') (P : I ⥤ C.carrier) (Q : I ⥤ D.carrier) :
    EqAlong (tens P Q) (braidNatIso f g).hom := fun i =>
  eqAlong_pureIso dense₂ _ _ (P.obj i, Q.obj i)

theorem eqAlong_braidUnit (P : I ⥤ C.carrier) (Q : I ⥤ D.carrier) :
    EqAlong (tens P Q) (braidUnit C D).hom := fun i =>
  eqAlong_pureIso dense₂ _ _ (P.obj i, Q.obj i)

theorem eqAlong_braidCounit (P : I ⥤ D.carrier) (Q : I ⥤ C.carrier) :
    EqAlong (tens P Q) (braidCounit C D).hom := fun i =>
  eqAlong_pureIso dense₂ _ _ (P.obj i, Q.obj i)

theorem braidNatIso_app (f : C ⟶ C') (g : D ⟶ D') (x : C) (y : D) :
    NatTrans.app (braidNatIso f g).hom ((DeligneSum.box k C.carrier D.carrier).obj (x, y)) =
      𝟙 _ := by
  obtain ⟨_, e⟩ := eqAlong_pureIso (dense₂ (C := C) (D := D)) (tensorHom f g ≫ braidHom C' D')
    (braidHom C D ≫ tensorHom g f) (x, y)
  exact e

/-- The exchange commutes with the tensor of two 2-cells. -/
theorem braidNatIso_naturality {f f' : C ⟶ C'} {g g' : D ⟶ D'} (η : f ⟶ f') (θ : g ⟶ g') :
    tensorHom₂ η θ ▷ braidHom C' D' ≫ (braidNatIso f' g').hom =
      (braidNatIso f g).hom ≫ braidHom C D ◁ tensorHom₂ θ η := by
  refine cell_ext dense₂ fun i => ?_
  obtain ⟨x, y⟩ := i
  change (braidHom C' D').functor.map (NatTrans.app (tensorHom₂ η θ)
      ((DeligneSum.box k C.carrier D.carrier).obj (x, y))) ≫
    NatTrans.app (braidNatIso f' g').hom ((DeligneSum.box k C.carrier D.carrier).obj (x, y)) =
      NatTrans.app (braidNatIso f g).hom ((DeligneSum.box k C.carrier D.carrier).obj (x, y)) ≫
        NatTrans.app (tensorHom₂ θ η) ((DeligneSum.box k D.carrier C.carrier).obj (y, x))
  rw [braidNatIso_app, braidNatIso_app]
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  exact (congrArg (braidHom C' D').functor.map (tensorHom₂_app η θ x y)).trans
    ((braidHom_map_box _ _).trans (tensorHom₂_app θ η y x).symm)

/-- The exchange as a strong transformation. -/
noncomputable def braidTrans :
    tensor.{w, v, u} k ⟶ (Bicategory.Prod.swap (FinSemisimpleLinCat.{w, v, u} k)
      (FinSemisimpleLinCat.{w, v, u} k)).toPseudofunctor.comp (tensor k) where
  app X := braidHom X.1 X.2
  naturality f := braidNatIso f.1 f.2
  naturality_naturality η := braidNatIso_naturality η.1 η.2
  naturality_id X := by
    obtain ⟨A, B⟩ := X
    dsimp [Bicategory.Prod.swap, StrictPseudofunctor.mk', tensor, Pseudofunctor.comp,
      PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp, PrelaxFunctor.map₂Iso,
      PrelaxFunctor.mapFunctor, Functor.mapIso, Iso.trans, Iso.prod, Iso.refl]
    refine EqAlong.ext dense₂ ?_ ?_ <;>
      repeat' first
        | with_reducible exact eqAlong_id _ _
        | with_reducible exact eqAlong_tensorId _ _
        | with_reducible exact eqAlong_braidNatIso _ _ _ _
        | with_reducible exact eqAlong_leftUnitor _ _
        | with_reducible exact eqAlong_rightUnitor_inv _ _
        | with_reducible apply EqAlong.comp
        | with_reducible apply EqAlong.whiskerLeft
        | with_reducible apply EqAlong.whiskerRight
        | with_reducible apply EqAlong.tensorHom₂
  naturality_comp := by
    intro X Y Z f g
    obtain ⟨A, B⟩ := X
    obtain ⟨A', B'⟩ := Y
    obtain ⟨A'', B''⟩ := Z
    obtain ⟨f₁, f₂⟩ := f
    obtain ⟨g₁, g₂⟩ := g
    dsimp [Bicategory.Prod.swap, StrictPseudofunctor.mk', tensor, Pseudofunctor.comp,
      PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp, PrelaxFunctor.map₂Iso,
      PrelaxFunctor.mapFunctor, Functor.mapIso, Iso.trans, Iso.prod, Iso.refl]
    refine EqAlong.ext dense₂ ?_ ?_ <;>
      repeat' first
        | with_reducible exact eqAlong_id _ _
        | with_reducible exact eqAlong_tensorComp _ _ _ _ _ _
        | with_reducible exact eqAlong_braidNatIso _ _ _ _
        | with_reducible exact eqAlong_associator _ _ _ _
        | with_reducible exact eqAlong_associator_inv _ _ _ _
        | with_reducible apply EqAlong.comp
        | with_reducible apply EqAlong.whiskerLeft
        | with_reducible apply EqAlong.whiskerRight
        | with_reducible apply EqAlong.tensorHom₂

/-- The exchange read in the other direction. -/
noncomputable def braidInvTrans :
    (Bicategory.Prod.swap (FinSemisimpleLinCat.{w, v, u} k)
      (FinSemisimpleLinCat.{w, v, u} k)).toPseudofunctor.comp (tensor k) ⟶ tensor.{w, v, u} k where
  app X := braidHom X.2 X.1
  naturality f := braidNatIso f.2 f.1
  naturality_naturality η := braidNatIso_naturality η.2 η.1
  naturality_id X := by
    obtain ⟨A, B⟩ := X
    dsimp [Bicategory.Prod.swap, StrictPseudofunctor.mk', tensor, Pseudofunctor.comp,
      PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp, PrelaxFunctor.map₂Iso,
      PrelaxFunctor.mapFunctor, Functor.mapIso, Iso.trans, Iso.prod, Iso.refl]
    refine EqAlong.ext dense₂ ?_ ?_ <;>
      repeat' first
        | with_reducible exact eqAlong_id _ _
        | with_reducible exact eqAlong_tensorId _ _
        | with_reducible exact eqAlong_braidNatIso _ _ _ _
        | with_reducible exact eqAlong_leftUnitor _ _
        | with_reducible exact eqAlong_rightUnitor_inv _ _
        | with_reducible apply EqAlong.comp
        | with_reducible apply EqAlong.whiskerLeft
        | with_reducible apply EqAlong.whiskerRight
        | with_reducible apply EqAlong.tensorHom₂
  naturality_comp := by
    intro X Y Z f g
    obtain ⟨A, B⟩ := X
    obtain ⟨A', B'⟩ := Y
    obtain ⟨A'', B''⟩ := Z
    obtain ⟨f₁, f₂⟩ := f
    obtain ⟨g₁, g₂⟩ := g
    dsimp [Bicategory.Prod.swap, StrictPseudofunctor.mk', tensor, Pseudofunctor.comp,
      PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp, PrelaxFunctor.map₂Iso,
      PrelaxFunctor.mapFunctor, Functor.mapIso, Iso.trans, Iso.prod, Iso.refl]
    refine EqAlong.ext dense₂ ?_ ?_ <;>
      repeat' first
        | with_reducible exact eqAlong_id _ _
        | with_reducible exact eqAlong_tensorComp _ _ _ _ _ _
        | with_reducible exact eqAlong_braidNatIso _ _ _ _
        | with_reducible exact eqAlong_associator _ _ _ _
        | with_reducible exact eqAlong_associator_inv _ _ _ _
        | with_reducible apply EqAlong.comp
        | with_reducible apply EqAlong.whiskerLeft
        | with_reducible apply EqAlong.whiskerRight
        | with_reducible apply EqAlong.tensorHom₂

/-- The unit of the braiding. -/
noncomputable def braidUnitMod : 𝟙 (tensor.{w, v, u} k) ≅ braidTrans ≫ braidInvTrans :=
  Pseudofunctor.StrongTrans.isoMk (fun X => braidUnit X.1 X.2) (by
    intro X Y f
    obtain ⟨A, B⟩ := X
    obtain ⟨A', B'⟩ := Y
    obtain ⟨f₁, f₂⟩ := f
    dsimp [braidTrans, braidInvTrans, Bicategory.Prod.swap, StrictPseudofunctor.mk', tensor,
      Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp, Iso.trans]
    refine EqAlong.ext dense₂ ?_ ?_ <;>
      repeat' first
        | with_reducible exact eqAlong_braidNatIso _ _ _ _
        | with_reducible exact eqAlong_braidUnit _ _
        | with_reducible exact eqAlong_associator _ _ _ _
        | with_reducible exact eqAlong_associator_inv _ _ _ _
        | with_reducible exact eqAlong_leftUnitor _ _
        | with_reducible exact eqAlong_leftUnitor_inv _ _
        | with_reducible exact eqAlong_rightUnitor _ _
        | with_reducible exact eqAlong_rightUnitor_inv _ _
        | with_reducible apply EqAlong.comp
        | with_reducible apply EqAlong.whiskerLeft
        | with_reducible apply EqAlong.whiskerRight)

/-- The counit of the braiding. -/
noncomputable def braidCounitMod :
    braidInvTrans ≫ braidTrans ≅
      𝟙 ((Bicategory.Prod.swap (FinSemisimpleLinCat.{w, v, u} k)
        (FinSemisimpleLinCat.{w, v, u} k)).toPseudofunctor.comp (tensor k)) :=
  Pseudofunctor.StrongTrans.isoMk (fun X => braidCounit X.1 X.2) (by
    intro X Y f
    obtain ⟨A, B⟩ := X
    obtain ⟨A', B'⟩ := Y
    obtain ⟨f₁, f₂⟩ := f
    dsimp [braidTrans, braidInvTrans, Bicategory.Prod.swap, StrictPseudofunctor.mk', tensor,
      Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp, Iso.trans]
    refine EqAlong.ext dense₂ ?_ ?_ <;>
      repeat' first
        | with_reducible exact eqAlong_braidNatIso _ _ _ _
        | with_reducible exact eqAlong_braidCounit _ _
        | with_reducible exact eqAlong_associator _ _ _ _
        | with_reducible exact eqAlong_associator_inv _ _ _ _
        | with_reducible exact eqAlong_leftUnitor _ _
        | with_reducible exact eqAlong_leftUnitor_inv _ _
        | with_reducible exact eqAlong_rightUnitor _ _
        | with_reducible exact eqAlong_rightUnitor_inv _ _
        | with_reducible apply EqAlong.comp
        | with_reducible apply EqAlong.whiskerLeft
        | with_reducible apply EqAlong.whiskerRight)

variable (k) in
/-- The braiding of the Deligne product. -/
noncomputable def braiding : Braiding (assocData.{w, v, u} k) where
  hom := braidTrans
  inv := braidInvTrans
  unit := braidUnitMod
  counit := braidCounitMod
  left_triangle := triangle_of_app _ _ fun X => by
    obtain ⟨A, B⟩ := X
    change (braidUnit A B).hom ▷ braidHom A B ≫
        (α_ (braidHom A B) (braidHom B A) (braidHom A B)).hom ≫
          braidHom A B ◁ (braidCounit A B).hom =
      (λ_ (braidHom A B)).hom ≫ (ρ_ (braidHom A B)).inv
    exact EqAlong.ext dense₂
      (((eqAlong_braidUnit _ _).whiskerRight _).comp
        ((eqAlong_associator _ _ _ _).comp (EqAlong.whiskerLeft (eqAlong_braidCounit _ _))))
      ((eqAlong_leftUnitor _ _).comp (eqAlong_rightUnitor_inv _ _))

end CategoryTheory.FinSemisimpleLinCat.Deligne
