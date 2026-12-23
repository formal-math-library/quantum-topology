/-
The Frobeniusators of the modular object of a category are mates.
-/
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.Data
import Canon.Lemmas.BordismPresentation.Presentation.Category.Transpose

/-!
# The Frobeniusators as mates

For a fixed object `x`, multiplication by `x` on the left commutes with the multiplication
`m : A ⊠ A → A` up to the associator (`leftSquare`).  At a pure tensor `x ⊠ y` the left
Frobeniusator is the mate of this square at `y`, and the composite named as its inverse is the
transposed mate (`app_frobeniusatorLeft`, `app_frobeniusatorLeftInv`); the same holds on the
right (`app_frobeniusatorRight`, `app_frobeniusatorRightInv`).  The composites named as inverses
are transposed mates for every adjunction in the other direction (`app_frobLeftInvOf`,
`app_frobRightInvOf`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace BordismPresentation

namespace ModularObjectOfCategory

open FinSemisimpleLinCat DeligneSymMonBicat LinearTrace CategoryOfModularObject

variable {k : Type w} [Field k] {V : DeligneSymMonBicat.{w, v, u} k}
  {A : FinSemisimpleLinCat.{w, v, u} k}

section Functors

variable {C D E : FinSemisimpleLinCat.{w, v, u} k} (G : V.monoidal.tensorObj C D ⟶ E)

/-- A 1-cell out of a Deligne product with the first variable fixed. -/
def fixLeft (x : C) : D.carrier ⥤ E.carrier :=
  Prod.sectR x D.carrier ⋙ V.box.box C D ⋙ G.functor

/-- A 1-cell out of a Deligne product with the second variable fixed. -/
def fixRight (y : D) : C.carrier ⥤ E.carrier :=
  Prod.sectL C.carrier y ⋙ V.box.box C D ⋙ G.functor

instance additive_fixLeft (x : C) : (fixLeft G x).Additive where
  map_add {y y' f g} := by
    change G.functor.map (V.box.pureHom (𝟙 x) (f + g)) =
      G.functor.map (V.box.pureHom (𝟙 x) f) + G.functor.map (V.box.pureHom (𝟙 x) g)
    rw [V.box.pureHom_add_right, G.functor.map_add]

instance additive_fixRight (y : D) : (fixRight G y).Additive where
  map_add {x x' f g} := by
    change G.functor.map (V.box.pureHom (f + g) (𝟙 y)) =
      G.functor.map (V.box.pureHom f (𝟙 y)) + G.functor.map (V.box.pureHom g (𝟙 y))
    rw [V.box.pureHom_add_left, G.functor.map_add]

end Functors

variable [MonoidalCategory A] [BraidedCategory A] (K : V.BraidedCells A)

/-- Multiplication by `x` on the left, on `A ⊠ A`. -/
abbrev leftAct (x : A) :
    (V.monoidal.tensorObj A A).carrier ⥤ (V.monoidal.tensorObj A A).carrier :=
  fixLeft (V.monoidal.assocInvApp A A A ≫ V.monoidal.tensorHom K.m (𝟙 A)) x

/-- Multiplication by `z` on the right, on `A ⊠ A`. -/
abbrev rightAct (z : A) :
    (V.monoidal.tensorObj A A).carrier ⥤ (V.monoidal.tensorObj A A).carrier :=
  fixRight (V.monoidal.assocApp A A A ≫ V.monoidal.tensorHom (𝟙 A) K.m) z

/-- Multiplication by `x` on the left commutes with the multiplication up to the associator. -/
def leftSquare (x : A) : leftAct K x ⋙ K.m.functor ≅ K.m.functor ⋙ fixLeft K.m x :=
  NatIso.ofComponents
    (fun Z => (appIso (Pseudomonoid.assocInv K.m K.α) (V.box.pure x Z)).symm ≪≫
      K.m.functor.mapIso (V.box.mapPure (𝟙 A) K.m x Z))
    fun {Z Z'} f => by
      have h1 := NatTrans.naturality (Pseudomonoid.assocInv K.m K.α).inv (V.box.pureHom (𝟙 x) f)
      have h2 := congrArg K.m.functor.map (V.mapPure_natural (𝟙 A) K.m (𝟙 x) f)
      simp only [Functor.map_comp, categoryStruct_comp_functor, categoryStruct_id_functor,
        Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj] at h1 h2
      change K.m.functor.map ((V.monoidal.tensorHom K.m (𝟙 A)).functor.map
          ((V.monoidal.assocInvApp A A A).functor.map (V.box.pureHom (𝟙 x) f))) ≫
          (NatTrans.app (Pseudomonoid.assocInv K.m K.α).inv (V.box.pure x Z') ≫
            K.m.functor.map (V.box.mapPure (𝟙 A) K.m x Z').hom) =
        (NatTrans.app (Pseudomonoid.assocInv K.m K.α).inv (V.box.pure x Z) ≫
          K.m.functor.map (V.box.mapPure (𝟙 A) K.m x Z).hom) ≫
            K.m.functor.map (V.box.pureHom (𝟙 x) (K.m.functor.map f))
      rw [reassoc_of% h1]
      exact (congrArg _ h2).trans (Category.assoc _ _ _).symm

/-- Multiplication by `z` on the right commutes with the multiplication up to the associator. -/
def rightSquare (z : A) : rightAct K z ⋙ K.m.functor ≅ K.m.functor ⋙ fixRight K.m z :=
  NatIso.ofComponents
    (fun Z => (appIso K.α (V.box.pure Z z)).symm ≪≫
      K.m.functor.mapIso (V.box.mapPure K.m (𝟙 A) Z z))
    fun {Z Z'} f => by
      have h1 := NatTrans.naturality K.α.inv (V.box.pureHom f (𝟙 z))
      have h2 := congrArg K.m.functor.map (V.mapPure_natural K.m (𝟙 A) f (𝟙 z))
      simp only [Functor.map_comp, categoryStruct_comp_functor, categoryStruct_id_functor,
        Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj] at h1 h2
      change K.m.functor.map ((V.monoidal.tensorHom (𝟙 A) K.m).functor.map
          ((V.monoidal.assocApp A A A).functor.map (V.box.pureHom f (𝟙 z)))) ≫
          (NatTrans.app K.α.inv (V.box.pure Z' z) ≫
            K.m.functor.map (V.box.mapPure K.m (𝟙 A) Z' z).hom) =
        (NatTrans.app K.α.inv (V.box.pure Z z) ≫
          K.m.functor.map (V.box.mapPure K.m (𝟙 A) Z z).hom) ≫
            K.m.functor.map (V.box.pureHom (K.m.functor.map f) (𝟙 z))
      rw [reassoc_of% h1]
      exact (congrArg _ h2).trans (Category.assoc _ _ _).symm

omit [MonoidalCategory A] [BraidedCategory A] in
/-- The component at a pure tensor of `1 ⊗ ε`, read as a counit. -/
theorem app_leftTensorCounit_pure {B C : FinSemisimpleLinCat.{w, v, u} k} {f : B ⟶ C} {g : C ⟶ B}
    (e : f ≫ g ⟶ 𝟙 B) (x : A) (y : B) :
    NatTrans.app (V.monoidal.leftTensorCounit A e) (V.box.pure x y) =
      (V.monoidal.tensorHom (𝟙 A) g).functor.map (V.box.mapPure (𝟙 A) f x y).hom ≫
        (V.box.mapPure (𝟙 A) g x (f.functor.obj y)).hom ≫
          V.box.pureHom (𝟙 x) (NatTrans.app e y) := by
  rw [TensorAssociator.leftTensorCounit]
  simp only [app_comp, ← appIso_inv, appIso_tensorCompLeft_pure, app_map₂_pure,
    app_tensorIdIso_pure, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_hom, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

omit [MonoidalCategory A] [BraidedCategory A] in
/-- The component at a pure tensor of `1 ⊗ ε†`, read as a unit. -/
theorem app_leftTensorUnit_pure {B C : FinSemisimpleLinCat.{w, v, u} k} {f : B ⟶ C} {g : C ⟶ B}
    (e : 𝟙 B ⟶ f ≫ g) (x : A) (y : B) :
    NatTrans.app (V.monoidal.leftTensorUnit A e) (V.box.pure x y) =
      V.box.pureHom (𝟙 x) (NatTrans.app e y) ≫
        (V.box.mapPure (𝟙 A) g x (f.functor.obj y)).inv ≫
          (V.monoidal.tensorHom (𝟙 A) g).functor.map (V.box.mapPure (𝟙 A) f x y).inv := by
  rw [TensorAssociator.leftTensorUnit]
  simp only [app_comp, app_hom_eq, appIso_tensorCompLeft_pure, app_map₂_pure,
    app_tensorIdIso_inv_pure, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv, Category.assoc]
  erw [Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]
  rfl

omit [MonoidalCategory A] [BraidedCategory A] in
/-- The component at a pure tensor of `ε ⊗ 1`, read as a counit. -/
theorem app_rightTensorCounit_pure {B C : FinSemisimpleLinCat.{w, v, u} k} {f : B ⟶ C}
    {g : C ⟶ B} (e : f ≫ g ⟶ 𝟙 B) (y : B) (z : A) :
    NatTrans.app (V.monoidal.rightTensorCounit e A) (V.box.pure y z) =
      (V.monoidal.tensorHom g (𝟙 A)).functor.map (V.box.mapPure f (𝟙 A) y z).hom ≫
        (V.box.mapPure g (𝟙 A) (f.functor.obj y) z).hom ≫
          V.box.pureHom (NatTrans.app e y) (𝟙 z) := by
  rw [TensorAssociator.rightTensorCounit]
  simp only [app_comp, ← appIso_inv, appIso_tensorCompRight_pure, app_map₂_pure,
    app_tensorIdIso_pure, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_hom, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

omit [MonoidalCategory A] [BraidedCategory A] in
/-- The component at a pure tensor of `ε† ⊗ 1`, read as a unit. -/
theorem app_rightTensorUnit_pure {B C : FinSemisimpleLinCat.{w, v, u} k} {f : B ⟶ C} {g : C ⟶ B}
    (e : 𝟙 B ⟶ f ≫ g) (y : B) (z : A) :
    NatTrans.app (V.monoidal.rightTensorUnit e A) (V.box.pure y z) =
      V.box.pureHom (NatTrans.app e y) (𝟙 z) ≫
        (V.box.mapPure g (𝟙 A) (f.functor.obj y) z).inv ≫
          (V.monoidal.tensorHom g (𝟙 A)).functor.map (V.box.mapPure f (𝟙 A) y z).inv := by
  rw [TensorAssociator.rightTensorUnit]
  simp only [app_comp, app_hom_eq, appIso_tensorCompRight_pure, app_map₂_pure,
    app_tensorIdIso_inv_pure, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv, Category.assoc]
  erw [Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]
  rfl

variable (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier) {Δ : A ⟶ V.monoidal.tensorObj A A}
  {cap : A ⟶ V.monoidal.tensorUnit.unit} (adjm : K.m.functor ⊣ Δ.functor)
  (adje : K.e.functor ⊣ cap.functor) (tA : LinearTrace k A.carrier)
  (t₂ : LinearTrace k (V.monoidal.tensorObj A A).carrier)
  (t₁ : LinearTrace k V.monoidal.tensorUnit.unit.carrier)

/-- The left Frobeniusator of a braided category, for an adjoint of the multiplication. -/
def frobLeft :
    V.monoidal.tensorHom (𝟙 A) Δ ≫ V.monoidal.assocInvApp A A A ≫
      V.monoidal.tensorHom K.m (𝟙 A) ⟶ K.m ≫ Δ :=
  𝟙 _ ⊗≫ (V.monoidal.tensorHom (𝟙 A) Δ ≫ V.monoidal.assocInvApp A A A ≫
        V.monoidal.tensorHom K.m (𝟙 A)) ◁
      ofNatTrans (F := 𝟙 (V.monoidal.tensorObj A A)) (G := K.m ≫ Δ) adjm.unit ⊗≫
    (V.monoidal.tensorHom (𝟙 A) Δ ≫ V.monoidal.assocInvApp A A A) ◁ K.α.hom ▷ Δ ⊗≫
    V.monoidal.tensorHom (𝟙 A) Δ ◁ (V.monoidal.assocCounitIso A A A).hom ▷
      (V.monoidal.tensorHom (𝟙 A) K.m ≫ K.m ≫ Δ) ⊗≫
    V.monoidal.leftTensorCounit A (ofNatTrans (F := Δ ≫ K.m) (G := 𝟙 A) adjm.counit) ▷
      (K.m ≫ Δ) ⊗≫ 𝟙 _

/-- At a pure tensor `x ⊠ y` the left Frobeniusator is the mate of the left square of `x`. -/
theorem app_frobeniusatorLeft (x y : A) :
    NatTrans.app (frobLeft K adjm) (V.box.pure x y) =
      (V.monoidal.tensorHom K.m (𝟙 A)).functor.map ((V.monoidal.assocInvApp A A A).functor.map
          (V.box.mapPure (𝟙 A) Δ x y).hom) ≫
        mateApp adjm (leftSquare K x) y := by
  set P := V.box.pure x y
  set Q := (V.monoidal.tensorHom (𝟙 A) Δ).functor.obj P
  set mp := (V.box.mapPure (𝟙 A) Δ x y).hom
  set W := (V.monoidal.assocInvApp A A A).functor.obj Q
  have hdef : NatTrans.app (frobLeft K adjm) P =
      adjm.unit.app ((V.monoidal.tensorHom K.m (𝟙 A)).functor.obj W) ≫
        Δ.functor.map (NatTrans.app K.α.hom W) ≫
        Δ.functor.map (K.m.functor.map ((V.monoidal.tensorHom (𝟙 A) K.m).functor.map
          (NatTrans.app (V.monoidal.assocCounitIso A A A).hom Q))) ≫
        Δ.functor.map (K.m.functor.map (NatTrans.app (V.monoidal.leftTensorCounit A
          (ofNatTrans (F := Δ ≫ K.m) (G := 𝟙 A) adjm.counit)) P)) := by
    unfold frobLeft
    simp only [bicategoricalComp, BicategoricalCoherence.assoc_iso,
      BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left'_iso,
      BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
      BicategoricalCoherence.whiskerRight_iso, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, Iso.symm_hom, app_comp, app_whiskerLeft, app_whiskerRight,
      app_associator_hom, app_associator_inv, app_leftUnitor_inv, app_id,
      categoryStruct_comp_functor, categoryStruct_id_functor, Functor.comp_obj, Functor.id_obj,
      Functor.comp_map, Category.assoc, Category.id_comp, Category.comp_id]
    refine congrArg₂ (· ≫ ·) rfl ?_
    simp
    refine congrArg₂ (· ≫ ·) rfl (congrArg₂ (· ≫ ·) rfl ?_)
    exact (congrArg (Δ.functor.map (K.m.functor.map (NatTrans.app (V.monoidal.leftTensorCounit A
      (ofNatTrans (F := Δ ≫ K.m) (G := 𝟙 A) adjm.counit)) P)) ≫ ·)
      (Δ.functor.map_id _)).trans (Category.comp_id _)
  rw [hdef]
  have hη := adjm.unit.naturality ((V.monoidal.tensorHom K.m (𝟙 A)).functor.map
    ((V.monoidal.assocInvApp A A A).functor.map mp))
  simp only [Functor.id_map, Functor.comp_map] at hη
  dsimp only [mateApp]
  erw [reassoc_of% hη]
  refine congrArg (fun t => adjm.unit.app _ ≫ t) ?_
  erw [← Functor.map_comp, ← Functor.map_comp]
  refine Eq.trans ?_ (Δ.functor.map_comp _ _)
  refine congrArg Δ.functor.map ?_
  have h1 := NatTrans.naturality (Pseudomonoid.assocInv K.m K.α).inv mp
  have h2 : NatTrans.app (Pseudomonoid.assocInv K.m K.α).inv Q = NatTrans.app K.α.hom W ≫
      K.m.functor.map ((V.monoidal.tensorHom (𝟙 A) K.m).functor.map
        (NatTrans.app (V.monoidal.assocCounitIso A A A).hom Q)) := by
    simp only [Pseudomonoid.assocInv, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
      whiskerRightIso_inv, app_comp, app_whiskerLeft, app_whiskerRight, app_leftUnitor_hom,
      app_associator_inv, categoryStruct_comp_functor, Functor.comp_map, Category.assoc]
    exact congrArg₂ (· ≫ ·) rfl ((Category.id_comp _).trans (Category.comp_id _))
  simp only [categoryStruct_comp_functor, Functor.comp_map] at h1
  rw [app_leftTensorCounit_pure]
  change _ = K.m.functor.map ((V.monoidal.tensorHom K.m (𝟙 A)).functor.map
      ((V.monoidal.assocInvApp A A A).functor.map mp)) ≫
    ((NatTrans.app (Pseudomonoid.assocInv K.m K.α).inv (V.box.pure x (Δ.functor.obj y)) ≫
      K.m.functor.map (V.box.mapPure (𝟙 A) K.m x (Δ.functor.obj y)).hom) ≫
      K.m.functor.map (V.box.pureHom (𝟙 x) (adjm.counit.app y)))
  rw [Category.assoc]
  erw [reassoc_of% h1, h2]
  simp only [Functor.map_comp, Category.assoc]
  rfl

/-- The right Frobeniusator of a braided category, for an adjoint of the multiplication. -/
def frobRight :
    V.monoidal.tensorHom Δ (𝟙 A) ≫ V.monoidal.assocApp A A A ≫
      V.monoidal.tensorHom (𝟙 A) K.m ⟶ K.m ≫ Δ :=
  𝟙 _ ⊗≫ (V.monoidal.tensorHom Δ (𝟙 A) ≫ V.monoidal.assocApp A A A ≫
        V.monoidal.tensorHom (𝟙 A) K.m) ◁
      ofNatTrans (F := 𝟙 (V.monoidal.tensorObj A A)) (G := K.m ≫ Δ) adjm.unit ⊗≫
    V.monoidal.tensorHom Δ (𝟙 A) ◁ K.α.inv ▷ Δ ⊗≫
    V.monoidal.rightTensorCounit (ofNatTrans (F := Δ ≫ K.m) (G := 𝟙 A) adjm.counit) A ▷
      (K.m ≫ Δ) ⊗≫ 𝟙 _

/-- At a pure tensor `y ⊠ z` the right Frobeniusator is the mate of the right square of `z`. -/
theorem app_frobeniusatorRight (y z : A) :
    NatTrans.app (frobRight K adjm) (V.box.pure y z) =
      (V.monoidal.tensorHom (𝟙 A) K.m).functor.map ((V.monoidal.assocApp A A A).functor.map
          (V.box.mapPure Δ (𝟙 A) y z).hom) ≫
        mateApp adjm (rightSquare K z) y := by
  set P := V.box.pure y z
  set Q := (V.monoidal.tensorHom Δ (𝟙 A)).functor.obj P
  set mp := (V.box.mapPure Δ (𝟙 A) y z).hom
  have hdef : NatTrans.app (frobRight K adjm) P =
      adjm.unit.app ((V.monoidal.tensorHom (𝟙 A) K.m).functor.obj
          ((V.monoidal.assocApp A A A).functor.obj Q)) ≫
        Δ.functor.map (NatTrans.app K.α.inv Q) ≫
        Δ.functor.map (K.m.functor.map (NatTrans.app (V.monoidal.rightTensorCounit
          (ofNatTrans (F := Δ ≫ K.m) (G := 𝟙 A) adjm.counit) A) P)) := by
    unfold frobRight
    simp only [bicategoricalComp, BicategoricalCoherence.assoc_iso,
      BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left'_iso,
      BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
      BicategoricalCoherence.whiskerRight_iso, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, Iso.symm_hom, app_comp, app_whiskerLeft, app_whiskerRight,
      app_associator_hom, app_associator_inv, app_leftUnitor_inv, app_id,
      categoryStruct_comp_functor, categoryStruct_id_functor, Functor.comp_obj, Functor.id_obj,
      Functor.comp_map, Category.assoc, Category.id_comp, Category.comp_id]
    refine congrArg₂ (· ≫ ·) rfl ?_
    simp
    refine congrArg₂ (· ≫ ·) rfl ?_
    refine (congrArg (Δ.functor.map (K.m.functor.map (NatTrans.app (V.monoidal.rightTensorCounit
      (ofNatTrans (F := Δ ≫ K.m) (G := 𝟙 A) adjm.counit) A) P)) ≫ ·)
      (Δ.functor.map_id _)).trans (Category.comp_id _)
  rw [hdef]
  have hη := adjm.unit.naturality ((V.monoidal.tensorHom (𝟙 A) K.m).functor.map
    ((V.monoidal.assocApp A A A).functor.map mp))
  simp only [Functor.id_map, Functor.comp_map] at hη
  dsimp only [mateApp]
  erw [reassoc_of% hη]
  refine congrArg (fun t => adjm.unit.app _ ≫ t) ?_
  erw [← Functor.map_comp]
  refine Eq.trans ?_ (Δ.functor.map_comp _ _)
  refine congrArg Δ.functor.map ?_
  have h1 := NatTrans.naturality K.α.inv mp
  simp only [categoryStruct_comp_functor, Functor.comp_map] at h1
  rw [app_rightTensorCounit_pure]
  change _ = K.m.functor.map ((V.monoidal.tensorHom (𝟙 A) K.m).functor.map
      ((V.monoidal.assocApp A A A).functor.map mp)) ≫
    ((NatTrans.app K.α.inv (V.box.pure (Δ.functor.obj y) z) ≫
      K.m.functor.map (V.box.mapPure K.m (𝟙 A) (Δ.functor.obj y) z).hom) ≫
      K.m.functor.map (V.box.pureHom (adjm.counit.app y) (𝟙 z)))
  rw [Category.assoc]
  erw [reassoc_of% h1]
  simp only [Functor.map_comp]
  rfl

variable (adjd : Δ.functor ⊣ K.m.functor)

/-- The composite named as the inverse of the left Frobeniusator, for an adjunction in the
other direction. -/
def frobLeftInvOf :
    K.m ≫ Δ ⟶ V.monoidal.tensorHom (𝟙 A) Δ ≫ V.monoidal.assocInvApp A A A ≫
      V.monoidal.tensorHom K.m (𝟙 A) :=
  𝟙 _ ⊗≫ V.monoidal.leftTensorUnit A
      (ofNatTrans (F := 𝟙 A) (G := Δ ≫ K.m) adjd.unit) ▷ (K.m ≫ Δ) ⊗≫
    V.monoidal.tensorHom (𝟙 A) Δ ◁ (V.monoidal.assocCounitIso A A A).inv ▷
      (V.monoidal.tensorHom (𝟙 A) K.m ≫ K.m ≫ Δ) ⊗≫
    (V.monoidal.tensorHom (𝟙 A) Δ ≫ V.monoidal.assocInvApp A A A) ◁ K.α.inv ▷ Δ ⊗≫
    (V.monoidal.tensorHom (𝟙 A) Δ ≫ V.monoidal.assocInvApp A A A ≫
        V.monoidal.tensorHom K.m (𝟙 A)) ◁
      ofNatTrans (F := K.m ≫ Δ) (G := 𝟙 (V.monoidal.tensorObj A A)) adjd.counit ⊗≫
    𝟙 _

/-- At a pure tensor `x ⊠ y` the composite named as the inverse of the left Frobeniusator is the
transposed mate of the left square of `x`. -/
theorem app_frobLeftInvOf (x y : A) :
    NatTrans.app (frobLeftInvOf K adjd) (V.box.pure x y) =
      transposedMate adjd (leftSquare K x) y ≫
        (V.monoidal.tensorHom K.m (𝟙 A)).functor.map ((V.monoidal.assocInvApp A A A).functor.map
          (V.box.mapPure (𝟙 A) Δ x y).inv) := by
  set P := V.box.pure x y
  set Q := (V.monoidal.tensorHom (𝟙 A) Δ).functor.obj P
  set mp := (V.box.mapPure (𝟙 A) Δ x y).inv
  set W := (V.monoidal.assocInvApp A A A).functor.obj Q
  have hdef : NatTrans.app (frobLeftInvOf K adjd) P =
      Δ.functor.map (K.m.functor.map (NatTrans.app (V.monoidal.leftTensorUnit A
          (ofNatTrans (F := 𝟙 A) (G := Δ ≫ K.m) adjd.unit)) P)) ≫
        Δ.functor.map (K.m.functor.map ((V.monoidal.tensorHom (𝟙 A) K.m).functor.map
          (NatTrans.app (V.monoidal.assocCounitIso A A A).inv Q))) ≫
        Δ.functor.map (NatTrans.app K.α.inv W) ≫
        adjd.counit.app ((V.monoidal.tensorHom K.m (𝟙 A)).functor.obj W) := by
    unfold frobLeftInvOf
    simp only [bicategoricalComp, BicategoricalCoherence.assoc_iso,
      BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.refl_iso,
      BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
      Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
      app_comp, app_whiskerLeft, app_whiskerRight, app_associator_hom, app_associator_inv,
      app_id, categoryStruct_comp_functor, categoryStruct_id_functor,
      Functor.comp_obj, Functor.id_obj, Functor.comp_map, Category.assoc, Category.id_comp,
      Category.comp_id]
    simp
    exact congrArg₂ (· ≫ ·) rfl (congrArg₂ (· ≫ ·) rfl (congrArg₂ (· ≫ ·) rfl
      (Category.comp_id _)))
  rw [hdef]
  have hη := adjd.counit.naturality ((V.monoidal.tensorHom K.m (𝟙 A)).functor.map
    ((V.monoidal.assocInvApp A A A).functor.map mp))
  simp only [Functor.id_map, Functor.comp_map] at hη
  dsimp only [transposedMate]
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  erw [← hη]
  simp only [← Category.assoc, ← Functor.map_comp]
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ adjd.counit.app _) ?_
  refine Eq.trans ?_ (Δ.functor.map_comp _ _)
  refine congrArg Δ.functor.map ?_
  have h1 := NatTrans.naturality (Pseudomonoid.assocInv K.m K.α).hom mp
  have h2 : NatTrans.app (Pseudomonoid.assocInv K.m K.α).hom Q =
      K.m.functor.map ((V.monoidal.tensorHom (𝟙 A) K.m).functor.map
        (NatTrans.app (V.monoidal.assocCounitIso A A A).inv Q)) ≫ NatTrans.app K.α.inv W := by
    simp only [Pseudomonoid.assocInv, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, app_comp, app_whiskerLeft, app_whiskerRight, app_leftUnitor_inv,
      app_associator_hom, categoryStruct_comp_functor, Functor.comp_map]
    exact (Category.id_comp _).trans (congrArg (_ ≫ ·) (Category.id_comp _))
  simp only [categoryStruct_comp_functor, Functor.comp_map] at h1
  rw [app_leftTensorUnit_pure]
  change _ = ((K.m.functor.map (V.box.pureHom (𝟙 x) (adjd.unit.app y))) ≫
      (K.m.functor.map (V.box.mapPure (𝟙 A) K.m x (Δ.functor.obj y)).inv ≫
        NatTrans.app (Pseudomonoid.assocInv K.m K.α).hom (V.box.pure x (Δ.functor.obj y)))) ≫
    K.m.functor.map ((V.monoidal.tensorHom K.m (𝟙 A)).functor.map
      ((V.monoidal.assocInvApp A A A).functor.map mp))
  simp only [Category.assoc]
  erw [← h1, h2]
  simp only [Functor.map_comp, Category.assoc]
  rfl

/-- The composite named as the inverse of the right Frobeniusator, for an adjunction in the
other direction. -/
def frobRightInvOf :
    K.m ≫ Δ ⟶ V.monoidal.tensorHom Δ (𝟙 A) ≫ V.monoidal.assocApp A A A ≫
      V.monoidal.tensorHom (𝟙 A) K.m :=
  𝟙 _ ⊗≫ V.monoidal.rightTensorUnit
      (ofNatTrans (F := 𝟙 A) (G := Δ ≫ K.m) adjd.unit) A ▷ (K.m ≫ Δ) ⊗≫
    V.monoidal.tensorHom Δ (𝟙 A) ◁ K.α.hom ▷ Δ ⊗≫
    (V.monoidal.tensorHom Δ (𝟙 A) ≫ V.monoidal.assocApp A A A ≫
        V.monoidal.tensorHom (𝟙 A) K.m) ◁
      ofNatTrans (F := K.m ≫ Δ) (G := 𝟙 (V.monoidal.tensorObj A A)) adjd.counit ⊗≫
    𝟙 _

/-- At a pure tensor `y ⊠ z` the composite named as the inverse of the right Frobeniusator is the
transposed mate of the right square of `z`. -/
theorem app_frobRightInvOf (y z : A) :
    NatTrans.app (frobRightInvOf K adjd) (V.box.pure y z) =
      transposedMate adjd (rightSquare K z) y ≫
        (V.monoidal.tensorHom (𝟙 A) K.m).functor.map ((V.monoidal.assocApp A A A).functor.map
          (V.box.mapPure Δ (𝟙 A) y z).inv) := by
  set P := V.box.pure y z
  set Q := (V.monoidal.tensorHom Δ (𝟙 A)).functor.obj P
  set mp := (V.box.mapPure Δ (𝟙 A) y z).inv
  have hdef : NatTrans.app (frobRightInvOf K adjd) P =
      Δ.functor.map (K.m.functor.map (NatTrans.app (V.monoidal.rightTensorUnit
          (ofNatTrans (F := 𝟙 A) (G := Δ ≫ K.m) adjd.unit) A) P)) ≫
        Δ.functor.map (NatTrans.app K.α.hom Q) ≫
        adjd.counit.app ((V.monoidal.tensorHom (𝟙 A) K.m).functor.obj
          ((V.monoidal.assocApp A A A).functor.obj Q)) := by
    unfold frobRightInvOf
    simp only [bicategoricalComp, BicategoricalCoherence.assoc_iso,
      BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.refl_iso,
      BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
      Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
      app_comp, app_whiskerLeft, app_whiskerRight, app_associator_hom, app_associator_inv,
      app_id, categoryStruct_comp_functor, categoryStruct_id_functor,
      Functor.comp_obj, Functor.id_obj, Functor.comp_map, Category.assoc, Category.id_comp,
      Category.comp_id]
    simp
    exact congrArg₂ (· ≫ ·) rfl (congrArg₂ (· ≫ ·) rfl (Category.comp_id _))
  rw [hdef]
  have hη := adjd.counit.naturality ((V.monoidal.tensorHom (𝟙 A) K.m).functor.map
    ((V.monoidal.assocApp A A A).functor.map mp))
  simp only [Functor.id_map, Functor.comp_map] at hη
  dsimp only [transposedMate]
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  erw [← hη]
  simp only [← Category.assoc, ← Functor.map_comp]
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ adjd.counit.app _) ?_
  refine Eq.trans ?_ (Δ.functor.map_comp _ _)
  refine congrArg Δ.functor.map ?_
  have h1 := NatTrans.naturality K.α.hom mp
  simp only [categoryStruct_comp_functor, Functor.comp_map] at h1
  rw [app_rightTensorUnit_pure]
  change _ = ((K.m.functor.map (V.box.pureHom (adjd.unit.app y) (𝟙 z))) ≫
      (K.m.functor.map (V.box.mapPure K.m (𝟙 A) (Δ.functor.obj y) z).inv ≫
        NatTrans.app K.α.hom (V.box.pure (Δ.functor.obj y) z))) ≫
    K.m.functor.map ((V.monoidal.tensorHom (𝟙 A) K.m).functor.map
      ((V.monoidal.assocApp A A A).functor.map mp))
  simp only [Category.assoc]
  erw [← h1]
  simp only [Functor.map_comp, Category.assoc]
  rfl

/-- The composite named as the inverse of the left Frobeniusator, for the transposes of the unit
and of the counit. -/
noncomputable def frobLeftInv :
    K.m ≫ Δ ⟶ V.monoidal.tensorHom (𝟙 A) Δ ≫ V.monoidal.assocInvApp A A A ≫
      V.monoidal.tensorHom K.m (𝟙 A) :=
  frobLeftInvOf K (daggerAdjunction t₂ tA adjm)

/-- At a pure tensor `x ⊠ y` the composite named as the inverse of the left Frobeniusator is the
transposed mate of the left square of `x`. -/
theorem app_frobeniusatorLeftInv (x y : A) :
    NatTrans.app (frobLeftInv K adjm tA t₂) (V.box.pure x y) =
      mateInvApp t₂ tA adjm (leftSquare K x) y ≫
        (V.monoidal.tensorHom K.m (𝟙 A)).functor.map ((V.monoidal.assocInvApp A A A).functor.map
          (V.box.mapPure (𝟙 A) Δ x y).inv) :=
  app_frobLeftInvOf K (daggerAdjunction t₂ tA adjm) x y

/-- The composite named as the inverse of the right Frobeniusator, for the transposes of the unit
and of the counit. -/
noncomputable def frobRightInv :
    K.m ≫ Δ ⟶ V.monoidal.tensorHom Δ (𝟙 A) ≫ V.monoidal.assocApp A A A ≫
      V.monoidal.tensorHom (𝟙 A) K.m :=
  frobRightInvOf K (daggerAdjunction t₂ tA adjm)

/-- At a pure tensor `y ⊠ z` the composite named as the inverse of the right Frobeniusator is the
transposed mate of the right square of `z`. -/
theorem app_frobeniusatorRightInv (y z : A) :
    NatTrans.app (frobRightInv K adjm tA t₂) (V.box.pure y z) =
      mateInvApp t₂ tA adjm (rightSquare K z) y ≫
        (V.monoidal.tensorHom (𝟙 A) K.m).functor.map ((V.monoidal.assocApp A A A).functor.map
          (V.box.mapPure Δ (𝟙 A) y z).inv) :=
  app_frobRightInvOf K (daggerAdjunction t₂ tA adjm) y z

end ModularObjectOfCategory

end BordismPresentation
