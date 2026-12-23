import Canon.AlgebraicTopology.Theta.Morphism
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.CategoryTheory.EssentialImage
import Mathlib.CategoryTheory.FiberedCategory.Fiber
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Square


universe u v

open CategoryTheory Limits Opposite MonoidalCategory

section HocolimMap

variable {J J' J'' : Type v} [Category.{v} J] [Category.{v} J'] [Category.{v} J'']

def CategoryTheory.Under.postMapFunctor (Φ : J ⥤ J') :
    Under.mapFunctor J ⟶ Φ.op ⋙ Under.mapFunctor J' where
  app j := (Under.post (X := j.unop) Φ).toCatHom
  naturality _ _ f := by
    refine congrArg Functor.toCatHom (?_ :
      Under.map f.unop ⋙ Under.post Φ = Under.post Φ ⋙ Under.map (Φ.map f.unop))
    refine CategoryTheory.Functor.ext (fun Y => ?_) (fun Y Z g => ?_)
    · change Under.mk (Φ.map (f.unop ≫ Y.hom)) = Under.mk (Φ.map f.unop ≫ Φ.map Y.hom)
      rw [Φ.map_comp]
    · ext
      simp only [Functor.comp_map, Under.comp_right, Under.eqToHom_right]
      dsimp
      erw [eqToHom_refl, eqToHom_refl]
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm

namespace TopCat

noncomputable def hocolimMap (Φ : J ⥤ J') (D : J' ⥤ TopCat.{max v u}) :
    hocolim.{v, u} (Φ ⋙ D) ⟶ hocolim.{v, u} D :=
  coend.desc (fun j => D.obj (Φ.obj j) ◁ (Functor.whiskerRight (Under.postMapFunctor Φ)
      (Cat.opFunctor ⋙ nerveFunctor ⋙ SSet.uliftFunctor.{u, v} ⋙ SSet.toTop)).app (op j) ≫
    coend.ι (((Under.mapFunctor J' ⋙ Cat.opFunctor ⋙ nerveFunctor) ⋙
      (SSet.uliftFunctor.{u, v} ⋙ SSet.toTop)) ⋙ (curriedTensor TopCat).flip ⋙
        (Functor.whiskeringLeft J' _ _).obj D) (Φ.obj j))
    (fun {i j} g => by
      let W : Jᵒᵖ ⥤ TopCat.{max v u} := (Under.mapFunctor J ⋙ Cat.opFunctor ⋙ nerveFunctor) ⋙
        (SSet.uliftFunctor.{u, v} ⋙ SSet.toTop)
      let W' : J'ᵒᵖ ⥤ TopCat.{max v u} := (Under.mapFunctor J' ⋙ Cat.opFunctor ⋙ nerveFunctor) ⋙
        (SSet.uliftFunctor.{u, v} ⋙ SSet.toTop)
      let α := Functor.whiskerRight (Under.postMapFunctor Φ)
        (Cat.opFunctor ⋙ nerveFunctor ⋙ SSet.uliftFunctor.{u, v} ⋙ SSet.toTop)
      have h := coend.condition (W' ⋙ (curriedTensor TopCat).flip ⋙
        (Functor.whiskeringLeft J' _ _).obj D) (Φ.map g)
      have e₁ : D.obj (Φ.obj i) ◁ W.map g.op ≫ D.obj (Φ.obj i) ◁ α.app (op i) =
          D.obj (Φ.obj i) ◁ α.app (op j) ≫ D.obj (Φ.obj i) ◁ W'.map (Φ.map g).op := by
        rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp]
        exact congrArg (D.obj (Φ.obj i) ◁ ·) (α.naturality g.op)
      have e₂ : D.map (Φ.map g) ▷ W.obj (op j) ≫ D.obj (Φ.obj j) ◁ α.app (op j) =
          D.obj (Φ.obj i) ◁ α.app (op j) ≫ D.map (Φ.map g) ▷ W'.obj (op (Φ.obj j)) :=
        (whisker_exchange _ _).symm
      change D.obj (Φ.obj i) ◁ W.map g.op ≫ D.obj (Φ.obj i) ◁ α.app (op i) ≫ _ =
        D.map (Φ.map g) ▷ W.obj (op j) ≫ D.obj (Φ.obj j) ◁ α.app (op j) ≫ _
      erw [reassoc_of% e₁, reassoc_of% e₂]
      exact congrArg (D.obj (Φ.obj i) ◁ α.app (op j) ≫ ·) h)

end TopCat

end HocolimMap

namespace CategoryTheory

variable {M : Type u} [Category.{v} M]

inductive ObjectProperty.closedCoverClosure (J : ObjectProperty (Square M)) (P : ObjectProperty M) :
    M → Prop
  | of {X : M} : P X → closedCoverClosure J P X
  | iso {X Y : M} : closedCoverClosure J P X → (X ≅ Y) → closedCoverClosure J P Y
  | cover (sq : Square M) : J sq → sq.IsPullback → closedCoverClosure J P sq.X₂ →
      closedCoverClosure J P sq.X₃ → closedCoverClosure J P sq.X₄ → closedCoverClosure J P sq.X₁

abbrev Theta.DiskCategory (n : ℕ) (J : ObjectProperty (Square M))
    (j : (Theta.ZeroPointed n)ᵒᵖ ⥤ M) : Type u :=
  ObjectProperty.FullSubcategory (ObjectProperty.closedCoverClosure J j.essImage)

abbrev Theta.CompactDiskCategory (n : ℕ) (J : ObjectProperty (Square M))
    (j : (Theta n)ᵒᵖ ⥤ M) : Type u :=
  ObjectProperty.FullSubcategory (ObjectProperty.closedCoverClosure J j.essImage)

noncomputable def ObjectProperty.factorizationHomology {M : Type u} [Category.{u} M]
    (P : ObjectProperty M) (F : P.FullSubcategory ⥤ TopCat.{u}) (X : M) : TopCat.{u} :=
  TopCat.hocolim (CostructuredArrow.proj P.ι X ⋙ F)

noncomputable def ObjectProperty.factorizationHomologyMap {M : Type u} [Category.{u} M]
    (P : ObjectProperty M) (F : P.FullSubcategory ⥤ TopCat.{u}) {X Y : M} (f : X ⟶ Y) :
    TopCat.hocolim (CostructuredArrow.proj P.ι X ⋙ F) ⟶
      TopCat.hocolim (CostructuredArrow.proj P.ι Y ⋙ F) :=
  TopCat.hocolimMap.{u} (CostructuredArrow.map f) (CostructuredArrow.proj P.ι Y ⋙ F)

noncomputable def ObjectProperty.factorizationHomologyFunctor {M : Type u} [Category.{u} M]
    (P : ObjectProperty M) (F : P.FullSubcategory ⥤ TopCat.{u}) : M ⥤ TopCat.{u} where
  obj X := TopCat.hocolim (CostructuredArrow.proj P.ι X ⋙ F)
  map := P.factorizationHomologyMap F
  map_id X := by
    have hmap : CostructuredArrow.map (S := P.ι) (𝟙 X) = 𝟭 _ :=
      CategoryTheory.Functor.ext_of_iso
        (NatIso.ofComponents (fun _ ↦ CostructuredArrow.isoMk (Iso.refl _)))
        (fun _ ↦ by
          simp only [CostructuredArrow.map, Comma.mapRight, ι_obj, Functor.const_obj_obj,
            Functor.const_map_app, CostructuredArrow.right_eq_id, Category.comp_id, Functor.id_obj]
          rfl)
        (fun _ ↦ by
          ext
          simp only [CostructuredArrow.map_obj_left, Functor.id_obj, NatIso.ofComponents_hom_app,
            CostructuredArrow.isoMk_hom_left, Iso.refl_hom, FullSubcategory.id_hom,
            CostructuredArrow.eqToHom_left, eqToHom_refl])
    have hcongr : ∀ {Φ : CostructuredArrow P.ι X ⥤ CostructuredArrow P.ι X} (h : Φ = 𝟭 _)
        (D : CostructuredArrow P.ι X ⥤ TopCat.{u}),
        TopCat.hocolimMap.{u} Φ D = eqToHom (by rw [h]) ≫ TopCat.hocolimMap.{u} (𝟭 _) D := by
      intro Φ h D
      subst h
      simp only [eqToHom_refl, Category.id_comp]
    have hid (D : CostructuredArrow P.ι X ⥤ TopCat.{u}) : TopCat.hocolimMap.{u} (𝟭 _) D = 𝟙 _ := by
      refine coend.hom_ext fun j => (coend.ι_desc _ _ _).trans ?_
      have hα : (Functor.whiskerRight (Under.postMapFunctor (𝟭 (CostructuredArrow P.ι X)))
          (Cat.opFunctor ⋙ nerveFunctor ⋙ SSet.uliftFunctor.{u, u} ⋙ SSet.toTop)).app (op j) =
            𝟙 _ :=
        (Cat.opFunctor ⋙ nerveFunctor ⋙ SSet.uliftFunctor.{u, u} ⋙ SSet.toTop).map_id _
      erw [hα, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    rw [ObjectProperty.factorizationHomologyMap, hcongr hmap, hid, Category.comp_id]
    rfl
  map_comp {X Y Z} f g := by
    have hmap : CostructuredArrow.map (S := P.ι) (f ≫ g) =
        CostructuredArrow.map f ⋙ CostructuredArrow.map g :=
      CategoryTheory.Functor.ext_of_iso
        (NatIso.ofComponents (fun _ ↦ CostructuredArrow.isoMk (Iso.refl _)))
        (fun _ ↦ by
          simp only [CostructuredArrow.map, Comma.mapRight, ι_obj, Functor.const_obj_obj,
            Functor.const_map_app, CostructuredArrow.right_eq_id, Functor.comp_obj, Category.assoc])
        (fun _ ↦ by
          ext
          simp only [CostructuredArrow.map_obj_left, Functor.comp_obj, NatIso.ofComponents_hom_app,
            CostructuredArrow.isoMk_hom_left, Iso.refl_hom, FullSubcategory.id_hom,
            CostructuredArrow.eqToHom_left, eqToHom_refl])
    have hcongr : ∀ {Φ Φ' : CostructuredArrow P.ι X ⥤ CostructuredArrow P.ι Z} (h : Φ = Φ')
        (D : CostructuredArrow P.ι Z ⥤ TopCat.{u}),
        TopCat.hocolimMap.{u} Φ D = eqToHom (by rw [h]) ≫ TopCat.hocolimMap.{u} Φ' D := by
      intro Φ Φ' h D
      subst h
      simp only [eqToHom_refl, Category.id_comp]
    have hcomp (D : CostructuredArrow P.ι Z ⥤ TopCat.{u}) :
        TopCat.hocolimMap.{u} (CostructuredArrow.map f ⋙ CostructuredArrow.map g) D =
          TopCat.hocolimMap.{u} (CostructuredArrow.map f) (CostructuredArrow.map g ⋙ D) ≫
            TopCat.hocolimMap.{u} (CostructuredArrow.map g) D := by
      refine coend.hom_ext fun j => (coend.ι_desc _ _ _).trans ?_
      have hα := (Cat.opFunctor ⋙ nerveFunctor ⋙ SSet.uliftFunctor.{u, u} ⋙ SSet.toTop).map_comp
        (Under.post (X := j) (CostructuredArrow.map f)).toCatHom
        (Under.post (X := (CostructuredArrow.map f).obj j) (CostructuredArrow.map g)).toCatHom
      have hι : ∀ {J J' : Type u} [Category.{u} J] [Category.{u} J'] (Φ : J ⥤ J')
          (D : J' ⥤ TopCat.{u}) (j : J),
          coend.ι _ j ≫ TopCat.hocolimMap.{u} Φ D = D.obj (Φ.obj j) ◁ (Functor.whiskerRight
            (Under.postMapFunctor Φ)
            (Cat.opFunctor ⋙ nerveFunctor ⋙ SSet.uliftFunctor.{u, u} ⋙ SSet.toTop)).app (op j) ≫
          coend.ι (((Under.mapFunctor J' ⋙ Cat.opFunctor ⋙ nerveFunctor) ⋙
            (SSet.uliftFunctor.{u, u} ⋙ SSet.toTop)) ⋙ (curriedTensor TopCat).flip ⋙
              (Functor.whiskeringLeft J' _ _).obj D) (Φ.obj j) :=
        fun _ _ _ => coend.ι_desc _ _ _
      refine Eq.trans ?_ (congrArg (· ≫ TopCat.hocolimMap.{u} (CostructuredArrow.map g) D)
        (hι (CostructuredArrow.map f) (CostructuredArrow.map g ⋙ D) j).symm)
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine Eq.trans ?_
        (congrArg (_ ≫ ·) (hι (CostructuredArrow.map g) D ((CostructuredArrow.map f).obj j)).symm)
      refine Eq.trans ?_ (MonoidalCategory.whiskerLeft_comp_assoc (D.obj
        ((CostructuredArrow.map g).obj ((CostructuredArrow.map f).obj j))) _ _ _)
      exact congrArg (fun x => D.obj _ ◁ x ≫ _) hα
    rw [ObjectProperty.factorizationHomologyMap, hcongr hmap, hcomp]
    exact Category.id_comp _

noncomputable def ObjectProperty.augmentation {M : Type u} [Category.{u} M] (P : ObjectProperty M)
    (F : P.FullSubcategory ⥤ TopCat.{u}) (X : P.FullSubcategory) :
    TopCat.hocolim (CostructuredArrow.proj P.ι X.obj ⋙ F) ⟶ F.obj X :=
  coend.desc (fun j => CartesianMonoidalCategory.fst _ _ ≫
      F.map (ObjectProperty.homMk j.hom : j.left ⟶ X))
    (fun {i j} g => by
      change (_ ◁ _) ≫ CartesianMonoidalCategory.fst _ _ ≫ _ =
        (_ ▷ _) ≫ CartesianMonoidalCategory.fst _ _ ≫ _
      rw [CartesianMonoidalCategory.whiskerLeft_fst_assoc,
        CartesianMonoidalCategory.whiskerRight_fst_assoc]
      congr 1
      refine Eq.trans ?_ (F.map_comp g.left (ObjectProperty.homMk j.hom))
      exact congrArg F.map (by ext; exact (CostructuredArrow.w g).symm))

noncomputable def ObjectProperty.factorizationHomologyNatTrans {M : Type u} [Category.{u} M]
    (P : ObjectProperty M) {F F' : P.FullSubcategory ⥤ TopCat.{u}} (α : F ⟶ F') :
    P.factorizationHomologyFunctor F ⟶ P.factorizationHomologyFunctor F' where
  app X := coend.map (Functor.whiskerLeft (((Under.mapFunctor (CostructuredArrow P.ι X) ⋙
      Cat.opFunctor ⋙ nerveFunctor) ⋙ (SSet.uliftFunctor.{u, u} ⋙ SSet.toTop)) ⋙
        (curriedTensor TopCat).flip)
    ((Functor.whiskeringLeft _ _ _).map (Functor.whiskerLeft (CostructuredArrow.proj P.ι X) α)))
  naturality X Y f := by
    refine coend.hom_ext fun j => ?_
    have hι : ∀ (D : CostructuredArrow P.ι Y ⥤ TopCat.{u}),
        coend.ι _ j ≫ TopCat.hocolimMap.{u} (CostructuredArrow.map f) D =
          D.obj ((CostructuredArrow.map f).obj j) ◁ (Functor.whiskerRight
            (Under.postMapFunctor (CostructuredArrow.map f))
            (Cat.opFunctor ⋙ nerveFunctor ⋙ SSet.uliftFunctor.{u, u} ⋙ SSet.toTop)).app (op j) ≫
          coend.ι (((Under.mapFunctor (CostructuredArrow P.ι Y) ⋙ Cat.opFunctor ⋙ nerveFunctor) ⋙
            (SSet.uliftFunctor.{u, u} ⋙ SSet.toTop)) ⋙ (curriedTensor TopCat).flip ⋙
              (Functor.whiskeringLeft _ _ _).obj D) ((CostructuredArrow.map f).obj j) :=
      fun _ => coend.ι_desc _ _ _
    erw [reassoc_of% (hι (CostructuredArrow.proj P.ι Y ⋙ F))]
    erw [Category.assoc, coend.ι_map, coend.ι_map_assoc]
    erw [hι (CostructuredArrow.proj P.ι Y ⋙ F')]
    exact (whisker_exchange_assoc (C := TopCat.{u}) _ _ _).symm

noncomputable def ObjectProperty.factorizationHomologyBifunctor {M : Type u} [Category.{u} M]
    (P : ObjectProperty M) : (P.FullSubcategory ⥤ TopCat.{u}) ⥤ (M ⥤ TopCat.{u}) where
  obj F := P.factorizationHomologyFunctor F
  map α := P.factorizationHomologyNatTrans α
  map_id F := NatTrans.ext (funext fun X => by
    simp only [ObjectProperty.factorizationHomologyNatTrans, Functor.whiskerLeft_id',
      CategoryTheory.Functor.map_id]
    erw [coend.map_id]
    rfl)
  map_comp α β := NatTrans.ext (funext fun X => by
    simp only [ObjectProperty.factorizationHomologyNatTrans, Functor.whiskerLeft_comp,
      CategoryTheory.Functor.map_comp]
    erw [← coend.map_comp]
    rfl)

namespace MorphismProperty

variable (W W₁ W₂ : MorphismProperty M)

abbrev ArrowSubcategory : Type (max u v) :=
  ObjectProperty.FullSubcategory fun f : Arrow M => W f.hom

abbrev ComposablePairs : Type (max u v) :=
  ObjectProperty.FullSubcategory fun F : ComposableArrows M 2 => W₁ (F.map' 0 1) ∧ W₂ (F.map' 1 2)

def compositionFunctor : ComposablePairs W₁ W₂ ⥤ Arrow M where
  obj F := Arrow.mk (F.obj.map' 0 2)
  map φ := Arrow.homMk (φ.hom.app _) (φ.hom.app _) (φ.hom.naturality _).symm

abbrev ComposablePairsUnder (X : M) : Type (max u v) :=
  ObjectProperty.FullSubcategory fun g : Arrow (Under X) => W₁ g.left.hom ∧ W₂ g.hom.right

def compositionUnder (X : M) : ComposablePairsUnder W₁ W₂ X ⥤ Under X :=
  ObjectProperty.ι _ ⋙ Arrow.rightFunc

end MorphismProperty

abbrev FramedTangleCategory (W₁ W₂ : MorphismProperty M) (R : M) : Type (max u v) :=
  MorphismProperty.ComposablePairsUnder W₁ W₂ R

abbrev FramedTangle (W₁ W₂ : MorphismProperty M) (R D : M) : Type (max u v) :=
  (ObjectProperty.ι _ ⋙ Arrow.rightFunc ⋙ Under.forget R :
    FramedTangleCategory W₁ W₂ R ⥤ M).Fiber D

end CategoryTheory
