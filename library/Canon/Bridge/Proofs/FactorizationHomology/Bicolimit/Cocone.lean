import Canon.Other.Proofs.Lemmas.FactorizationHomology.RepLocalSystem.DiscSystem
import Mathlib.CategoryTheory.Bicategory.Grothendieck

/-!
# Cocones on diagrams of presentable linear categories

A cocone on a pseudofunctor from a category to presentable linear categories is a family of
cocontinuous linear functors with isomorphisms at the arrows.  Such a cocone induces a functor out
of the Grothendieck construction of the diagram of underlying categories, which inverts the arrows
whose vertical part is invertible.
-/

open CategoryTheory Limits Bicategory
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open Canon Canon.PresentableLinearCategory

variable {k : Type w} [CommRing k] {J : Type w} [SmallCategory J]

variable (k) in
/-- The underlying category of a presentable linear category, as a pseudofunctor. -/
def underlyingCat : PresentableLinearCategory.{w, w, w + 1} k ⥤ᵖ Cat.{w, w + 1} where
  obj C := Cat.of C.carrier
  map F := F.functor.toCatHom
  map₂ η := η.iso.hom.toCatHom₂
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_id _ := Cat.Hom₂.ext rfl
  map₂_comp _ _ := Cat.Hom₂.ext rfl
  map₂_whisker_left _ _ _ _ := Cat.Hom₂.ext (NatTrans.ext (funext fun _ =>
    ((Category.id_comp _).trans (Category.comp_id _)).symm))
  map₂_whisker_right _ _ := Cat.Hom₂.ext (NatTrans.ext (funext fun _ =>
    ((Category.id_comp _).trans (Category.comp_id _)).symm))
  map₂_associator f g h := Cat.Hom₂.ext (NatTrans.ext (funext fun X => by
    show 𝟙 (h.functor.obj (g.functor.obj (f.functor.obj X))) =
      𝟙 _ ≫ h.functor.map (𝟙 (g.functor.obj (f.functor.obj X))) ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    simp))
  map₂_left_unitor f := Cat.Hom₂.ext (NatTrans.ext (funext fun X => by
    show 𝟙 (f.functor.obj X) = 𝟙 _ ≫ f.functor.map (𝟙 X) ≫ 𝟙 _
    exact ((Category.id_comp _).trans ((Category.comp_id _).trans (f.functor.map_id X))).symm))
  map₂_right_unitor f := Cat.Hom₂.ext (NatTrans.ext (funext fun X => by
    show 𝟙 (f.functor.obj X) = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    simp))

/-- The Grothendieck construction of the underlying categories of a diagram. -/
abbrev Fibres (F : LocallyDiscrete J ⥤ᵖ PresentableLinearCategory.{w, w, w + 1} k) : Type (w + 1) :=
  Pseudofunctor.Grothendieck (F.comp (underlyingCat k))

variable (F : LocallyDiscrete J ⥤ᵖ PresentableLinearCategory.{w, w, w + 1} k)

/-- The functor of an arrow of the diagram. -/
abbrev push {i j : J} (f : i ⟶ j) : (F.obj ⟨i⟩).carrier ⥤ (F.obj ⟨j⟩).carrier :=
  (F.map f.toLoc).functor

/-- The unit isomorphism of the diagram. -/
abbrev pushId (i : J) : push F (𝟙 i) ≅ 𝟭 (F.obj ⟨i⟩).carrier :=
  (F.mapId ⟨i⟩).hom.iso

/-- The composition isomorphism of the diagram. -/
abbrev pushComp {i j l : J} (f : i ⟶ j) (g : j ⟶ l) : push F (f ≫ g) ≅ push F f ⋙ push F g :=
  (F.mapComp f.toLoc g.toLoc).hom.iso

theorem fibres_id_fiber (X : Fibres F) :
    (𝟙 X : X ⟶ X).fiber = (pushId F X.base).hom.app X.fiber :=
  Category.comp_id _

theorem fibres_comp_fiber {X Y Z : Fibres F} (a : X ⟶ Y) (b : Y ⟶ Z) :
    (a ≫ b).fiber = (pushComp F a.base b.base).hom.app X.fiber ≫
      (push F b.base).map a.fiber ≫ b.fiber :=
  congrArg (· ≫ _) (Category.comp_id _)

variable {F} {E : PresentableLinearCategory.{w, w, w + 1} k}

/-- The isomorphism of a cocone at an arrow. -/
def natIso (σ : F ⟶ constPseudofunctor _ E) {i j : J} (f : i ⟶ j) :
    push F f ⋙ (σ.app ⟨j⟩).functor ≅ (σ.app ⟨i⟩).functor :=
  (σ.naturality (a := ⟨i⟩) (b := ⟨j⟩) f.toLoc).hom.iso ≪≫ Functor.rightUnitor _

theorem natIso_app (σ : F ⟶ constPseudofunctor _ E) {i j : J} (f : i ⟶ j)
    (X : (F.obj ⟨i⟩).carrier) :
    (natIso σ f).hom.app X = (σ.naturality (a := ⟨i⟩) (b := ⟨j⟩) f.toLoc).hom.iso.hom.app X :=
  Category.comp_id _

theorem natIso_id (σ : F ⟶ constPseudofunctor _ E) (i : J) (X : (F.obj ⟨i⟩).carrier) :
    (natIso σ (𝟙 i)).hom.app X = (σ.app ⟨i⟩).functor.map ((pushId F i).hom.app X) :=
  (natIso_app σ (𝟙 i) X).trans (naturality_id_component _ _ _ (σ.naturality_id ⟨i⟩) X)

theorem natIso_comp (σ : F ⟶ constPseudofunctor _ E) {i j l : J} (f : i ⟶ j) (g : j ⟶ l)
    (X : (F.obj ⟨i⟩).carrier) :
    (natIso σ (f ≫ g)).hom.app X = (σ.app ⟨l⟩).functor.map ((pushComp F f g).hom.app X) ≫
      (natIso σ g).hom.app ((push F f).obj X) ≫ (natIso σ f).hom.app X := by
  rw [natIso_app, natIso_app, natIso_app]
  exact naturality_comp_component _ _ _ _ _ _ _
    (σ.naturality_comp (a := ⟨i⟩) (b := ⟨j⟩) (c := ⟨l⟩) f.toLoc g.toLoc) X

theorem natIso_postcomp {D : PresentableLinearCategory.{w, w, w + 1} k}
    (σ : F ⟶ constPseudofunctor _ D) (φ : D ⟶ E) {i j : J} (f : i ⟶ j)
    (X : (F.obj ⟨i⟩).carrier) :
    (natIso (σ ≫ constPseudofunctorMap φ) f).hom.app X =
      φ.functor.map ((natIso σ f).hom.app X) := by
  rw [natIso_app, natIso_app]
  exact postcomp_naturality_app σ φ f.toLoc X

/-- A cocone from functors and isomorphisms satisfying the two laws. -/
def mkCocone (app : ∀ i : J, F.obj ⟨i⟩ ⟶ E)
    (iso : ∀ {i j : J} (f : i ⟶ j), push F f ⋙ (app j).functor ≅ (app i).functor)
    (iso_id : ∀ i X, (iso (𝟙 i)).hom.app X = (app i).functor.map ((pushId F i).hom.app X))
    (iso_comp : ∀ {i j l : J} (f : i ⟶ j) (g : j ⟶ l) X, (iso (f ≫ g)).hom.app X =
      (app l).functor.map ((pushComp F f g).hom.app X) ≫
        (iso g).hom.app ((push F f).obj X) ≫ (iso f).hom.app X) :
    F ⟶ constPseudofunctor _ E where
  app i := app i.as
  naturality f := isoMk (iso f.as ≪≫ (Functor.rightUnitor _).symm)
  naturality_naturality {i j f g} η := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    rw [show η = 𝟙 f from Subsingleton.elim _ _]
    simp
  naturality_id i := hom₂_ext fun X => unit_component (iso_id i.as X)
  naturality_comp f g := hom₂_ext fun X => comp_component (iso_comp f.as g.as X)

theorem natIso_mkCocone (app : ∀ i : J, F.obj ⟨i⟩ ⟶ E)
    (iso : ∀ {i j : J} (f : i ⟶ j), push F f ⋙ (app j).functor ≅ (app i).functor)
    (iso_id : ∀ i X, (iso (𝟙 i)).hom.app X = (app i).functor.map ((pushId F i).hom.app X))
    (iso_comp : ∀ {i j l : J} (f : i ⟶ j) (g : j ⟶ l) X, (iso (f ≫ g)).hom.app X =
      (app l).functor.map ((pushComp F f g).hom.app X) ≫
        (iso g).hom.app ((push F f).obj X) ≫ (iso f).hom.app X)
    {i j : J} (f : i ⟶ j) (X : (F.obj ⟨i⟩).carrier) :
    (natIso (mkCocone app iso iso_id iso_comp) f).hom.app X = (iso f).hom.app X :=
  (natIso_app _ f X).trans (Category.comp_id _)

/-- Isomorphisms of the functors of two cocones which commute with the isomorphisms at the arrows
give an isomorphism of cocones. -/
def coconeIsoOfComponents {σ τ : F ⟶ constPseudofunctor _ E}
    (e : ∀ i : J, (σ.app ⟨i⟩).functor ≅ (τ.app ⟨i⟩).functor)
    (he : ∀ {i j : J} (f : i ⟶ j) (X : (F.obj ⟨i⟩).carrier),
      (e j).hom.app ((push F f).obj X) ≫ (natIso τ f).hom.app X =
        (natIso σ f).hom.app X ≫ (e i).hom.app X) : σ ≅ τ :=
  Pseudofunctor.StrongTrans.isoMk (fun i => isoMk (e i.as)) fun {i j} f => hom₂_ext fun X => by
    exact (congrArg _ (natIso_app τ f.as X)).symm.trans
      ((he f.as X).trans (congrArg (· ≫ _) (natIso_app σ f.as X)))

/-- A modification commutes with the isomorphisms at the arrows. -/
theorem modification_natIso {σ τ : F ⟶ constPseudofunctor _ E} (m : σ ⟶ τ) {i j : J} (f : i ⟶ j)
    (X : (F.obj ⟨i⟩).carrier) :
    (m.as.app ⟨j⟩).iso.hom.app ((push F f).obj X) ≫ (natIso τ f).hom.app X =
      (natIso σ f).hom.app X ≫ (m.as.app ⟨i⟩).iso.hom.app X := by
  rw [natIso_app, natIso_app]
  exact congrArg (fun z => z.iso.hom.app X) (m.as.naturality (a := ⟨i⟩) (b := ⟨j⟩) f.toLoc)

/-- The inverses of the isomorphisms of a cocone compose like the arrows of the Grothendieck
construction. -/
theorem inv_natIso_comp (τ : F ⟶ constPseudofunctor _ E) {i j l : J} (f : i ⟶ j) (g : j ⟶ l)
    {x : (F.obj ⟨i⟩).carrier} {y : (F.obj ⟨j⟩).carrier} {z : (F.obj ⟨l⟩).carrier}
    (u : (push F f).obj x ⟶ y) (v : (push F g).obj y ⟶ z) :
    (natIso τ (f ≫ g)).inv.app x ≫
        (τ.app ⟨l⟩).functor.map ((pushComp F f g).hom.app x ≫ (push F g).map u ≫ v) =
      ((natIso τ f).inv.app x ≫ (τ.app ⟨j⟩).functor.map u) ≫
        (natIso τ g).inv.app y ≫ (τ.app ⟨l⟩).functor.map v := by
  have hn := (natIso τ g).inv.naturality u
  rw [← cancel_epi ((natIso τ (f ≫ g)).hom.app x), Iso.hom_inv_id_app_assoc, natIso_comp]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Functor.map_comp]
  rw [reassoc_of% hn]
  simp

/-- The functor out of the Grothendieck construction induced by a cocone. -/
def descend (τ : F ⟶ constPseudofunctor _ E) : Fibres F ⥤ E.carrier where
  obj X := (τ.app ⟨X.base⟩).functor.obj X.fiber
  map {X Y} a := (natIso τ a.base).inv.app X.fiber ≫ (τ.app ⟨Y.base⟩).functor.map a.fiber
  map_id X := by
    rw [fibres_id_fiber]
    exact (congrArg (_ ≫ ·) (natIso_id τ X.base X.fiber).symm).trans
      ((natIso τ (𝟙 X.base)).inv_hom_id_app X.fiber)
  map_comp {X Y Z} a b :=
    (congrArg (fun u => (natIso τ (a.base ≫ b.base)).inv.app X.fiber ≫
      (τ.app ⟨Z.base⟩).functor.map u) (fibres_comp_fiber F a b)).trans
      (inv_natIso_comp τ a.base b.base a.fiber b.fiber)

theorem descend_map (τ : F ⟶ constPseudofunctor _ E) {X Y : Fibres F} (a : X ⟶ Y) :
    (descend τ).map a =
      (natIso τ a.base).inv.app X.fiber ≫ (τ.app ⟨Y.base⟩).functor.map a.fiber :=
  rfl

/-- A cocone inverts the arrows whose vertical part is invertible. -/
theorem isIso_descend_map (τ : F ⟶ constPseudofunctor _ E) {X Y : Fibres F} (a : X ⟶ Y)
    (h : IsIso a.fiber) : IsIso ((descend τ).map a) := by
  rw [descend_map]
  exact IsIso.comp_isIso' ((natIso τ a.base).app X.fiber).isIso_inv
    (@Functor.map_isIso _ _ _ _ _ _ (τ.app ⟨Y.base⟩).functor a.fiber h)

end FactorizationHomology.Bridge

end
