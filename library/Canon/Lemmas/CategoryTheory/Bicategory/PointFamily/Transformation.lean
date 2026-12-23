/-
Transformations and modifications are determined on an object that everything is a retract of.
-/
import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import Canon.Lemmas.CategoryTheory.Bicategory.PointFamily.Image

/-!
# Extension of transformations from a generator

Let every object of `M` be a retract of `R`. A transformation of pseudofunctors `F`, `F'` on the
endomorphisms of `R` extends to one on `M` when idempotent 2-morphisms split, and a 2-morphism of
components at `R` that commutes with the endomorphisms extends to a modification. Both are
determined by their values at the points.

## Main definitions and results

* `CategoryTheory.Bicategory.PointTrans`: transformations on the endomorphisms of an object.
* `CategoryTheory.Bicategory.PointTrans.extend`: the extension, with
  `CategoryTheory.Bicategory.PointTrans.extend_square` its values at points.
* `CategoryTheory.Pseudofunctor.StrongTrans.modificationOfPoint`: extension of modifications.
* `CategoryTheory.Bicategory.PointTrans.hom_ext_point`: uniqueness.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace CategoryTheory.Bicategory

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {R X Y : M} {I : D} {ψ : EndoMap R I}

namespace PointFamily

variable {T T' : D}

/-- An isomorphism of families read along a 1-morphism. -/
@[simps!, reducible]
def precompIso {W W' : PointFamily ψ Y T} (e : W ≅ W') (f : X ⟶ Y) :
    W.precomp f ≅ W'.precomp f :=
  isoMk (NatIso.ofComponents (fun x => appIso e (x ≫ f)) fun θ =>
    e.hom.nat.naturality (θ ▷ f)) fun c x => by
    change ψ.functor.obj c ◁ e.hom.nat.app (x ≫ f) ≫
        (W'.act c (x ≫ f)).hom ≫ W'.functor.map (α_ c x f).inv =
      ((W.act c (x ≫ f)).hom ≫ W.functor.map (α_ c x f).inv) ≫ e.hom.nat.app ((c ≫ x) ≫ f)
    rw [e.hom.comm_assoc, Category.assoc, e.hom.nat.naturality]

/-- Reading along `f` commutes with composing afterwards. -/
@[simps!, reducible]
def precompPostcomp (W : PointFamily ψ Y T) (f : X ⟶ Y) (g : T ⟶ T') :
    (W.precomp f).postcomp g ≅ (W.postcomp g).precomp f :=
  isoMk (NatIso.ofComponents (fun x => Iso.refl _) fun θ => by simp) fun c x => by
    simp

end PointFamily

variable (F F' : M ⥤ᵖ D) (R)

/-- A transformation of two pseudofunctors on the endomorphisms of an object. -/
structure PointTrans where
  /-- The component. -/
  app : F.obj R ⟶ F'.obj R
  /-- The squares. -/
  naturality (c : R ⟶ R) : F.map c ≫ app ≅ app ≫ F'.map c
  naturality_naturality {c d : R ⟶ R} (η : c ⟶ d) :
    F.map₂ η ▷ app ≫ (naturality d).hom = (naturality c).hom ≫ app ◁ F'.map₂ η
  naturality_comp (c d : R ⟶ R) :
    (naturality (c ≫ d)).hom ≫ app ◁ (F'.mapComp c d).hom =
      (F.mapComp c d).hom ▷ app ≫ (α_ _ _ _).hom ≫ F.map c ◁ (naturality d).hom ≫
        (α_ _ _ _).inv ≫ (naturality c).hom ▷ F'.map d ≫ (α_ _ _ _).hom

variable {R F F'}

namespace PointTrans

/-- The image of an inverse associator. -/
private theorem map₂_associator_inv'' (G : M ⥤ᵖ D) {a b c d : M} (f : a ⟶ b) (g : b ⟶ c)
    (h : c ⟶ d) :
    G.map₂ (α_ f g h).inv = (G.mapComp f (g ≫ h)).hom ≫ G.map f ◁ (G.mapComp g h).hom ≫
      (α_ (G.map f) (G.map g) (G.map h)).inv ≫ (G.mapComp f g).inv ▷ G.map h ≫
        (G.mapComp (f ≫ g) h).inv := by
  rw [G.mapComp_assoc_left_inv]
  simp

variable (t : PointTrans R F F')

/-- The values of the extension at the points of an object. -/
@[simps, reducible]
def family (X : M) : PointFamily (EndoMap.ofPseudofunctor F R) X (F'.obj X) where
  functor :=
    { obj := fun x => t.app ≫ F'.map x
      map := fun θ => t.app ◁ F'.map₂ θ }
  act c x := (α_ _ _ _).symm ≪≫ whiskerRightIso (t.naturality c) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (F'.mapComp c x).symm
  act_naturality_left {c c'} η x := by
    change F.map₂ η ▷ (t.app ≫ F'.map x) ≫ (α_ _ _ _).inv ≫ (t.naturality c').hom ▷ F'.map x ≫
        (α_ _ _ _).hom ≫ t.app ◁ (F'.mapComp c' x).inv =
      ((α_ _ _ _).inv ≫ (t.naturality c).hom ▷ F'.map x ≫ (α_ _ _ _).hom ≫
        t.app ◁ (F'.mapComp c x).inv) ≫ t.app ◁ F'.map₂ (η ▷ x)
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, t.naturality_naturality]
    simp
  act_naturality_right c x y θ := by
    change F.map c ◁ t.app ◁ F'.map₂ θ ≫ (α_ _ _ _).inv ≫ (t.naturality c).hom ▷ F'.map y ≫
        (α_ _ _ _).hom ≫ t.app ◁ (F'.mapComp c y).inv =
      ((α_ _ _ _).inv ≫ (t.naturality c).hom ▷ F'.map x ≫ (α_ _ _ _).hom ≫
        t.app ◁ (F'.mapComp c x).inv) ≫ t.app ◁ F'.map₂ (c ◁ θ)
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
    simp
  act_assoc c d x := by
    have h := t.naturality_comp c d
    rw [← cancel_mono (t.app ◁ (F'.mapComp c d).inv)] at h
    simp only [Category.assoc, whiskerLeft_hom_inv, Category.comp_id] at h
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
      Bicategory.whiskerLeft_comp, Category.assoc]
    rw [h, Pseudofunctor.map₂_associator]
    simp only [comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc,
      whiskerLeft_inv_hom_assoc]
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
    simp

/-- The values at points of composites with `f`. -/
def familyPostcomp (f : X ⟶ Y) :
    (t.family X).postcomp (F'.map f) ≅ (t.family Y).precomp f :=
  PointFamily.isoMk (NatIso.ofComponents
    (fun x => α_ _ _ _ ≪≫ whiskerLeftIso t.app (F'.mapComp x f).symm) fun θ => by
      change (t.app ◁ F'.map₂ θ) ▷ F'.map f ≫ (α_ _ _ _).hom ≫ t.app ◁ (F'.mapComp _ f).inv =
        ((α_ _ _ _).hom ≫ t.app ◁ (F'.mapComp _ f).inv) ≫ t.app ◁ F'.map₂ (θ ▷ f)
      simp) fun c x => by
    simp only [NatIso.ofComponents_hom_app, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom, Functor.mapIso_hom, Bicategory.whiskerLeft_comp, comp_whiskerRight,
      Category.assoc]
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
      map₂_associator_inv'' F' c x f]
    simp

theorem familyPostcomp_hom_app (f : X ⟶ Y) (x : R ⟶ X) :
    (t.familyPostcomp f).hom.nat.app x =
      (α_ _ _ _).hom ≫ t.app ◁ (F'.mapComp x f).inv := rfl

variable (r : ∀ X, PointRetraction R X)
  (hD : ∀ a b : D, IsIdempotentComplete (a ⟶ b))

include r hD in
theorem exists_component (X : M) : ∃ g : F.obj X ⟶ F'.obj X,
    Nonempty ((PointFamily.image F R X).postcomp g ≅ t.family X) :=
  ((Realisation.image F (r X)).restrict_essSurj (hD _ _)).mem_essImage (t.family X)

/-- The component of the extension. -/
def component (X : M) : F.obj X ⟶ F'.obj X :=
  (t.exists_component r hD X).choose

/-- The component at the points. -/
def componentIso (X : M) :
    (PointFamily.image F R X).postcomp (t.component r hD X) ≅ t.family X :=
  (t.exists_component r hD X).choose_spec.some

/-- The square of the extension at a point. -/
abbrev square {X : M} (x : R ⟶ X) : F.map x ≫ t.component r hD X ≅ t.app ≫ F'.map x :=
  PointFamily.appIso (t.componentIso r hD X) x

/-- The squares of the extension, read at the points. -/
def naturalityFamily (f : X ⟶ Y) :
    (PointFamily.image F R X).postcomp (F.map f ≫ t.component r hD Y) ≅
      (PointFamily.image F R X).postcomp (t.component r hD X ≫ F'.map f) :=
  PointFamily.postcompComp _ _ _ ≪≫
    PointFamily.postcompIso (PointFamily.imagePostcomp F f) _ ≪≫
      PointFamily.precompPostcomp _ f _ ≪≫ PointFamily.precompIso (t.componentIso r hD Y) f ≪≫
        (t.familyPostcomp f).symm ≪≫ PointFamily.postcompIso (t.componentIso r hD X).symm _ ≪≫
          (PointFamily.postcompComp _ _ _).symm

/-- The square of the extension. -/
def extendNaturality (f : X ⟶ Y) :
    F.map f ≫ t.component r hD Y ≅ t.component r hD X ≫ F'.map f :=
  haveI := (Realisation.image F (r X)).restrict_faithful (T := F'.obj Y)
  haveI := (Realisation.image F (r X)).restrict_full (T := F'.obj Y)
  ((Realisation.image F (r X)).restrict (F'.obj Y)).preimageIso (t.naturalityFamily r hD f)

/-- The square of the extension at a point, in the squares of the points. -/
theorem whiskerLeft_extendNaturality {X Y : M} (x : R ⟶ X) (f : X ⟶ Y) :
    F.map x ◁ (t.extendNaturality r hD f).hom =
      (α_ _ _ _).inv ≫ (F.mapComp x f).inv ▷ t.component r hD Y ≫
        (t.square r hD (x ≫ f)).hom ≫ t.app ◁ (F'.mapComp x f).hom ≫ (α_ _ _ _).inv ≫
          (t.square r hD x).inv ▷ F'.map f ≫ (α_ _ _ _).hom := by
  have := (Realisation.image F (r X)).restrict_faithful (T := F'.obj Y)
  have := (Realisation.image F (r X)).restrict_full (T := F'.obj Y)
  refine (congrArg (fun Φ : (PointFamily.image F R X).postcomp (F.map f ≫ t.component r hD Y) ⟶
      (PointFamily.image F R X).postcomp (t.component r hD X ≫ F'.map f) => Φ.nat.app x)
      (((Realisation.image F (r X)).restrict (F'.obj Y)).map_preimage
        (t.naturalityFamily r hD f).hom)).trans ?_
  simp [naturalityFamily, familyPostcomp, PointFamily.imagePostcomp]

/-- The squares compose at points. -/
theorem square_comp {X Y : M} (x : R ⟶ X) (f : X ⟶ Y) :
    (t.square r hD (x ≫ f)).hom ≫ t.app ◁ (F'.mapComp x f).hom =
      (F.mapComp x f).hom ▷ t.component r hD Y ≫ (α_ _ _ _).hom ≫
        F.map x ◁ (t.extendNaturality r hD f).hom ≫ (α_ _ _ _).inv ≫
          (t.square r hD x).hom ▷ F'.map f ≫ (α_ _ _ _).hom := by
  simp [whiskerLeft_extendNaturality, ← comp_whiskerRight_assoc]

omit hD in
/-- 2-morphisms out of an image agree as soon as they agree at the point of a retraction. -/
theorem hom_ext_point {X : M} (r : PointRetraction R X) {T : D} {g g' : F.obj X ⟶ T}
    {η η' : g ⟶ g'} (h : F.map r.point ◁ η = F.map r.point ◁ η') : η = η' := by
  rw [← (Realisation.image F r).spread_whiskerLeft η, h,
    (Realisation.image F r).spread_whiskerLeft]

theorem extend_naturality_naturality {f g : X ⟶ Y} (η : f ⟶ g) :
    F.map₂ η ▷ t.component r hD Y ≫ (t.extendNaturality r hD g).hom =
      (t.extendNaturality r hD f).hom ≫ t.component r hD X ◁ F'.map₂ η := by
  apply hom_ext_point (r X)
  set p := (r X).point
  have hη := (t.componentIso r hD Y).hom.nat.naturality (p ◁ η)
  simp only [Bicategory.whiskerLeft_comp, whiskerLeft_extendNaturality, Category.assoc]
  have h₁ : F.map p ◁ F.map₂ η ▷ t.component r hD Y =
      (α_ _ _ _).inv ≫ (F.map p ◁ F.map₂ η) ▷ t.component r hD Y ≫ (α_ _ _ _).hom := by
    bicategory
  have h₂ : F.map p ◁ F.map₂ η = (F.mapComp p f).inv ≫ F.map₂ (p ◁ η) ≫ (F.mapComp p g).hom := by
    simp
  rw [h₁, h₂]
  simp only [comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc]
  rw [reassoc_of% hη]
  simp only [F'.map₂_whisker_left, Bicategory.whiskerLeft_comp, Category.assoc, whiskerLeft_inv_hom_assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  simp

/-- The square at a composite point, from the squares of the factors. -/
theorem square_comp' {X Y : M} (x : R ⟶ X) (f : X ⟶ Y) :
    (t.square r hD (x ≫ f)).hom =
      (F.mapComp x f).hom ▷ t.component r hD Y ≫ (α_ _ _ _).hom ≫
        F.map x ◁ (t.extendNaturality r hD f).hom ≫ (α_ _ _ _).inv ≫
          (t.square r hD x).hom ▷ F'.map f ≫ (α_ _ _ _).hom ≫
            t.app ◁ (F'.mapComp x f).inv := by
  rw [← cancel_mono (t.app ◁ (F'.mapComp x f).hom), square_comp]
  simp

/-- The square at an isomorphic point. -/
theorem square_congr {X : M} {x y : R ⟶ X} (θ : x ≅ y) :
    (t.square r hD y).hom = F.map₂ θ.inv ▷ t.component r hD X ≫ (t.square r hD x).hom ≫
      t.app ◁ F'.map₂ θ.hom := by
  have h : F.map₂ θ.inv ▷ t.component r hD X ≫ (t.square r hD x).hom =
      (t.square r hD y).hom ≫ t.app ◁ F'.map₂ θ.inv :=
    (t.componentIso r hD X).hom.nat.naturality θ.inv
  rw [reassoc_of% h, ← Bicategory.whiskerLeft_comp, ← PrelaxFunctor.map₂_comp, θ.inv_hom_id]
  simp

theorem extend_naturality_id (X : M) :
    (t.extendNaturality r hD (𝟙 X)).hom ≫ t.component r hD X ◁ (F'.mapId X).hom =
      (F.mapId X).hom ▷ t.component r hD X ≫ (λ_ _).hom ≫ (ρ_ _).inv := by
  apply hom_ext_point (r X)
  set p := (r X).point
  rw [Bicategory.whiskerLeft_comp, whiskerLeft_extendNaturality,
    t.square_congr r hD (ρ_ p).symm]
  have hρ : F'.map₂ (ρ_ p).inv ≫ (F'.mapComp p (𝟙 X)).hom =
      (ρ_ (F'.map p)).inv ≫ F'.map p ◁ (F'.mapId X).inv := by
    rw [← cancel_epi (F'.map₂ (ρ_ p).hom), ← PrelaxFunctor.map₂_comp_assoc, Iso.hom_inv_id,
      PrelaxFunctor.map₂_id, Category.id_comp, Pseudofunctor.map₂_right_unitor]
    simp
  simp only [Pseudofunctor.map₂_right_unitor, Iso.symm_hom, Iso.symm_inv, comp_whiskerRight,
    Category.assoc, Bicategory.whiskerLeft_comp]
  simp [← Bicategory.whiskerLeft_comp_assoc t.app, hρ]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  simp

theorem extend_naturality_comp {Z : M} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (t.extendNaturality r hD (f ≫ g)).hom ≫ t.component r hD X ◁ (F'.mapComp f g).hom =
      (F.mapComp f g).hom ▷ t.component r hD Z ≫ (α_ _ _ _).hom ≫
        F.map f ◁ (t.extendNaturality r hD g).hom ≫ (α_ _ _ _).inv ≫
          (t.extendNaturality r hD f).hom ▷ F'.map g ≫ (α_ _ _ _).hom := by
  apply hom_ext_point (r X)
  set p := (r X).point
  rw [Bicategory.whiskerLeft_comp, whiskerLeft_extendNaturality,
    t.square_congr r hD (α_ p f g), t.square_comp' r hD (p ≫ f) g, t.square_comp' r hD p f]
  simp only [map₂_associator_inv'' F p f g, Pseudofunctor.map₂_associator, comp_whiskerRight, Category.assoc,
    Bicategory.whiskerLeft_comp]
  simp
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  simp
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc (((F.mapComp p f).inv) ▷ _),
    ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, id_whiskerRight, Category.id_comp]
  rw [associator_inv_naturality_right_assoc t.app (F'.map p), whisker_exchange_assoc]
  simp
  rw [← comp_whiskerRight_assoc ((t.componentIso r hD X).hom.nat.app p ▷ F'.map f),
    ← comp_whiskerRight, PointFamily.hom_inv_app, id_whiskerRight, id_whiskerRight,
    Category.id_comp]
  bicategory

/-- **A transformation on the endomorphisms of a generator extends.** -/
def extend : F ⟶ F' where
  app X := t.component r hD X
  naturality f := t.extendNaturality r hD f
  naturality_naturality η := t.extend_naturality_naturality r hD η
  naturality_id X := t.extend_naturality_id r hD X
  naturality_comp f g := t.extend_naturality_comp r hD f g

/-- The extension at the points. -/
theorem extend_square {X Y : M} (x : R ⟶ X) (f : X ⟶ Y) :
    (t.square r hD (x ≫ f)).hom ≫ t.app ◁ (F'.mapComp x f).hom =
      (F.mapComp x f).hom ▷ (t.extend r hD).app Y ≫ (α_ _ _ _).hom ≫
        F.map x ◁ ((t.extend r hD).naturality f).hom ≫ (α_ _ _ _).inv ≫
          (t.square r hD x).hom ▷ F'.map f ≫ (α_ _ _ _).hom :=
  t.square_comp r hD x f

end PointTrans

end CategoryTheory.Bicategory

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {F F' : M ⥤ᵖ D} {R X : M} {θ θ' : F ⟶ F'}

/-- A 2-morphism of the components at `R` commuting with the endomorphisms, read at the points of
`X`. -/
def pointHom (Γ : θ.app R ⟶ θ'.app R)
    (hΓ : ∀ c : R ⟶ R,
      F.map c ◁ Γ ≫ (θ'.naturality c).hom = (θ.naturality c).hom ≫ Γ ▷ F'.map c) :
    (PointFamily.image F R X).postcomp (θ.app X) ⟶
      (PointFamily.image F R X).postcomp (θ'.app X) where
  nat :=
    { app := fun x => (θ.naturality x).hom ≫ Γ ▷ F'.map x ≫ (θ'.naturality x).inv
      naturality := fun x y η => by
        change F.map₂ η ▷ θ.app X ≫ _ = _ ≫ F.map₂ η ▷ θ'.app X
        rw [← cancel_mono (θ'.naturality y).hom]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, θ'.naturality_naturality,
          Iso.inv_hom_id_assoc, θ.naturality_naturality_assoc, whisker_exchange] }
  comm c x := by
    change F.map c ◁ ((θ.naturality x).hom ≫ Γ ▷ F'.map x ≫ (θ'.naturality x).inv) ≫
        (α_ _ _ _).inv ≫ (F.mapComp c x).inv ▷ θ'.app X =
      ((α_ _ _ _).inv ≫ (F.mapComp c x).inv ▷ θ.app X) ≫
        (θ.naturality (c ≫ x)).hom ≫ Γ ▷ F'.map (c ≫ x) ≫ (θ'.naturality (c ≫ x)).inv
    have h := congrArg (fun z => z ≫ θ.app R ◁ (F'.mapComp c x).inv) (θ.naturality_comp c x)
    have h' := congrArg (fun z => z ≫ θ'.app R ◁ (F'.mapComp c x).inv) (θ'.naturality_comp c x)
    simp only [Category.assoc, whiskerLeft_hom_inv, Category.comp_id] at h h'
    rw [← cancel_mono (θ'.naturality (c ≫ x)).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [h, h']
    simp only [Category.assoc, inv_hom_whiskerRight_assoc, Bicategory.whiskerLeft_comp,
      Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc]
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, hΓ,
      whisker_exchange]
    simp

theorem exists_modificationApp (r : PointRetraction R X) (Γ : θ.app R ⟶ θ'.app R)
    (hΓ : ∀ c : R ⟶ R,
      F.map c ◁ Γ ≫ (θ'.naturality c).hom = (θ.naturality c).hom ≫ Γ ▷ F'.map c) :
    ∃ γ : θ.app X ⟶ θ'.app X, ∀ x : R ⟶ X,
      F.map x ◁ γ ≫ (θ'.naturality x).hom = (θ.naturality x).hom ≫ Γ ▷ F'.map x := by
  have := (Realisation.image F r).restrict_full (T := F'.obj X)
  obtain ⟨γ, hγ⟩ := ((Realisation.image F r).restrict (F'.obj X)).map_surjective (pointHom Γ hΓ)
  refine ⟨γ, fun x => ?_⟩
  have h : F.map x ◁ γ = (θ.naturality x).hom ≫ Γ ▷ F'.map x ≫ (θ'.naturality x).inv :=
    congrArg (fun Φ : (PointFamily.image F R X).postcomp (θ.app X) ⟶
      (PointFamily.image F R X).postcomp (θ'.app X) => Φ.nat.app x) hγ
  simp [h]

/-- **A 2-morphism of components at a generator that commutes with its endomorphisms extends to
a modification.** -/
def modificationOfPoint (r : ∀ X, PointRetraction R X) (Γ : θ.app R ⟶ θ'.app R)
    (hΓ : ∀ c : R ⟶ R,
      F.map c ◁ Γ ≫ (θ'.naturality c).hom = (θ.naturality c).hom ≫ Γ ▷ F'.map c) :
    Modification θ θ' where
  app X := (exists_modificationApp (r X) Γ hΓ).choose
  naturality {X Y} f := by
    apply PointTrans.hom_ext_point (r X)
    set p := (r X).point
    set γ := (exists_modificationApp (r X) Γ hΓ).choose
    set δ := (exists_modificationApp (r Y) Γ hΓ).choose
    have hp : F.map p ◁ γ ≫ (θ'.naturality p).hom = (θ.naturality p).hom ≫ Γ ▷ F'.map p :=
      (exists_modificationApp (r X) Γ hΓ).choose_spec p
    have hf : F.map (p ≫ f) ◁ δ ≫ (θ'.naturality (p ≫ f)).hom =
        (θ.naturality (p ≫ f)).hom ≫ Γ ▷ F'.map (p ≫ f) :=
      (exists_modificationApp (r Y) Γ hΓ).choose_spec (p ≫ f)
    have h := congrArg (fun z => z ≫ θ.app R ◁ (F'.mapComp p f).inv) (θ.naturality_comp p f)
    have h' := congrArg (fun z => z ≫ θ'.app R ◁ (F'.mapComp p f).inv)
      (θ'.naturality_comp p f)
    simp only [Category.assoc, whiskerLeft_hom_inv, Category.comp_id] at h h'
    rw [h, h', whisker_exchange_assoc] at hf
    simp only [Category.assoc, cancel_epi] at hf
    rw [associator_naturality_right_assoc] at hf
    simp only [cancel_epi] at hf
    rw [whisker_exchange] at hf
    rw [← cancel_mono ((α_ _ _ _).inv ≫ (θ'.naturality p).hom ▷ F'.map f ≫ (α_ _ _ _).hom ≫
      θ'.app R ◁ (F'.mapComp p f).inv)]
    simp only [Bicategory.whiskerLeft_comp, Category.assoc]
    rw [hf, associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, hp]
    simp

/-- The modification commutes with the squares at points. -/
theorem whiskerLeft_modificationOfPoint_app (r : ∀ X, PointRetraction R X)
    (Γ : θ.app R ⟶ θ'.app R)
    (hΓ : ∀ c : R ⟶ R,
      F.map c ◁ Γ ≫ (θ'.naturality c).hom = (θ.naturality c).hom ≫ Γ ▷ F'.map c)
    (x : R ⟶ X) :
    F.map x ◁ (modificationOfPoint r Γ hΓ).app X ≫ (θ'.naturality x).hom =
      (θ.naturality x).hom ≫ Γ ▷ F'.map x :=
  (exists_modificationApp (r X) Γ hΓ).choose_spec x

end CategoryTheory.Pseudofunctor.StrongTrans

end
