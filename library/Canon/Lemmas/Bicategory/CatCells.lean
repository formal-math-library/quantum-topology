/-
The 2-cells of `Cat` whose components are identities up to equalities of objects.
-/
import Canon.Lemmas.Bicategory.CatTensor

/-!
# Identity-like 2-cells of the bicategory of categories

Every constraint 2-cell of the cartesian product on `Cat` is a natural transformation whose
components are the morphisms `eqToHom` of equalities of objects.  Such 2-cells are closed under
the operations of the bicategory and under the product, and two of them between the same
functors are equal.  This proves the coherence axioms of the cartesian product on `Cat` without
a computation.

## Main statements

* `CategoryTheory.CatCartesian.IsEqToHom`: the components of a 2-cell are morphisms `eqToHom`.
* `CategoryTheory.CatCartesian.IsEqToHom.ext`: two such 2-cells between the same functors are
  equal.
-/

universe v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.CatCartesian

variable {B C D E C' D' : Cat.{v, u}}

/-- The components of the 2-cell `η` of `Cat` are morphisms `eqToHom` of equalities between the
values of its two functors. -/
def IsEqToHom {F G : C ⟶ D} (η : F ⟶ G) : Prop :=
  ∀ x : C, ∃ h : F.toFunctor.obj x = G.toFunctor.obj x, η.toNatTrans.app x = eqToHom h

/-- Two 2-cells between the same functors whose components are morphisms `eqToHom` are
equal. -/
theorem IsEqToHom.ext {F G : C ⟶ D} {η θ : F ⟶ G} (hη : IsEqToHom η) (hθ : IsEqToHom θ) :
    η = θ := by
  apply Cat.Hom₂.ext
  ext x
  obtain ⟨h, e⟩ := hη x
  obtain ⟨h', e'⟩ := hθ x
  rw [e, e']

/-- The identity 2-cell of a functor has components `eqToHom`. -/
theorem isEqToHom_id (F : C ⟶ D) : IsEqToHom (𝟙 F) :=
  fun _ => ⟨rfl, rfl⟩

/-- The vertical composite of two 2-cells with components `eqToHom` has components `eqToHom`. -/
theorem IsEqToHom.comp {F G H : C ⟶ D} {η : F ⟶ G} {θ : G ⟶ H} (hη : IsEqToHom η)
    (hθ : IsEqToHom θ) : IsEqToHom (η ≫ θ) := fun x => by
  obtain ⟨h, e⟩ := hη x
  obtain ⟨h', e'⟩ := hθ x
  refine ⟨h.trans h', ?_⟩
  change η.toNatTrans.app x ≫ θ.toNatTrans.app x = _
  rw [e, e', eqToHom_trans]

/-- Whiskering a 2-cell with components `eqToHom` on the left by a functor gives a 2-cell with
components `eqToHom`. -/
theorem IsEqToHom.whiskerLeft (F : B ⟶ C) {G H : C ⟶ D} {η : G ⟶ H} (hη : IsEqToHom η) :
    IsEqToHom (F ◁ η) :=
  fun x => hη (F.toFunctor.obj x)

/-- Whiskering a 2-cell with components `eqToHom` on the right by a functor gives a 2-cell with
components `eqToHom`. -/
theorem IsEqToHom.whiskerRight {F G : C ⟶ D} {η : F ⟶ G} (hη : IsEqToHom η) (H : D ⟶ E) :
    IsEqToHom (η ▷ H) := fun x => by
  obtain ⟨h, e⟩ := hη x
  refine ⟨congrArg H.toFunctor.obj h, ?_⟩
  change H.toFunctor.map (η.toNatTrans.app x) = _
  rw [e, eqToHom_map]

/-- A pair of morphisms `eqToHom` is the morphism `eqToHom` of the product category. -/
theorem prod_eqToHom {X : Type*} {Y : Type*} [Category X] [Category Y] {x x' : X} {y y' : Y}
    (h : x = x') (h' : y = y') :
    ((eqToHom h, eqToHom h') : (x, y) ⟶ (x', y')) = eqToHom (congrArg₂ Prod.mk h h') := by
  subst h
  subst h'
  rfl

/-- The product `prodMap₂ η θ` of two 2-cells with components `eqToHom` has components `eqToHom`. -/
theorem IsEqToHom.prodMap₂ {F F' : C ⟶ C'} {G G' : D ⟶ D'} {η : F ⟶ F'} {θ : G ⟶ G'}
    (hη : IsEqToHom η) (hθ : IsEqToHom θ) : IsEqToHom (prodMap₂ η θ) := fun p => by
  obtain ⟨h, e⟩ := hη p.1
  obtain ⟨h', e'⟩ := hθ p.2
  refine ⟨congrArg₂ Prod.mk h h', ?_⟩
  change ((η.toNatTrans.app p.1, θ.toNatTrans.app p.2) :
    (F.toFunctor.obj p.1, G.toFunctor.obj p.2) ⟶ (F'.toFunctor.obj p.1, G'.toFunctor.obj p.2)) = _
  rw [e, e', prod_eqToHom]

/-! ### Invertible 2-cells -/

/-- The inverse of an invertible 2-cell with components `eqToHom` has components `eqToHom`. -/
theorem IsEqToHom.inv {F G : C ⟶ D} {e : F ≅ G} (h : IsEqToHom e.hom) : IsEqToHom e.inv :=
  fun x => by
    obtain ⟨k, hk⟩ := h x
    refine ⟨k.symm, ?_⟩
    have h1 : e.hom.toNatTrans.app x ≫ e.inv.toNatTrans.app x = 𝟙 _ :=
      congrArg (fun t => t.toNatTrans.app x) e.hom_inv_id
    rw [hk] at h1
    rw [← cancel_epi (eqToHom k), h1, eqToHom_trans, eqToHom_refl]

/-- The composite of two invertible 2-cells whose forward cells have components `eqToHom` has a
forward cell with components `eqToHom`. -/
theorem IsEqToHom.trans {F G H : C ⟶ D} {e : F ≅ G} {e' : G ≅ H} (h : IsEqToHom e.hom)
    (h' : IsEqToHom e'.hom) : IsEqToHom (e ≪≫ e').hom :=
  h.comp h'

/-- The inverse of an invertible 2-cell whose forward cell has components `eqToHom` has components
`eqToHom`. -/
theorem IsEqToHom.symm {F G : C ⟶ D} {e : F ≅ G} (h : IsEqToHom e.hom) :
    IsEqToHom e.symm.hom :=
  h.inv

/-- Whiskering on the left an invertible 2-cell whose forward cell has components `eqToHom` gives an
invertible 2-cell of the same kind. -/
theorem IsEqToHom.whiskerLeftIso (K : B ⟶ C) {F G : C ⟶ D} {e : F ≅ G}
    (h : IsEqToHom e.hom) : IsEqToHom (Bicategory.whiskerLeftIso K e).hom :=
  h.whiskerLeft K

/-- Whiskering on the right an invertible 2-cell whose forward cell has components `eqToHom` gives
an invertible 2-cell of the same kind. -/
theorem IsEqToHom.whiskerRightIso {F G : C ⟶ D} {e : F ≅ G} (h : IsEqToHom e.hom)
    (K : D ⟶ E) : IsEqToHom (Bicategory.whiskerRightIso e K).hom :=
  h.whiskerRight K

/-- The identity isomorphism of a functor has components `eqToHom`. -/
theorem isEqToHom_refl (F : C ⟶ D) : IsEqToHom (Iso.refl F).hom :=
  isEqToHom_id F

/-- The associator of three composable functors in `Cat` has components `eqToHom`. -/
theorem isEqToHom_associator (F : B ⟶ C) (G : C ⟶ D) (H : D ⟶ E) : IsEqToHom (α_ F G H).hom :=
  fun _ => ⟨rfl, rfl⟩

/-- The left unitor of a functor in `Cat` has components `eqToHom`. -/
theorem isEqToHom_leftUnitor (F : C ⟶ D) : IsEqToHom (λ_ F).hom :=
  fun _ => ⟨rfl, rfl⟩

/-- The right unitor of a functor in `Cat` has components `eqToHom`. -/
theorem isEqToHom_rightUnitor (F : C ⟶ D) : IsEqToHom (ρ_ F).hom :=
  fun _ => ⟨rfl, rfl⟩

/-- A composite of two 2-cells through a coherence isomorphism has components `eqToHom` when
the three of them have. -/
theorem IsEqToHom.bicategoricalComp {F G H K : C ⟶ D} [BicategoricalCoherence G H] {η : F ⟶ G}
    {θ : H ⟶ K} (hη : IsEqToHom η)
    (hι : IsEqToHom (BicategoricalCoherence.iso (f := G) (g := H)).hom) (hθ : IsEqToHom θ) :
    IsEqToHom (η ⊗≫ θ) :=
  hη.comp (hι.comp hθ)

/-! ### Components up to equalities of objects -/

/-- The component of the 2-cell `η` of `Cat` at the object `p` is the morphism `φ`, up to
morphisms `eqToHom` of equalities of objects before and after it. -/
def HasApp {F G : C ⟶ D} (η : F ⟶ G) (p : C) {X Y : D} (φ : X ⟶ Y) : Prop :=
  ∃ (h₁ : F.toFunctor.obj p = X) (h₂ : Y = G.toFunctor.obj p),
    η.toNatTrans.app p = eqToHom h₁ ≫ φ ≫ eqToHom h₂

/-- A 2-cell has at most one component at an object between two given objects. -/
theorem HasApp.eq {F G : C ⟶ D} {η : F ⟶ G} {p : C} {X Y : D} {φ ψ : X ⟶ Y}
    (h : HasApp η p φ) (h' : HasApp η p ψ) : φ = ψ := by
  obtain ⟨h₁, h₂, e⟩ := h
  obtain ⟨h₁', h₂', e'⟩ := h'
  subst h₁
  subst h₂
  simpa using e.symm.trans e'

/-- Two 2-cells between the same functors, with given components at every object, are equal
exactly when their components are equal. -/
theorem HasApp.eq_iff {F G : C ⟶ D} {η θ : F ⟶ G} {X Y : C → D} {Φ Ψ : ∀ p, X p ⟶ Y p}
    (hη : ∀ p, HasApp η p (Φ p)) (hθ : ∀ p, HasApp θ p (Ψ p)) :
    η = θ ↔ ∀ p, Φ p = Ψ p := by
  constructor
  · rintro rfl p
    exact (hη p).eq (hθ p)
  · intro h
    apply Cat.Hom₂.ext
    ext p
    obtain ⟨h₁, h₂, e⟩ := hη p
    obtain ⟨h₁', h₂', e'⟩ := hθ p
    rw [e, e', h p]

/-- A 2-cell of `Cat` whose component at an object is a morphism `φ` between the values of its
two functors, up to equalities of objects, has the component `φ` there. -/
theorem HasApp.app_eq {F G : C ⟶ D} {η : F ⟶ G} {p : C}
    {φ : F.toFunctor.obj p ⟶ G.toFunctor.obj p} (h : HasApp η p φ) :
    η.toNatTrans.app p = φ := by
  obtain ⟨h₁, h₂, e⟩ := h
  simpa using e

/-- The component at `p` of the forward 2-cell of `Cat.Hom.isoMk e` is `e.hom.app p`. -/
theorem hasApp_isoMk_hom {X Y : Type u} [Category.{v} X] [Category.{v} Y] {F G : X ⥤ Y}
    (e : F ≅ G) (p : X) : HasApp (Cat.Hom.isoMk e).hom p (e.hom.app p) :=
  ⟨rfl, rfl, by simp [Cat.Hom.isoMk]⟩

/-- The component at `p` of the inverse 2-cell of `Cat.Hom.isoMk e` is `e.inv.app p`. -/
theorem hasApp_isoMk_inv {X Y : Type u} [Category.{v} X] [Category.{v} Y] {F G : X ⥤ Y}
    (e : F ≅ G) (p : X) : HasApp (Cat.Hom.isoMk e).inv p (e.inv.app p) :=
  ⟨rfl, rfl, by simp [Cat.Hom.isoMk]⟩

/-- The component of the identity 2-cell of `F` at `p` is the identity of `F p`. -/
theorem hasApp_id (F : C ⟶ D) (p : C) : HasApp (𝟙 F) p (𝟙 (F.toFunctor.obj p)) :=
  ⟨rfl, rfl, by simp⟩

/-- The component of a vertical composite of 2-cells is the composite of their components. -/
theorem HasApp.comp {F G H : C ⟶ D} {η : F ⟶ G} {θ : G ⟶ H} {p : C} {X Y Z : D}
    {φ : X ⟶ Y} {ψ : Y ⟶ Z} (h : HasApp η p φ) (h' : HasApp θ p ψ) :
    HasApp (η ≫ θ) p (φ ≫ ψ) := by
  obtain ⟨h₁, h₂, e⟩ := h
  obtain ⟨h₁', h₂', e'⟩ := h'
  refine ⟨h₁, h₂', ?_⟩
  change η.toNatTrans.app p ≫ θ.toNatTrans.app p = _
  rw [e, e']
  simp

/-- Composing in front with a 2-cell with components `eqToHom` does not change the component of a
2-cell up to equalities of objects. -/
theorem HasApp.isEqToHom_comp {F G H : C ⟶ D} {ι : F ⟶ G} {θ : G ⟶ H} {p : C} {X Y : D}
    {ψ : X ⟶ Y} (h : IsEqToHom ι) (h' : HasApp θ p ψ) : HasApp (ι ≫ θ) p ψ := by
  obtain ⟨k, e⟩ := h p
  obtain ⟨h₁', h₂', e'⟩ := h'
  refine ⟨k.trans h₁', h₂', ?_⟩
  change ι.toNatTrans.app p ≫ θ.toNatTrans.app p = _
  rw [e, e']
  simp

/-- Composing behind with a 2-cell with components `eqToHom` does not change the component of a
2-cell up to equalities of objects. -/
theorem HasApp.comp_isEqToHom {F G H : C ⟶ D} {η : F ⟶ G} {ι : G ⟶ H} {p : C} {X Y : D}
    {φ : X ⟶ Y} (h : HasApp η p φ) (h' : IsEqToHom ι) : HasApp (η ≫ ι) p φ := by
  obtain ⟨h₁, h₂, e⟩ := h
  obtain ⟨k, e'⟩ := h' p
  refine ⟨h₁, h₂.trans k, ?_⟩
  change η.toNatTrans.app p ≫ ι.toNatTrans.app p = _
  rw [e, e']
  simp

/-- The component at `p` of the left whiskering `K ◁ η` is the component of `η` at `K p`. -/
theorem HasApp.whiskerLeft (K : B ⟶ C) {F G : C ⟶ D} {η : F ⟶ G} {p : B} {X Y : D}
    {φ : X ⟶ Y} (h : HasApp η (K.toFunctor.obj p) φ) : HasApp (K ◁ η) p φ :=
  h

/-- The component at `p` of the right whiskering `η ▷ K` is the image under `K` of the component of
`η` at `p`. -/
theorem HasApp.whiskerRight {F G : C ⟶ D} {η : F ⟶ G} {p : C} {X Y : D} {φ : X ⟶ Y}
    (h : HasApp η p φ) (K : D ⟶ E) : HasApp (η ▷ K) p (K.toFunctor.map φ) := by
  obtain ⟨h₁, h₂, e⟩ := h
  refine ⟨congrArg K.toFunctor.obj h₁, congrArg K.toFunctor.obj h₂, ?_⟩
  change K.toFunctor.map (η.toNatTrans.app p) = _
  rw [e]
  simp [eqToHom_map]

/-- The component of the product `prodMap₂ η θ` at a pair of objects is the pair of the components
of `η` and `θ`. -/
theorem HasApp.prod {F F' : C ⟶ C'} {G G' : D ⟶ D'} {η : F ⟶ F'} {θ : G ⟶ G'}
    {p : prodObj C D} {X Y : C'} {X' Y' : D'} {φ : X ⟶ Y} {ψ : X' ⟶ Y'} (h : HasApp η p.1 φ)
    (h' : HasApp θ p.2 ψ) :
    HasApp (prodMap₂ η θ) p ((φ, ψ) : (X, X') ⟶ (Y, Y')) := by
  obtain ⟨h₁, h₂, e⟩ := h
  obtain ⟨h₁', h₂', e'⟩ := h'
  refine ⟨congrArg₂ Prod.mk h₁ h₁', congrArg₂ Prod.mk h₂ h₂', ?_⟩
  refine Prod.ext ?_ ?_
  · change η.toNatTrans.app p.1 = _
    rw [e]
    simp [CategoryTheory.eqToHom_fst]
  · change θ.toNatTrans.app p.2 = _
    rw [e']
    simp [CategoryTheory.eqToHom_snd]

/-- The component of `prodMap₂ η θ` at a pair of objects, when `θ` has components `eqToHom`, is the
component of `η` paired with an identity. -/
theorem HasApp.prodMap₂_left {F F' : C ⟶ C'} {G G' : D ⟶ D'} {η : F ⟶ F'} {θ : G ⟶ G'}
    {p : prodObj C D} {X Y : C'} {φ : X ⟶ Y} (h : HasApp η p.1 φ) (h' : IsEqToHom θ) :
    HasApp (prodMap₂ η θ) p
      ((φ, 𝟙 (G.toFunctor.obj p.2)) :
        (X, G.toFunctor.obj p.2) ⟶ (Y, G.toFunctor.obj p.2)) := by
  obtain ⟨h₁, h₂, e⟩ := h
  obtain ⟨k, e'⟩ := h' p.2
  refine ⟨congrArg₂ Prod.mk h₁ rfl, congrArg₂ Prod.mk h₂ k, ?_⟩
  refine Prod.ext ?_ ?_
  · change η.toNatTrans.app p.1 = _
    rw [e]
    simp [CategoryTheory.eqToHom_fst]
  · change θ.toNatTrans.app p.2 = _
    rw [e']
    simp [CategoryTheory.eqToHom_snd]

/-- The component of `prodMap₂ η θ` at a pair of objects, when `η` has components `eqToHom`, is an
identity paired with the component of `θ`. -/
theorem HasApp.prodMap₂_right {F F' : C ⟶ C'} {G G' : D ⟶ D'} {η : F ⟶ F'} {θ : G ⟶ G'}
    {p : prodObj C D} {X Y : D'} {ψ : X ⟶ Y} (h : IsEqToHom η) (h' : HasApp θ p.2 ψ) :
    HasApp (prodMap₂ η θ) p
      ((𝟙 (F.toFunctor.obj p.1), ψ) :
        (F.toFunctor.obj p.1, X) ⟶ (F.toFunctor.obj p.1, Y)) := by
  obtain ⟨k, e⟩ := h p.1
  obtain ⟨h₁, h₂, e'⟩ := h'
  refine ⟨congrArg₂ Prod.mk rfl h₁, congrArg₂ Prod.mk k h₂, ?_⟩
  refine Prod.ext ?_ ?_
  · change η.toNatTrans.app p.1 = _
    rw [e]
    simp [CategoryTheory.eqToHom_fst]
  · change θ.toNatTrans.app p.2 = _
    rw [e']
    simp [CategoryTheory.eqToHom_snd]

end CategoryTheory.CatCartesian
