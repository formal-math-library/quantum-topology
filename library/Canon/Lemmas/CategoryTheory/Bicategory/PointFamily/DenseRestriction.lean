/-
Transformations determined by their restriction along a dense pseudofunctor.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.PointFamily.Restriction

/-!
# Restriction of transformations along a dense pseudofunctor

Let the endomorphisms of `J a` be retracts of images of endomorphisms of `a`. A transformation given
along `J` whose squares are natural for all 2-morphisms between the images restricts to the
endomorphisms of `J a`, so it extends when `J a` generates.

## Main results

* `CategoryTheory.Bicategory.PointTrans.ofDense`: the restriction to the endomorphisms.
* `CategoryTheory.Bicategory.PointTrans.exists_trans_of_dense`: the extension.
-/

universe w w₁ w₂ v v₁ v₂ u u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace CategoryTheory.Bicategory.PointTrans

variable {A : Type u} [Bicategory.{w, v} A] {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u₂}
  [Bicategory.{w₂, v₂} D] {F F' : M ⥤ᵖ D} (J : A ⥤ᵖ M) (a : A) (t : J.comp F ⟶ J.comp F')

/-- Squares at retracts are pasted as the squares they are cut from. -/
theorem core_pasteRetract {M : Type u} [Bicategory.{w, v} M] {o o' : M} {f f₁ g g₁ : o ⟶ o}
    {f' f₁' g' g₁' : o' ⟶ o'} {z : o ⟶ o'} (i : f ⟶ f₁) (j : g ⟶ g₁) (r : f₁' ⟶ f') (s : g₁' ⟶ g')
    (a : f₁ ≫ z ⟶ z ≫ f₁') (b : g₁ ≫ z ⟶ z ≫ g₁') :
    (i ▷ g ≫ f₁ ◁ j) ▷ z ≫ (α_ _ _ _).hom ≫ f₁ ◁ b ≫ (α_ _ _ _).inv ≫ a ▷ g₁' ≫ (α_ _ _ _).hom ≫
        z ◁ (f₁' ◁ s ≫ r ▷ g') =
      (α_ _ _ _).hom ≫ f ◁ (j ▷ z ≫ b ≫ z ◁ s) ≫ (α_ _ _ _).inv ≫
        (i ▷ z ≫ a ≫ z ◁ r) ▷ g' ≫ (α_ _ _ _).hom := by
  calc
    _ = 𝟙 _ ⊗≫ i ▷ (g ≫ z) ⊗≫ f₁ ◁ (j ▷ z ≫ b) ⊗≫ (a ▷ g₁' ≫ (z ≫ f₁') ◁ s) ⊗≫
        z ◁ r ▷ g' ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ (i ▷ (g ≫ z) ≫ f₁ ◁ (j ▷ z ≫ b)) ⊗≫ ((f₁ ≫ z) ◁ s ≫ a ▷ g') ⊗≫
        z ◁ r ▷ g' ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ f ◁ (j ▷ z ≫ b) ⊗≫ (i ▷ (z ≫ g₁') ≫ f₁ ◁ (z ◁ s)) ⊗≫ a ▷ g' ⊗≫
        z ◁ r ▷ g' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ f ◁ (j ▷ z ≫ b) ⊗≫ (f ◁ (z ◁ s) ≫ i ▷ (z ≫ g')) ⊗≫ a ▷ g' ⊗≫
        z ◁ r ▷ g' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
    _ = _ := by bicategory

/-- The squares of a transformation along `J` are natural for all 2-morphisms between images of
endomorphisms of `a`. -/
def NaturalAt : Prop :=
  ∀ {c d : a ⟶ a} (η : J.map c ⟶ J.map d),
    F.map₂ η ▷ t.app a ≫ (t.naturality d).hom = (t.naturality c).hom ≫ t.app a ◁ F'.map₂ η

variable {J a t}

/-- The square at a retract of an image. -/
def retractSquare (ht : NaturalAt J a t) {x : J.obj a ⟶ J.obj a} {c : a ⟶ a}
    (p : Retract x (J.map c)) : F.map x ≫ t.app a ≅ t.app a ≫ F'.map x where
  hom := F.map₂ p.i ▷ t.app a ≫ (t.naturality c).hom ≫ t.app a ◁ F'.map₂ p.r
  inv := t.app a ◁ F'.map₂ p.i ≫ (t.naturality c).inv ≫ F.map₂ p.r ▷ t.app a
  hom_inv_id := by
    have h := ht (p.r ≫ p.i)
    rw [PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, comp_whiskerRight,
      Bicategory.whiskerLeft_comp, Category.assoc] at h
    simp only [Category.assoc]
    rw [← reassoc_of% h, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
      ← PrelaxFunctor.map₂_comp, ← comp_whiskerRight, ← PrelaxFunctor.map₂_comp, p.retract]
    simp
  inv_hom_id := by
    have h := ht (p.r ≫ p.i)
    rw [PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, comp_whiskerRight,
      Bicategory.whiskerLeft_comp, Category.assoc] at h
    simp only [Category.assoc]
    rw [reassoc_of% h, Iso.inv_hom_id_assoc, ← Bicategory.whiskerLeft_comp_assoc,
      ← PrelaxFunctor.map₂_comp, ← Bicategory.whiskerLeft_comp, ← PrelaxFunctor.map₂_comp,
      p.retract]
    simp

/-- Squares at retracts of images are natural. -/
theorem retractSquare_natural (ht : NaturalAt J a t) {x y : J.obj a ⟶ J.obj a} {c d : a ⟶ a}
    (p : Retract x (J.map c)) (q : Retract y (J.map d)) (η : x ⟶ y) :
    F.map₂ η ▷ t.app a ≫ (retractSquare ht q).hom =
      (retractSquare ht p).hom ≫ t.app a ◁ F'.map₂ η := by
  have h := ht (p.r ≫ η ≫ q.i)
  have hi : F.map₂ p.i ▷ t.app a ≫ F.map₂ (p.r ≫ η ≫ q.i) ▷ t.app a =
      F.map₂ η ▷ t.app a ≫ F.map₂ q.i ▷ t.app a := by
    rw [← comp_whiskerRight, ← comp_whiskerRight, ← PrelaxFunctor.map₂_comp,
      ← PrelaxFunctor.map₂_comp, p.retract_assoc]
  have hr : t.app a ◁ F'.map₂ (p.r ≫ η ≫ q.i) ≫ t.app a ◁ F'.map₂ q.r =
      t.app a ◁ F'.map₂ p.r ≫ t.app a ◁ F'.map₂ η := by
    rw [← Bicategory.whiskerLeft_comp, ← Bicategory.whiskerLeft_comp, ← PrelaxFunctor.map₂_comp,
      ← PrelaxFunctor.map₂_comp, Category.assoc, Category.assoc, q.retract, Category.comp_id]
  simp only [retractSquare, Category.assoc]
  rw [← reassoc_of% hi, reassoc_of% h, hr]

/-- A composite of retracts of images is a retract of the image of the composite. -/
def compRetract {x y : J.obj a ⟶ J.obj a} {c d : a ⟶ a} (p : Retract x (J.map c))
    (q : Retract y (J.map d)) : Retract (x ≫ y) (J.map (c ≫ d)) where
  i := (p.i ▷ y ≫ J.map c ◁ q.i) ≫ (J.mapComp c d).inv
  r := (J.mapComp c d).hom ≫ J.map c ◁ q.r ≫ p.r ▷ y
  retract := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Bicategory.whiskerLeft_comp_assoc, q.retract, Bicategory.whiskerLeft_id,
      Category.id_comp, ← comp_whiskerRight, p.retract, id_whiskerRight]

theorem retractSquare_comp (ht : NaturalAt J a t) {x y : J.obj a ⟶ J.obj a} {c d : a ⟶ a}
    (p : Retract x (J.map c)) (q : Retract y (J.map d)) :
    (retractSquare ht (compRetract p q)).hom ≫ t.app a ◁ (F'.mapComp x y).hom =
      (F.mapComp x y).hom ▷ t.app a ≫ (α_ _ _ _).hom ≫ F.map x ◁ (retractSquare ht q).hom ≫
        (α_ _ _ _).inv ≫ (retractSquare ht p).hom ▷ F'.map y ≫ (α_ _ _ _).hom := by
  have h : (t.naturality (c ≫ d)).hom ≫ t.app a ◁ (F'.map₂ (J.mapComp c d).hom ≫
        (F'.mapComp (J.map c) (J.map d)).hom) =
      (F.map₂ (J.mapComp c d).hom ≫ (F.mapComp (J.map c) (J.map d)).hom) ▷ t.app a ≫
        (α_ _ _ _).hom ≫ F.map (J.map c) ◁ (t.naturality d).hom ≫ (α_ _ _ _).inv ≫
          (t.naturality c).hom ▷ F'.map (J.map d) ≫ (α_ _ _ _).hom := t.naturality_comp c d
  have hF : F.map₂ (p.i ▷ y ≫ J.map c ◁ q.i) ≫ (F.mapComp (J.map c) (J.map d)).hom =
      (F.mapComp x y).hom ≫ F.map₂ p.i ▷ F.map y ≫ F.map (J.map c) ◁ F.map₂ q.i := by
    simp
  have hF' : F'.map₂ (J.map c ◁ q.r ≫ p.r ▷ y) ≫ (F'.mapComp x y).hom =
      (F'.mapComp (J.map c) (J.map d)).hom ≫ F'.map (J.map c) ◁ F'.map₂ q.r ≫
        F'.map₂ p.r ▷ F'.map y := by
    simp
  have hl : F.map₂ (compRetract p q).i ▷ t.app a ≫
      (F.map₂ (J.mapComp c d).hom ≫ (F.mapComp (J.map c) (J.map d)).hom) ▷ t.app a =
        (F.mapComp x y).hom ▷ t.app a ≫
          (F.map₂ p.i ▷ F.map y ≫ F.map (J.map c) ◁ F.map₂ q.i) ▷ t.app a := by
    rw [← comp_whiskerRight, ← comp_whiskerRight, ← hF, ← PrelaxFunctor.map₂_comp_assoc]
    simp [compRetract]
  have hr : t.app a ◁ F'.map₂ (compRetract p q).r ≫ t.app a ◁ (F'.mapComp x y).hom =
      t.app a ◁ (F'.map₂ (J.mapComp c d).hom ≫ (F'.mapComp (J.map c) (J.map d)).hom) ≫
        t.app a ◁ (F'.map (J.map c) ◁ F'.map₂ q.r ≫ F'.map₂ p.r ▷ F'.map y) := by
    rw [← Bicategory.whiskerLeft_comp, ← Bicategory.whiskerLeft_comp, Category.assoc, ← hF',
      ← PrelaxFunctor.map₂_comp_assoc]
    rfl
  have hc := core_pasteRetract (F.map₂ p.i) (F.map₂ q.i) (F'.map₂ p.r) (F'.map₂ q.r)
    (t.naturality c).hom (t.naturality d).hom
  simp only [retractSquare, Category.assoc]
  rw [hr, reassoc_of% h, reassoc_of% hl]
  exact congrArg _ hc

variable (J a t) in
/-- The restriction to the endomorphisms of `J a` of a transformation along `J`. -/
def ofDense (ht : NaturalAt J a t)
    (hJ : ∀ x : J.obj a ⟶ J.obj a, ∃ c : a ⟶ a, Nonempty (Retract x (J.map c))) :
    PointTrans (J.obj a) F F' where
  app := t.app a
  naturality x := retractSquare ht (hJ x).choose_spec.some
  naturality_naturality η := retractSquare_natural ht _ _ η
  naturality_comp x y := by
    rw [← retractSquare_comp ht]
    have h := retractSquare_natural ht (hJ (x ≫ y)).choose_spec.some
      (compRetract (hJ x).choose_spec.some (hJ y).choose_spec.some) (𝟙 _)
    rw [PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id, id_whiskerRight, Category.id_comp,
      Bicategory.whiskerLeft_id, Category.comp_id] at h
    rw [h]

/-- **A transformation along a dense pseudofunctor extends** when its squares are natural for all
2-morphisms between images. -/
theorem exists_trans_of_dense (ht : NaturalAt J a t)
    (hJ : ∀ x : J.obj a ⟶ J.obj a, ∃ c : a ⟶ a, Nonempty (Retract x (J.map c)))
    (r : ∀ X, PointRetraction (J.obj a) X) (hD : ∀ a b : D, IsIdempotentComplete (a ⟶ b))
    (h : IsEquivalence (t.app a)) : ∃ θ : F ⟶ F', ∀ X, IsEquivalence (θ.app X) := by
  let P := ofDense J a t ht hJ
  refine ⟨P.extend r hD, fun X =>
    Pseudofunctor.StrongTrans.isEquivalence_app_of_retraction _ (r X) ?_ hD⟩
  change IsEquivalence (P.component r hD (J.obj a))
  exact IsEquivalence.of_iso (((λ_ _).symm ≪≫ whiskerRightIso (F.mapId _).symm _ ≪≫
    P.square r hD (𝟙 _) ≪≫ whiskerLeftIso _ (F'.mapId _) ≪≫ ρ_ _).symm) h

end CategoryTheory.Bicategory.PointTrans

end
