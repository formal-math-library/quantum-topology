/-
Images of the triangles of a transformation.
-/
import Canon.CategoryTheory.Tricategory.Algebraic
import Canon.Lemmas.Bicategory.PushTriangle

/-!
# Images of the triangles of a transformation

A transformation of pseudofunctors whose component at one object lies over an object `z` has all its
components over `z`. If a 1-cell `r : z ⟶ z'` takes the triangle at one object to one at another,
then it takes the triangles of all components along.

* `CategoryTheory.Pseudofunctor.pushIso`: the comparison of the image of an end with the end of its
  image along a square of 1-cells.
* `CategoryTheory.Pseudofunctor.mapTri_pushIso`: this comparison for an end that is followed by
  another 1-cell.
* `CategoryTheory.Pseudofunctor.StrongTrans.appTri_isPush`: the triangles of all components of a
  transformation.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory AlgebraicTricategory

noncomputable section

namespace CategoryTheory.Pseudofunctor

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- The comparison of the image of an end with its image along a square. -/
def pushIso (T : A ⥤ᵖ C) {a o o' : A} {z z' : C} {k : o ⟶ o'} {p : T.obj o ⟶ z} {p' : T.obj o' ⟶ z'}
    {r : z ⟶ z'} (P : T.map k ≫ p' ≅ p ≫ r) {x : a ⟶ o} {x' : a ⟶ o'} (i : x ≫ k ≅ x') :
    (T.map x ≫ p) ≫ r ≅ T.map x' ≫ p' :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ P.symm ≪≫ T.mapTri i p'

/-- The comparison for a composite of pseudofunctors. -/
theorem pushIso_comp {E : Type u₃} [Bicategory.{w₃, v₃} E] (S : A ⥤ᵖ C) (T : C ⥤ᵖ E) {a o o' : A}
    {z z' : E} {k : o ⟶ o'} {p : T.obj (S.obj o) ⟶ z} {p' : T.obj (S.obj o') ⟶ z'} {r : z ⟶ z'}
    (P : T.map (S.map k) ≫ p' ≅ p ≫ r) {x : a ⟶ o} {x' : a ⟶ o'} (i : x ≫ k ≅ x') :
    (S.comp T).pushIso P i = T.pushIso P ((S.mapComp x k).symm ≪≫ S.map₂Iso i) :=
  congrArg (fun j => α_ _ _ _ ≪≫ whiskerLeftIso _ P.symm ≪≫ j) (mapTri_comp S T i p')

/-- The comparison for a 1-cell that is followed by another one: it belongs to the image of a square
of 1-cells, pasted to a second square. -/
theorem mapTri_pushIso (T : A ⥤ᵖ C) {a o o' b b' : A} {z z' : C} {k : o ⟶ o'} {c : o ⟶ b}
    {c' : o' ⟶ b'} {l : b ⟶ b'} (X : k ≫ c' ≅ c ≫ l) {p : T.obj b ⟶ z} {p' : T.obj b' ⟶ z'}
    {r : z ⟶ z'} (Y : T.map l ≫ p' ≅ p ≫ r) {x : a ⟶ o} {x' : a ⟶ o'} (i : x ≫ k ≅ x')
    {y : a ⟶ b} {y' : a ⟶ b'} (e : x ≫ c ≅ y) (e' : x' ≫ c' ≅ y') (j : y ≫ l ≅ y')
    (h : e.hom ▷ l ≫ j.hom = (α_ _ _ _).hom ≫ x ◁ X.inv ≫ (α_ _ _ _).inv ≫ i.hom ▷ c' ≫ e'.hom) :
    (T.mapTri e p).hom ▷ r ≫ (T.pushIso Y j).hom =
      (T.pushIso (p := T.map c ≫ p) (p' := T.map c' ≫ p')
          (pasteNat ((T.mapComp k c').symm ≪≫ T.map₂Iso X ≪≫ T.mapComp c l) Y) i).hom ≫
        (T.mapTri e' p').hom := by
  have h₁ : (T.mapComp x c).inv ▷ T.map l ≫ T.map₂ e.hom ▷ T.map l ≫ (T.mapComp y l).inv ≫
      T.map₂ j.hom = (α_ _ _ _).hom ≫ T.map x ◁ ((T.mapComp c l).inv ≫ T.map₂ X.inv ≫
        (T.mapComp k c').hom) ≫ (α_ _ _ _).inv ≫ ((T.mapComp x k).inv ≫ T.map₂ i.hom) ▷ T.map c' ≫
          (T.mapComp x' c').inv ≫ T.map₂ e'.hom := by
    have h' := congrArg T.map₂ h
    simp only [PrelaxFunctor.map₂_comp, T.map₂_whisker_right, T.map₂_whisker_left,
      T.map₂_associator, Whitehead.map₂_associator_inv' T, Category.assoc,
      Iso.inv_hom_id_assoc, cancel_epi] at h'
    rw [h']
    simp
  simp only [pushIso, mapTri, pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.trans_inv,
    Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv]
  calc
    _ = 𝟙 _ ⊗≫ (((T.mapComp x c).inv ≫ T.map₂ e.hom) ▷ (p ≫ r) ≫ T.map y ◁ Y.inv) ⊗≫
          ((T.mapComp y l).inv ≫ T.map₂ j.hom) ▷ p' ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (T.map x ≫ T.map c) ◁ Y.inv ⊗≫ ((T.mapComp x c).inv ▷ T.map l ≫
          T.map₂ e.hom ▷ T.map l ≫ (T.mapComp y l).inv ≫ T.map₂ j.hom) ▷ p' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by
      rw [h₁]; bicategory

end CategoryTheory.Pseudofunctor

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {T T' : A ⥤ᵖ C}

/-- Squares that respect the triangle at one object respect those of all components. -/
theorem appTri_isPush (θ : StrongTrans T T') {a o o' : A} {z z' : C} {k : o ⟶ o'}
    {p : T.obj o ⟶ z} {q : T'.obj o ⟶ z} {p' : T.obj o' ⟶ z'} {q' : T'.obj o' ⟶ z'}
    (ω : θ.app o ≫ q ≅ p) (ω' : θ.app o' ≫ q' ≅ p') {r : z ⟶ z'} (P : T.map k ≫ p' ≅ p ≫ r)
    (Q : T'.map k ≫ q' ≅ q ≫ r)
    (h : T.map k ◁ ω'.hom ≫ P.hom = (pasteNat (θ.naturality k) Q).hom ≫ ω.hom ▷ r)
    {x : a ⟶ o} {x' : a ⟶ o'} (i : x ≫ k ≅ x') :
    IsPush r (θ.appTri ω x) (θ.appTri ω' x') (T.pushIso P i) (T'.pushIso Q i) := by
  have h₁ : θ.app a ◁ (T'.mapComp x k).inv ≫ θ.app a ◁ T'.map₂ i.hom ≫ (θ.naturality x').inv =
      (α_ _ _ _).inv ≫ (θ.naturality x).inv ▷ T'.map k ≫ (α_ _ _ _).hom ≫
        T.map x ◁ (θ.naturality k).inv ≫ (α_ _ _ _).inv ≫ (T.mapComp x k).inv ▷ θ.app o' ≫
          T.map₂ i.hom ▷ θ.app o' := by
    rw [← cancel_mono (θ.naturality x').hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [θ.naturality_naturality i.hom, θ.naturality_comp_hom]
    simp
  have h₂ : ω.hom ▷ r ≫ P.inv = (α_ _ _ _).hom ≫ θ.app o ◁ Q.inv ≫ (α_ _ _ _).inv ≫
      (θ.naturality k).inv ▷ q' ≫ (α_ _ _ _).hom ≫ T.map k ◁ ω'.hom := by
    rw [Iso.comp_inv_eq]
    simp only [Category.assoc, h, pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom]
    simp
  simp only [IsPush, pushIso, mapTri, appTri, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom]
  calc
    _ = 𝟙 _ ⊗≫ (θ.app a ≫ T'.map x) ◁ Q.inv ⊗≫
          (θ.app a ◁ (T'.mapComp x k).inv ≫ θ.app a ◁ T'.map₂ i.hom ≫
            (θ.naturality x').inv) ▷ q' ⊗≫ T.map x' ◁ ω'.hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ ((θ.app a ≫ T'.map x) ◁ Q.inv ≫ (θ.naturality x).inv ▷ (T'.map k ≫ q')) ⊗≫
          T.map x ◁ (θ.naturality k).inv ▷ q' ⊗≫ (((T.mapComp x k).inv ≫ T.map₂ i.hom) ▷
            (θ.app o' ≫ q') ≫ T.map x' ◁ ω'.hom) ⊗≫ 𝟙 _ := by
      rw [h₁]; bicategory
    _ = 𝟙 _ ⊗≫ (θ.naturality x).inv ▷ (q ≫ r) ⊗≫ T.map x ◁ ((α_ _ _ _).hom ≫ θ.app o ◁ Q.inv ≫
          (α_ _ _ _).inv ≫ (θ.naturality k).inv ▷ q' ≫ (α_ _ _ _).hom ≫ T.map k ◁ ω'.hom) ⊗≫
          ((T.mapComp x k).inv ≫ T.map₂ i.hom) ▷ p' ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, ← whisker_exchange ((T.mapComp x k).inv ≫ T.map₂ i.hom)]; bicategory
    _ = _ := by
      rw [← h₂]; bicategory

end CategoryTheory.Pseudofunctor.StrongTrans

end
