import Canon.Lemmas.Bicategory.CompositeEnds

/-!
# Ends of threefold composites, over plain cells

An end of a threefold composite of homomorphisms can be moved and merged at once or in two steps.
The results agree.

## Main results

* `CategoryTheory.Bicategory.core_map₂_endMove`: the image of an end that is moved and merged.
* `CategoryTheory.Bicategory.core_end_assoc`: the two ways agree.
* `CategoryTheory.Bicategory.core_merge_assoc`: the relation of merges holds for images.
-/

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

variable {B E D : Type*} [Bicategory B] [Bicategory E] [Bicategory D]

/-- The image of an end that is moved and merged, on the composition comparisons. -/
theorem core_map₂_endMove (K : E ⥤ᵖ D) {a₀ a₁ a₂ g₀ g₁ g₂ : E} {y : a₀ ⟶ a₁} {w : a₁ ⟶ a₂}
    {yw : a₀ ⟶ a₂} (f : y ≫ w ⟶ yw) {z₀ : a₁ ⟶ g₀} {z₁ : a₂ ⟶ g₁} {q : g₀ ⟶ g₁} {r : g₁ ⟶ g₂}
    {s : g₀ ⟶ g₂} (m : s ⟶ q ≫ r) (n : w ≫ z₁ ≅ z₀ ≫ q) :
    K.map₂ ((y ≫ z₀) ◁ m ≫ (α_ _ _ _).inv ≫
          ((α_ _ _ _).hom ≫ y ◁ n.inv ≫ (α_ _ _ _).inv) ▷ r ≫ (α_ _ _ _).hom ≫
          f ▷ (z₁ ≫ r)) ≫
        (K.mapComp yw (z₁ ≫ r)).hom ≫ K.map yw ◁ (K.mapComp z₁ r).hom =
      ((K.mapComp (y ≫ z₀) s).hom ≫ (K.mapComp y z₀).hom ▷ K.map s ≫ (α_ _ _ _).hom ≫
          K.map y ◁ (K.map z₀ ◁ (K.map₂ m ≫ (K.mapComp q r).hom) ≫ (α_ _ _ _).inv ≫
            (K.mapSquare n).inv ▷ K.map r ≫ (α_ _ _ _).hom)) ≫
        (α_ _ _ _).inv ≫ ((K.mapComp y w).inv ≫ K.map₂ f) ▷ (K.map z₁ ≫ K.map r) := by
  simp [Pseudofunctor.mapSquare, Pseudofunctor.map₂_whisker_right,
    Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_associator,
    SymBicatComp.core_map₂_associator_inv]

/-- An end of a threefold composite, moved and merged at once and in two steps. -/
theorem core_end_assoc {P Q : B ⥤ᵖ D} (η : Pseudofunctor.StrongTrans P Q) {a₀ a₁ a₂ : B}
    {y : a₀ ⟶ a₁} {w : a₁ ⟶ a₂} {yw : a₀ ⟶ a₂} (f : y ≫ w ⟶ yw) {W₀ W₁ W₂ : D}
    {k₀ k₁ : Q.obj a₀ ⟶ W₂} {kz : Q.obj a₀ ⟶ W₀} {s : W₀ ⟶ W₂} {z₀ : Q.obj a₁ ⟶ W₀}
    {z₁ : Q.obj a₂ ⟶ W₁} {q : W₀ ⟶ W₁} {r : W₁ ⟶ W₂} {κ : Q.obj a₂ ⟶ W₂} (J : k₀ ⟶ k₁)
    (c : k₁ ⟶ Q.map yw ≫ κ) (d : κ ⟶ z₁ ≫ r) (m₀ : k₀ ⟶ kz ≫ s) (m₁ : kz ⟶ Q.map y ≫ z₀)
    (m : s ⟶ q ≫ r) (n : Q.map w ≫ z₁ ≅ z₀ ≫ q)
    {φ : Q.map y ≫ Q.map w ⟶ Q.map yw} (hφ : φ = (Q.mapComp y w).inv ≫ Q.map₂ f)
    (hJ : J ≫ c ≫ Q.map yw ◁ d =
      (m₀ ≫ m₁ ▷ s ≫ (α_ _ _ _).hom ≫
          Q.map y ◁ (z₀ ◁ m ≫ (α_ _ _ _).inv ≫ n.inv ▷ r ≫ (α_ _ _ _).hom)) ≫
        (α_ _ _ _).inv ≫ φ ▷ (z₁ ≫ r))
    {p : D} {x : p ⟶ P.obj a₀} {xy : p ⟶ P.obj a₁} {z z' : p ⟶ P.obj a₂} (g : x ≫ P.map y ⟶ xy)
    (h : xy ≫ P.map w ⟶ z') (Θ : x ≫ P.map yw ⟶ z) (t : z ⟶ z')
    (hT : x ◁ ((P.mapComp y w).inv ≫ P.map₂ f) ≫ Θ ≫ t = (α_ _ _ _).inv ≫ g ▷ P.map w ≫ h) :
    (x ≫ η.app a₀) ◁ J ≫
        ((x ≫ η.app a₀) ◁ c ≫ (α_ _ _ _).inv ≫ (η.endPost x yw).hom ▷ κ ≫ (α_ _ _ _).hom ≫
          Θ ▷ (η.app a₂ ≫ κ)) ≫
        t ▷ (η.app a₂ ≫ κ) ≫ z' ◁ (η.app a₂ ◁ d ≫ (α_ _ _ _).inv) =
      (x ≫ η.app a₀) ◁ m₀ ≫ (α_ _ _ _).inv ≫
        ((x ≫ η.app a₀) ◁ m₁ ≫ (α_ _ _ _).inv ≫ (η.endPost x y).hom ▷ z₀ ≫ (α_ _ _ _).hom ≫
          g ▷ (η.app a₁ ≫ z₀)) ▷ s ≫
        (xy ≫ η.app a₁ ≫ z₀) ◁ m ≫ (α_ _ _ _).inv ≫
        ((α_ _ _ _).hom ≫ xy ◁ (pasteNat (η.naturality w) n).inv ≫ (α_ _ _ _).inv) ▷ r ≫
        (α_ _ _ _).hom ≫ h ▷ ((η.app a₂ ≫ z₁) ≫ r) := by
  have hη : (x ≫ η.app a₀) ◁ φ ≫ (η.endPost x yw).hom =
      (α_ _ _ _).inv ≫ (η.endPost x y).hom ▷ Q.map w ≫ (η.endPost (x ≫ P.map y) w).hom ≫
        ((α_ _ _ _).hom ≫ x ◁ ((P.mapComp y w).inv ≫ P.map₂ f)) ▷ η.app a₂ := by
    have hp := η.endPost_map₂ x f
    rw [hφ, whiskerLeft_comp, Category.assoc, hp, η.endPost_comp]
    simp only [Category.assoc]
    rw [← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
    simp
  have hg := η.endPost_natural g w
  generalize (P.mapComp y w).inv ≫ P.map₂ f = ψ at hT hη
  calc
    _ = (x ≫ η.app a₀) ◁ (J ≫ c) ⊗≫
          (((η.endPost x yw).hom ≫ (Θ ≫ t) ▷ η.app a₂) ▷ κ ≫ (z' ≫ η.app a₂) ◁ d) ⊗≫ 𝟙 _ := by
      bicategory
    _ = (x ≫ η.app a₀) ◁ (J ≫ c ≫ Q.map yw ◁ d) ⊗≫
          ((η.endPost x yw).hom ≫ (Θ ≫ t) ▷ η.app a₂) ▷ (z₁ ≫ r) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = (x ≫ η.app a₀) ◁ (m₀ ≫ m₁ ▷ s) ⊗≫
          ((x ≫ η.app a₀) ≫ Q.map y) ◁ (z₀ ◁ m ≫ (α_ _ _ _).inv ≫ n.inv ▷ r) ⊗≫
          ((x ≫ η.app a₀) ◁ φ ≫ (η.endPost x yw).hom) ▷ (z₁ ≫ r) ⊗≫
          (Θ ≫ t) ▷ (η.app a₂ ≫ z₁ ≫ r) ⊗≫ 𝟙 _ := by
      rw [hJ]; bicategory
    _ = (x ≫ η.app a₀) ◁ (m₀ ≫ m₁ ▷ s) ⊗≫
          ((x ≫ η.app a₀) ≫ Q.map y) ◁ (z₀ ◁ m ≫ (α_ _ _ _).inv ≫ n.inv ▷ r) ⊗≫
          ((η.endPost x y).hom ▷ Q.map w ≫ (η.endPost (x ≫ P.map y) w).hom) ▷ (z₁ ≫ r) ⊗≫
          (x ◁ ψ ≫ Θ ≫ t) ▷ (η.app a₂ ≫ z₁ ≫ r) ⊗≫ 𝟙 _ := by
      rw [hη]; bicategory
    _ = (x ≫ η.app a₀) ◁ (m₀ ≫ m₁ ▷ s) ⊗≫
          ((x ≫ η.app a₀) ≫ Q.map y) ◁ (z₀ ◁ m ≫ (α_ _ _ _).inv ≫ n.inv ▷ r) ⊗≫
          ((η.endPost x y).hom ▷ Q.map w ≫ ((η.endPost (x ≫ P.map y) w).hom ≫
            g ▷ P.map w ▷ η.app a₂)) ▷ (z₁ ≫ r) ⊗≫
          h ▷ (η.app a₂ ≫ z₁ ≫ r) ⊗≫ 𝟙 _ := by
      rw [hT]; bicategory
    _ = (x ≫ η.app a₀) ◁ (m₀ ≫ m₁ ▷ s) ⊗≫
          (((x ≫ η.app a₀) ≫ Q.map y) ◁ (z₀ ◁ m ≫ (α_ _ _ _).inv ≫ n.inv ▷ r) ≫
            ((η.endPost x y).hom ≫ g ▷ η.app a₁) ▷ ((Q.map w ≫ z₁) ≫ r)) ⊗≫
          (η.endPost xy w).hom ▷ (z₁ ≫ r) ⊗≫ h ▷ (η.app a₂ ≫ z₁ ≫ r) ⊗≫ 𝟙 _ := by
      rw [← hg]; bicategory
    _ = _ := by
      rw [whisker_exchange]
      simp only [pasteNat, Pseudofunctor.StrongTrans.endPost, Iso.trans_hom, Iso.trans_inv,
        Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
      bicategory

/-- The relation of merges that `core_end_assoc` needs holds for images. -/
theorem core_merge_assoc (T : E ⥤ᵖ D) {p a₀ a₁ a₂ : E} {y : a₀ ⟶ a₁} {w : a₁ ⟶ a₂} {yw : a₀ ⟶ a₂}
    {x : p ⟶ a₀} {xy : p ⟶ a₁} {z z' : p ⟶ a₂} (f : y ≫ w ⟶ yw) (g : x ≫ y ⟶ xy) (h : xy ≫ w ⟶ z')
    (Θ : x ≫ yw ⟶ z) (t : z ⟶ z') (hT : x ◁ f ≫ Θ ≫ t = (α_ _ _ _).inv ≫ g ▷ w ≫ h)
    {φ : T.map y ≫ T.map w ⟶ T.map yw} (hφ : φ = (T.mapComp y w).inv ≫ T.map₂ f) :
    T.map x ◁ φ ≫ ((T.mapComp x yw).inv ≫ T.map₂ Θ) ≫ T.map₂ t =
      (α_ _ _ _).inv ≫ ((T.mapComp x y).inv ≫ T.map₂ g) ▷ T.map w ≫
        (T.mapComp xy w).inv ≫ T.map₂ h := by
  calc
    _ = T.map x ◁ (T.mapComp y w).inv ≫ (T.mapComp x (y ≫ w)).inv ≫
          T.map₂ (x ◁ f ≫ Θ ≫ t) := by
      simp [hφ, Pseudofunctor.map₂_whisker_left]
    _ = _ := by
      rw [hT]
      simp [Pseudofunctor.map₂_whisker_right, SymBicatComp.core_map₂_associator_inv]

end CategoryTheory.Bicategory
