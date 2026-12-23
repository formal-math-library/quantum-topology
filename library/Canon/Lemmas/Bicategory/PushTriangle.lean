/-
Images of triangles in a bicategory.
-/
import Canon.Lemmas.Bicategory.TriangleComm

/-!
# Images of triangles in a bicategory

A 1-cell `r : z ⟶ z'` of a bicategory takes the triangles over `z` to triangles over `z'`. The
operations on triangles respect this relation, and so do pseudofunctors.

* `CategoryTheory.Bicategory.IsPush`: a triangle over `z'` is the image of one over `z`.
* `CategoryTheory.Bicategory.IsPush.triangleComm`: a 2-cell over `z` lies over `z'`.
* `CategoryTheory.Pseudofunctor.mapTri_isPush`: images under a pseudofunctor.
-/

universe w v u w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b c z z' : B}

/-- The triangle `n'` over `z'` is the image of the triangle `n` over `z` along `r : z ⟶ z'`, up to
isomorphisms of the ends. -/
def IsPush (r : z ⟶ z') {x : a ⟶ z} {y : b ⟶ z} {x' : a ⟶ z'} {y' : b ⟶ z'} {u : a ⟶ b}
    (n : u ≫ y ≅ x) (n' : u ≫ y' ≅ x') (i : x ≫ r ≅ x') (j : y ≫ r ≅ y') : Prop :=
  u ◁ j.hom ≫ n'.hom = (α_ u y r).inv ≫ n.hom ▷ r ≫ i.hom

namespace IsPush

variable {r : z ⟶ z'} {x : a ⟶ z} {y : b ⟶ z} {w : c ⟶ z} {x' : a ⟶ z'} {y' : b ⟶ z'} {w' : c ⟶ z'}
  {u u₂ : a ⟶ b} {v : b ⟶ c} {n : u ≫ y ≅ x} {n' : u ≫ y' ≅ x'} {m : v ≫ w ≅ y} {m' : v ≫ w' ≅ y'}
  {i : x ≫ r ≅ x'} {j : y ≫ r ≅ y'} {k : w ≫ r ≅ w'}

/-- The image of an identity. -/
theorem refl (i : x ≫ r ≅ x') : IsPush r (λ_ x) (λ_ x') i i := by
  simp [IsPush]

/-- The image of a composite. -/
theorem comp (hn : IsPush r n n' i j) (hm : IsPush r m m' j k) :
    IsPush r (compTri n m) (compTri n' m') i k := by
  unfold IsPush at *
  simp only [compTri, Iso.trans_hom, whiskerLeftIso_hom]
  rw [comp_whiskerLeft_assoc]
  simp only [Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp_assoc, hm]
  simp only [whiskerLeft_comp, Category.assoc, hn]
  simp

/-- A 2-cell lies over `z'` if it lies over `z`. -/
theorem triangleComm {n₂ : u₂ ≫ y ≅ x} {n₂' : u₂ ≫ y' ≅ x'} (hn : IsPush r n n' i j)
    (hn₂ : IsPush r n₂ n₂' i j) {t : u ⟶ u₂} (h : TriangleComm n n₂ t) : TriangleComm n' n₂' t := by
  unfold IsPush TriangleComm at *
  rw [← cancel_epi (u ◁ j.hom), hn, whisker_exchange_assoc, hn₂, ← h]
  simp

/-- The image of a triangle whose ends are replaced along isomorphisms. -/
theorem conj (h : IsPush r n n' i j) {x₁ : a ⟶ z} {y₁ : b ⟶ z} {x₁' : a ⟶ z'} {y₁' : b ⟶ z'}
    {e : x ≅ x₁} {f : y ≅ y₁} {e' : x' ≅ x₁'} {f' : y' ≅ y₁'} {i₁ : x₁ ≫ r ≅ x₁'}
    {j₁ : y₁ ≫ r ≅ y₁'} (hi : i.hom ≫ e'.hom = e.hom ▷ r ≫ i₁.hom)
    (hj : j.hom ≫ f'.hom = f.hom ▷ r ≫ j₁.hom) :
    IsPush r (conjTri n e f) (conjTri n' e' f') i₁ j₁ := by
  unfold IsPush at *
  simp only [conjTri, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, comp_whiskerRight,
    Category.assoc]
  have hj' : j₁.hom ≫ f'.inv = f.inv ▷ r ≫ j.hom := by
    rw [Iso.comp_inv_eq, Category.assoc, hj, ← comp_whiskerRight_assoc]; simp
  rw [← hi, ← whiskerLeft_comp_assoc, hj', whiskerLeft_comp_assoc, reassoc_of% h]
  simp

end IsPush

end CategoryTheory.Bicategory

namespace CategoryTheory.Pseudofunctor

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- A pseudofunctor takes the image of a triangle to the image of its image. -/
theorem mapTri_isPush (T : A ⥤ᵖ C) {o o' : A} {k : o ⟶ o'} {z z' : C} {p : T.obj o ⟶ z}
    {p' : T.obj o' ⟶ z'} {r : z ⟶ z'} (X : T.map k ≫ p' ≅ p ≫ r) {a b : A} {x : a ⟶ o} {y : b ⟶ o}
    {x' : a ⟶ o'} {y' : b ⟶ o'} {i : x ≫ k ≅ x'} {j : y ≫ k ≅ y'} {u : a ⟶ b} {n : u ≫ y ≅ x}
    {n' : u ≫ y' ≅ x'} (h : IsPush k n n' i j) :
    IsPush r (T.mapTri n p) (T.mapTri n' p')
      (α_ _ _ _ ≪≫ whiskerLeftIso _ X.symm ≪≫ T.mapTri i p')
      (α_ _ _ _ ≪≫ whiskerLeftIso _ X.symm ≪≫ T.mapTri j p') := by
  have h' := congrArg T.map₂ h
  simp only [PrelaxFunctor.map₂_comp, T.map₂_whisker_left, T.map₂_whisker_right,
    Whitehead.map₂_associator_inv' T, Category.assoc, Iso.cancel_iso_hom_left,
    Iso.inv_hom_id_assoc] at h'
  unfold IsPush
  simp only [mapTri, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    PrelaxFunctor.map₂Iso_hom]
  calc
    _ = 𝟙 _ ⊗≫ T.map u ◁ T.map y ◁ X.inv ⊗≫ (T.map u ◁ (T.mapComp y k).inv ≫
          (T.map u ◁ T.map₂ j.hom ≫ (T.mapComp u y').inv ≫ T.map₂ n'.hom)) ▷ p' := by bicategory
    _ = 𝟙 _ ⊗≫ ((T.map u ≫ T.map y) ◁ X.inv ≫ (T.mapComp u y).inv ▷ (T.map k ≫ p')) ⊗≫
          T.map₂ n.hom ▷ T.map k ▷ p' ⊗≫ ((T.mapComp x k).inv ≫ T.map₂ i.hom) ▷ p' := by
      rw [h', ← whiskerLeft_comp_assoc, Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ (T.mapComp u y).inv ▷ (p ≫ r) ⊗≫ (T.map (u ≫ y) ◁ X.inv ≫
          T.map₂ n.hom ▷ (T.map k ≫ p')) ⊗≫ ((T.mapComp x k).inv ≫ T.map₂ i.hom) ▷ p' := by
      rw [whisker_exchange]; bicategory
    _ = _ := by
      rw [whisker_exchange]; bicategory

end CategoryTheory.Pseudofunctor
