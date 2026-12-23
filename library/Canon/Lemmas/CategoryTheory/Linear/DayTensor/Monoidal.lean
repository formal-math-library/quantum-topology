/-
The braided monoidal category of linear presheaves under Day convolution.
-/
import Canon.Lemmas.CategoryTheory.Linear.DayTensor.Functorial
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The braided monoidal category of linear presheaves

For a small linear monoidal category `A`, Day convolution makes the linear presheaves on `A` a
monoidal category, braided when `A` is. These structures are definitions, not instances.

## Main definitions

* `CategoryTheory.Linear.DayTensor.monoidal`
* `CategoryTheory.Linear.DayTensor.braided`
-/

noncomputable section

universe w

namespace CategoryTheory

open Opposite MonoidalCategory

namespace Linear.DayTensor

variable (k : Type w) [CommRing k] (A : Type w) [SmallCategory A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]

/-- The tensor product, unit, associator and unitors of Day convolution. -/
@[instance_reducible]
def monoidalStruct : MonoidalCategoryStruct (LeftModule k A) where
  tensorObj := conv
  whiskerLeft F _ _ ψ := map (𝟙 F) ψ
  whiskerRight φ G := map φ (𝟙 G)
  tensorHom := map
  tensorUnit := unit k A
  associator F G H := assoc F G H
  leftUnitor F := leftUnit F
  rightUnitor F := rightUnit F

/-- **Day convolution makes linear presheaves a monoidal category.** -/
@[instance_reducible]
def monoidal : MonoidalCategory (LeftModule k A) :=
  letI := monoidalStruct k A
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun F G => map_id (F := F) (G := G))
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun _ _ _ _ => (map_comp _ _ _ _).symm)
    (associator_naturality := fun {F G H F' G' H'} f g h => hom_ext₃ fun X Y Z a b c => by
      change comp' (map (map f g) h ≫ assocHom F' G' H') _ _ =
        comp' (assocHom F G H ≫ map f (map g h)) _ _
      rw [comp'_comp, map_tmul, map_tmul, assocHom_tmul, comp'_comp, assocHom_tmul, comp'_restr,
        map_tmul, map_tmul])
    (leftUnitor_naturality := fun {F G} f => hom_ext fun X Y u a => by
      change comp' (map (𝟙 (unit k A)) f ≫ leftUnitHom G) _ _ = comp' (leftUnitHom F ≫ f) _ _
      rw [comp'_comp, map_tmul, comp'_id, comp'_comp]
      exact (leftUnitHom_tmul u _).trans ((comp'_restr f _ a).symm.trans
        (congrArg (comp' f _) (leftUnitHom_tmul u a).symm)))
    (rightUnitor_naturality := fun {F G} f => hom_ext fun X Y a u => by
      change comp' (map f (𝟙 (unit k A)) ≫ rightUnitHom G) _ _ = comp' (rightUnitHom F ≫ f) _ _
      rw [comp'_comp, map_tmul, comp'_id, comp'_comp]
      exact (rightUnitHom_tmul _ u).trans ((comp'_restr f _ a).symm.trans
        (congrArg (comp' f _) (rightUnitHom_tmul a u).symm)))
    (pentagon := fun F G H K => hom_ext₄ fun X Y Z W a b c d => by
      change comp' (map (assocHom F G H) (𝟙 K) ≫ assocHom F (conv G H) K ≫
          map (𝟙 F) (assocHom G H K)) _ _ =
        comp' (assocHom (conv F G) H K ≫ assocHom F G (conv H K)) _ _
      rw [comp'_comp, comp'_comp, map_tmul, assocHom_tmul, comp'_id, tmul_restr_left,
        comp'_restr, assocHom_tmul, restr_restr, comp'_restr, map_tmul, assocHom_tmul, comp'_id,
        tmul_restr_right, restr_restr, comp'_comp, assocHom_tmul, comp'_restr, assocHom_tmul,
        restr_restr, Category.assoc, MonoidalCategory.pentagon])
    (triangle := fun F G => hom_ext₃ fun X Y Z a u b => by
      change comp' (assocHom F (unit k A) G ≫ map (𝟙 F) (leftUnitHom G)) _ _ =
        comp' (map (rightUnitHom F) (𝟙 G)) _ _
      rw [comp'_comp, assocHom_tmul, comp'_restr, map_tmul, map_tmul, comp'_id, comp'_id]
      refine (congrArg (fun t => restr (conv F G) (α_ X Y Z).hom (tmul a t))
        (leftUnitHom_tmul u b)).trans (Eq.trans ?_ (congrArg (fun t => tmul t b)
          (rightUnitHom_tmul a u).symm))
      have key (u : Y ⟶ 𝟙_ A) :
          restr (conv F G) (α_ X Y Z).hom (tmul a (restr G (u ▷ Z ≫ (λ_ Z).hom) b)) =
            tmul (restr F (X ◁ u ≫ (ρ_ X).hom) a) b := by
        rw [tmul_restr_right, restr_restr, tmul_restr_left, MonoidalCategory.whiskerLeft_comp,
          ← associator_naturality_middle_assoc, MonoidalCategory.triangle, comp_whiskerRight]
      exact key u)

variable {k A}

section Braided

variable [BraidedCategory A]

omit [MonoidalPreadditive A] [MonoidalLinear k A] in
/-- The braiding of Day convolution. -/
def braidHom (F G : LeftModule k A) : conv F G ⟶ conv G F :=
  desc (fun X Y => LinearMap.mk₂ k (fun a b => restr (conv G F) (β_ X Y).hom (tmul b a))
    (fun a a' b => by rw [map_add, map_add]) (fun r a b => by rw [map_smul, map_smul])
    (fun a b b' => by rw [map_add, LinearMap.add_apply, map_add])
    (fun r a b => by rw [map_smul, LinearMap.smul_apply, map_smul]))
    fun ⦃X X' Y Y'⦄ g h a b => by
      change restr (conv G F) (β_ X Y).hom (tmul (restr G h b) (restr F g a)) =
        restr (conv G F) (g ⊗ₘ h) (restr (conv G F) (β_ X' Y').hom (tmul b a))
      rw [tmul_restr, restr_restr, restr_restr, BraidedCategory.braiding_naturality]

omit [MonoidalPreadditive A] [MonoidalLinear k A] in
theorem braidHom_tmul (F G : LeftModule k A) {X Y : A} (a : F.obj.obj (op X))
    (b : G.obj.obj (op Y)) :
    comp' (braidHom F G) (X ⊗ Y) (tmul a b) = restr (conv G F) (β_ X Y).hom (tmul b a) := by
  rw [braidHom, desc_tmul]
  rfl

omit [MonoidalPreadditive A] [MonoidalLinear k A] in
/-- The inverse of the braiding of Day convolution. -/
def braidInv (F G : LeftModule k A) : conv G F ⟶ conv F G :=
  desc (fun Y X => LinearMap.mk₂ k (fun b a => restr (conv F G) (β_ X Y).inv (tmul a b))
    (fun a a' b => by rw [map_add, map_add]) (fun r a b => by rw [map_smul, map_smul])
    (fun a b b' => by rw [map_add, LinearMap.add_apply, map_add])
    (fun r a b => by rw [map_smul, LinearMap.smul_apply, map_smul]))
    fun ⦃Y Y' X X'⦄ h g b a => by
      change restr (conv F G) (β_ X Y).inv (tmul (restr F g a) (restr G h b)) =
        restr (conv F G) (h ⊗ₘ g) (restr (conv F G) (β_ X' Y').inv (tmul a b))
      rw [tmul_restr, restr_restr, restr_restr, BraidedCategory.braiding_inv_naturality]

omit [MonoidalPreadditive A] [MonoidalLinear k A] in
theorem braidInv_tmul (F G : LeftModule k A) {X Y : A} (a : F.obj.obj (op X))
    (b : G.obj.obj (op Y)) :
    comp' (braidInv F G) (Y ⊗ X) (tmul b a) = restr (conv F G) (β_ X Y).inv (tmul a b) := by
  rw [braidInv, desc_tmul]
  rfl

/-- The braiding of Day convolution, as an isomorphism. -/
def braid (F G : LeftModule k A) : conv F G ≅ conv G F where
  hom := braidHom F G
  inv := braidInv F G
  hom_inv_id := hom_ext fun X Y a b => by
    rw [comp'_comp, braidHom_tmul, comp'_restr, braidInv_tmul, restr_restr, Iso.hom_inv_id,
      restr_id, comp'_id]
  inv_hom_id := hom_ext fun Y X b a => by
    rw [comp'_comp, braidInv_tmul, comp'_restr, braidHom_tmul, restr_restr, Iso.inv_hom_id,
      restr_id, comp'_id]

variable (k A) in
/-- **Day convolution makes linear presheaves on a braided category a braided category.** -/
@[instance_reducible]
def braided : @BraidedCategory (LeftModule k A) _ (monoidal k A) :=
  letI := monoidal k A
  { braiding := braid
    braiding_naturality_right := fun F {G H} f => hom_ext fun X Y a b => by
      change comp' (map (𝟙 F) f ≫ braidHom F H) _ _ = comp' (braidHom F G ≫ map f (𝟙 F)) _ _
      rw [comp'_comp, map_tmul, braidHom_tmul, comp'_comp, braidHom_tmul, comp'_restr, map_tmul]
    braiding_naturality_left := fun {F G} f H => hom_ext fun X Y a b => by
      change comp' (map f (𝟙 H) ≫ braidHom G H) _ _ = comp' (braidHom F H ≫ map (𝟙 H) f) _ _
      rw [comp'_comp, map_tmul, braidHom_tmul, comp'_comp, braidHom_tmul, comp'_restr, map_tmul]
    hexagon_forward := fun F G H => hom_ext₃ fun X Y Z a b c => by
      change comp' (assocHom F G H ≫ braidHom F (conv G H) ≫ assocHom G H F) _ _ =
        comp' (map (braidHom F G) (𝟙 H) ≫ assocHom G F H ≫ map (𝟙 G) (braidHom F H)) _ _
      rw [comp'_comp, comp'_comp, assocHom_tmul, comp'_restr, braidHom_tmul, restr_restr,
        comp'_restr, assocHom_tmul, restr_restr, comp'_comp, comp'_comp, map_tmul,
        braidHom_tmul, comp'_id, tmul_restr_left, comp'_restr, assocHom_tmul, restr_restr,
        comp'_restr, map_tmul, braidHom_tmul, comp'_id, tmul_restr_right, restr_restr,
        Category.assoc, BraidedCategory.hexagon_forward, Category.assoc]
    hexagon_reverse := fun F G H => hom_ext₃' fun X Y Z a b c => by
      change comp' (assocInv F G H ≫ braidHom (conv F G) H ≫ assocInv H F G) _ _ =
        comp' (map (𝟙 F) (braidHom G H) ≫ assocInv F H G ≫ map (braidHom F H) (𝟙 G)) _ _
      rw [comp'_comp, comp'_comp, assocInv_tmul, comp'_restr, braidHom_tmul, restr_restr,
        comp'_restr, assocInv_tmul, restr_restr, comp'_comp, comp'_comp, map_tmul,
        braidHom_tmul, comp'_id, tmul_restr_right, comp'_restr, assocInv_tmul, restr_restr,
        comp'_restr, map_tmul, braidHom_tmul, comp'_id, tmul_restr_left, restr_restr,
        Category.assoc, BraidedCategory.hexagon_reverse, Category.assoc] }

end Braided

end Linear.DayTensor

end CategoryTheory
