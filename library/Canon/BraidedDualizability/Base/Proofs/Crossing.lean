import Canon.TensorCat.BimoduleBalanced
import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Families of comparisons between the two actions on a bimodule category

For a bimodule category `M` over monoidal categories `C` and `D`, a family of isomorphisms
`e m : x ⊙ₗ m ≅ m ⊙ᵣ y` is the value at one acting object of a centered structure.

* `BraidedDualizability.Crossing.tensor`: the family at a tensor product of acting objects.
* `BraidedDualizability.Crossing.Intertwines`: a pair of morphisms carries one family to another.
* `BraidedDualizability.Crossing.IsCentered`: the conditions that a centered structure puts on
  the family of one acting object, for central objects `X` and `Y`.
* `BraidedDualizability.Crossing.IsCentered.tensor`: they pass to tensor products.
* `BraidedDualizability.Crossing.IsCentered.intertwines_braiding`: the braidings of the two
  centres exchange the factors of a tensor product of such families.
-/

namespace BraidedDualizability.Crossing

open CategoryTheory MonoidalCategory

open TensorCat TensorCat.BimoduleCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u} [Category.{v} D]
  [MonoidalCategory D] {M : Type u} [Category.{v} M] [MonoidalLeftAction C M]
  [MonoidalRightAction D M] [TensorCat.BimoduleCategory C D M]

/-- The inverse middle associator is natural in the object acting on the left. -/
@[reassoc]
theorem middle_inv_natural_left {x x' : C} (f : x ⟶ x') (m : M) (w : D) :
    (f ⊵ₗ (m ⊙ᵣ w)) ≫ (middleAssocIso x' m w).inv =
      (middleAssocIso x m w).inv ≫ ((f ⊵ₗ m) ⊵ᵣ w) := by
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
  simpa using (middleAssocIso_hom_naturality f (𝟙 m) (𝟙 w)).symm

/-- The inverse middle associator is natural in the object of the bimodule category. -/
@[reassoc]
theorem middle_inv_natural (x : C) {m m' : M} (g : m ⟶ m') (w : D) :
    (x ⊴ₗ (g ⊵ᵣ w)) ≫ (middleAssocIso x m' w).inv =
      (middleAssocIso x m w).inv ≫ ((x ⊴ₗ g) ⊵ᵣ w) := by
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
  simpa using (middleAssocIso_hom_naturality (𝟙 x) g (𝟙 w)).symm

/-- The inverse middle associator is natural in the object acting on the right. -/
@[reassoc]
theorem middle_inv_natural_right (x : C) (m : M) {w w' : D} (f : w ⟶ w') :
    (x ⊴ₗ (m ⊴ᵣ f)) ≫ (middleAssocIso x m w').inv =
      (middleAssocIso x m w).inv ≫ ((x ⊙ₗ m) ⊴ᵣ f) := by
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
  simpa using (middleAssocIso_hom_naturality (𝟙 x) (𝟙 m) f).symm

/-- The pentagon of two left acting objects, for the inverse middle associators. -/
@[reassoc]
theorem middle_inv_pentagon_left (x x' : C) (m : M) (w : D) :
    (x ⊴ₗ (middleAssocIso x' m w).inv) ≫ (middleAssocIso x (x' ⊙ₗ m) w).inv =
      (αₗ x x' (m ⊙ᵣ w)).inv ≫ (middleAssocIso (x ⊗ x') m w).inv ≫
        ((αₗ x x' m).hom ⊵ᵣ w) := by
  rw [Iso.eq_inv_comp, Iso.eq_inv_comp,
    reassoc_of% (BimoduleCategory.pentagon_left x x' m w).symm]
  simp

/-- The pentagon of two right acting objects, for the inverse middle associators. -/
@[reassoc]
theorem middle_inv_pentagon_right (x : C) (m : M) (y y' : D) :
    (x ⊴ₗ (αᵣ m y y').inv) ≫ (middleAssocIso x m (y ⊗ y')).inv =
      (middleAssocIso x (m ⊙ᵣ y) y').inv ≫ ((middleAssocIso x m y).inv ⊵ᵣ y') ≫
        (αᵣ (x ⊙ₗ m) y y').inv := by
  rw [← cancel_mono (αᵣ (x ⊙ₗ m) y y').hom,
    ← cancel_mono ((middleAssocIso x m y).hom ⊵ᵣ y'),
    ← cancel_mono (middleAssocIso x (m ⊙ᵣ y) y').hom]
  simp only [Category.assoc]
  conv_lhs => rw [← BimoduleCategory.pentagon_right]
  simp

omit [MonoidalLeftAction C M] [TensorCat.BimoduleCategory C D M] in
/-- The pentagon of the right action, for the inverse associators. -/
@[reassoc]
theorem actionAssoc_inv_pentagon (m : M) (y₁ y₂ y₃ : D) :
    (αᵣ m y₁ y₂).inv ⊵ᵣ y₃ ≫ (αᵣ m (y₁ ⊗ y₂) y₃).inv ≫ (m ⊴ᵣ (α_ y₁ y₂ y₃).hom) =
      (αᵣ (m ⊙ᵣ y₁) y₂ y₃).inv ≫ (αᵣ m y₁ (y₂ ⊗ y₃)).inv := by
  rw [← cancel_epi ((αᵣ m y₁ y₂).hom ⊵ᵣ y₃), ← cancel_epi (αᵣ m (y₁ ⊗ y₂) y₃).hom,
    MonoidalRightAction.hom_inv_actionHomLeft_assoc, Iso.hom_inv_id_assoc,
    ← MonoidalRightAction.actionHom_associator_assoc]
  simp

/-- The family at a tensor product: first the second object crosses, then the first. -/
def tensor {x x' : C} {y y' : D} (e : ∀ m : M, x ⊙ₗ m ≅ m ⊙ᵣ y)
    (e' : ∀ m : M, x' ⊙ₗ m ≅ m ⊙ᵣ y') (m : M) : (x ⊗ x') ⊙ₗ m ≅ m ⊙ᵣ (y ⊗ y') :=
  αₗ x x' m ≪≫ (MonoidalLeftAction.curriedAction C M |>.obj x).mapIso (e' m) ≪≫
    (middleAssocIso x m y').symm ≪≫
      (MonoidalRightAction.curriedAction D M |>.obj y').mapIso (e m) ≪≫ (αᵣ m y y').symm

theorem tensor_hom {x x' : C} {y y' : D} (e : ∀ m : M, x ⊙ₗ m ≅ m ⊙ᵣ y)
    (e' : ∀ m : M, x' ⊙ₗ m ≅ m ⊙ᵣ y') (m : M) :
    (tensor e e' m).hom = (αₗ x x' m).hom ≫ (x ⊴ₗ (e' m).hom) ≫ (middleAssocIso x m y').inv ≫
      ((e m).hom ⊵ᵣ y') ≫ (αᵣ m y y').inv := by
  rfl

/-- The pair of morphisms `f`, `g` carries the family `e` to the family `e'`. -/
def Intertwines {x x' : C} {y y' : D} (f : x ⟶ x') (g : y ⟶ y')
    (e : ∀ m : M, x ⊙ₗ m ≅ m ⊙ᵣ y) (e' : ∀ m : M, x' ⊙ₗ m ≅ m ⊙ᵣ y') : Prop :=
  ∀ m, (f ⊵ₗ m) ≫ (e' m).hom = (e m).hom ≫ (m ⊴ᵣ g)

namespace Intertwines

variable {x x' x'' z : C} {y y' y'' w : D} {f : x ⟶ x'} {g : y ⟶ y'}
  {e : ∀ m : M, x ⊙ₗ m ≅ m ⊙ᵣ y} {e' : ∀ m : M, x' ⊙ₗ m ≅ m ⊙ᵣ y'}
  {e'' : ∀ m : M, x'' ⊙ₗ m ≅ m ⊙ᵣ y''} {d : ∀ m : M, z ⊙ₗ m ≅ m ⊙ᵣ w}

omit [TensorCat.BimoduleCategory C D M] in
/-- Composites of morphisms that carry families carry families. -/
theorem comp (h : Intertwines f g e e') {f' : x' ⟶ x''} {g' : y' ⟶ y''}
    (h' : Intertwines f' g' e' e'') : Intertwines (f ≫ f') (g ≫ g') e e'' := by
  intro m
  rw [MonoidalLeftAction.comp_actionHomLeft, Category.assoc, h' m, reassoc_of% (h m),
    MonoidalRightAction.actionHomRight_comp]

omit [TensorCat.BimoduleCategory C D M] in
/-- The inverses of isomorphisms that carry one family to another carry it back. -/
theorem of_inverse (h : Intertwines f g e e') {f' : x' ⟶ x} {g' : y' ⟶ y} (hf : f' ≫ f = 𝟙 x')
    (hg : g ≫ g' = 𝟙 y) : Intertwines f' g' e' e := by
  intro m
  calc _ = ((f' ⊵ₗ m) ≫ (e m).hom ≫ (m ⊴ᵣ g)) ≫ (m ⊴ᵣ g') := by
        simp only [Category.assoc, ← MonoidalRightAction.actionHomRight_comp, hg,
          MonoidalRightAction.actionHomRight_id, Category.comp_id]
    _ = _ := by
        rw [← h m, ← MonoidalLeftAction.comp_actionHomLeft_assoc, hf,
          MonoidalLeftAction.id_actionHomLeft, Category.id_comp]

omit [TensorCat.BimoduleCategory C D M] in
/-- Two families that identities intertwine are equal. -/
theorem ext {e' : ∀ m : M, x ⊙ₗ m ≅ m ⊙ᵣ y} (h : Intertwines (𝟙 x) (𝟙 y) e e') : e = e' := by
  funext m
  apply Iso.ext
  simpa using (h m).symm

/-- Acting objects may be exchanged on the left factor of a tensor product. -/
theorem tensorRight (h : Intertwines f g e e') (d : ∀ m : M, z ⊙ₗ m ≅ m ⊙ᵣ w) :
    Intertwines (f ▷ z) (g ▷ w) (tensor e d) (tensor e' d) := by
  intro m
  rw [tensor_hom, tensor_hom]
  have h₃ := congrArg (fun t => t ⊵ᵣ w) (h m)
  simp only [MonoidalRightAction.comp_actionHomLeft] at h₃
  rw [MonoidalLeftAction.whiskerRight_actionHomLeft]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← MonoidalLeftAction.action_exchange_assoc, middle_inv_natural_left_assoc, reassoc_of% h₃]
  simp

/-- Acting objects may be exchanged on the right factor of a tensor product. -/
theorem tensorLeft (h : Intertwines f g e e') (d : ∀ m : M, z ⊙ₗ m ≅ m ⊙ᵣ w) :
    Intertwines (z ◁ f) (w ◁ g) (tensor d e) (tensor d e') := by
  intro m
  rw [tensor_hom, tensor_hom]
  have h₃ := congrArg (fun t => z ⊴ₗ t) (h m)
  simp only [MonoidalLeftAction.actionHomRight_comp] at h₃
  rw [MonoidalLeftAction.whiskerLeft_actionHomLeft]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% h₃, middle_inv_natural_right_assoc, MonoidalRightAction.action_exchange_assoc]
  simp

/-- Tensor products of morphisms that carry families carry the tensor products. -/
theorem tensorHom (h : Intertwines f g e e') {f' : z ⟶ x''} {g' : w ⟶ y''}
    (h' : Intertwines f' g' d e'') :
    Intertwines (f ⊗ₘ f') (g ⊗ₘ g') (tensor e d) (tensor e' e'') := by
  rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def]
  exact (h.tensorRight d).comp (h'.tensorLeft e')

end Intertwines

/-- The associators carry one bracketing of a triple tensor product to the other. -/
theorem intertwines_associator {x₁ x₂ x₃ : C} {y₁ y₂ y₃ : D}
    (e₁ : ∀ m : M, x₁ ⊙ₗ m ≅ m ⊙ᵣ y₁) (e₂ : ∀ m : M, x₂ ⊙ₗ m ≅ m ⊙ᵣ y₂)
    (e₃ : ∀ m : M, x₃ ⊙ₗ m ≅ m ⊙ᵣ y₃) :
    Intertwines (α_ x₁ x₂ x₃).hom (α_ y₁ y₂ y₃).hom (tensor (tensor e₁ e₂) e₃)
      (tensor e₁ (tensor e₂ e₃)) := by
  intro m
  rw [tensor_hom, tensor_hom, tensor_hom, tensor_hom]
  simp only [MonoidalLeftAction.actionHomRight_comp, MonoidalRightAction.comp_actionHomLeft,
    Category.assoc]
  simp [middle_inv_pentagon_left_assoc, middle_inv_pentagon_right_assoc,
    middle_inv_natural_assoc, actionAssoc_inv_pentagon]

/-- The unitors carry the tensor product with the unit family to the family. -/
theorem intertwines_rightUnitor {x : C} {y : D} (e : ∀ m : M, x ⊙ₗ m ≅ m ⊙ᵣ y) :
    Intertwines (ρ_ x).hom (ρ_ y).hom
      (tensor e fun m => λₗ m ≪≫ (ρᵣ m).symm) e := by
  intro m
  rw [tensor_hom]
  have h : (x ⊴ₗ (ρᵣ m).inv) ≫ (middleAssocIso x m (𝟙_ D)).inv ≫ (ρᵣ (x ⊙ₗ m)).hom = 𝟙 _ := by
    rw [← BimoduleCategory.triangle_right x m]
    simp
  simp [reassoc_of% h]

/-- The unitors carry the tensor product of the unit family with a family to the family, when the
family is natural in the object acted on. -/
theorem intertwines_leftUnitor {x : C} {y : D} (e : ∀ m : M, x ⊙ₗ m ≅ m ⊙ᵣ y) :
    Intertwines (λ_ x).hom (λ_ y).hom
      (tensor (fun m => λₗ m ≪≫ (ρᵣ m).symm) e) e := by
  intro m
  rw [tensor_hom]
  have h : (middleAssocIso (𝟙_ C) m y).inv ≫ ((λₗ m).hom ⊵ᵣ y) = (λₗ (m ⊙ᵣ y)).hom := by
    rw [Iso.inv_comp_eq, BimoduleCategory.triangle_left]
  simp [reassoc_of% h]

section Center

variable {X X' : Center C} {Y Y' : Center D}

/-- The conditions of a centered structure at one pair of central objects. -/
structure IsCentered (X : Center C) (Y : Center D) (e : ∀ m : M, X.1 ⊙ₗ m ≅ m ⊙ᵣ Y.1) :
    Prop where
  /-- The family is natural in the object acted on. -/
  naturality {m m' : M} (g : m ⟶ m') : (X.1 ⊴ₗ g) ≫ (e m').hom = (e m).hom ≫ (g ⊵ᵣ Y.1)
  /-- The family is compatible with the left action through the half-braiding of `X`. -/
  left (c : C) (m : M) :
    (e (c ⊙ₗ m)).hom = (αₗ X.1 c m).inv ≫ ((X.2.β c).hom ⊵ₗ m) ≫ (αₗ c X.1 m).hom ≫
      (c ⊴ₗ (e m).hom) ≫ (middleAssocIso c m Y.1).inv
  /-- The family is compatible with the right action through the half-braiding of `Y`. -/
  right (m : M) (d : D) :
    (e (m ⊙ᵣ d)).hom = (middleAssocIso X.1 m d).inv ≫ ((e m).hom ⊵ᵣ d) ≫ (αᵣ m Y.1 d).inv ≫
      (m ⊴ᵣ (Y.2.β d).hom) ≫ (αᵣ m d Y.1).hom

variable {e : ∀ m : M, X.1 ⊙ₗ m ≅ m ⊙ᵣ Y.1}

/-- The braidings of the two centres exchange the factors of a tensor product, whatever the
second family, when the first satisfies the conditions. -/
theorem IsCentered.intertwines_braiding (h : IsCentered X Y e) {X' : Center C} {Y' : Center D}
    (e' : ∀ m : M, X'.1 ⊙ₗ m ≅ m ⊙ᵣ Y'.1) :
    Intertwines (X.2.β X'.1).hom (Y.2.β Y'.1).hom (tensor e e') (tensor e' e) := by
  intro m
  have h₁ := h.naturality (e' m).hom
  rw [h.left, h.right] at h₁
  rw [tensor_hom, tensor_hom]
  simp only [Category.assoc] at h₁ ⊢
  rw [← cancel_epi (αₗ X.1 X'.1 m).inv]
  simp only [Iso.inv_hom_id_assoc]
  rw [← reassoc_of% h₁]
  simp

/-- The conditions pass to the tensor product of two central pairs. -/
theorem IsCentered.tensor (h : IsCentered X Y e) {e' : ∀ m : M, X'.1 ⊙ₗ m ≅ m ⊙ᵣ Y'.1}
    (h' : IsCentered X' Y' e') : IsCentered (X ⊗ X') (Y ⊗ Y') (Crossing.tensor e e') where
  naturality {m m'} g := by
    change ((X.1 ⊗ X'.1) ⊴ₗ g) ≫ _ = _ ≫ (g ⊵ᵣ (Y.1 ⊗ Y'.1))
    rw [tensor_hom, tensor_hom]
    simp only [MonoidalLeftAction.tensor_actionHomRight, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← MonoidalLeftAction.actionHomRight_comp_assoc, h'.naturality,
      MonoidalLeftAction.actionHomRight_comp_assoc, middle_inv_natural_assoc,
      ← MonoidalRightAction.comp_actionHomLeft_assoc, h.naturality,
      MonoidalRightAction.comp_actionHomLeft_assoc]
    simp
  left c m := by
    change (Crossing.tensor e e' (c ⊙ₗ m)).hom = (αₗ (X.1 ⊗ X'.1) c m).inv ≫
      (((X ⊗ X').2.β c).hom ⊵ₗ m) ≫ (αₗ c (X.1 ⊗ X'.1) m).hom ≫
        (c ⊴ₗ (Crossing.tensor e e' m).hom) ≫ (middleAssocIso c m (Y.1 ⊗ Y'.1)).inv
    rw [tensor_hom, tensor_hom, h.left, h'.left]
    have he : X.1 ⊴ₗ c ⊴ₗ (e' m).hom ≫ (αₗ X.1 c (m ⊙ᵣ Y'.1)).inv ≫
          ((X.2.β c).hom ⊵ₗ (m ⊙ᵣ Y'.1)) =
        (αₗ X.1 c (X'.1 ⊙ₗ m)).inv ≫ ((X.2.β c).hom ⊵ₗ (X'.1 ⊙ₗ m)) ≫
          ((c ⊗ X.1) ⊴ₗ (e' m).hom) := by
      rw [← MonoidalLeftAction.action_exchange]
      simp
    simp [Center.tensor_β, middle_inv_pentagon_left_assoc,
      middle_inv_natural_assoc, middle_inv_pentagon_right,
      ← middle_inv_natural_left_assoc, reassoc_of% he]
    have hp : (αₗ X.1 X'.1 (c ⊙ₗ m)).hom ≫ (X.1 ⊴ₗ (αₗ X'.1 c m).inv) =
        (αₗ (X.1 ⊗ X'.1) c m).inv ≫ ((α_ X.1 X'.1 c).hom ⊵ₗ m) ≫
          (αₗ X.1 (X'.1 ⊗ c) m).hom := by
      rw [← cancel_mono (X.1 ⊴ₗ (αₗ X'.1 c m).hom),
        ← cancel_epi (αₗ (X.1 ⊗ X'.1) c m).hom]
      simp
    have hq : (X.1 ⊴ₗ (αₗ c X'.1 m).hom) ≫ (αₗ X.1 c (X'.1 ⊙ₗ m)).inv ≫
          (αₗ (X.1 ⊗ c) X'.1 m).inv =
        (αₗ X.1 (c ⊗ X'.1) m).inv ≫ ((α_ X.1 c X'.1).inv ⊵ₗ m) := by
      rw [← cancel_epi (αₗ X.1 (c ⊗ X'.1) m).hom,
        ← cancel_epi ((α_ X.1 c X'.1).hom ⊵ₗ m)]
      simp
    rw [reassoc_of% hp, reassoc_of% hq]
  right m d := by
    change (Crossing.tensor e e' (m ⊙ᵣ d)).hom = (middleAssocIso (X.1 ⊗ X'.1) m d).inv ≫
      ((Crossing.tensor e e' m).hom ⊵ᵣ d) ≫ (αᵣ m (Y.1 ⊗ Y'.1) d).inv ≫
        (m ⊴ᵣ ((Y ⊗ Y').2.β d).hom) ≫ (αᵣ m d (Y.1 ⊗ Y'.1)).hom
    rw [tensor_hom, tensor_hom, h.right, h'.right]
    simp only [Center.tensor_β, MonoidalLeftAction.actionHomRight_comp,
      MonoidalRightAction.comp_actionHomLeft, Category.assoc]
    have hr : (X.1 ⊴ₗ (αᵣ m d Y'.1).hom) ≫ (middleAssocIso X.1 (m ⊙ᵣ d) Y'.1).inv ≫
          ((middleAssocIso X.1 m d).inv ⊵ᵣ Y'.1) =
        (middleAssocIso X.1 m (d ⊗ Y'.1)).inv ≫ (αᵣ (X.1 ⊙ₗ m) d Y'.1).hom := by
      rw [← cancel_mono (αᵣ (X.1 ⊙ₗ m) d Y'.1).inv, Category.assoc, Category.assoc,
        ← middle_inv_pentagon_right]
      simp
    have hx : ((X.1 ⊙ₗ m) ⊴ᵣ (Y'.2.β d).hom) ≫ (αᵣ (X.1 ⊙ₗ m) d Y'.1).hom ≫
          (((e m).hom ⊵ᵣ d) ⊵ᵣ Y'.1) =
        ((e m).hom ⊵ᵣ (Y'.1 ⊗ d)) ≫ ((m ⊙ᵣ Y.1) ⊴ᵣ (Y'.2.β d).hom) ≫
          (αᵣ (m ⊙ᵣ Y.1) d Y'.1).hom := by
      rw [← MonoidalRightAction.action_exchange_assoc]
      simp
    rw [reassoc_of% hr, middle_inv_natural_right_assoc, middle_inv_pentagon_right_assoc,
      middle_inv_natural_assoc, middle_inv_pentagon_left_assoc, reassoc_of% hx]
    have hp : (αᵣ m Y.1 Y'.1).inv ⊵ᵣ d ≫ (αᵣ m (Y.1 ⊗ Y'.1) d).inv ≫
          (m ⊴ᵣ (α_ Y.1 Y'.1 d).hom) =
        (αᵣ (m ⊙ᵣ Y.1) Y'.1 d).inv ≫ (αᵣ m Y.1 (Y'.1 ⊗ d)).inv :=
      actionAssoc_inv_pentagon m Y.1 Y'.1 d
    have hq : (αᵣ m Y.1 (d ⊗ Y'.1)).hom ≫ (αᵣ (m ⊙ᵣ Y.1) d Y'.1).hom ≫
          (αᵣ m Y.1 d).inv ⊵ᵣ Y'.1 =
        m ⊴ᵣ (α_ Y.1 d Y'.1).inv ≫ (αᵣ m (Y.1 ⊗ d) Y'.1).hom := by
      rw [← cancel_mono ((αᵣ m Y.1 d).hom ⊵ᵣ Y'.1)]
      simp [← MonoidalRightAction.actionHom_associator]
    have ho : (αᵣ m d Y.1).hom ⊵ᵣ Y'.1 ≫ (αᵣ (m ⊙ᵣ d) Y.1 Y'.1).inv =
        (αᵣ m (d ⊗ Y.1) Y'.1).inv ≫ (m ⊴ᵣ (α_ d Y.1 Y'.1).hom) ≫
          (αᵣ m d (Y.1 ⊗ Y'.1)).hom := by
      rw [← cancel_mono (αᵣ m d (Y.1 ⊗ Y'.1)).inv, ← cancel_epi ((αᵣ m d Y.1).inv ⊵ᵣ Y'.1)]
      simp [← actionAssoc_inv_pentagon]
    simp [← reassoc_of% hp, reassoc_of% hq, ho]

/-- The conditions pass along isomorphisms of the two central objects. -/
theorem IsCentered.of_intertwines (h : IsCentered X Y e)
    {e' : ∀ m : M, X'.1 ⊙ₗ m ≅ m ⊙ᵣ Y'.1} (f : X ≅ X') (g : Y ≅ Y')
    (hi : Intertwines f.hom.f g.hom.f e e') : IsCentered X' Y' e' := by
  have he : ∀ m : M, (e' m).hom = (f.inv.f ⊵ₗ m) ≫ (e m).hom ≫ (m ⊴ᵣ g.hom.f) := by
    intro m
    rw [← hi m, ← MonoidalLeftAction.comp_actionHomLeft_assoc, ← Center.comp_f, f.inv_hom_id,
      Center.id_f, MonoidalLeftAction.id_actionHomLeft, Category.id_comp]
  refine ⟨fun {m m'} k => ?_, fun c m => ?_, fun m d => ?_⟩
  · rw [he, he, MonoidalLeftAction.action_exchange_assoc, reassoc_of% (h.naturality k)]
    simp [MonoidalRightAction.action_exchange]
  · have hc := f.inv.comm c
    have hc' := congrArg (fun t => t ⊵ₗ m) hc
    simp only [MonoidalLeftAction.comp_actionHomLeft] at hc'
    rw [he, he, h.left]
    simp [middle_inv_natural_right]
    rw [reassoc_of% hc']
    simp
  · have hc := g.hom.comm d
    rw [he, he, h.right]
    simp [middle_inv_natural_left_assoc]
    have hn : (αᵣ m Y.1 d).inv ≫ (m ⊴ᵣ (g.hom.f ▷ d)) =
        ((m ⊴ᵣ g.hom.f) ⊵ᵣ d) ≫ (αᵣ m Y'.1 d).inv := by
      simp
    have hk : m ⊴ᵣ (Y.2.β d).hom ≫ m ⊴ᵣ d ◁ g.hom.f =
        m ⊴ᵣ (g.hom.f ▷ d) ≫ m ⊴ᵣ (Y'.2.β d).hom := by
      rw [← MonoidalRightAction.actionHomRight_comp, ← MonoidalRightAction.actionHomRight_comp,
        hc]
    rw [reassoc_of% hk, reassoc_of% hn]

/-- The exchanges of the two middle factors of fourfold tensor products in the two centres
carry families along, when the second family satisfies the conditions. -/
theorem intertwines_tensorμ {X₁ X₂ X₃ X₄ : Center C} {Y₁ Y₂ Y₃ Y₄ : Center D}
    (e₁ : ∀ m : M, X₁.1 ⊙ₗ m ≅ m ⊙ᵣ Y₁.1) {e₂ : ∀ m : M, X₂.1 ⊙ₗ m ≅ m ⊙ᵣ Y₂.1}
    (h₂ : IsCentered X₂ Y₂ e₂) (e₃ : ∀ m : M, X₃.1 ⊙ₗ m ≅ m ⊙ᵣ Y₃.1)
    (e₄ : ∀ m : M, X₄.1 ⊙ₗ m ≅ m ⊙ᵣ Y₄.1) :
    Intertwines (tensorμ X₁ X₂ X₃ X₄).f (tensorμ Y₁ Y₂ Y₃ Y₄).f
      (Crossing.tensor (Crossing.tensor e₁ e₂) (Crossing.tensor e₃ e₄))
      (Crossing.tensor (Crossing.tensor e₁ e₃) (Crossing.tensor e₂ e₄)) := by
  have a := fun {x₁ x₂ x₃ : C} {y₁ y₂ y₃ : D} (d₁ : ∀ m : M, x₁ ⊙ₗ m ≅ m ⊙ᵣ y₁)
    (d₂ : ∀ m : M, x₂ ⊙ₗ m ≅ m ⊙ᵣ y₂) (d₃ : ∀ m : M, x₃ ⊙ₗ m ≅ m ⊙ᵣ y₃) =>
      (intertwines_associator d₁ d₂ d₃).of_inverse (α_ x₁ x₂ x₃).inv_hom_id
        (α_ y₁ y₂ y₃).hom_inv_id
  have h := (intertwines_associator e₁ e₂ _).comp
    (((a e₂ e₃ e₄).tensorLeft e₁).comp
      ((((h₂.intertwines_braiding e₃).tensorRight e₄).tensorLeft e₁).comp
        (((intertwines_associator e₃ e₂ e₄).tensorLeft e₁).comp (a e₁ e₃ _))))
  simp only [tensorμ, Center.comp_f, Center.whiskerLeft_f, Center.whiskerRight_f,
    Center.associator_hom_f, Center.associator_inv_f]
  exact h

end Center

end BraidedDualizability.Crossing
