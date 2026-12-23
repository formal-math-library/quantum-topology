/-
Bimodule categories of ind-objects given by filtered diagrams.
-/
import Canon.Lemmas.CategoryTheory.IndDiagram.Action
import Canon.TensorCat.Bimodule

/-!
# Bimodule categories of filtered diagrams

* `CategoryTheory.IndDiagram.bimoduleCategory`: the filtered diagrams in a bimodule category are a
  bimodule category over the filtered diagrams in the two monoidal categories.
-/

universe v u

namespace CategoryTheory.IndDiagram

open MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

variable {A : Type u} [Category.{v} A] [MonoidalCategory A]
variable {B : Type u} [Category.{v} B] [MonoidalCategory B]
variable {M : Type u} [Category.{v} M] [MonoidalLeftAction A M] [MonoidalRightAction B M]
variable [BimoduleCategory A B M]

theorem middleAssoc_naturality {a a' : A} {m m' : M} {b b' : B} (f : a ⟶ a') (g : m ⟶ m')
    (h : b ⟶ b') : ((f ⊵ₗ m ≫ a' ⊴ₗ g) ⊵ᵣ b ≫ (a' ⊙ₗ m') ⊴ᵣ h) ≫
        (BimoduleCategory.middleAssocIso a' m' b').hom =
      (BimoduleCategory.middleAssocIso a m b).hom ≫ f ⊵ₗ (m ⊙ᵣ b) ≫ a' ⊴ₗ (g ⊵ᵣ b ≫ m' ⊴ᵣ h) := by
  rw [← MonoidalLeftAction.actionHom_def, ← MonoidalRightAction.actionHom_def,
    ← MonoidalRightAction.actionHom_def, ← MonoidalLeftAction.actionHom_def,
    BimoduleCategory.middleAssocIso_hom_naturality]

theorem middleAssoc_inv_naturality {a a' : A} {m m' : M} {b b' : B} (f : a ⟶ a') (g : m ⟶ m')
    (h : b ⟶ b') : (f ⊵ₗ (m ⊙ᵣ b) ≫ a' ⊴ₗ (g ⊵ᵣ b ≫ m' ⊴ᵣ h)) ≫
        (BimoduleCategory.middleAssocIso a' m' b').inv =
      (BimoduleCategory.middleAssocIso a m b).inv ≫
        (f ⊵ₗ m ≫ a' ⊴ₗ g) ⊵ᵣ b ≫ (a' ⊙ₗ m') ⊴ᵣ h := by
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, middleAssoc_naturality]

attribute [local instance] leftAction rightAction

/-- The middle associator of diagrams, index by index. -/
def middleAssoc (X : IndDiagram A) (Z : IndDiagram M) (Y : IndDiagram B) :
    (X ⊙ₗ Z) ⊙ᵣ Y ≅ X ⊙ₗ (Z ⊙ᵣ Y) where
  hom := level (fun i => (i.1.1, (i.1.2, i.2)))
    (fun i => (BimoduleCategory.middleAssocIso (X.F.obj i.1.1) (Z.F.obj i.1.2) (Y.F.obj i.2)).hom)
    fun u => ⟨(u.1.1, (u.1.2, u.2)), middleAssoc_naturality _ _ _⟩
  inv := level (fun i => ((i.1, i.2.1), i.2.2))
    (fun i => (BimoduleCategory.middleAssocIso (X.F.obj i.1) (Z.F.obj i.2.1) (Y.F.obj i.2.2)).inv)
    fun u => ⟨((u.1, u.2.1), u.2.2), middleAssoc_inv_naturality _ _ _⟩
  hom_inv_id := hom_ext fun _ => congrArg Point.mk (Iso.hom_inv_id _)
  inv_hom_id := hom_ext fun _ => congrArg Point.mk (Iso.inv_hom_id _)

theorem rep_middleAssoc (X : IndDiagram A) (Z : IndDiagram M) (Y : IndDiagram B) (i : X.J)
    (k : Z.J) (j : Y.J) :
    Rep (X := (X ⊙ₗ Z) ⊙ᵣ Y) (Y := X ⊙ₗ (Z ⊙ᵣ Y)) (j := ((i, k), j)) (k := (i, (k, j)))
      (middleAssoc X Z Y).hom
      (BimoduleCategory.middleAssocIso (X.F.obj i) (Z.F.obj k) (Y.F.obj j)).hom :=
  rfl

/-- The filtered diagrams in a bimodule category form a bimodule category. -/
@[instance_reducible]
def bimoduleCategory : BimoduleCategory (IndDiagram A) (IndDiagram B) (IndDiagram M) where
  middleAssocIso := middleAssoc
  middleAssocIso_hom_naturality s t r := hom_ext fun i => by
    obtain ⟨_, f, hf⟩ := exists_rep s i.1.1
    obtain ⟨_, g, hg⟩ := exists_rep t i.1.2
    obtain ⟨_, h, hh⟩ := exists_rep r i.2
    exact ((rep_rightActionHom (rep_leftActionHom hf hg) hh).comp (rep_middleAssoc _ _ _ _ _ _)).eq
      ((rep_middleAssoc _ _ _ _ _ _).comp (rep_leftActionHom hf (rep_rightActionHom hg hh)))
      (BimoduleCategory.middleAssocIso_hom_naturality _ _ _)
  pentagon_left _ _ _ _ := hom_ext fun _ =>
    congrArg Point.mk (BimoduleCategory.pentagon_left _ _ _ _)
  pentagon_right _ _ _ _ := hom_ext fun _ =>
    congrArg Point.mk (BimoduleCategory.pentagon_right _ _ _ _)
  triangle_left _ _ := hom_ext fun _ => congrArg Point.mk (BimoduleCategory.triangle_left _ _)
  triangle_right _ _ := hom_ext fun _ => congrArg Point.mk (BimoduleCategory.triangle_right _ _)

end CategoryTheory.IndDiagram
