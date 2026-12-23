/-
Actions of a monoidal category on ind-objects given by filtered diagrams.
-/
import Canon.Lemmas.CategoryTheory.IndDiagram.Monoidal
import Mathlib.CategoryTheory.Monoidal.Action.Basic

/-!
# Actions on filtered diagrams

An action of a monoidal category on a category extends to the filtered diagrams in both, index by
index.

* `CategoryTheory.IndDiagram.leftAction`, `CategoryTheory.IndDiagram.rightAction`.
-/

universe v u u₁

namespace CategoryTheory.IndDiagram

open MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {M : Type u₁} [Category.{v} M]

section Left

variable [MonoidalLeftAction C M]

theorem leftAssoc_naturality {a a' b b' : C} {m m' : M} (f : a ⟶ a') (g : b ⟶ b') (h : m ⟶ m') :
    ((f ▷ b ≫ a' ◁ g) ⊵ₗ m ≫ (a' ⊗ b') ⊴ₗ h) ≫ (αₗ a' b' m').hom =
      (αₗ a b m).hom ≫ f ⊵ₗ (b ⊙ₗ m) ≫ a' ⊴ₗ (g ⊵ₗ m ≫ b' ⊴ₗ h) := by
  rw [← tensorHom_def, ← MonoidalLeftAction.actionHom_def, ← MonoidalLeftAction.actionHom_def,
    ← MonoidalLeftAction.actionHom_def, MonoidalLeftAction.actionAssocIso_hom_naturality]

theorem leftAssoc_inv_naturality {a a' b b' : C} {m m' : M} (f : a ⟶ a') (g : b ⟶ b')
    (h : m ⟶ m') : (f ⊵ₗ (b ⊙ₗ m) ≫ a' ⊴ₗ (g ⊵ₗ m ≫ b' ⊴ₗ h)) ≫ (αₗ a' b' m').inv =
      (αₗ a b m).inv ≫ (f ▷ b ≫ a' ◁ g) ⊵ₗ m ≫ (a' ⊗ b') ⊴ₗ h := by
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, leftAssoc_naturality]

theorem leftUnit_naturality {m m' : M} (h : m ⟶ m') :
    ((𝟙 (𝟙_ C)) ⊵ₗ m ≫ (𝟙_ C) ⊴ₗ h) ≫ (λₗ[C] m').hom = (λₗ[C] m).hom ≫ h := by
  rw [MonoidalLeftAction.id_actionHomLeft, Category.id_comp,
    MonoidalLeftAction.actionUnitIso_hom_naturality]

theorem leftUnit_inv_naturality {m m' : M} (h : m ⟶ m') :
    h ≫ (λₗ[C] m').inv = (λₗ[C] m).inv ≫ (𝟙 (𝟙_ C)) ⊵ₗ m ≫ (𝟙_ C) ⊴ₗ h := by
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, leftUnit_naturality]

/-- The left action on diagrams, index by index. -/
@[instance_reducible]
def leftActionStruct : MonoidalLeftActionStruct (IndDiagram C) (IndDiagram M) where
  actionObj := mapObj₂ (MonoidalLeftAction.curriedAction C M)
  actionHomLeft s Y := mapHomLeft (MonoidalLeftAction.curriedAction C M) s Y
  actionHomRight X _ _ t := mapHomRight (MonoidalLeftAction.curriedAction C M) X t
  actionAssocIso X Y Z :=
    { hom := level (fun i => (i.1.1, (i.1.2, i.2)))
        (fun i => (αₗ (X.F.obj i.1.1) (Y.F.obj i.1.2) (Z.F.obj i.2)).hom)
        fun u => ⟨(u.1.1, (u.1.2, u.2)), leftAssoc_naturality _ _ _⟩
      inv := level (fun i => ((i.1, i.2.1), i.2.2))
        (fun i => (αₗ (X.F.obj i.1) (Y.F.obj i.2.1) (Z.F.obj i.2.2)).inv)
        fun u => ⟨((u.1, u.2.1), u.2.2), leftAssoc_inv_naturality _ _ _⟩
      hom_inv_id := hom_ext fun _ => congrArg Point.mk (Iso.hom_inv_id _)
      inv_hom_id := hom_ext fun _ => congrArg Point.mk (Iso.inv_hom_id _) }
  actionUnitIso X :=
    { hom := level (fun i => i.2) (fun i => (λₗ[C] (X.F.obj i.2)).hom)
        fun u => ⟨u.2, leftUnit_naturality _⟩
      inv := level (fun i => (⟨⟨⟩⟩, i)) (fun i => (λₗ[C] (X.F.obj i)).inv)
        fun u => ⟨(𝟙 _, u), leftUnit_inv_naturality _⟩
      hom_inv_id := hom_ext fun _ => congrArg Point.mk (Iso.hom_inv_id _)
      inv_hom_id := hom_ext fun _ => congrArg Point.mk (Iso.inv_hom_id _) }

attribute [local instance] leftActionStruct

theorem rep_leftActionHomRight (X : IndDiagram C) (i : X.J) {Y Y' : IndDiagram M} {t : Y ⟶ Y'}
    {k : Y.J} {l : Y'.J} {g : Y.F.obj k ⟶ Y'.F.obj l} (hg : Rep t g) :
    Rep (X := X ⊙ₗ Y) (Y := X ⊙ₗ Y') (j := (i, k)) (k := (i, l)) (X ⊴ₗ t) (X.F.obj i ⊴ₗ g) :=
  rep_mapHomRight (MonoidalLeftAction.curriedAction C M) X i hg

theorem rep_leftActionHomLeft {X X' : IndDiagram C} {s : X ⟶ X'} {i : X.J} {l : X'.J}
    {f : X.F.obj i ⟶ X'.F.obj l} (hf : Rep s f) (Y : IndDiagram M) (k : Y.J) :
    Rep (X := X ⊙ₗ Y) (Y := X' ⊙ₗ Y) (j := (i, k)) (k := (l, k)) (s ⊵ₗ Y) (f ⊵ₗ Y.F.obj k) :=
  rep_mapHomLeft (MonoidalLeftAction.curriedAction C M) hf Y k

theorem rep_leftActionHom {X X' : IndDiagram C} {Y Y' : IndDiagram M} {s : X ⟶ X'} {t : Y ⟶ Y'}
    {i : X.J} {i' : X'.J} {f : X.F.obj i ⟶ X'.F.obj i'} (hf : Rep s f) {k : Y.J} {k' : Y'.J}
    {g : Y.F.obj k ⟶ Y'.F.obj k'} (hg : Rep t g) :
    Rep (X := X ⊙ₗ Y) (Y := X' ⊙ₗ Y') (j := (i, k)) (k := (i', k')) (s ⊙ₗₘ t) (f ⊙ₗₘ g) :=
  ((rep_leftActionHomLeft hf Y k).comp (rep_leftActionHomRight X' i' hg)).trans
    (congrArg Point.mk (MonoidalLeftAction.actionHom_def f g).symm)

theorem rep_leftActionAssoc (X Y : IndDiagram C) (Z : IndDiagram M) (i : X.J) (j : Y.J) (k : Z.J) :
    Rep (X := (X ⊗ Y) ⊙ₗ Z) (Y := X ⊙ₗ Y ⊙ₗ Z) (j := ((i, j), k)) (k := (i, (j, k)))
      (αₗ X Y Z).hom (αₗ (X.F.obj i) (Y.F.obj j) (Z.F.obj k)).hom :=
  rfl

theorem rep_leftActionAssoc_inv (X Y : IndDiagram C) (Z : IndDiagram M) (i : X.J) (j : Y.J)
    (k : Z.J) : Rep (X := X ⊙ₗ Y ⊙ₗ Z) (Y := (X ⊗ Y) ⊙ₗ Z) (j := (i, (j, k))) (k := ((i, j), k))
      (αₗ X Y Z).inv (αₗ (X.F.obj i) (Y.F.obj j) (Z.F.obj k)).inv :=
  rfl

theorem rep_leftActionUnit (X : IndDiagram M) (i : X.J) :
    Rep (X := 𝟙_ (IndDiagram C) ⊙ₗ X) (j := (⟨⟨⟩⟩, i)) (λₗ[IndDiagram C] X).hom
      (λₗ[C] (X.F.obj i)).hom :=
  rfl

/-- The left action on diagrams is coherent because it is so at each index. -/
@[instance_reducible]
def leftAction : MonoidalLeftAction (IndDiagram C) (IndDiagram M) where
  toMonoidalLeftActionStruct := leftActionStruct
  actionHom_def _ _ := rfl
  actionHomRight_id X Y := ((map₂ (MonoidalLeftAction.curriedAction C M)).obj X).map_id Y
  id_actionHomLeft X Y :=
    NatTrans.congr_app ((map₂ (MonoidalLeftAction.curriedAction C M)).map_id X) Y
  actionHom_comp s t s' t' := hom_ext fun i => by
    obtain ⟨_, f, hf⟩ := exists_rep s i.1
    obtain ⟨_, g, hg⟩ := exists_rep t _
    obtain ⟨_, f', hf'⟩ := exists_rep s' i.2
    obtain ⟨_, g', hg'⟩ := exists_rep t' _
    exact (rep_leftActionHom (hf.comp hg) (hf'.comp hg')).eq
      ((rep_leftActionHom hf hf').comp (rep_leftActionHom hg hg'))
      (MonoidalLeftAction.actionHom_comp _ _ _ _)
  actionAssocIso_hom_naturality s t r := hom_ext fun i => by
    obtain ⟨_, f, hf⟩ := exists_rep s i.1.1
    obtain ⟨_, g, hg⟩ := exists_rep t i.1.2
    obtain ⟨_, h, hh⟩ := exists_rep r i.2
    exact ((rep_leftActionHom (rep_tensorHom hf hg) hh).comp (rep_leftActionAssoc _ _ _ _ _ _)).eq
      ((rep_leftActionAssoc _ _ _ _ _ _).comp (rep_leftActionHom hf (rep_leftActionHom hg hh)))
      (MonoidalLeftAction.actionAssocIso_hom_naturality _ _ _)
  actionUnitIso_hom_naturality s := hom_ext fun i => by
    obtain ⟨_, f, hf⟩ := exists_rep s i.2
    exact ((rep_leftActionUnit _ _).comp hf).eq
      ((rep_leftActionHomRight _ i.1 hf).comp (rep_leftActionUnit _ _))
      (MonoidalLeftAction.actionUnitIso_hom_naturality _)
  whiskerLeft_actionHomLeft X {Y' Y} s Z := hom_ext fun i => by
    obtain ⟨j, f, hf⟩ := exists_rep s i.1.2
    have h := rep_leftActionHomLeft (rep_whiskerLeft X i.1.1 (t := s) hf) Z i.2
    exact h.eq ((rep_leftActionAssoc X Y' Z i.1.1 i.1.2 i.2).comp ((rep_leftActionHomRight X i.1.1
      (rep_leftActionHomLeft hf Z i.2)).comp (rep_leftActionAssoc_inv X Y Z i.1.1 j i.2)))
      (MonoidalLeftAction.whiskerLeft_actionHomLeft _ _ _)
  whiskerRight_actionHomLeft {X' X} Y s Z := hom_ext fun i => by
    obtain ⟨j, f, hf⟩ := exists_rep s i.1.1
    have h := rep_leftActionHomLeft (rep_whiskerRight hf Y i.1.2) Z i.2
    exact h.eq ((rep_leftActionAssoc X' Y Z i.1.1 i.1.2 i.2).comp
      ((rep_leftActionHomLeft hf (Y ⊙ₗ Z) (i.1.2, i.2)).comp
        (rep_leftActionAssoc_inv X Y Z j i.1.2 i.2)))
      (MonoidalLeftAction.whiskerRight_actionHomLeft _ _ _)
  associator_actionHom _ _ _ _ := hom_ext fun _ =>
    congrArg Point.mk (MonoidalLeftAction.associator_actionHom _ _ _ _)
  leftUnitor_actionHom _ _ := hom_ext fun _ =>
    congrArg Point.mk (MonoidalLeftAction.leftUnitor_actionHom _ _)
  rightUnitor_actionHom _ _ := hom_ext fun _ =>
    congrArg Point.mk (MonoidalLeftAction.rightUnitor_actionHom _ _)

end Left

section Right

variable [MonoidalRightAction C M]

theorem rightAssoc_naturality {m m' : M} {a a' b b' : C} (h : m ⟶ m') (f : a ⟶ a') (g : b ⟶ b') :
    (h ⊵ᵣ (a ⊗ b) ≫ m' ⊴ᵣ (f ▷ b ≫ a' ◁ g)) ≫ (αᵣ m' a' b').hom =
      (αᵣ m a b).hom ≫ (h ⊵ᵣ a ≫ m' ⊴ᵣ f) ⊵ᵣ b ≫ (m' ⊙ᵣ a') ⊴ᵣ g := by
  rw [← tensorHom_def, ← MonoidalRightAction.actionHom_def, ← MonoidalRightAction.actionHom_def,
    ← MonoidalRightAction.actionHom_def, MonoidalRightAction.actionAssocIso_hom_naturality]

theorem rightAssoc_inv_naturality {m m' : M} {a a' b b' : C} (h : m ⟶ m') (f : a ⟶ a')
    (g : b ⟶ b') : ((h ⊵ᵣ a ≫ m' ⊴ᵣ f) ⊵ᵣ b ≫ (m' ⊙ᵣ a') ⊴ᵣ g) ≫ (αᵣ m' a' b').inv =
      (αᵣ m a b).inv ≫ h ⊵ᵣ (a ⊗ b) ≫ m' ⊴ᵣ (f ▷ b ≫ a' ◁ g) := by
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, rightAssoc_naturality]

theorem rightUnit_naturality {m m' : M} (h : m ⟶ m') :
    (h ⊵ᵣ (𝟙_ C) ≫ m' ⊴ᵣ (𝟙 (𝟙_ C))) ≫ (ρᵣ[C] m').hom = (ρᵣ[C] m).hom ≫ h := by
  rw [MonoidalRightAction.actionHomRight_id, Category.comp_id,
    MonoidalRightAction.actionUnitIso_hom_naturality]

theorem rightUnit_inv_naturality {m m' : M} (h : m ⟶ m') :
    h ≫ (ρᵣ[C] m').inv = (ρᵣ[C] m).inv ≫ h ⊵ᵣ (𝟙_ C) ≫ m' ⊴ᵣ (𝟙 (𝟙_ C)) := by
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, rightUnit_naturality]

/-- The right action on diagrams, index by index. -/
@[instance_reducible]
def rightActionStruct : MonoidalRightActionStruct (IndDiagram C) (IndDiagram M) where
  actionObj Y X := mapObj₂ (MonoidalRightAction.curriedAction C M).flip Y X
  actionHomRight Y _ _ s := mapHomRight (MonoidalRightAction.curriedAction C M).flip Y s
  actionHomLeft t X := mapHomLeft (MonoidalRightAction.curriedAction C M).flip t X
  actionAssocIso Z X Y :=
    { hom := level (fun i => ((i.1, i.2.1), i.2.2))
        (fun i => (αᵣ (Z.F.obj i.1) (X.F.obj i.2.1) (Y.F.obj i.2.2)).hom)
        fun u => ⟨((u.1, u.2.1), u.2.2), rightAssoc_naturality _ _ _⟩
      inv := level (fun i => (i.1.1, (i.1.2, i.2)))
        (fun i => (αᵣ (Z.F.obj i.1.1) (X.F.obj i.1.2) (Y.F.obj i.2)).inv)
        fun u => ⟨(u.1.1, (u.1.2, u.2)), rightAssoc_inv_naturality _ _ _⟩
      hom_inv_id := hom_ext fun _ => congrArg Point.mk (Iso.hom_inv_id _)
      inv_hom_id := hom_ext fun _ => congrArg Point.mk (Iso.inv_hom_id _) }
  actionUnitIso X :=
    { hom := level (fun i => i.1) (fun i => (ρᵣ[C] (X.F.obj i.1)).hom)
        fun u => ⟨u.1, rightUnit_naturality _⟩
      inv := level (fun i => (i, ⟨⟨⟩⟩)) (fun i => (ρᵣ[C] (X.F.obj i)).inv)
        fun u => ⟨(u, 𝟙 _), rightUnit_inv_naturality _⟩
      hom_inv_id := hom_ext fun _ => congrArg Point.mk (Iso.hom_inv_id _)
      inv_hom_id := hom_ext fun _ => congrArg Point.mk (Iso.inv_hom_id _) }

attribute [local instance] rightActionStruct

theorem rep_rightActionHomRight (Y : IndDiagram M) (j : Y.J) {X X' : IndDiagram C} {s : X ⟶ X'}
    {i : X.J} {l : X'.J} {f : X.F.obj i ⟶ X'.F.obj l} (hf : Rep s f) :
    Rep (X := Y ⊙ᵣ X) (Y := Y ⊙ᵣ X') (j := (j, i)) (k := (j, l)) (Y ⊴ᵣ s) (Y.F.obj j ⊴ᵣ f) :=
  rep_mapHomRight (MonoidalRightAction.curriedAction C M).flip Y j hf

theorem rep_rightActionHomLeft {Y Y' : IndDiagram M} {t : Y ⟶ Y'} {j : Y.J} {l : Y'.J}
    {g : Y.F.obj j ⟶ Y'.F.obj l} (hg : Rep t g) (X : IndDiagram C) (i : X.J) :
    Rep (X := Y ⊙ᵣ X) (Y := Y' ⊙ᵣ X) (j := (j, i)) (k := (l, i)) (t ⊵ᵣ X) (g ⊵ᵣ X.F.obj i) :=
  rep_mapHomLeft (MonoidalRightAction.curriedAction C M).flip hg X i

theorem rep_rightActionHom {Y Y' : IndDiagram M} {X X' : IndDiagram C} {t : Y ⟶ Y'} {s : X ⟶ X'}
    {j : Y.J} {j' : Y'.J} {g : Y.F.obj j ⟶ Y'.F.obj j'} (hg : Rep t g) {i : X.J} {i' : X'.J}
    {f : X.F.obj i ⟶ X'.F.obj i'} (hf : Rep s f) :
    Rep (X := Y ⊙ᵣ X) (Y := Y' ⊙ᵣ X') (j := (j, i)) (k := (j', i')) (t ⊙ᵣₘ s) (g ⊙ᵣₘ f) :=
  ((rep_rightActionHomLeft hg X i).comp (rep_rightActionHomRight Y' j' hf)).trans
    (congrArg Point.mk (MonoidalRightAction.actionHom_def g f).symm)

theorem rep_rightActionAssoc (Z : IndDiagram M) (X Y : IndDiagram C) (k : Z.J) (i : X.J) (j : Y.J) :
    Rep (X := Z ⊙ᵣ (X ⊗ Y)) (Y := (Z ⊙ᵣ X) ⊙ᵣ Y) (j := (k, (i, j))) (k := ((k, i), j))
      (αᵣ Z X Y).hom (αᵣ (Z.F.obj k) (X.F.obj i) (Y.F.obj j)).hom :=
  rfl

theorem rep_rightActionAssoc_inv (Z : IndDiagram M) (X Y : IndDiagram C) (k : Z.J) (i : X.J)
    (j : Y.J) : Rep (X := (Z ⊙ᵣ X) ⊙ᵣ Y) (Y := Z ⊙ᵣ (X ⊗ Y)) (j := ((k, i), j)) (k := (k, (i, j)))
      (αᵣ Z X Y).inv (αᵣ (Z.F.obj k) (X.F.obj i) (Y.F.obj j)).inv :=
  rfl

theorem rep_rightActionUnit (X : IndDiagram M) (i : X.J) :
    Rep (X := X ⊙ᵣ 𝟙_ (IndDiagram C)) (j := (i, ⟨⟨⟩⟩)) (ρᵣ[IndDiagram C] X).hom
      (ρᵣ[C] (X.F.obj i)).hom :=
  rfl

/-- The right action on diagrams is coherent because it is so at each index. -/
@[instance_reducible]
def rightAction : MonoidalRightAction (IndDiagram C) (IndDiagram M) where
  toMonoidalRightActionStruct := rightActionStruct
  actionHom_def _ _ := rfl
  actionHomRight_id X Y :=
    ((map₂ (MonoidalRightAction.curriedAction C M).flip).obj Y).map_id X
  id_actionHomLeft X Y :=
    NatTrans.congr_app ((map₂ (MonoidalRightAction.curriedAction C M).flip).map_id Y) X
  actionHom_comp t t' s s' := hom_ext fun i => by
    obtain ⟨_, g, hg⟩ := exists_rep t i.1
    obtain ⟨_, g', hg'⟩ := exists_rep t' _
    obtain ⟨_, f, hf⟩ := exists_rep s i.2
    obtain ⟨_, f', hf'⟩ := exists_rep s' _
    exact (rep_rightActionHom (hg.comp hg') (hf.comp hf')).eq
      ((rep_rightActionHom hg hf).comp (rep_rightActionHom hg' hf'))
      (MonoidalRightAction.actionHom_comp _ _ _ _)
  actionAssocIso_hom_naturality r s t := hom_ext fun i => by
    obtain ⟨_, h, hh⟩ := exists_rep r i.1
    obtain ⟨_, f, hf⟩ := exists_rep s i.2.1
    obtain ⟨_, g, hg⟩ := exists_rep t i.2.2
    exact ((rep_rightActionHom hh (rep_tensorHom hf hg)).comp
      (rep_rightActionAssoc _ _ _ _ _ _)).eq ((rep_rightActionAssoc _ _ _ _ _ _).comp
        (rep_rightActionHom (rep_rightActionHom hh hf) hg))
      (MonoidalRightAction.actionAssocIso_hom_naturality _ _ _)
  actionUnitIso_hom_naturality s := hom_ext fun i => by
    obtain ⟨_, f, hf⟩ := exists_rep s i.1
    exact ((rep_rightActionUnit _ _).comp hf).eq
      ((rep_rightActionHomLeft hf _ i.2).comp (rep_rightActionUnit _ _))
      (MonoidalRightAction.actionUnitIso_hom_naturality _)
  actionHomRight_whiskerRight {Y' Y} s X Z := hom_ext fun i => by
    obtain ⟨j, f, hf⟩ := exists_rep s i.2.1
    have h := rep_rightActionHomRight Z i.1 (rep_whiskerRight (s := s) hf X i.2.2)
    have h' := rep_rightActionHomLeft (rep_rightActionHomRight Z i.1 (s := s) hf) X i.2.2
    exact h.eq ((rep_rightActionAssoc Z Y' X i.1 i.2.1 i.2.2).comp (h'.comp
      (rep_rightActionAssoc_inv Z Y X i.1 j i.2.2)))
      (MonoidalRightAction.actionHomRight_whiskerRight _ _ _)
  whiskerRight_actionHomLeft X {Y' Y} s Z := hom_ext fun i => by
    obtain ⟨j, f, hf⟩ := exists_rep s i.2.2
    have h := rep_rightActionHomRight Z i.1 (rep_whiskerLeft X i.2.1 (t := s) hf)
    exact h.eq ((rep_rightActionAssoc Z X Y' i.1 i.2.1 i.2.2).comp ((rep_rightActionHomRight
      (Z ⊙ᵣ X) (i.1, i.2.1) hf).comp (rep_rightActionAssoc_inv Z X Y i.1 i.2.1 j)))
      (MonoidalRightAction.whiskerRight_actionHomLeft _ _ _)
  actionHom_associator _ _ _ _ := hom_ext fun _ =>
    congrArg Point.mk (MonoidalRightAction.actionHom_associator _ _ _ _)
  actionHom_leftUnitor _ _ := hom_ext fun _ =>
    congrArg Point.mk (MonoidalRightAction.actionHom_leftUnitor _ _)
  actionHom_rightUnitor _ _ := hom_ext fun _ =>
    congrArg Point.mk (MonoidalRightAction.actionHom_rightUnitor _ _)

end Right

end CategoryTheory.IndDiagram
