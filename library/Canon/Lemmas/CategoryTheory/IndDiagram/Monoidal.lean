/-
The tensor product of ind-objects given by filtered diagrams.
-/
import Canon.Lemmas.CategoryTheory.IndDiagram.Functor
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The tensor product of filtered diagrams

The tensor product and the braiding of a category extend to the filtered diagrams in it, index by
index.

* `CategoryTheory.IndDiagram.monoidalCategory`, `CategoryTheory.IndDiagram.braidedCategory`.
-/

universe v u

namespace CategoryTheory.IndDiagram

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The tensor product of diagrams, index by index. -/
instance : MonoidalCategoryStruct (IndDiagram C) where
  tensorObj := mapObj₂ (curriedTensor C)
  whiskerLeft X _ _ t := mapHomRight (curriedTensor C) X t
  whiskerRight s Y := mapHomLeft (curriedTensor C) s Y
  tensorUnit := ofObj (𝟙_ C)
  associator X Y Z :=
    { hom := level (fun i => (i.1.1, (i.1.2, i.2)))
        (fun i => (α_ (X.F.obj i.1.1) (Y.F.obj i.1.2) (Z.F.obj i.2)).hom)
        fun u => ⟨(u.1.1, (u.1.2, u.2)), by simp⟩
      inv := level (fun i => ((i.1, i.2.1), i.2.2))
        (fun i => (α_ (X.F.obj i.1) (Y.F.obj i.2.1) (Z.F.obj i.2.2)).inv)
        fun u => ⟨((u.1, u.2.1), u.2.2), by simp⟩
      hom_inv_id := hom_ext fun i => congrArg Point.mk (Iso.hom_inv_id _)
      inv_hom_id := hom_ext fun i => congrArg Point.mk (Iso.inv_hom_id _) }
  leftUnitor X :=
    { hom := level (fun i => i.2) (fun i => (λ_ (X.F.obj i.2)).hom) fun u => ⟨u.2, by simp⟩
      inv := level (fun i => (⟨⟨⟩⟩, i)) (fun i => (λ_ (X.F.obj i)).inv)
        fun u => ⟨(𝟙 _, u), by simp⟩
      hom_inv_id := hom_ext fun i => congrArg Point.mk (Iso.hom_inv_id _)
      inv_hom_id := hom_ext fun i => congrArg Point.mk (Iso.inv_hom_id _) }
  rightUnitor X :=
    { hom := level (fun i => i.1) (fun i => (ρ_ (X.F.obj i.1)).hom) fun u => ⟨u.1, by simp⟩
      inv := level (fun i => (i, ⟨⟨⟩⟩)) (fun i => (ρ_ (X.F.obj i)).inv)
        fun u => ⟨(u, 𝟙 _), by simp⟩
      hom_inv_id := hom_ext fun i => congrArg Point.mk (Iso.hom_inv_id _)
      inv_hom_id := hom_ext fun i => congrArg Point.mk (Iso.inv_hom_id _) }

theorem rep_whiskerLeft (X : IndDiagram C) (i : X.J) {Y Y' : IndDiagram C} {t : Y ⟶ Y'} {k : Y.J}
    {l : Y'.J} {g : Y.F.obj k ⟶ Y'.F.obj l} (hg : Rep t g) :
    Rep (X := X ⊗ Y) (Y := X ⊗ Y') (j := (i, k)) (k := (i, l)) (X ◁ t) (X.F.obj i ◁ g) :=
  rep_mapHomRight (curriedTensor C) X i hg

theorem rep_whiskerRight {X X' : IndDiagram C} {s : X ⟶ X'} {i : X.J} {l : X'.J}
    {f : X.F.obj i ⟶ X'.F.obj l} (hf : Rep s f) (Y : IndDiagram C) (k : Y.J) :
    Rep (X := X ⊗ Y) (Y := X' ⊗ Y) (j := (i, k)) (k := (l, k)) (s ▷ Y) (f ▷ Y.F.obj k) :=
  rep_mapHomLeft (curriedTensor C) hf Y k

theorem rep_tensorHom {X X' Y Y' : IndDiagram C} {s : X ⟶ X'} {t : Y ⟶ Y'} {i : X.J} {i' : X'.J}
    {f : X.F.obj i ⟶ X'.F.obj i'} (hf : Rep s f) {k : Y.J} {k' : Y'.J}
    {g : Y.F.obj k ⟶ Y'.F.obj k'} (hg : Rep t g) :
    Rep (X := X ⊗ Y) (Y := X' ⊗ Y') (j := (i, k)) (k := (i', k')) (s ⊗ₘ t) (f ⊗ₘ g) :=
  ((rep_whiskerRight hf Y k).comp (rep_whiskerLeft X' i' hg)).trans
    (congrArg Point.mk (tensorHom_def f g).symm)

theorem rep_associator (X Y Z : IndDiagram C) (i : X.J) (j : Y.J) (k : Z.J) :
    Rep (X := (X ⊗ Y) ⊗ Z) (Y := X ⊗ Y ⊗ Z) (j := ((i, j), k)) (k := (i, (j, k))) (α_ X Y Z).hom
      (α_ (X.F.obj i) (Y.F.obj j) (Z.F.obj k)).hom :=
  rfl

theorem rep_associator_inv (X Y Z : IndDiagram C) (i : X.J) (j : Y.J) (k : Z.J) :
    Rep (X := X ⊗ Y ⊗ Z) (Y := (X ⊗ Y) ⊗ Z) (j := (i, (j, k))) (k := ((i, j), k)) (α_ X Y Z).inv
      (α_ (X.F.obj i) (Y.F.obj j) (Z.F.obj k)).inv :=
  rfl

theorem rep_leftUnitor (X : IndDiagram C) (i : X.J) :
    Rep (X := 𝟙_ _ ⊗ X) (j := (⟨⟨⟩⟩, i)) (λ_ X).hom (λ_ (X.F.obj i)).hom :=
  rfl

theorem rep_rightUnitor (X : IndDiagram C) (i : X.J) :
    Rep (X := X ⊗ 𝟙_ _) (j := (i, ⟨⟨⟩⟩)) (ρ_ X).hom (ρ_ (X.F.obj i)).hom :=
  rfl

/-- The tensor product of diagrams is coherent because it is so at each index. -/
instance monoidalCategory : MonoidalCategory (IndDiagram C) where
  tensorHom_def _ _ := rfl
  id_tensorHom_id X Y := hom_ext fun i =>
    (rep_tensorHom (Rep.id X i.1) (Rep.id Y i.2)).eq (Rep.id _ i) (id_tensorHom_id _ _)
  tensorHom_comp_tensorHom s t s' t' := hom_ext fun i => by
    obtain ⟨_, f, hf⟩ := exists_rep s i.1
    obtain ⟨_, g, hg⟩ := exists_rep t i.2
    obtain ⟨_, f', hf'⟩ := exists_rep s' _
    obtain ⟨_, g', hg'⟩ := exists_rep t' _
    exact ((rep_tensorHom hf hg).comp (rep_tensorHom hf' hg')).eq
      (rep_tensorHom (hf.comp hf') (hg.comp hg')) (tensorHom_comp_tensorHom _ _ _ _)
  whiskerLeft_id X Y := ((map₂ (curriedTensor C)).obj X).map_id Y
  id_whiskerRight X Y := NatTrans.congr_app ((map₂ (curriedTensor C)).map_id X) Y
  associator_naturality s t r := hom_ext fun i => by
    obtain ⟨_, f, hf⟩ := exists_rep s i.1.1
    obtain ⟨_, g, hg⟩ := exists_rep t i.1.2
    obtain ⟨_, h, hh⟩ := exists_rep r i.2
    exact ((rep_tensorHom (rep_tensorHom hf hg) hh).comp (rep_associator _ _ _ _ _ _)).eq
      ((rep_associator _ _ _ _ _ _).comp (rep_tensorHom hf (rep_tensorHom hg hh)))
      (associator_naturality _ _ _)
  leftUnitor_naturality s := hom_ext fun i => by
    obtain ⟨_, f, hf⟩ := exists_rep s i.2
    exact ((rep_whiskerLeft _ i.1 hf).comp (rep_leftUnitor _ _)).eq ((rep_leftUnitor _ _).comp hf)
      (leftUnitor_naturality _)
  rightUnitor_naturality s := hom_ext fun i => by
    obtain ⟨_, f, hf⟩ := exists_rep s i.1
    exact ((rep_whiskerRight hf _ i.2).comp (rep_rightUnitor _ _)).eq
      ((rep_rightUnitor _ _).comp hf) (rightUnitor_naturality _)
  pentagon _ _ _ _ := hom_ext fun _ => congrArg Point.mk (pentagon _ _ _ _)
  triangle _ _ := hom_ext fun _ => congrArg Point.mk (triangle _ _)

theorem tensorObj_map (X Y : IndDiagram C) {i i' : (X ⊗ Y).J} (u : i ⟶ i') :
    (X ⊗ Y).F.map u = X.F.map u.1 ▷ Y.F.obj i.2 ≫ X.F.obj i'.1 ◁ Y.F.map u.2 :=
  rfl

variable [BraidedCategory C]

/-- The braiding of diagrams, index by index. -/
def braiding (X Y : IndDiagram C) : X ⊗ Y ≅ Y ⊗ X where
  hom := level (fun i => (i.2, i.1)) (fun i => (β_ (X.F.obj i.1) (Y.F.obj i.2)).hom)
    fun u => ⟨(u.2, u.1), by simp [tensorObj_map, whisker_exchange]⟩
  inv := level (fun i => (i.2, i.1)) (fun i => (β_ (X.F.obj i.2) (Y.F.obj i.1)).inv)
    fun u => ⟨(u.2, u.1), by simp [tensorObj_map, whisker_exchange]⟩
  hom_inv_id := hom_ext fun i => congrArg Point.mk (Iso.hom_inv_id _)
  inv_hom_id := hom_ext fun i => congrArg Point.mk (Iso.inv_hom_id _)

theorem rep_braiding (X Y : IndDiagram C) (i : X.J) (j : Y.J) :
    Rep (X := X ⊗ Y) (Y := Y ⊗ X) (j := (i, j)) (k := (j, i)) (braiding X Y).hom
      (β_ (X.F.obj i) (Y.F.obj j)).hom :=
  rfl

theorem rep_braiding_inv (X Y : IndDiagram C) (i : X.J) (j : Y.J) :
    Rep (X := Y ⊗ X) (Y := X ⊗ Y) (j := (j, i)) (k := (i, j)) (braiding X Y).inv
      (β_ (X.F.obj i) (Y.F.obj j)).inv :=
  rfl

/-- The braiding of diagrams is coherent because it is so at each index. -/
instance braidedCategory : BraidedCategory (IndDiagram C) where
  braiding := braiding
  braiding_naturality_right X Y Z t := hom_ext fun i => by
    obtain ⟨_, g, hg⟩ := exists_rep t i.2
    exact ((rep_whiskerLeft X i.1 hg).comp (rep_braiding _ _ _ _)).eq
      ((rep_braiding _ _ _ _).comp (rep_whiskerRight hg X i.1))
      (BraidedCategory.braiding_naturality_right _ _)
  braiding_naturality_left s Z := hom_ext fun i => by
    obtain ⟨_, f, hf⟩ := exists_rep s i.1
    exact ((rep_whiskerRight hf Z i.2).comp (rep_braiding _ _ _ _)).eq
      ((rep_braiding _ _ _ _).comp (rep_whiskerLeft Z i.2 hf))
      (BraidedCategory.braiding_naturality_left _ _)
  hexagon_forward _ _ _ := hom_ext fun _ =>
    congrArg Point.mk (BraidedCategory.hexagon_forward _ _ _)
  hexagon_reverse _ _ _ := hom_ext fun _ =>
    congrArg Point.mk (BraidedCategory.hexagon_reverse _ _ _)

end CategoryTheory.IndDiagram
