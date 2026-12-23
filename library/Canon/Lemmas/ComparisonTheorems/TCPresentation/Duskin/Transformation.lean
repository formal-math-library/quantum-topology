/-
The bicategory of diagrams of a given shape in a bicategory.
-/
import Canon.Lemmas.Links3.HigherCategory.DuskinNerve
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Transformations of diagrams in a bicategory

The diagrams of shape `K` in a bicategory `B`, that is, the maps from a simplicial set `K` to the
Duskin nerve of `B`, are the objects of a bicategory.  Its 1-cells are the pseudonatural
transformations and its 2-cells are the modifications.

## Main definitions

* `ComparisonTheorems.TCPresentation.Diagrams K B`: the bicategory of diagrams.
* `ComparisonTheorems.TCPresentation.Diagrams.Trans`: pseudonatural transformations.
* `ComparisonTheorems.TCPresentation.Diagrams.Modification`: modifications.
-/

universe u v w w'

open CategoryTheory Simplicial SSet Bicategory Published2.DuskinNerve

namespace ComparisonTheorems.TCPresentation

/-- The diagrams of shape `K` in the bicategory `B`, as the objects of a bicategory. -/
structure Diagrams (K : SSet.{u}) (B : Type v) [Bicategory.{w, w'} B] where
  /-- The diagram. -/
  as : Diagram K B

namespace Diagrams

variable {K : SSet.{u}} {B : Type v} [Bicategory.{w, w'} B]

/-- A pseudonatural transformation of diagrams: a 1-cell at every vertex and an invertible 2-cell
on every edge, compatible with the 2-cells on the triangles. -/
@[ext]
structure Trans (X Y : Diagrams K B) where
  /-- The 1-cell at a vertex. -/
  app (x : K _⦋0⦌) : X.as.obj x ⟶ Y.as.obj x
  /-- The 2-cell on an edge. -/
  naturality {x y : K _⦋0⦌} (e : Edge x y) : X.as.map e ≫ app y ≅ app x ≫ Y.as.map e
  /-- The 2-cells on the three edges of a triangle are compatible. -/
  naturality_comp {x y z : K _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z}
    (t : Edge.CompStruct e f g) :
    (X.as.comp t).hom ▷ app z ≫ (naturality g).hom =
      (α_ _ _ _).hom ≫ X.as.map e ◁ (naturality f).hom ≫ (α_ _ _ _).inv ≫
        (naturality e).hom ▷ Y.as.map f ≫ (α_ _ _ _).hom ≫ app x ◁ (Y.as.comp t).hom

variable {X Y Z W : Diagrams K B}

/-- The identity transformation. -/
@[simps]
abbrev Trans.id (X : Diagrams K B) : Trans X X where
  app x := 𝟙 (X.as.obj x)
  naturality e := ρ_ (X.as.map e) ≪≫ (λ_ (X.as.map e)).symm
  naturality_comp t := by
    simp

/-- The composite of two transformations. -/
@[simps]
abbrev Trans.comp (σ : Trans X Y) (τ : Trans Y Z) : Trans X Z where
  app x := σ.app x ≫ τ.app x
  naturality {x y} e := (α_ _ _ _).symm ≪≫ whiskerRightIso (σ.naturality e) (τ.app y) ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso (σ.app x) (τ.naturality e) ≪≫ (α_ _ _ _).symm
  naturality_comp {x y z e f g} t := by
    have h₁ := σ.naturality_comp t
    have h₂ := τ.naturality_comp t
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
    calc
      _ = 𝟙 _ ⊗≫ ((X.as.comp t).hom ▷ σ.app z ≫ (σ.naturality g).hom) ▷ τ.app z ⊗≫
            σ.app x ◁ (τ.naturality g).hom ⊗≫ 𝟙 _ := by
        bicategory
      _ = 𝟙 _ ⊗≫ X.as.map e ◁ (σ.naturality f).hom ▷ τ.app z ⊗≫
            (σ.naturality e).hom ▷ (Y.as.map f ≫ τ.app z) ⊗≫
              σ.app x ◁ ((Y.as.comp t).hom ▷ τ.app z ≫ (τ.naturality g).hom) ⊗≫ 𝟙 _ := by
        rw [h₁]
        bicategory
      _ = 𝟙 _ ⊗≫ X.as.map e ◁ (σ.naturality f).hom ▷ τ.app z ⊗≫
            ((σ.naturality e).hom ▷ (Y.as.map f ≫ τ.app z) ≫
              (σ.app x ≫ Y.as.map e) ◁ (τ.naturality f).hom) ⊗≫
                σ.app x ◁ (τ.naturality e).hom ▷ Z.as.map f ⊗≫
                  σ.app x ◁ τ.app x ◁ (Z.as.comp t).hom ⊗≫ 𝟙 _ := by
        rw [h₂]
        bicategory
      _ = _ := by
        rw [← whisker_exchange]
        bicategory

/-- Diagrams and their transformations. -/
instance : CategoryStruct (Diagrams K B) where
  Hom := Trans
  id := Trans.id
  comp := Trans.comp

/-- A modification of transformations: a 2-cell at every vertex, compatible with the 2-cells on the
edges. -/
@[ext]
structure Modification (σ τ : X ⟶ Y) where
  /-- The 2-cell at a vertex. -/
  app (x : K _⦋0⦌) : σ.app x ⟶ τ.app x
  /-- The 2-cells at the ends of an edge are compatible. -/
  naturality {x y : K _⦋0⦌} (e : Edge x y) :
    X.as.map e ◁ app y ≫ (τ.naturality e).hom = (σ.naturality e).hom ≫ app x ▷ Y.as.map e

/-- The transformations between two diagrams and their modifications form a category. -/
instance : Category (X ⟶ Y) where
  Hom := Modification
  id σ := { app := fun x => 𝟙 (σ.app x), naturality := fun e => by simp }
  comp α β :=
    { app := fun x => α.app x ≫ β.app x
      naturality := fun e => by
        rw [whiskerLeft_comp, Category.assoc, β.naturality, ← Category.assoc, α.naturality,
          Category.assoc, comp_whiskerRight] }
  id_comp α := Modification.ext (funext fun x => Category.id_comp (α.app x))
  comp_id α := Modification.ext (funext fun x => Category.comp_id (α.app x))
  assoc α β γ := Modification.ext (funext fun x => Category.assoc (α.app x) (β.app x) (γ.app x))

/-- Modifications with the same 2-cells are equal. -/
@[ext]
theorem modification_ext {σ τ : X ⟶ Y} {α β : σ ⟶ τ} (h : ∀ x, α.app x = β.app x) : α = β :=
  Modification.ext (funext h)

/-- The 2-cells of a composite of modifications are composites. -/
@[simp]
theorem comp_app' {σ τ ρ : X ⟶ Y} (α : σ ⟶ τ) (β : τ ⟶ ρ) (x : K _⦋0⦌) :
    (α ≫ β).app x = α.app x ≫ β.app x :=
  rfl

/-- Invertible 2-cells at the vertices that form a modification form an invertible one. -/
abbrev isoMk {σ τ : X ⟶ Y} (α : ∀ x, σ.app x ≅ τ.app x)
    (h : ∀ {x y : K _⦋0⦌} (e : Edge x y),
      X.as.map e ◁ (α y).hom ≫ (τ.naturality e).hom =
        (σ.naturality e).hom ≫ (α x).hom ▷ Y.as.map e) : σ ≅ τ where
  hom := ⟨fun x => (α x).hom, h⟩
  inv := ⟨fun x => (α x).inv, fun {x y} e => by
    rw [← cancel_mono ((α x).hom ▷ Y.as.map e), Category.assoc, Category.assoc, ← h e]
    simp⟩
  hom_inv_id := modification_ext fun x => (α x).hom_inv_id
  inv_hom_id := modification_ext fun x => (α x).inv_hom_id

/-- The 1-cells of a composite of transformations are composites. -/
@[simp]
theorem comp_app (σ : X ⟶ Y) (τ : Y ⟶ Z) (x : K _⦋0⦌) :
    (σ ≫ τ).app x = σ.app x ≫ τ.app x :=
  rfl

/-- The 1-cells of an identity are identities. -/
@[simp]
theorem id_app (X : Diagrams K B) (x : K _⦋0⦌) : Trans.app (𝟙 X) x = 𝟙 (X.as.obj x) :=
  rfl

/-- The 2-cells of a composite of transformations on the edges. -/
theorem comp_naturality_hom (σ : X ⟶ Y) (τ : Y ⟶ Z) {x y : K _⦋0⦌} (e : Edge x y) :
    ((σ ≫ τ).naturality e).hom = (α_ _ _ _).inv ≫ (σ.naturality e).hom ▷ τ.app y ≫
      (α_ _ _ _).hom ≫ σ.app x ◁ (τ.naturality e).hom ≫ (α_ _ _ _).inv :=
  rfl

/-- The 2-cells of an identity on the edges. -/
theorem id_naturality_hom (X : Diagrams K B) {x y : K _⦋0⦌} (e : Edge x y) :
    (Trans.naturality (𝟙 X) e).hom = (ρ_ (X.as.map e)).hom ≫ (λ_ (X.as.map e)).inv :=
  rfl

/-- The composite of a transformation and a modification. -/
abbrev whiskerLeftMod (σ : X ⟶ Y) {τ τ' : Y ⟶ Z} (α : τ ⟶ τ') : σ ≫ τ ⟶ σ ≫ τ' :=
  Modification.mk (fun x => σ.app x ◁ α.app x) fun {x y} e => by
    have h := α.naturality e
    rw [comp_naturality_hom, comp_naturality_hom]
    dsimp only [comp_app]
    calc
      _ = 𝟙 _ ⊗≫ ((X.as.map e ≫ σ.app y) ◁ α.app y ≫ (σ.naturality e).hom ▷ τ'.app y) ⊗≫
            σ.app x ◁ (τ'.naturality e).hom ⊗≫ 𝟙 _ := by
        bicategory
      _ = 𝟙 _ ⊗≫ (σ.naturality e).hom ▷ τ.app y ⊗≫
            σ.app x ◁ (Y.as.map e ◁ α.app y ≫ (τ'.naturality e).hom) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        bicategory
      _ = _ := by
        rw [h]
        bicategory

/-- The composite of a modification and a transformation. -/
abbrev whiskerRightMod {σ σ' : X ⟶ Y} (α : σ ⟶ σ') (τ : Y ⟶ Z) : σ ≫ τ ⟶ σ' ≫ τ :=
  Modification.mk (fun x => α.app x ▷ τ.app x) fun {x y} e => by
    have h := α.naturality e
    rw [comp_naturality_hom, comp_naturality_hom]
    dsimp only [comp_app]
    calc
      _ = 𝟙 _ ⊗≫ (X.as.map e ◁ α.app y ≫ (σ'.naturality e).hom) ▷ τ.app y ⊗≫
            σ'.app x ◁ (τ.naturality e).hom ⊗≫ 𝟙 _ := by
        bicategory
      _ = 𝟙 _ ⊗≫ (σ.naturality e).hom ▷ τ.app y ⊗≫
            (α.app x ▷ (Y.as.map e ≫ τ.app y) ≫ σ'.app x ◁ (τ.naturality e).hom) ⊗≫ 𝟙 _ := by
        rw [h]
        bicategory
      _ = _ := by
        rw [← whisker_exchange]
        bicategory

/-- The associator of transformations. -/
abbrev assocMod (σ : X ⟶ Y) (τ : Y ⟶ Z) (ρ : Z ⟶ W) : (σ ≫ τ) ≫ ρ ≅ σ ≫ τ ≫ ρ :=
  isoMk (fun x => α_ (σ.app x) (τ.app x) (ρ.app x)) fun {x y} e => by
    simp only [comp_naturality_hom, comp_app]
    bicategory

/-- The left unitor of transformations. -/
abbrev leftUnitorMod (σ : X ⟶ Y) : 𝟙 X ≫ σ ≅ σ :=
  isoMk (fun x => λ_ (σ.app x)) fun {x y} e => by
    rw [comp_naturality_hom, id_naturality_hom]
    dsimp only [comp_app, id_app]
    bicategory

/-- The right unitor of transformations. -/
abbrev rightUnitorMod (σ : X ⟶ Y) : σ ≫ 𝟙 Y ≅ σ :=
  isoMk (fun x => ρ_ (σ.app x)) fun {x y} e => by
    rw [comp_naturality_hom, id_naturality_hom]
    dsimp only [comp_app, id_app]
    bicategory

/-- The diagrams of a given shape in a bicategory form a bicategory. -/
instance : Bicategory (Diagrams K B) where
  homCategory _ _ := inferInstance
  whiskerLeft σ _ _ α := whiskerLeftMod σ α
  whiskerRight α τ := whiskerRightMod α τ
  associator σ τ ρ := assocMod σ τ ρ
  leftUnitor σ := leftUnitorMod σ
  rightUnitor σ := rightUnitorMod σ
  whiskerLeft_id _ _ := modification_ext fun _ => whiskerLeft_id _ _
  whiskerLeft_comp _ _ _ _ _ _ := modification_ext fun _ => whiskerLeft_comp _ _ _
  id_whiskerLeft _ := modification_ext fun _ => id_whiskerLeft _
  comp_whiskerLeft _ _ _ _ _ := modification_ext fun _ => comp_whiskerLeft _ _ _
  id_whiskerRight _ _ := modification_ext fun _ => id_whiskerRight _ _
  comp_whiskerRight _ _ _ := modification_ext fun _ => comp_whiskerRight _ _ _
  whiskerRight_id _ := modification_ext fun _ => whiskerRight_id _
  whiskerRight_comp _ _ _ := modification_ext fun _ => whiskerRight_comp _ _ _
  whisker_assoc _ _ _ _ _ := modification_ext fun _ => whisker_assoc _ _ _
  whisker_exchange _ _ := modification_ext fun _ => whisker_exchange _ _
  pentagon _ _ _ _ := modification_ext fun _ => pentagon _ _ _ _
  triangle _ _ := modification_ext fun _ => triangle _ _

end Diagrams

end ComparisonTheorems.TCPresentation
