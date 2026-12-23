/-
The monoidal category of coloured G-graphs in the strip.
-/
import Canon.FurtherTheory.GraphHQFT.GraphDiagram

/-!
# The category of coloured `G`-graphs

The coloured `G`-graphs in the strip `ℝ² × [0,1]` are, up to isotopy, the morphisms of a monoidal
category, whose objects are the rows of their ends.

## Main definitions

* `FurtherTheory.GraphHQFT.GraphCat.monoidalCategory`: the category of coloured `G`-graphs.
* `FurtherTheory.GraphHQFT.GraphCat.homMk`: the graph that a diagram gives.
-/

open CategoryTheory MonoidalCategory TensorCat

universe w w' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]

/-- The objects of the category of coloured `G`-graphs: rows of signed colours. -/
def GraphCat (S : BraidedGCrossed k G C) : Type (max w' u) :=
  Row S

namespace GraphCat

variable {S : BraidedGCrossed k G C}

/-- Isotopy of the graphs between two rows. -/
instance isotopy (X Y : Row S) : Setoid (GraphDiagram S X Y) where
  r := GraphDiagram.Isotopic
  iseqv := ⟨.refl, .symm, .trans⟩

/-- Isotopic diagrams give the same graph. -/
theorem sound {X Y : Row S} {f g : GraphDiagram S X Y} (h : f.Isotopic g) :
    Quotient.mk (isotopy X Y) f = Quotient.mk (isotopy X Y) g :=
  Quotient.sound h

/-- The graphs between rows: they are composed by gluing one after the other. -/
instance category : Category (GraphCat S) where
  Hom X Y := Quotient (isotopy X Y)
  id X := ⟦GraphDiagram.id X⟧
  comp := Quotient.map₂ GraphDiagram.comp fun _ _ h _ _ h' => .comp h h'
  id_comp := by
    rintro X Y ⟨f⟩
    exact sound (.id_comp f)
  comp_id := by
    rintro X Y ⟨f⟩
    exact sound (.comp_id f)
  assoc := by
    rintro W X Y Z ⟨f⟩ ⟨g⟩ ⟨h⟩
    exact sound (.assoc f g h)

/-- The graph that a diagram gives. -/
def homMk {X Y : GraphCat S} (f : GraphDiagram S X Y) : X ⟶ Y :=
  Quotient.mk (isotopy X Y) f

/-- The graphs of parallel strands, which change the bracketing of a row. -/
def strands : Row S ⥤ GraphCat S where
  obj X := X
  map s := homMk (.strands s)
  map_comp s t := sound (.strands_comp s t)

/-- Two graphs side by side. -/
def tensor {X Y X' Y' : GraphCat S} (f : X ⟶ Y) (g : X' ⟶ Y') :
    @Quiver.Hom (GraphCat S) _ (FreeMonoidalCategory.tensor X X')
      (FreeMonoidalCategory.tensor Y Y') :=
  Quotient.map₂ GraphDiagram.tensor (fun _ _ h _ _ h' => .tensor h h') f g

/-- Rebracketings of two rows side by side. -/
theorem strands_tensorHom {X Y X' Y' : Row S} (s : X ⟶ Y) (t : X' ⟶ Y') :
    strands.map (s ⊗ₘ t) = tensor (strands.map s) (strands.map t) :=
  sound (.strands_tensor s t)

/-- Parallel strands beside parallel strands. -/
theorem tensor_id (X Y : Row S) : tensor (strands.map (𝟙 X)) (strands.map (𝟙 Y)) =
    strands.map (𝟙 (X ⊗ Y)) := by
  rw [← strands_tensorHom, id_tensorHom_id]

/-- The pentagon of the rebracketings of four rows. -/
theorem pentagon (W X Y Z : Row S) :
    tensor (strands.map (α_ W X Y).hom) (strands.map (𝟙 Z)) ≫ strands.map (α_ W (X ⊗ Y) Z).hom ≫
        tensor (strands.map (𝟙 W)) (strands.map (α_ X Y Z).hom) =
      strands.map (α_ (W ⊗ X) Y Z).hom ≫ strands.map (α_ W X (Y ⊗ Z)).hom := by
  have h := congrArg strands.map (MonoidalCategory.pentagon W X Y Z)
  rw [← tensorHom_id, ← id_tensorHom, Functor.map_comp, Functor.map_comp, Functor.map_comp,
    strands_tensorHom, strands_tensorHom] at h
  exact h

/-- The triangle of the rebracketings of two rows and the empty row. -/
theorem triangle (X Y : Row S) : strands.map (α_ X (𝟙_ (Row S)) Y).hom ≫
      tensor (strands.map (𝟙 X)) (strands.map (λ_ Y).hom) =
    tensor (strands.map (ρ_ X).hom) (strands.map (𝟙 Y)) := by
  have h := congrArg strands.map (MonoidalCategory.triangle X Y)
  rw [← tensorHom_id, ← id_tensorHom, Functor.map_comp, strands_tensorHom, strands_tensorHom] at h
  exact h

/-- The **category of coloured `G`-graphs** in the strip `ℝ² × [0,1]`, with its tensor product.

Its objects are the rows of signed colours, which the ends of graphs form on a line.  A morphism from
the row `X` to the row `Y` is an isotopy class of coloured `G`-graphs with the ends `X` on the source
line and `Y` on the target line.  Two graphs are composed by gluing the source line of the second to
the target line of the first.  The tensor product puts rows and graphs side by side, the second on
the right of the first, and its unit is the empty row.

See more: turaev-virelizier-3-dimensional-homotopy p.28
Convention: graphs are given by diagrams, up to the moves of `GraphDiagram.Isotopic`; rows are bracketed, Mathlib's tensor products not being strict. -/
instance monoidalCategory : MonoidalCategory (GraphCat S) where
  tensorObj X Y := FreeMonoidalCategory.tensor X Y
  tensorHom f g := tensor f g
  whiskerLeft X _ _ f := tensor (𝟙 X) f
  whiskerRight f Y := tensor f (𝟙 Y)
  tensorUnit := FreeMonoidalCategory.unit
  associator X Y Z := strands.mapIso (@MonoidalCategoryStruct.associator (Row S) _ _ X Y Z)
  leftUnitor X := strands.mapIso (@MonoidalCategoryStruct.leftUnitor (Row S) _ _ X)
  rightUnitor X := strands.mapIso (@MonoidalCategoryStruct.rightUnitor (Row S) _ _ X)
  tensorHom_def := by
    rintro X₁ Y₁ X₂ Y₂ ⟨f⟩ ⟨g⟩
    exact sound (.trans (.tensor (.symm (.comp_id f)) (.symm (.id_comp g))) (.tensor_comp _ _ _ _))
  id_tensorHom_id := tensor_id
  tensorHom_comp_tensorHom := by
    rintro X₁ Y₁ Z₁ X₂ Y₂ Z₂ ⟨f₁⟩ ⟨f₂⟩ ⟨g₁⟩ ⟨g₂⟩
    exact sound (.symm (.tensor_comp f₁ g₁ f₂ g₂))
  whiskerLeft_id := tensor_id
  id_whiskerRight := tensor_id
  associator_naturality := by
    rintro X₁ X₂ X₃ Y₁ Y₂ Y₃ ⟨f₁⟩ ⟨f₂⟩ ⟨f₃⟩
    exact sound (.associator f₁ f₂ f₃)
  leftUnitor_naturality := by
    rintro X Y ⟨f⟩
    exact sound (.leftUnitor f)
  rightUnitor_naturality := by
    rintro X Y ⟨f⟩
    exact sound (.rightUnitor f)
  pentagon := pentagon
  triangle := triangle

end GraphCat

end FurtherTheory.GraphHQFT

end
