/-
The functor from the coloured G-graphs in the strip to their colours.
-/
import Canon.CategoryTheory.Monoidal.StrongMonoidalFunctor
import Canon.FurtherTheory.GraphHQFT.GraphCat
import Canon.Lemmas.FurtherTheory.GraphHQFT.GraphDiagram.Eval

/-!
# The functor of coloured `G`-graphs

A ribbon crossed category gives a monoidal functor from the category of the `G`-graphs in the strip
that it colours to itself.

## Main definitions

* `FurtherTheory.GraphHQFT.graphFunctor`: the functor.
-/

open CategoryTheory MonoidalCategory TensorCat

universe w w' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  {S : BraidedGCrossed k G C}

/-- The **monoidal functor `F`** from the `G`-graphs in the strip coloured by the ribbon crossed
category `S`, up to isotopy, to the category `C` of the colours: a row goes to the product of its
signed colours, and a graph to the morphism of its diagrams.

See more: turaev-virelizier-3-dimensional-homotopy p.28
Convention: the graphs in the strip are given by diagrams (see `GraphDiagram`), so the functor is defined by its values on elementary graphs, the crossed braiding `X ⊗ Y ≅ T_g Y ⊗ X` on crossings. -/
def graphFunctor (hS : S.IsGRibbon) : StrongMonoidalFunctor (GraphCat S) C where
  obj X := (rowFunctor S).obj X
  map := Quotient.lift GraphDiagram.eval fun _ _ h => GraphDiagram.eval_eq_of_isotopic hS h
  map_id X := (rowFunctor S).map_id X
  map_comp := by
    rintro X Y Z ⟨f⟩ ⟨g⟩
    rfl
  core :=
    { εIso := Iso.refl (𝟙_ C)
      μIso := fun X Y => Iso.refl ((rowFunctor S).obj X ⊗ (rowFunctor S).obj Y)
      μIso_hom_natural_left := by
        rintro X Y ⟨f⟩ Z
        exact (Category.comp_id _).trans
          ((tensorHom_id f.eval ((rowFunctor S).obj Z)).symm.trans (Category.id_comp _).symm)
      μIso_hom_natural_right := by
        rintro X Y Z ⟨f⟩
        exact (Category.comp_id _).trans
          ((id_tensorHom ((rowFunctor S).obj Z) f.eval).symm.trans (Category.id_comp _).symm)
      associativity := fun X Y Z => by
        have h : 𝟙 ((rowFunctor S).obj X ⊗ (rowFunctor S).obj Y) ▷ (rowFunctor S).obj Z ≫
            𝟙 _ ≫ (α_ _ _ _).hom = (α_ _ _ _).hom ≫ (rowFunctor S).obj X ◁
              𝟙 ((rowFunctor S).obj Y ⊗ (rowFunctor S).obj Z) ≫ 𝟙 _ := by simp
        exact h
      left_unitality := fun X => by
        have h : (λ_ ((rowFunctor S).obj X)).hom = 𝟙 (𝟙_ C) ▷ (rowFunctor S).obj X ≫ 𝟙 _ ≫
          (λ_ ((rowFunctor S).obj X)).hom := by simp
        exact h
      right_unitality := fun X => by
        have h : (ρ_ ((rowFunctor S).obj X)).hom = (rowFunctor S).obj X ◁ 𝟙 (𝟙_ C) ≫ 𝟙 _ ≫
          (ρ_ ((rowFunctor S).obj X)).hom := by simp
        exact h }

end FurtherTheory.GraphHQFT

end
