import Canon.HigherFusion.Condensation.Proofs.Fibration.InnerPowers
import Canon.Other.Proofs.HigherCategory.SegalSpace.Basic
import Canon.Other.Proofs.Lemmas.HigherCategory.Discrete.Space

/-!
# Adjunctions between spaces over a base

Over a base with two indices, a transformation between maps is a map out of the product with an
interval in the second index, and composites of transformations are maps out of the product with a
triangle. An adjunction is a pair of maps with a unit and a counit whose triangle composites are
invertible: at every first index and every point their value is an invertible edge of the column.

## Main definitions

* `HigherFusion.innerShape`, `HigherFusion.innerCylinder`: simplicial sets in the second index.
* `HigherFusion.innerColumn`: the simplicial spaces in the second index, at each first index.
* `HigherFusion.AdjunctionOver`: adjunctions over the base.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift toUnit)

namespace HigherFusion

open Canon HigherFusion.Condensation

/-- A simplicial set as a discrete diagram in the second index. -/
abbrev innerShape : SSet.{0} ⥤ MultiSimplicialSpace.{0} 1 :=
  (Functor.whiskeringRight SimplexCategoryᵒᵖ (Type 0) SSet.{0}).obj
      (Functor.const SimplexCategoryᵒᵖ) ⋙
    (Functor.whiskeringLeft _ _ _).obj (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op

/-- A simplicial set in the second index, constant in the first. -/
abbrev innerCylinder (K : SSet.{0}) : MultiSimplicialSpace.{0} 2 :=
  (innerConst 1).obj (innerShape.obj K)

/-- A map of simplicial sets in the second index, constant in the first. -/
abbrev innerCylinderMap {K L : SSet.{0}} (c : K ⟶ L) : innerCylinder K ⟶ innerCylinder L :=
  (innerConst 1).map (innerShape.map c)

/-- A vertex of a simplicial set as a point of the diagram constant in the first index. -/
def innerPoint {K : SSet.{0}} (x : K _⦋0⦌) :
    𝟙_ (MultiSimplicialSpace.{0} 2) ⟶ innerCylinder K where
  app c :=
    { app := fun m => ↾fun _ =>
        (K.map (SimplexCategory.const (((innerIndex 1).obj c.unop) 0) ⦋0⦌ 0).op x :)
      naturality := fun _ _ _ => rfl }
  naturality c c' f := by
    ext m y
    change K.map (SimplexCategory.const _ ⦋0⦌ 0).op x =
      K.map (((innerIndex 1).map f.unop) 0).op (K.map (SimplexCategory.const _ ⦋0⦌ 0).op x)
    rw [← Functor.map_comp_apply, ← op_comp]
    rfl

/-- The section of a product with a diagram in the second index at a vertex. -/
def innerSection (X : MultiSimplicialSpace.{0} 2) {K : SSet.{0}} (x : K _⦋0⦌) :
    X ⟶ X ⊗ innerCylinder K :=
  lift (𝟙 X) (toUnit X ≫ innerPoint x)

/-- The indices with a given first entry. -/
def columnIndex (a : SimplexCategory) : SimplexCategory ⥤ MultiSimplex 2 where
  obj b := Fin.cons a fun _ => b
  map g := Fin.cases (𝟙 a) fun _ => g
  map_id b := by funext j; cases j using Fin.cases <;> rfl
  map_comp g g' := by
    funext j
    cases j using Fin.cases with
    | zero => exact (Category.id_comp (𝟙 a)).symm
    | succ j => rfl

/-- The simplicial space in the second index at a first index. -/
abbrev innerColumn (X : MultiSimplicialSpace.{0} 2) (a : SimplexCategory) : SimplicialSpace.{0} :=
  (columnIndex a).op ⋙ X

variable {B : MultiSimplicialSpace.{0} 2}

/-- A transformation between maps over the base: a homotopy in the second index. -/
structure TransOver {D E : Over B} (F G : D ⟶ E) where
  /-- The homotopy. -/
  app : D.left ⊗ innerCylinder Δ[1] ⟶ E.left
  app_w : app ≫ E.hom = fst _ _ ≫ D.hom
  app_src : innerSection D.left (SSet.stdSimplex.obj₀Equiv.symm 0) ≫ app = F.left
  app_tgt : innerSection D.left (SSet.stdSimplex.obj₀Equiv.symm 1) ≫ app = G.left

/-- The value of a homotopy in the second index at a point of a first index: an edge of the
column. -/
def innerEdge {X Y : MultiSimplicialSpace.{0} 2} (u : X ⊗ innerCylinder Δ[1] ⟶ Y)
    (a : SimplexCategory) (x : ((innerColumn X a) _⦋0⦌) _⦋0⦌) :
    ((innerColumn Y a) _⦋1⦌) _⦋0⦌ :=
  (u.app (op ((columnIndex a).obj ⦋1⦌))).app (op ⦋0⦌)
    (((innerColumn X a).σ 0).app _ x, SSet.stdSimplex.objEquiv.symm (𝟙 _))

/-- A homotopy in the second index is invertible: its values are invertible edges of the
columns. -/
def IsInvertibleHomotopy {X Y : MultiSimplicialSpace.{0} 2}
    (u : X ⊗ innerCylinder Δ[1] ⟶ Y) : Prop :=
  ∀ a x, (innerColumn Y a).IsInvertibleEdge (innerEdge u a x)

/-- The inclusion of a side of the triangle in the second index. -/
noncomputable abbrev innerFace (i : Fin 3) : innerCylinder Δ[1] ⟶ innerCylinder Δ[2] :=
  innerCylinderMap (SSet.stdSimplex.δ i)

/-- An adjunction over the base whose triangle composites are invertible. -/
structure AdjunctionOver (E₀ E₁ : Over B) where
  /-- The left adjoint. -/
  left : E₀ ⟶ E₁
  /-- The right adjoint. -/
  right : E₁ ⟶ E₀
  /-- The unit. -/
  unit : TransOver (𝟙 E₀) (left ≫ right)
  /-- The counit. -/
  counit : TransOver (right ≫ left) (𝟙 E₁)
  /-- The triangles composing the image of the unit with the counit at the image. -/
  triangle₁ : E₀.left ⊗ innerCylinder Δ[2] ⟶ E₁.left
  triangle₁_w : triangle₁ ≫ E₁.hom = fst _ _ ≫ E₀.hom
  triangle₁_first : E₀.left ◁ innerFace 2 ≫ triangle₁ = unit.app ≫ left.left
  triangle₁_second :
    E₀.left ◁ innerFace 0 ≫ triangle₁ = left.left ▷ innerCylinder Δ[1] ≫ counit.app
  triangle₁_isInvertible : IsInvertibleHomotopy (E₀.left ◁ innerFace 1 ≫ triangle₁)
  /-- The triangles composing the unit at the image with the image of the counit. -/
  triangle₂ : E₁.left ⊗ innerCylinder Δ[2] ⟶ E₀.left
  triangle₂_w : triangle₂ ≫ E₀.hom = fst _ _ ≫ E₁.hom
  triangle₂_first :
    E₁.left ◁ innerFace 2 ≫ triangle₂ = right.left ▷ innerCylinder Δ[1] ≫ unit.app
  triangle₂_second : E₁.left ◁ innerFace 0 ≫ triangle₂ = counit.app ≫ right.left
  triangle₂_isInvertible : IsInvertibleHomotopy (E₁.left ◁ innerFace 1 ≫ triangle₂)

end HigherFusion
