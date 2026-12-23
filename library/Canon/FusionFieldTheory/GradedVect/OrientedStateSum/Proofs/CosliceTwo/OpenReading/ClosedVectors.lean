/-
The vectors of coloured closed surfaces from the cells of surfaces.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ClosedSides
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.Vectors

/-!
# Vectors of closed surfaces

The coloured closed cells are mapped to surfaces with both vertices at one point.  Read in a
category, the cell of a surface followed by a comparison of its side with the value of the
colourless surface is a vector of the surface, and it is natural along paths of coloured surfaces
as soon as the comparison is.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.SquareValues.closedVector`: the vector of a member.
* `FusionFieldTheory.CosliceTwo.SquareValues.isPathNatural_closedVector`: **the vectors are
  natural along paths.**
-/

open CategoryTheory CategoryTheory.Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.CosliceTwo.SquareValues

variable {Z : Canon.GammaSpace.{0} 3} {m : ℕ} {z : ((levelsTotal Z m ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  (V : SquareValues (endsDomain Z m (totalPoint Z m z)) Y)
  {hW : IsMarked (pinnedMark (stepSpace Y))} {p : ((surfaces Z m z).obj (op ⦋0⦌)) _⦋0⦌}
  {C : Type*} [Category C] {one : C} {n : ℕ} {D : NUpleSimplicialSpace.{0} (n + 1)}
  (Λ : hoCat D ⥤ C)
  {R : (V.pointObj (hW := hW) p ⟶ V.pointEnd p) ⥤ C}
  {E : (V.pointObj (hW := hW) p ⟶ V.pointObj p) ⥤ C}
  (ν : postcomp (V.pointObj (hW := hW) p) (V.pointCircle p) ⋙ R ⟶ E)
  (u : one ⟶ R.obj (V.pointCircle (hW := hW) p))

section

variable {W : SSet.{0}} {j : W ⟶ (surfaces Z m z).obj (op ⦋1⦌)}
  (hj : ∀ i : ⦋0⦌ ⟶ ⦋1⦌, j ≫ (surfaces Z m z).map i.op = SSet.const p)
  (f : W ⟶ D.obj (op (zeroIndex (n + 1))))

/-- **The vector of a member**: its cell, read, followed by a comparison of its side with the
value of its object. -/
def closedVector
    (θ : ∀ c, E.obj (V.closedSide (hW := hW) hj c) ⟶ Λ.obj (hoCat.mk (f.app (op ⦋0⦌) c)))
    (c : W _⦋0⦌) : one ⟶ Λ.obj (hoCat.mk (f.app (op ⦋0⦌) c)) :=
  u ≫ R.map (V.closedHom hj c) ≫ ν.app (V.closedSide hj c) ≫ θ c

end

variable {X : Type} [TopologicalSpace X] {F : X → Type} [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℝ (F x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 2)) F)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) F] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) F]
  {B : Type} [TopologicalSpace B]
  (g : (closedCells 2 (n := 0) (planar F)).obj (op (zeroIndex 0)) ⟶
    D.obj (op (zeroIndex (n + 1))))
  {j : (closedCells 2 (n := 0) (colouredPlanar F B)).obj (op (zeroIndex 0)) ⟶
    (surfaces Z m z).obj (op ⦋1⦌)}
  (hj : ∀ i : ⦋0⦌ ⟶ ⦋1⦌, j ≫ (surfaces Z m z).map i.op = SSet.const p)
  (θ : ∀ c, E.obj (V.closedSide (hW := hW) hj c) ⟶
    Λ.obj (hoCat.mk ((colourlessObj B g).app (op ⦋0⦌) c)))

/-- **The vectors are natural along paths**: when the comparison carries the cell of the path of
the side to the morphism of the path of the objects, so does it the vectors. -/
theorem isPathNatural_closedVector
    (hθ : ∀ (c c') (δ : Δ[1] ⟶ (closedCells 2 (n := 0) (colouredPlanar F B)).obj
        (op (zeroIndex 0))) (_ : intervalVertex 0 ≫ δ = SSet.const c)
      (_ : intervalVertex 1 ≫ δ = SSet.const c')
      (σ : V.closedSide (hW := hW) hj c ⟶ V.closedSide hj c')
      (_ : HoPoint.arrow (hZ := hW.isPinned.segal 1) σ =
        (pathArrow (V.sidePath hj δ)).map (constMap _))
      (e₀ : intervalVertex 0 ≫ δ ≫ colourlessObj B g =
        SSet.const ((colourlessObj B g).app (op ⦋0⦌) c))
      (e₁ : intervalVertex 1 ≫ δ ≫ colourlessObj B g =
        SSet.const ((colourlessObj B g).app (op ⦋0⦌) c')),
      E.map σ ≫ θ c' = θ c ≫ Λ.map (pathHom (δ ≫ colourlessObj B g) e₀ e₁)) :
    IsPathNatural B g Λ (V.closedVector Λ ν u hj (colourlessObj B g) θ) := by
  intro c c' δ h₀ h₁ e₀ e₁
  obtain ⟨σ, -, hσ, hv⟩ := V.closedHom_path (hW := hW) hj δ c c' h₀ h₁
  have key : R.map (V.closedHom (hW := hW) hj c') ≫ ν.app (V.closedSide hj c') =
      R.map (V.closedHom hj c) ≫ ν.app (V.closedSide hj c) ≫ E.map σ :=
    (congrArg (fun t ↦ R.map t ≫ ν.app _) hv.symm).trans
      ((congrArg (· ≫ ν.app _) (R.map_comp _ _)).trans
        ((Category.assoc _ _ _).trans (congrArg (R.map _ ≫ ·) (ν.naturality σ))))
  calc (u ≫ R.map (V.closedHom hj c) ≫ ν.app (V.closedSide hj c) ≫ θ c) ≫
        Λ.map (pathHom (δ ≫ colourlessObj B g) e₀ e₁)
      = u ≫ R.map (V.closedHom hj c) ≫ ν.app (V.closedSide hj c) ≫ θ c ≫
          Λ.map (pathHom (δ ≫ colourlessObj B g) e₀ e₁) :=
        (Category.assoc _ _ _).trans (congrArg (u ≫ ·) ((Category.assoc _ _ _).trans
          (congrArg (R.map _ ≫ ·) (Category.assoc _ _ _))))
    _ = u ≫ R.map (V.closedHom hj c) ≫ ν.app (V.closedSide hj c) ≫ E.map σ ≫ θ c' :=
        congrArg (u ≫ R.map _ ≫ ν.app _ ≫ ·) (hθ c c' δ h₀ h₁ σ hσ e₀ e₁).symm
    _ = u ≫ R.map (V.closedHom hj c') ≫ ν.app (V.closedSide hj c') ≫ θ c' :=
        congrArg (u ≫ ·) (((congrArg (R.map _ ≫ ·) (Category.assoc _ _ _).symm).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ θ c') key.symm))).trans
          (Category.assoc _ _ _))

end FusionFieldTheory.CosliceTwo.SquareValues
