/-
Squares of the total spaces of a family with a still horizontal side.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.CubeSquare

/-!
# Squares with a still horizontal side

A square of the total spaces of a family is an edge of the total space at length one, with a
horizontal and a vertical side.  The horizontal side is still when it is in the component of a
degenerate one.  This depends only on the component of the square, and the square of a slab in
the two-level lax coslice has a still side, as its horizontal side is degenerate.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.HasStillSide`: the horizontal side is still.
* `FusionFieldTheory.CosliceTwo.hasStillSide_cubeSquare`: **squares of slabs have still sides.**
-/

open CategoryTheory Simplicial Opposite HigherCat
open FusionFieldTheory.Codiagonal (CubeCells pairIndex pairHom total horEdge toLevels edgeOfSides)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable {T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)} {m : ℕ}
  {K : SSet.{0}}

/-- Maps with one composite agree on the images of a point. -/
theorem app_eq_of_comp_eq {X Y W : SSet.{0}} {a : K ⟶ X} {f : X ⟶ Y} {b : K ⟶ W} {g : W ⟶ Y}
    (e : a ≫ f = b ≫ g) (t : K _⦋0⦌) :
    f.app (op ⦋0⦌) (a.app (op ⦋0⦌) t) = g.app (op ⦋0⦌) (b.app (op ⦋0⦌) t) :=
  congrArg (fun φ : K ⟶ Y ↦ φ.app (op ⦋0⦌) t) e

/-- The horizontal side of a square is in the component of a degenerate one. -/
def HasStillSide
    (x : (((familyObj T).obj (m : SegalGamma)).obj (op (pairIndex ⦋1⦌ ⦋1⦌))) _⦋0⦌) : Prop :=
  ∃ y, SSet.π₀.mk ((horEdge (T.obj (op ⦋1⦌)) m).app (op ⦋0⦌) x) =
    SSet.π₀.mk (((Codiagonal.levels (T.obj (op ⦋1⦌)) m).map
      (pairHom (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋0⦌)).op).app (op ⦋0⦌) y)

/-- Having a still side depends only on the component. -/
theorem HasStillSide.of_π₀_eq
    {x x' : (((familyObj T).obj (m : SegalGamma)).obj (op (pairIndex ⦋1⦌ ⦋1⦌))) _⦋0⦌}
    (h : SSet.π₀.mk x = SSet.π₀.mk x') (hx : HasStillSide x) : HasStillSide x' := by
  obtain ⟨y, hy⟩ := hx
  let f := horEdge (T.obj (op ⦋1⦌)) m
  have e := ((SSet.mapπ₀_mk f x).symm.trans (congrArg (SSet.mapπ₀ f) h)).trans
    (SSet.mapπ₀_mk f x')
  exact ⟨y, e.symm.trans hy⟩

/-- The horizontal side of the edge of a cell over the vertical grid is degenerate. -/
theorem verticalEdge_horEdge {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (y : K ⟶ (C.obj (m : SegalGamma)).obj (op vertGrid)) :
    verticalEdge y ≫ horEdge C m =
      ((y ≫ (C.obj (m : SegalGamma)).map
          (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op) ≫ (toLevels C m).app _) ≫
        (Codiagonal.levels C m).map (pairHom (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋0⦌)).op := by
  have hv : gridBottom = pairHom (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋0⦌) ≫
      pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) :=
    funext fun i ↦ by
      fin_cases i
      · exact SimplexCategory.isTerminalZero.hom_ext _ _
      · exact (Category.id_comp _).symm
  refine (Codiagonal.edgeOfSides_horEdge m _ _ (verticalEdge_meet y)).trans ?_
  rw [hv, op_comp, Functor.map_comp]
  simp only [Category.assoc]
  exact congrArg (y ≫ ·) (congrArg (_ ≫ ·)
    ((toLevels C m).naturality (pairHom (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋0⦌)).op))

/-- The square of a cell of length one over the vertical grid has a still side. -/
theorem hasStillSide_familySquare
    (y : K ⟶ ((T.obj (op ⦋1⦌)).obj (m : SegalGamma)).obj (op vertGrid)) (t : K _⦋0⦌) :
    HasStillSide ((familySquare y).app (op ⦋0⦌) t) :=
  ⟨_, congrArg SSet.π₀.mk (app_eq_of_comp_eq
    (show familySquare y ≫ horEdge (T.obj (op ⦋1⦌)) m = _ from verticalEdge_horEdge y) t)⟩

/-- **Squares of slabs have still sides.** -/
theorem hasStillSide_cubeSquare {Z : Canon.GammaSpace.{0} 3}
    (c : CubeCells (firstTwo.obj Z) m K) (t : K _⦋0⦌) :
    HasStillSide ((cubeSquare c).app (op ⦋0⦌) t) := by
  delta cubeSquare
  exact hasStillSide_familySquare (T := levels Z) (cubeLevel c) t

end FusionFieldTheory.CosliceTwo
