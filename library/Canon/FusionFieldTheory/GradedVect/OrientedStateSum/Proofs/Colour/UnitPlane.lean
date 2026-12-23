/-
The theory of the plane at a parameter of a family of squares.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.UnitCap
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.ArcMemberAt

/-!
# The theory of the plane at a parameter

A family of theories of curves which is a point on the empty curves is that point there at each
parameter, so it has a theory of bordisms without critical points at each parameter. When a family
of squares over its sides carries a unit at a parameter over the triangle on the top of the
boundary of the cap of that theory, a theory of the plane there has its square joined to the
square of the family over the sides.

## Main results

* `FusionFieldTheory.Colour.exists_planeEdge_of_isUnitSquare`: **the theory of the plane.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  HigherBord Canon.Bordism
open HigherCat hiding cellIndex pinned
open CobordismLow.Opens (fieldBord)
open CobordismLow.Local (model toPoint)
open CobordismLow.Slices (directionSimplices forgetLast)
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Values (planeCapBoundary)
open FusionFieldTheory.RotationSphere
open FusionFieldTheory.TwoDim
open Canon (mapSpace)

noncomputable section

namespace FusionFieldTheory.Colour

set_option backward.isDefEq.respectTransparency false

/-- The value of a pair of maps at a vertex. -/
theorem lift_app_vertex {A B X : SSet.{0}} (f : X ⟶ A) (g : X ⟶ B) (x : X _⦋0⦌) :
    (lift f g).app (op ⦋0⦌) x = (f.app (op ⦋0⦌) x, g.app (op ⦋0⦌) x) :=
  rfl

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {K : SSet.{0}}
  {w : K ⟶ coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C)}
  {point : TwoDim.pointDiagram ⟶ model C}

/-- A family which is a point on the empty curves is that point there at each parameter. -/
theorem emptyCurves_strictHom_app
    (hW : Functor.whiskerRight emptyCurves.ι (tensorRight K) ≫ strictHom (familyTheory w) =
      Canon.mapSpace.proj _ K ≫ toPoint emptyCurves.toDiagram ≫ point) (t₀ : K _⦋0⦌) :
    emptyCurves.ι ≫ strictHom (w.app (op ⦋0⦌) t₀) = toPoint emptyCurves.toDiagram ≫ point := by
  rw [← CircleValue.strictHom_familyTheory_point t₀ w]
  refine NatTrans.ext (funext fun d ↦ ?_)
  have h := congrArg ((CircleValue.familyPoint t₀ emptyCurves.toDiagram).app d ≫ ·)
    (NatTrans.congr_app hW d)
  refine Eq.trans ?_ (h.trans ?_)
  · refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    refine congrArg (· ≫ _) ?_
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp [CircleValue.familyPoint]
    · simp [CircleValue.familyPoint]
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (lift_fst _ _)).trans
      (Category.id_comp _))

/-- **The theory of the plane at a parameter.** Over a family of theories of curves which is a
point on the empty curves let a family of squares have the sides of the square of the cap. Then at
a parameter there is a theory without critical points such that, when the square there carries a
unit over the triangle on the top of the boundary of its cap, a theory of the plane over the
theory of curves has its square joined to the square there over the sides. -/
theorem exists_planeEdge_of_isUnitSquare (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    (hW : Functor.whiskerRight emptyCurves.ι (tensorRight K) ≫ strictHom (familyTheory w) =
      Canon.mapSpace.proj _ K ≫ toPoint emptyCurves.toDiagram ≫ point)
    (s : directionSimplices _⦋0⦌) (σ : K ⟶ ((diagramCells (model C)) _⦋1⦌) _⦋1⦌)
    (hc : σ ≫ squareColumns (diagramCells (model C)) (op ⦋1⦌) =
      lift (SSet.const (pointCell point 0 1)) (SSet.const (pointCell point 0 1)))
    (hrows : σ ≫ squareRows (diagramCells (model C)) =
      lift (SSet.const (pointCell point 1 0))
        (lift (SSet.const ((topCut.app (op ⦋0⦌) (cornerSquare s)).1)) (𝟙 K) ≫
          (strictHom (familyTheory w)).app (CobordismLow.Local.Index.mk 1 (cellIndex 1 0))))
    (t₀ : K _⦋0⦌) :
    ∃ g : planeRegular.toDiagram ⟶ model C,
      emptyPlane.ι ≫ g = toPoint emptyPlane.toDiagram ≫ point ∧
      planeInclusion ≫ g = Functor.whiskerLeft forgetLast planeSlice ≫ forgetColour ≫
        strictHom (w.app (op ⦋0⦌) t₀) ∧
      regularFields ≫ g = forgetColour ≫ strictHom (w.app (op ⦋0⦌) t₀) ∧
      (IsUnitSquare
          (isSegalSpace_cells_row
            (CobordismLow.Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ))
          (isSegalSpace_cells_column
            (CobordismLow.Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ))
          (σ.app (op ⦋0⦌) t₀)
          (boundaryTop ((mapSpace.precomp (planeCapBoundary s) (model C)).app (op ⦋0⦌)
            (mapSpace.ofHom g))) →
        ∃ t : fieldBord (frameType 2 2) ⟶ model C, planeRegular.ι ≫ t = g ∧
          (restrictFields C).app (op ⦋0⦌) ((Bridge.coherentNatIso (fieldBord (frameType 2 2))
              (Functor.uncurry.obj C)).inv.app (op ⦋0⦌) (mapSpace.ofHom t)) =
            (forgetColourTheory C).app (op ⦋0⦌) (w.app (op ⦋0⦌) t₀) ∧
          ∃ P : SSet.Edge (σ.app (op ⦋0⦌) t₀) ((idleValue t).app (op ⦋0⦌) (cornerSquare s)),
            (squareRim (model C)).app (op ⦋1⦌) P.edge =
              (Rims (model C)).σ 0
                ((squareRim (model C)).app (op ⦋0⦌) (σ.app (op ⦋0⦌) t₀))) := by
  have hu := emptyCurves_strictHom_app hW t₀
  obtain ⟨g, π, hπ, -, he, hcut, hreg⟩ := exists_selectedTheory hC
    (u := w.app (op ⦋0⦌) t₀) (p := mapSpace.ofHom point) (by
      rw [← ofHom_strictHom, mapSpace.precomp_ofHom, mapSpace.precomp_ofHom, hu])
  obtain rfl := mapSpace.ofHom_injective hπ
  refine ⟨g, he, hcut, hreg, fun hU ↦ exists_capEdge_of_isUnitSquare hC hD he hcut hreg ?_ ?_ hU⟩
  · rw [← NatTrans.comp_app_apply, hc, lift_app_vertex, SSet.const_app_vertex]
  · rw [← NatTrans.comp_app_apply, hrows, ← CircleValue.strictHom_familyTheory_point t₀ w]
    refine (lift_app_vertex _ _ _).trans (congrArg₂ Prod.mk (SSet.const_app_vertex _ _) ?_)
    let d := CobordismLow.Local.Index.mk 1 (cellIndex 1 0)
    change ((strictHom (familyTheory w)).app d).app (op ⦋0⦌) _ =
      ((strictHom (familyTheory w)).app d).app (op ⦋0⦌)
        (((CircleValue.familyPoint t₀ _).app d).app (op ⦋0⦌) _)
    refine congrArg (((strictHom (familyTheory w)).app d).app (op ⦋0⦌)) ?_
    exact (lift_app_vertex _ _ _).trans ((congrArg₂ Prod.mk (SSet.const_app_vertex _ _)
      (SSet.const_app_vertex t₀ _).symm).trans (lift_app_vertex _ _ _).symm)

end FusionFieldTheory.Colour
