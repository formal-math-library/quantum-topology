/-
The values on curves in a model as arrows of pinned rows.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.CoherentLift

/-!
# Arrows of pinned rows from curves in a model

Shifted cells over a diagram of curves in the model of a complete target, with first column at a
point and outer faces given rows, give arrows of pinned rows from the values on any curves whose
ends come from the level at no labels, with any pins of their ends, into one pinned row.

## Main definitions

* `FusionFieldTheory.CircleValue.rowBack`: a row read as a line.

## Main results

* `FusionFieldTheory.CircleValue.exists_modelArrows`: the arrows of curves in a model.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  Canon.Bordism
open HigherCat hiding cellIndex pinned
open HigherCat.Bridge (pinned pinnedι vertexApp)
open CobordismLow
open CobordismLow.Local (IsTarget model)
open CobordismLow.DimensionTwo.DualPart (cellIndex diagramCells)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (joinIndex joinRight lineIndex lineMap)
open FusionFieldTheory.RotationSphere

noncomputable section

namespace FusionFieldTheory.CircleValue

/-- A row read as a line. -/
def rowBack (r a : ℕ) : forgetLast.obj (Local.Index.mk r (cellIndex a 0)) ⟶ lineIndex r ⦋a⦌ :=
  (𝟙 (forgetLast.obj (Local.Index.mk r (cellIndex a 0))).1,
    Quiver.Hom.op fun i ↦ match i with | 0 => 𝟙 ⦋a⦌)

/-- It undoes reading a line as a row. -/
theorem rowBack_rowLine (r a : ℕ) : rowBack r a ≫ rowLine r a = 𝟙 _ := by
  refine Prod.ext (Category.comp_id _) (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
  fin_cases i
  exact Category.comp_id (𝟙 ⦋a⦌)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- **The arrows of curves in a model.** Shifted cells over a diagram of curves in the model of a
complete target give arrows of pinned rows from the values on any curves whose ends come from the
level at no labels. -/
theorem exists_modelArrows (hC : IsSymmetricMonoidalComplete C) {F : Local.Diagram 1}
    (W : joinIndex ⋙ F ⟶ Codiagonal.onLevels Codiagonal.shiftLevels ⋙ model C)
    {z : (Functor.const _).obj (𝟙_ SSet.{0}) ⟶
      Codiagonal.onLevels Codiagonal.colLevels ⋙ model C}
    (hW : W ≫ headRestrict (model C) = pointFrom _ ≫ z) {φ : forgetLast ⋙ F ⟶ model C}
    (hWt : W ≫ tailRestrict (model C) = Functor.whiskerRight joinRight F ≫ φ)
    {S : SSet.{0}} (κ : S ⟶ F.obj (lineIndex 1 ⦋1⦌))
    (ζ : Fin 2 → (F.obj (lineIndex 0 ⦋0⦌)) _⦋0⦌)
    (hκ : ∀ i : Fin 2, κ ≫ F.map (lineMap 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)) =
      SSet.const ((F.map (emptyLine ⦋0⦌)).app (op ⦋0⦌) (ζ i)))
    (y : Fin 2 → ((pinned (diagramCells (model C)) _⦋0⦌) _⦋0⦌) _⦋0⦌)
    (hy : ∀ i, (((pinnedι (diagramCells (model C))).app (op ⦋0⦌)).app (op ⦋0⦌)).app _ (y i) =
      (φ.app (Local.Index.mk 1 (cellIndex 0 0))).app (op ⦋0⦌)
        ((F.map (rowLine 1 0)).app (op ⦋0⦌) ((F.map (emptyLine ⦋0⦌)).app (op ⦋0⦌) (ζ i))))
    (τ : S ⟶ (pinned (diagramCells (model C)) _⦋1⦌) _⦋0⦌)
    (hτ : τ ≫ ((pinnedι (diagramCells (model C))).app (op ⦋1⦌)).app (op ⦋0⦌) =
      κ ≫ F.map (rowLine 1 1) ≫ φ.app (Local.Index.mk 1 (cellIndex 1 0)))
    (hτv : ∀ i : Fin 2,
      τ ≫ vertexApp (pinned (diagramCells (model C))) (op ⦋1⦌) (op ⦋0⦌) i = SSet.const (y i)) :
    ∃ (d : ((pinned (diagramCells (model C)) _⦋1⦌) _⦋0⦌) _⦋0⦌)
      (Φ : S ⟶ arrowsInto (pinned (diagramCells (model C)) _⦋1⦌) d)
      (γ : Δ[1] ⟶ (diagramCells (model C) _⦋1⦌) _⦋0⦌)
      (G : Δ[1] ⊗ S ⟶ (diagramCells (model C) _⦋2⦌) _⦋0⦌)
      (H : Δ[1] ⊗ S ⟶ (pinned (diagramCells (model C)) _⦋1⦌) _⦋0⦌),
      Φ ≫ hoPullback.snd _ _ = τ ∧
      (((pinnedι (diagramCells (model C))).app (op ⦋1⦌)).app (op ⦋0⦌)).app _ d =
        (shiftedValue W 1 0 0).app (op ⦋0⦌)
          ((F.map (lineMap 1 (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))).app (op ⦋0⦌)
            ((F.map (emptyLine ⦋0⦌)).app (op ⦋0⦌) (ζ 1))) ∧
      Φ ≫ hoPullback.fst _ _ ≫
          ((pinnedι (diagramCells (model C))).app (op ⦋1⦌)).app (op ⦋1⦌) = edgeSquare W κ ∧
      Φ ≫ hoPullback.path _ _ = MonoidalClosed.curry (lift H (SSet.const d)) ∧
      H ≫ ((pinnedι (diagramCells (model C))).app (op ⦋1⦌)).app (op ⦋0⦌) =
        G ≫ sideFace (model C) 1 1 ∧
      pathSpace.incl S 0 ≫ G = edgeTriangle W κ ∧
      pathSpace.incl S 1 ≫ G =
        edgeTriangle W κ ≫ sideFace (model C) 1 0 ≫ firstDegenerate (model C) ∧
      G ≫ sideFace (model C) 1 2 = fst _ _ ≫ γ ∧
      G ≫ sideFace (model C) 1 0 = snd _ _ ≫ edgeTriangle W κ ≫ sideFace (model C) 1 0 ∧
      H ≫ vertexApp (pinned (diagramCells (model C))) (op ⦋1⦌) (op ⦋0⦌) (1 : Fin 2) =
        SSet.const (y 1) ∧
      ∃ q : ((pinned (diagramCells (model C)) _⦋0⦌) _⦋0⦌) _⦋0⦌,
        SSet.π₀.mk q = SSet.π₀.mk (y 0) ∧
        (∀ i : Fin 2, (vertexApp (pinned (diagramCells (model C))) (op ⦋1⦌) (op ⦋0⦌) i).app _ d =
          ![q, y 1] i) ∧
        ∀ i : Fin 2, Φ ≫ hoPullback.fst _ _ ≫
            vertexApp (pinned (diagramCells (model C))) (op ⦋1⦌) (op ⦋1⦌) i =
          SSet.const (((pinned (diagramCells (model C)) _⦋0⦌).map
            (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op).app _ (![q, y 1] i)) := by
  have hT : IsTarget C := Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hZ := Local.isSymmetricMonoidalComplete_curry_model hC
  obtain ⟨q, d, Φ, γ, G, H, h₁, h₂, hd, h₃, hk, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, -, hq⟩ :=
    exists_lineArrows z (fun e ↦ congrArg (fun t ↦ NatTrans.app t e) hW) hWt
      (Local.isInjectivelyFibrant_model hT)
      (DimensionTwo.DualPart.isSegalSpace_cells_row hZ (1 : ℕ))
      (DimensionTwo.DualPart.isSegalSpace_cells_column hZ (1 : ℕ)
        (op ⦋0⦌))
      (fun a ↦ hZ.1.isWeakEquivalence_toUnit_obj_zero _) κ ζ hκ y hy τ hτ hτv
  exact ⟨d, Φ, γ, G, H, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, q, hq, hd, hk⟩

end FusionFieldTheory.CircleValue
