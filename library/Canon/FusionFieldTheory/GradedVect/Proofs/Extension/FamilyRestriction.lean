/-
One collapsed family of lifts whose restrictions give the boundaries along all maps of parameters.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.CollapsedBoundary
import Canon.FusionFieldTheory.Proofs.Extension.RowTarget

/-!
# The collapsed family and its restrictions

The boundaries of a family of lifts in the power by all its parameters are joined to boundaries
on collapsed curves. Restricting these to any map of parameters gives strict boundaries on
collapsed curves in that power. So all these boundaries come from one family, and their values
on rows are images of its values.

## Main results

* `FusionFieldTheory.Extension.isStrictBoundary_restriction`: restrictions are strict.
* `FusionFieldTheory.Extension.exists_collapsedRestrictions`: **the collapsed family.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits HigherBord Canon.Bordism
open HigherCat hiding cellIndex mapSpace
open CobordismLow
open CobordismLow.DimensionOne (constPower)
open CobordismLow.DimensionTwo.DualPart (cellIndex)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.CircleValue (curves joinCurves collapsedCurves collapse headRestrict
  tailRestrict pointFrom unitVertices rowTrack cylinderStart cylinderStop cylinderProj)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels colLevels joinIndex)
open FusionFieldTheory.TwoDim (emptyCurves pointDiagram)

noncomputable section

namespace FusionFieldTheory.Extension

variable {S K : SSet.{0}}

/-- Constant families restrict to constant families. -/
theorem constPower_comp_pre {J : Type} [SmallCategory J] (Z : J ⥤ SSet.{0}) (l : K ⟶ S) :
    constPower Z S ≫ Functor.whiskerLeft Z (pre l) = constPower Z K :=
  NatTrans.ext (funext fun d ↦ ((curry_pre_app _ _).trans
    (congrArg curry (whiskerRight_snd _ _)) :
      Canon.constantFamilyMaps S (Z.obj d) ≫ (pre l).app (Z.obj d) =
        Canon.constantFamilyMaps K (Z.obj d)))

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {p : ((C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌}

/-- **Restrictions of strict boundaries.** Strict boundaries in a power, with head at the unit and
outer faces a theory read by constants, restrict along maps of parameters to such boundaries. -/
theorem isStrictBoundary_restriction {F : Local.Diagram 1} {φ : forgetLast ⋙ F ⟶ Local.model C}
    {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ (Local.model C ⋙ ihom S)} {m : ℕ}
    (hW : IsStrictBoundary (φ ≫ constPower (Local.model C) S) W m
      ((unitVertices C p ≫ constPower (onLevels colLevels ⋙ Local.model C) S).app
          (Local.Index.mk m (cellIndex 0 0)) ≫
        (Local.model C ⋙ ihom S).map (CircleValue.headCell m 0 0))) (l : K ⟶ S) :
    IsStrictBoundary (φ ≫ constPower (Local.model C) K)
      (W ≫ Functor.whiskerLeft _ (Functor.whiskerLeft (Local.model C) (pre l))) m
      ((unitVertices C p ≫ constPower (onLevels colLevels ⋙ Local.model C) K).app
          (Local.Index.mk m (cellIndex 0 0)) ≫
        (Local.model C ⋙ ihom K).map (CircleValue.headCell m 0 0)) := by
  have h := hW.map_target (Functor.whiskerLeft (Local.model C) (pre l))
  rw [Category.assoc, constPower_comp_pre] at h
  rwa [Category.assoc, (Functor.whiskerLeft (Local.model C) (pre l)).naturality,
    ← Category.assoc, show (unitVertices C p ≫
        constPower (onLevels colLevels ⋙ Local.model C) S).app (Local.Index.mk m (cellIndex 0 0)) ≫
        (Functor.whiskerLeft (Local.model C) (pre l)).app _ =
      (unitVertices C p ≫ constPower (onLevels colLevels ⋙ Local.model C) K).app
        (Local.Index.mk m (cellIndex 0 0)) by
      rw [← constPower_comp_pre (onLevels colLevels ⋙ Local.model C) l]
      simp only [NatTrans.comp_app, Category.assoc]
      rfl] at h

variable {π : pointDiagram ⟶ Local.model C}
  {u : (coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C)) _⦋0⦌}
  {W : joinCurves ⋙ tensorRight S ⟶ onLevels shiftLevels ⋙ Local.model C}

/-- **The collapsed family.** The boundaries of a family in the power by all its parameters are
joined, keeping first column and outer faces, to boundaries on collapsed curves all whose
restrictions along maps of parameters are strict; their outer faces are a theory `φ₀` on the
collapsed curves, and their value at the collapsed point is constant in the parameters. -/
theorem exists_collapsedRestrictions (hC : Local.IsTarget C)
    (hu : emptyCurves.ι ≫ strictHom u = toPoint emptyCurves.toDiagram ≫ π)
    (hh : W ≫ headRestrict (Local.model C) = pointFrom _ ≫ unitVertices C p)
    (ht : W ≫ tailRestrict (Local.model C) =
      Canon.mapSpace.proj joinCurves S ≫ rowTrack (strictHom u)) :
    ∃ (φ₀ : forgetLast ⋙ collapsedCurves ⟶ Local.model C ⋙ ihom S)
      (W₀ : joinIndex ⋙ collapsedCurves ⟶ onLevels shiftLevels ⋙ (Local.model C ⋙ ihom S))
      (H : joinCurves ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
        onLevels shiftLevels ⋙ (Local.model C ⋙ ihom S)),
      (Functor.whiskerLeft forgetLast collapse ≫ φ₀ =
          strictHom u ≫ constPower (Local.model C) S ∧
        W₀ ≫ headRestrict (Local.model C ⋙ ihom S) =
          pointFrom _ ≫ unitVertices C p ≫ constPower (onLevels colLevels ⋙ Local.model C) S ∧
        W₀ ≫ tailRestrict (Local.model C ⋙ ihom S) =
          Functor.whiskerRight Codiagonal.joinRight collapsedCurves ≫ φ₀) ∧
      (∀ {K : SSet.{0}} (l : K ⟶ S) (m : ℕ),
        IsStrictBoundary (strictHom u ≫ constPower (Local.model C) K)
          (Functor.whiskerLeft joinIndex collapse ≫ W₀ ≫
            Functor.whiskerLeft _ (Functor.whiskerLeft (Local.model C) (pre l))) m
          ((unitVertices C p ≫ constPower (onLevels colLevels ⋙ Local.model C) K).app
              (Local.Index.mk m (cellIndex 0 0)) ≫
            (Local.model C ⋙ ihom K).map (CircleValue.headCell m 0 0))) ∧
      cylinderStart joinCurves ≫ H = familyHom W (𝟙 S) ∧
      cylinderStop joinCurves ≫ H = Functor.whiskerLeft joinIndex collapse ≫ W₀ ∧
      H ≫ headRestrict (Local.model C ⋙ ihom S) =
        pointFrom _ ≫ unitVertices C p ≫ constPower (onLevels colLevels ⋙ Local.model C) S ∧
      H ≫ tailRestrict (Local.model C ⋙ ihom S) =
        cylinderProj joinCurves ≫ familyHom W (𝟙 S) ≫ tailRestrict (Local.model C ⋙ ihom S) ∧
      ∃ e : joinIndex ⋙ CircleValue.pointLines ⟶ onLevels shiftLevels ⋙ Local.model C,
        Functor.whiskerLeft joinIndex (pushout.inr _ _) ≫ W₀ =
          e ≫ constPower (onLevels shiftLevels ⋙ Local.model C) S := by
  obtain ⟨φ₀, W₀, H, hφ₀, hW, hH₀, hH₁, hHh, hHt, he⟩ := exists_collapsedBoundary hC hu hh ht (𝟙 S)
  refine ⟨φ₀, W₀, H, hφ₀, fun {K} l m ↦ ?_, hH₀, hH₁, hHh, hHt, he⟩
  rw [← Category.assoc]
  exact isStrictBoundary_restriction (hW m) l

end FusionFieldTheory.Extension
