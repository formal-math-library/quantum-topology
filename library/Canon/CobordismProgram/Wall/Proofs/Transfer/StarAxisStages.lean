import Canon.CobordismGeneral.Generation.Proofs.Legs.AxisMarkingStages
import Canon.CobordismGeneral.Generation.Proofs.Legs.StarLinks
import Canon.CobordismProgram.Wall.Proofs.Transfer.StarAxis
import Canon.CobordismProgram.Wall.Proofs.Transfer.StarLinks

/-!
# Stages by models across the wall

Deformations of the stars with their fold on the wall by models across the wall keep the classes
when they have the slope at births and the signs of the slope of the charts.  So a stage of the
star part whose models are across the wall on these stars is a link there.  Retracting its end
onto the birth time and moving the birth to time zero are again such stages, and lead to constant
data along the axis.

## Main results

* `CobordismProgram.Transfer.keepsFoldClasses_axisModelSweep`: the deformations keep the classes.
* `CobordismProgram.Transfer.foldLink_of_isAxisStage`: a stage is a link.
* `CobordismProgram.Transfer.isWallAxis_retracting`, `isWallAxis_centring`: the next stages.
* `CobordismProgram.Transfer.transGen_centred`: a path reaches constant data along the axis.
-/

open CategoryTheory Simplicial Opposite Set Function Canon Canon.Bordism HigherCat CobordismLow
open CobordismLow.Opens (fieldBord)
open CobordismLow.Sites (Sweep spanFold)
open CobordismGeneral (labelType CriticalData HasCriticalPointsIn)
open CobordismGeneral.Generation (AxisModel IsAxisBirth IsAxisChange IsAxisStage IsAxisLine
  BirthChart starPart starChart axisModelSweep lastTwoGrid atTime)
open Relation (TransGen)
open scoped unitInterval

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Transfer

variable {j : ℕ} {p : Fin (j + 2)} {d : Local.Index (j + 2)}

section Sweep

variable {A : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (foldStarPart p d : SSet.{0}).obj L → AxisModel
    (Canon.TopologicalSimplex L.unop.len × I) (fun r ↦ (d.2.unop r).len)
    (Bridge.toCanonGamma.obj d.1).card}
  (hA : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (foldStarPart p d : SSet.{0}).obj L),
    IsAxisBirth p (Relative.AxisData p) (A x))
  (hface : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : (foldStarPart p d : SSet.{0}).obj L),
    ∃ Ψ, IsAxisChange p ((A x).comap ((Canon.TopologicalSimplex.map f.unop).prodMap
      (ContinuousMap.id I))) (A ((foldStarPart p d : SSet.{0}).map f x)) Ψ)

/-- **Deformations by models across the wall keep the classes** when they have the slope at births
and keep the signs of the slope of the charts. -/
theorem keepsFoldClasses_axisModelSweep
    (hW : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (foldStarPart p d : SSet.{0}).obj L),
      IsWallAxis p (A x))
    (hbirth : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (foldStarPart p d : SSet.{0}).obj L) (s),
      ∀ X ∈ spanFold (lastTwoGrid (A x).grid) (A x).profile s,
        deriv (fun Y ↦ (A x).profile (Y, s)) X = 0 → (A x).profileSecond (X, s) = 0 →
          (CobordismGeneral.ofJet ((A x).axisDataAt p (X, s) 0)).IsBirthSlope (p : ℕ))
    (hrise : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (foldStarPart p d : SSet.{0}).obj L) (q),
      (∀ X ∈ (starChart (foldStar x)).foldSet q.1,
        deriv (fun Y ↦ (starChart (foldStar x)).profile (Y, q.1)) X ≠ 0) →
          ∀ X ∈ spanFold (lastTwoGrid (A x).grid) (A x).profile q,
            deriv (fun Y ↦ (A x).profile (Y, q)) X ≠ 0)
    (hfall : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (foldStarPart p d : SSet.{0}).obj L) (q),
      (∃ X ∈ (starChart (foldStar x)).foldSet q.1,
        deriv (fun Y ↦ (starChart (foldStar x)).profile (Y, q.1)) X < 0) →
          ∃ X ∈ spanFold (lastTwoGrid (A x).grid) (A x).profile q,
            deriv (fun Y ↦ (A x).profile (Y, q)) X < 0) :
    KeepsFoldClasses (axisModelSweep (fun _ x ↦ (hA x).toIsAxisModel) hface) := by
  refine keepsFoldClasses_of_charts fun L x C b w ↦
    ⟨(hA x).hasCriticalPointsIn (a := ⦋b⦌) w (fun _ h ↦ h.1)
        (CobordismGeneral.Generation.isOpenCondition_isAllowed _).isKernelDetermined (hbirth x),
      (hW x).hasCollar_family (hA x) (a := ⦋b⦌) w, (hW x).foldOnWall_family (hA x) (a := ⦋b⦌) w,
      (hA x).birthChart (a := ⦋b⦌) w, fun s ↦ ?_⟩
  set K := starChart (foldStar x)
  have eprof : (fun Y ↦ ((hA x).birthChart (a := ⦋b⦌) w).profile (Y, s)) =
      fun Y ↦ (A x).profile (Y, w s) :=
    funext fun Y ↦ (hA x).profile_birthChart (a := ⦋b⦌) w (Y, s)
  rw [eprof]
  refine ⟨fun hno X hX ↦ hrise x (w s) (fun Y hY ↦
    ((C.deriv_profile_eq K (K.fold_congr C hY).1).trans_ne (hno Y (K.fold_congr C hY).1) :)) X
      (((hA x).foldSet_birthChart (a := ⦋b⦌) w s).le hX), fun ⟨Y, hY, hd⟩ ↦ ?_⟩
  obtain ⟨X, hX, hd'⟩ := hfall x (w s) ⟨Y, (C.fold_congr K hY).1,
    (C.deriv_profile_eq K hY).trans_lt hd⟩
  exact ⟨X, ((hA x).foldSet_birthChart (a := ⦋b⦌) w s).ge hX, hd'⟩

end Sweep

variable {R : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (starPart p (Relative.AxisData p) d : SSet.{0}).obj L →
    AxisModel (Canon.TopologicalSimplex L.unop.len × I) (fun r ↦ (d.2.unop r).len)
      (Bridge.toCanonGamma.obj d.1).card}
  (hR : IsAxisStage R)
  (hW : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (foldStarPart p d : SSet.{0}).obj L),
    IsWallAxis p (R (foldStar x)))
include hR hW

/-- **A stage across the wall is a link** from its start to its end. -/
theorem foldLink_of_isAxisStage :
    FoldLink (fun _ x ↦ hR.initial (foldStar x) : FoldValues p d)
      fun _ x ↦ hR.terminal (foldStar x) :=
  ⟨axisModelSweep (K := (foldStarPart p d : SSet.{0}))
      (A := fun _ x ↦ R (foldStar x)) (fun _ x ↦ (hR.birth (foldStar x)).toIsAxisModel)
      fun _ _ f x ↦ (hR.face f (foldStar x)).imp fun _ h ↦ h.toIsAxisChange,
    keepsFoldClasses_axisModelSweep (fun _ x ↦ hR.birth (foldStar x)) _ hW
      (fun _ x ↦ hR.slope (foldStar x)) (fun _ x ↦ hR.rise (foldStar x))
      fun _ x ↦ hR.fall (foldStar x),
    fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- The retraction of the end of such a stage is across the wall. -/
theorem isWallAxis_retracting ⦃L : SimplexCategoryᵒᵖ⦄
    (x : (foldStarPart p d : SSet.{0}).obj L) : IsWallAxis p (hR.retracting (foldStar x)) :=
  ((hW x).comap (atTime 1)).retraction (hR.birth_end (foldStar x))

/-- So is its move to time zero. -/
theorem isWallAxis_centring ⦃L : SimplexCategoryᵒᵖ⦄
    (x : (foldStarPart p d : SSet.{0}).obj L) : IsWallAxis p (hR.centring (foldStar x)) :=
  ((hW x).comap (atTime 1)).translation (hR.birth_end (foldStar x)) _ _

/-- **A path to the start of such a stage reaches constant data along the axis.** -/
theorem transGen_centred
    (h : TransGen FoldLink (fun _ x ↦ x.1 : FoldValues p d)
      fun _ x ↦ hR.initial (foldStar x)) :
    TransGen FoldLink (fun _ x ↦ x.1 : FoldValues p d) fun _ x ↦
      ((hR.isAxisStage_retracting fun _ ↦ Iff.rfl).isAxisStage_centring).terminal
        (foldStar x) := by
  have h₂ := hR.isAxisStage_retracting (Q := Relative.AxisData p) fun _ ↦ Iff.rfl
  have hW₂ := isWallAxis_retracting hR hW
  have e₂ : (fun _ x ↦ h₂.initial (foldStar x) : FoldValues p d) =
      fun _ x ↦ hR.terminal (foldStar x) :=
    funext fun L ↦ funext fun x ↦ hR.retracting_start (fun _ ↦ Iff.rfl) (foldStar x)
  have e₃ : (fun _ x ↦ h₂.isAxisStage_centring.initial (foldStar x) : FoldValues p d) =
      fun _ x ↦ h₂.terminal (foldStar x) :=
    funext fun L ↦ funext fun x ↦ h₂.centring_start (foldStar x)
  have t₁ := h.tail (foldLink_of_isAxisStage hR hW)
  rw [← e₂] at t₁
  have t₂ := t₁.tail (foldLink_of_isAxisStage h₂ hW₂)
  rw [← e₃] at t₂
  exact t₂.tail (foldLink_of_isAxisStage h₂.isAxisStage_centring (isWallAxis_centring h₂ hW₂))

end CobordismProgram.Transfer
