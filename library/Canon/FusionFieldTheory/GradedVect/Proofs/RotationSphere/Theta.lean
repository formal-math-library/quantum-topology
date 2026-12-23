/-
The loop of one turn on the standard disc from a family of squares.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.DiscNullTurn
import Canon.FusionFieldTheory.Proofs.RotationSphere.DetectsTurnStrict

/-!
# The loop of one turn from a family of squares

The square of a cap on the standard disc lies in families of squares with the same sides in the
second direction and the same empty lower side, whose upper sides move through closed curves. If
the lifts of the circles to arrows into an object extend along such a family, it suffices to
detect the turn at any other square of the family in the same component.

## Main results

* `FusionFieldTheory.RotationSphere.isNullTurn_discFibreEvaluation_of_family`: **the criterion.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits HigherCat
  HigherBord Canon.Bordism CobordismLow
open CobordismLow.Local (unitIndex part boundary model)
open CobordismLow.DimensionTwo.DualPart
open HigherCat.Bridge (pinned pinnedι isSegalSpace_pinned_row)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.TwoDim

noncomputable section

namespace FusionFieldTheory.RotationSphere

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)
  (u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C)) _⦋0⦌)

set_option backward.isDefEq.respectTransparency false

/-- The pinned lower side is the only one with the corners of `c` over the empty curve. -/
theorem eq_const_of_emptyArrow
    {a : ((pinned (diagramCells (model C)) _⦋1⦌) _⦋0⦌) _⦋0⦌}
    {c : ((pinned (diagramCells (model C)) _⦋0⦌) _⦋1⦌ ⊗
      (pinned (diagramCells (model C)) _⦋0⦌) _⦋1⦌) _⦋0⦌}
    {τ : circles ⟶ (pinned (diagramCells (model C)) _⦋1⦌) _⦋0⦌}
    (hp : lift (SSet.const a) τ ≫ (((pinnedι (diagramCells (model C))).app (op ⦋1⦌)).app (op ⦋0⦌)
        ⊗ₘ ((pinnedι (diagramCells (model C))).app (op ⦋1⦌)).app (op ⦋0⦌)) =
      circleBoundaries C u ≫ boundaryRows (model C))
    (hcorner : lift (SSet.const a) τ ≫ edgeVertices (pinned (diagramCells (model C))) =
      SSet.const ((columnVertices (pinned (diagramCells (model C)))).app _ c))
    {S : SSet.{0}} (K : S ⟶ (pinned (diagramCells (model C)) _⦋1⦌) _⦋1⦌)
    (hKc : K ≫ squareColumns (pinned (diagramCells (model C))) (op ⦋1⦌) = SSet.const c)
    (hKe : (K ≫ (pinned (diagramCells (model C)) _⦋1⦌).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) ≫
          ((pinnedι (diagramCells (model C))).app (op ⦋1⦌)).app (op ⦋0⦌) =
      SSet.const (emptyArrow C u)) :
    K ≫ (pinned (diagramCells (model C)) _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op =
      SSet.const a := by
  let W := diagramCells (model C)
  let π : S ⟶ circles := SSet.const standardCircle
  have h₁ := congrArg (π ≫ ·) (congrArg (· ≫ CartesianMonoidalCategory.fst _ _)
    (hp.trans (circleBoundaries_rows C u)))
  have h₂ := congrArg (π ≫ ·) (congrArg (· ≫ CartesianMonoidalCategory.fst _ _) hcorner)
  simp only [Category.assoc, tensorHom_fst, lift_fst_assoc, lift_fst, SSet.const_comp,
    SSet.comp_const] at h₁ h₂
  refine (isPullback_pinned_columns (Y := W) (op ⦋0⦌)).hom_ext ?_ ?_
  · rw [hKe, SSet.const_comp]
    exact h₁.symm
  · have h := congrArg (· ≫ CartesianMonoidalCategory.fst _ _)
      ((Category.assoc _ _ _).trans
        ((congrArg (K ≫ ·) (squareRows_edgeVertices (pinned W))).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hKc))))
    simp only [Category.assoc, tensorHom_fst, lift_fst_assoc, SSet.const_comp] at h
    rw [Category.assoc, h, SSet.const_comp]
    exact h₂.symm

attribute [local instance] directionAction continuousSMul_directions framesModObj framesIsModHom
  planeFramesModObj planeFramesIsModHom colouredFieldsModObj colouredFieldsIsModHom

/-- **The loop of one turn from a family of squares.** With pins and lifts `Φ` as in
`isNullTurn_discFibreEvaluation`, let pinned squares over `S` have the sides `c` and the empty
lower side, and be followed by arrows `R` into `d`. If at `s` they are the square of the strict
value on the disc and `Φ` at the standard circle, and at some `t` in the component of `s`
composition detects the turn, the loop of one turn bounds along the orbit of `v`. -/
theorem isNullTurn_discFibreEvaluation_of_family (hC : IsSymmetricMonoidalComplete C)
    (v : (fieldsFibre C u) _⦋0⦌)
    (a : ((pinned (diagramCells (model C)) _⦋1⦌) _⦋0⦌) _⦋0⦌)
    (c : ((pinned (diagramCells (model C)) _⦋0⦌) _⦋1⦌ ⊗
      (pinned (diagramCells (model C)) _⦋0⦌) _⦋1⦌) _⦋0⦌)
    (τ : circles ⟶ (pinned (diagramCells (model C)) _⦋1⦌) _⦋0⦌)
    (hc : circleBoundaries C u ≫ boundaryColumns (model C) =
      SSet.const ((((pinnedι (diagramCells (model C))).app (op ⦋0⦌)).app (op ⦋1⦌) ⊗ₘ
        ((pinnedι (diagramCells (model C))).app (op ⦋0⦌)).app (op ⦋1⦌)).app _ c))
    (hp : lift (SSet.const a) τ ≫ (((pinnedι (diagramCells (model C))).app (op ⦋1⦌)).app (op ⦋0⦌)
        ⊗ₘ ((pinnedι (diagramCells (model C))).app (op ⦋1⦌)).app (op ⦋0⦌)) =
      circleBoundaries C u ≫ boundaryRows (model C))
    (hcorner : lift (SSet.const a) τ ≫ edgeVertices (pinned (diagramCells (model C))) =
      SSet.const ((columnVertices (pinned (diagramCells (model C)))).app _ c))
    {d : ((pinned (diagramCells (model C)) _⦋1⦌) _⦋0⦌) _⦋0⦌}
    {Φ : circles ⟶ arrowsInto (pinned (diagramCells (model C)) _⦋1⦌) d}
    (hΦ : Φ ≫ hoPullback.snd _ _ = τ)
    {z : (pullback (squareBoundary (model C))
      (SSet.const ((circleBoundaries C u).app (op ⦋0⦌) standardCircle) : Δ[0] ⟶ _)) _⦋0⦌}
    (hz : SSet.π₀.mk ((strictDiscValue C u).app _ z) =
      SSet.π₀.mk ((discFibreEvaluation C u).app (op ⦋0⦌) v))
    {S : SSet.{0}} (K : S ⟶ (pinned (diagramCells (model C)) _⦋1⦌) _⦋1⦌)
    (hKc : K ≫ squareColumns (pinned (diagramCells (model C))) (op ⦋1⦌) = SSet.const c)
    (hKe : (K ≫ (pinned (diagramCells (model C)) _⦋1⦌).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) ≫
          ((pinnedι (diagramCells (model C))).app (op ⦋1⦌)).app (op ⦋0⦌) =
      SSet.const (emptyArrow C u))
    {R : S ⟶ arrowsInto (pinned (diagramCells (model C)) _⦋1⦌) d}
    (hR : R ≫ hoPullback.snd _ _ =
      K ≫ (pinned (diagramCells (model C)) _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
    {s t : S _⦋0⦌} (hst : SSet.π₀.mk s = SSet.π₀.mk t)
    (hKs : (((pinnedι (diagramCells (model C))).app (op ⦋1⦌)).app (op ⦋1⦌)).app _ (K.app _ s) =
      (pullback.fst (squareBoundary (model C)) _).app _ z)
    (hRs : R.app _ s = Φ.app (op ⦋0⦌) standardCircle)
    (hdet : ∀ (hs : edgeSource (pinned (diagramCells (model C)) _⦋1⦌) (K.app _ t) = a)
      (r : (HigherCat.mapSpace (pinned (diagramCells (model C)) _⦋1⦌)
        (edgeTarget (pinned (diagramCells (model C)) _⦋1⦌) (K.app _ t)) d) _⦋0⦌),
      (sourceIncl (pinned (diagramCells (model C)) _⦋1⦌) d _).app (op ⦋0⦌) r = R.app _ t →
        CompositionDetectsTurn (HigherCat.mapSpace.point (pinned (diagramCells (model C)) _⦋1⦌)
          (K.app _ t) hs rfl) r) :
    letI := fieldsFibreModObj C u
    IsNullTurn (orbitAt planeRotations v ≫ discFibreEvaluation C u) := by
  let W := diagramCells (model C)
  have hY : ∀ m : ℕ, SSet.KanComplex ((pinned W _⦋1⦌) _⦋m⦌) :=
    (isSegalSpace_pinned_row (Y := W) (isSegalSpace_cells_row
      (CobordismLow.Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ)) (op ⦋1⦌)).1
  have hKa := eq_const_of_emptyArrow C u hp hcorner K hKc hKe
  have hst' : edgeSource (pinned W _⦋1⦌) (K.app _ t) = a :=
    (congrArg (fun f ↦ f.app (op ⦋0⦌) t) hKa).trans (SSet.const_app_vertex _ _)
  have sq := isPullback_hoPullback_map_snd_of_eq
    (SSet.const (edgeTarget (pinned W _⦋1⦌) (K.app _ t)) : Δ[0] ⟶ (pinned W _⦋1⦌) _⦋0⦌)
    (arrowEnds (pinned W _⦋1⦌)) (lift (𝟙 _) (SSet.const d))
    (g' := SSet.const ((edgeTarget (pinned W _⦋1⦌) (K.app _ t), d) :
      ((pinned W _⦋1⦌) _⦋0⦌ ⊗ (pinned W _⦋1⦌) _⦋0⦌) _⦋0⦌))
    (by ext : 1 <;> simp [SSet.comp_const] <;> rfl)
  let r' := SSet.yonedaEquiv (sq.lift (SSet.const (R.app _ t)) (𝟙 _) (by
    rw [SSet.const_comp, Category.id_comp]
    exact congrArg SSet.const (congrArg (fun f ↦ f.app (op ⦋0⦌) t) hR)))
  have hr' : (sourceIncl (pinned W _⦋1⦌) d _).app (op ⦋0⦌) r' = R.app _ t := by
    refine SSet.yonedaEquiv_comp _ _ |>.symm.trans ?_
    exact (congrArg SSet.yonedaEquiv (sq.lift_fst _ _ _)).trans (SSet.yonedaEquiv_const _)
  refine isNullTurn_discFibreEvaluation C u hC v a c τ hc hp hcorner hΦ hz
    fun k hs ht hk hkc r hr ↦ CompositionDetectsTurn.of_strictFamily hY K hKa hR hst.symm rfl ?_
      hst' rfl hs ht hr' (hr.trans hRs.symm) (hdet hst' r' hr')
  refine eq_of_const_eq ((isPullback_pinned_columns (Y := W) (op ⦋1⦌)).hom_ext ?_ ?_)
  · rw [SSet.const_comp, SSet.const_comp, hk, hKs]
  · rw [SSet.const_comp, SSet.const_comp, hkc]
    exact congrArg SSet.const
      ((congrArg (fun f ↦ f.app (op ⦋0⦌) s) hKc).trans (SSet.const_app_vertex _ _))

end FusionFieldTheory.RotationSphere
