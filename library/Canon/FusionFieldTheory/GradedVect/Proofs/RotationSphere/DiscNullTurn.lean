/-
The loop of one turn along the values of rotated theories on the standard disc.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.SquareBoundary
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Edges
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.DiscArrows
import Canon.FusionFieldTheory.Proofs.RotationSphere.MovedCells
import Canon.FusionFieldTheory.Proofs.RotationSphere.MovingBoundary

/-!
# The loop of one turn read on the standard disc

The orbit of a point of the fibre over a theory without colours, read at the standard disc, moves
to a constant through discs whose boundaries follow the values of the theory on the circles
without colours of the turned discs. With pins of their constant sides and bottom, let the upper
sides lift, over the circles, to arrows into an object with which composition detects the turn at
the value on the disc. Then the loop of one turn bounds along the orbit.

## Main definitions

* `FusionFieldTheory.RotationSphere.strictDiscValue`: a square with the standard boundary as a
  value on the disc.

## Main results

* `FusionFieldTheory.RotationSphere.isNullTurn_discFibreEvaluation`: the criterion.
* `FusionFieldTheory.RotationSphere.exists_triangle_of_isNullTurn_orbit`: the triangle.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits HigherCat
  HigherBord HomotopicalAlgebra Canon.Bordism CobordismLow
open CobordismLow.Local (unitIndex Index part boundary model)
open CobordismLow.DimensionTwo.DualPart
open HigherCat.Bridge (pinned pinnedι)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (Directions colouredFields forgetLast)
open FusionFieldTheory.TwoDim
open Canon (mapSpace)
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory.RotationSphere

/-- The loop of one turn bounding along an orbit, as a triangle. -/
theorem exists_triangle_of_isNullTurn_orbit {X K : SSet.{0}} [ModObj planeRotations X]
    (z : X _⦋0⦌) (m : X ⟶ K) (h : IsNullTurn (orbitAt planeRotations z ≫ m)) :
    ∃ s : K _⦋2⦌, K.δ 0 s = K.σ 0 (m.app _ z) ∧
      K.δ 1 s = m.app _ (smulApp planeRotations _ rotationLoop (X.σ 0 z)) ∧
      K.δ 2 s = K.σ 0 (m.app _ z) := by
  have h₀ : (orbitAt planeRotations z ≫ m).app (op ⦋0⦌) (oneApp planeRotations _) =
      m.app _ z := by
    exact congrArg (m.app (op ⦋0⦌)) ((orbitAt_app_zero z _).trans (oneApp_smulApp _ _ z))
  have h₁ : (orbitAt planeRotations z ≫ m).app (op ⦋1⦌) rotationLoop =
      m.app _ (smulApp planeRotations _ rotationLoop (X.σ 0 z)) :=
    congrArg (fun b => m.app (op ⦋1⦌) (smulApp planeRotations _ rotationLoop (X.map b z)))
      (congrArg Quiver.Hom.op (Subsingleton.elim _ _))
  obtain ⟨s, e₀, e₁, e₂⟩ := (isNullTurn_iff _).1 h
  exact ⟨s, e₀.trans (congrArg _ h₀), e₁.trans h₁, e₂.trans (congrArg _ h₀)⟩

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)
  (u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C)) _⦋0⦌)

/-- Transformations out of the square as squares of cells of the cobar construction. -/
abbrev discSquareIso : coherentNat (CobordismLow.Local.corep discIndex) (Functor.uncurry.obj C) ≅
    ((diagramCells (model C)) _⦋1⦌) _⦋1⦌ :=
  Bridge.coherentNatIso (CobordismLow.Local.corep discIndex) (Functor.uncurry.obj C) ≪≫
    unitValue (model C)

/-- The boundary of the standard disc, among the boundaries of squares. -/
theorem coherentNatIso_standardBoundary :
    (Bridge.coherentNatIso (part (boundary 1 unitIndex)).toDiagram (Functor.uncurry.obj C)).hom.app
        (op ⦋0⦌) ((boundaryFamily ((forgetColourTheory C).app (op ⦋0⦌) u)
        (coherentNat.pair discRim.boundaryCurves discRim.boundaryCurves_natural _)).app (op ⦋0⦌)
          standardDiscVertex) =
      (circleBoundaries C u).app (op ⦋0⦌) standardCircle := by
  exact congrArg _ (circleBoundary_standardCircle C u).symm

/-- The boundary of a square of cells, for transformations. -/
theorem discSquareIso_squareBoundary :
    (discSquareIso C).hom ≫ squareBoundary (model C) =
      coherentNat.precomp (part (boundary 1 unitIndex)).ι (Functor.uncurry.obj C) ≫
        (Bridge.coherentNatIso (part (boundary 1 unitIndex)).toDiagram
          (Functor.uncurry.obj C)).hom := by
  rw [Bridge.precomp_coherentNatIso]
  simp only [discSquareIso, Iso.trans_hom, Category.assoc, squareBoundary, Iso.hom_inv_id_assoc]

/-- A square with the standard boundary has this boundary as a transformation. -/
theorem discSquareIso_inv_precomp :
    pullback.fst (squareBoundary (model C)) (SSet.const ((circleBoundaries C u).app (op ⦋0⦌)
        standardCircle) : Δ[0] ⟶ _) ≫
        (discSquareIso C).inv ≫
          coherentNat.precomp (part (boundary 1 unitIndex)).ι (Functor.uncurry.obj C) =
      SSet.const ((boundaryFamily ((forgetColourTheory C).app (op ⦋0⦌) u)
        (coherentNat.pair discRim.boundaryCurves discRim.boundaryCurves_natural _)).app (op ⦋0⦌)
          standardDiscVertex) := by
  refine (cancel_mono (Bridge.coherentNatIso (part (boundary 1 unitIndex)).toDiagram
    (Functor.uncurry.obj C)).hom).1 ?_
  rw [Category.assoc, Category.assoc, ← discSquareIso_squareBoundary, Iso.inv_hom_id_assoc,
    pullback.condition, SSet.const_comp, SSet.comp_const, coherentNatIso_standardBoundary]

/-- A square with the standard boundary as a value on the disc. -/
def strictDiscValue :
    pullback (squareBoundary (model C)) (SSet.const ((circleBoundaries C u).app (op ⦋0⦌)
        standardCircle) : Δ[0] ⟶ _) ⟶
      hoPullback (hoPullback.snd (coherentNat.precomp (part (boundary 1 unitIndex)).ι
        (Functor.uncurry.obj C)) (𝟙 _))
        (SSet.const ((boundaryFamily ((forgetColourTheory C).app (op ⦋0⦌) u)
        (coherentNat.pair discRim.boundaryCurves discRim.boundaryCurves_natural _)).app (op ⦋0⦌)
          standardDiscVertex) : Δ[0] ⟶ _) :=
  hoPullback.lift
    (a := pullback.fst _ _ ≫ (discSquareIso C).inv ≫
      hoPullback.lift (a := 𝟙 _)
        (b := coherentNat.precomp (part (boundary 1 unitIndex)).ι (Functor.uncurry.obj C))
        (f := coherentNat.precomp (part (boundary 1 unitIndex)).ι (Functor.uncurry.obj C))
        (g := 𝟙 _) (by simp))
    (b := pullback.snd _ _)
    (by rw [Category.assoc, Category.assoc, hoPullback.lift_snd, discSquareIso_inv_precomp,
      SSet.comp_const])

attribute [local instance] directionAction continuousSMul_directions framesModObj framesIsModHom
  planeFramesModObj planeFramesIsModHom colouredFieldsModObj colouredFieldsIsModHom

/-- **The loop of one turn on the standard disc.** Let `a`, `τ` be pins of the bottom and of the
values on the circles, with the corners of the pins `c` of the two sides, as
`exists_discPins` gives. If `Φ` lifts `τ` to arrows into `d` and composition with its value at
the standard circle detects the turn at the pinned square of a strict value `z` of `v` on the
disc, the
loop of one turn bounds along the orbit of `v` read on the disc. -/
theorem isNullTurn_discFibreEvaluation (hC : IsSymmetricMonoidalComplete C)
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
    (hdet : ∀
      (k : ((pinned (diagramCells (model C)) _⦋1⦌) _⦋1⦌) _⦋0⦌)
      (hs : edgeSource (pinned (diagramCells (model C)) _⦋1⦌) k = a)
      (ht : edgeTarget (pinned (diagramCells (model C)) _⦋1⦌) k =
        τ.app (op ⦋0⦌) standardCircle)
      (_ : (((pinnedι (diagramCells (model C))).app (op ⦋1⦌)).app (op ⦋1⦌)).app _ k =
        (pullback.fst (squareBoundary (model C)) _).app _ z)
      (_ : (squareColumns (pinned (diagramCells (model C))) (op ⦋1⦌)).app _ k = c)
      (r : (HigherCat.mapSpace (pinned (diagramCells (model C)) _⦋1⦌)
        (τ.app (op ⦋0⦌) standardCircle) d) _⦋0⦌),
      (sourceIncl (pinned (diagramCells (model C)) _⦋1⦌) d
          (τ.app (op ⦋0⦌) standardCircle)).app (op ⦋0⦌) r = Φ.app (op ⦋0⦌) standardCircle →
        CompositionDetectsTurn
          (HigherCat.mapSpace.point (pinned (diagramCells (model C)) _⦋1⦌) k hs ht) r) :
    letI := fieldsFibreModObj C u
    IsNullTurn (orbitAt planeRotations v ≫ discFibreEvaluation C u) := by
  let _ := fieldsFibreModObj C u
  have hK : ∀ d, SSet.KanComplex ((Functor.uncurry.obj C).obj d) :=
    fun d ↦ (hC.2 d.1).2.1 d.2.unop
  have hT := CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hF := CobordismLow.Local.isInjectivelyFibrant_model hT
  have hZ := CobordismLow.Local.isSymmetricMonoidalComplete_curry_model hC
  have := fibration_squareBoundary hF
  have (X : CobordismLow.Local.Diagram 2) :
      SSet.KanComplex (coherentNat X (Functor.uncurry.obj C)) := Bridge.kanComplex_coherentNat X hK
  have (X : CobordismLow.Local.Diagram 2) : SSet.KanComplex (mapSpace X (model C)) :=
    Canon.mapSpace.kanComplex hF
  obtain ⟨Ψ, hΨ, hfib⟩ := exists_movedCells
    (coherentNat.precomp (part (boundary 1 unitIndex)).ι (Functor.uncurry.obj C))
    (squareBoundary (model C)) (discSquareIso C) (Bridge.coherentNatIso _ _)
    (discSquareIso_squareBoundary C)
  obtain ⟨Ψ₀, hΨ₀, hΨ₀i, hΨ₀s⟩ := hfib _ _ (coherentNatIso_standardBoundary C u)
  obtain ⟨H, hH₀, hH₁, hH⟩ := exists_homotopy_orbit_discRim C u v
  have hHs : (H ≫ Ψ) ≫ hoPullback.snd (squareBoundary (model C)) (𝟙 _) =
      circleTrack ≫ circleBoundaries C u := by
    rw [Category.assoc, hΨ, ← Category.assoc, hH, Category.assoc, circleTrack, circleBoundaries,
      Category.assoc, ← Category.assoc toCircles, toCircles_circleBoundary]
    rfl
  have := kanComplex_stdSimplex_zero.{0}
  have := kanComplex_hoPullback
    (coherentNat.precomp (part (boundary 1 unitIndex)).ι (Functor.uncurry.obj C)) (𝟙 _)
  have := kanComplex_hoPullback (hoPullback.snd (coherentNat.precomp
      (part (boundary 1 unitIndex)).ι (Functor.uncurry.obj C)) (𝟙 _))
    (SSet.const ((boundaryFamily ((forgetColourTheory C).app (op ⦋0⦌) u)
        (coherentNat.pair discRim.boundaryCurves discRim.boundaryCurves_natural _)).app (op ⦋0⦌)
          standardDiscVertex) : Δ[0] ⟶ _)
  have := (isSegalSpace_cells_row hZ (1 : ℕ) (op ⦋1⦌)).kanComplex_obj (op ⦋1⦌)
  have := kanComplex_hoPullback (squareBoundary (model C))
    (SSet.const ((circleBoundaries C u).app (op ⦋0⦌) standardCircle) : Δ[0] ⟶ _)
  refine IsNullTurn.of_comp hΨ₀ (isNullTurn_of_movingBoundary
    (isSegalSpace_cells_row hZ (1 : ℕ)) (isHomotopyPullback_boundary hF hZ) _
    (squareBoundary_rows _) (squareBoundary_columns _) a c (H ≫ Ψ) (circleTrack ≫ τ)
    (by rw [hHs, Category.assoc, hc, SSet.comp_const])
    (by rw [hHs, Category.assoc, ← hp, ← Category.assoc, comp_lift, SSet.comp_const])
    (by
      rw [← SSet.comp_const circleTrack a, ← comp_lift, Category.assoc, hcorner, SSet.comp_const])
    (Φ := circleTrack ≫ Φ) (by rw [Category.assoc, hΦ])
    (congrArg (fun t ↦ t.app (op ⦋0⦌) standardCircle) hΦ)
    (by rw [← Category.assoc, ι₀_circleTrack, SSet.const_comp]; rfl)
    (by rw [← Category.assoc, ι₁_circleTrack, SSet.const_comp]; rfl)
    (x := Ψ₀.app _ ((discFibreEvaluation C u).app (op ⦋0⦌) v)) ?_ ?_ (z := z) ?_ hdet)
  · rw [← Category.assoc, hH₀]
    simp only [Category.assoc, hΨ₀i]
  · rw [← Category.assoc, hH₁, Category.assoc, ← hΨ₀i, ← Category.assoc, SSet.const_comp]
  · refine (congrArg SSet.π₀.mk (congrArg (fun t ↦ t.app (op ⦋0⦌) z)
      (hΨ₀s (discSquareIso_inv_precomp C u)))).symm.trans (((SSet.mapπ₀_mk Ψ₀ _).symm.trans
        ((congrArg _ hz).trans (SSet.mapπ₀_mk Ψ₀ _))).trans (congrArg SSet.π₀.mk ?_))
    exact congrArg (fun q ↦ Ψ₀.app (op ⦋0⦌) ((discFibreEvaluation C u).app (op ⦋0⦌) q))
      ((orbitAt_app_zero v _).trans (oneApp_smulApp _ _ v)).symm

end FusionFieldTheory.RotationSphere
