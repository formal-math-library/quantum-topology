import Canon.HigherFusion.Ribbon.Proofs.BeadSingular
import Canon.HigherFusion.Ribbon.Proofs.BeadCells
import Canon.HigherFusion.Ribbon.Proofs.BeadLabels
import Canon.HigherFusion.Ribbon.Proofs.Bead.LineFamilies

/-!
# The tangle with beads of an identity picture

The tangle with beads of the identity picture of a standard cell, over any parameters, consists of
the vertical lines over the centres of the gaps through the whole cell.  Each line has the colour
of its gap, the height a quarter of the last coordinate and a half, and constant frames, so as a
member of the model of tangles with beads it is labelled by constant paths of planes.

## Main definitions

* `HigherFusion.IntoSimplex.identity len θ`: the identity picture over parameters.

## Main results

* `HigherFusion.IntoSimplex.mem_beadTangle_identity`: the vertical lines.
* `HigherFusion.IntoSimplex.beadTangle_identity_colour`, `beadTangle_identity_height`,
  `beadTangle_identity_frame`: their data.
* `HigherFusion.label_beadMembers_identity`: their labels in the model.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherTangle Set
open Canon.Bordism
open TangleGeneral.Continuous
open scoped Matrix

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace HigherFusion

variable {len : Fin 3 → ℕ} {p : ℕ}

namespace IntoSimplex

variable (len) in
/-- The identity picture of a standard cell, over parameters. -/
def identity (θ : Fin (p + 1) →o Fin ((Cell.standard len).dim + 1)) :
    IntoSimplex len (Cell.standard len) p :=
  ofFramed θ ((standardPictureSets len).map (restrictOperator (Cell.standard len) θ).op (𝟙 _))

variable (θ : Fin (p + 1) →o Fin ((Cell.standard len).dim + 1))

/-- It is the inclusion of the restricted cell. -/
theorem identity_picture : (identity len θ).picture = restrictPicture (Cell.standard len) θ :=
  congrArg Subtype.val
    (Category.comp_id (BoxCell.toFramed.map (restrictOperator (Cell.standard len) θ)))

/-- Its set is the strand region. -/
theorem mem_identity_U {x : SpacePoint p} :
    x ∈ (identity len θ).picture.tube.U ↔
      (∃ σ : GapColour len, InGap σ x.1) ∧ -3 < x.1 2 ∧ x.1 2 < 4 * (len 2 : ℝ) - 1 := by
  rw [identity_picture]
  refine Iff.trans ?_ (mem_tubeSpace_standard (y := (x.1, ExtSimplex.map θ x.2)))
  refine ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩
  exact h.1 i

/-- Its map is the coordinates. -/
theorem identity_ψ {x : SpacePoint p} (hx : x ∈ (identity len θ).picture.tube.U) :
    (identity len θ).picture.tube.ψ x = x.1 := by
  rw [identity_picture] at hx ⊢
  exact indicator_of_mem hx _

/-- Its frames are one. -/
theorem identity_frame {x : SpacePoint p} (hx : x ∈ (identity len θ).picture.tube.U)
    (t : unitInterval) : (identity len θ).picture.frame x t = 1 := by
  rw [identity_picture] at hx ⊢
  exact congrFun (indicator_of_mem hx (1 : SpacePoint p → unitInterval → Matrix _ _ ℝ)) t

/-- **Its tangle is the vertical lines over the centres of the gaps.** -/
theorem mem_beadTangle_identity {x : SpacePoint p} :
    x ∈ (identity len θ).beadTangle.toTangleSimplex.points ↔ ∃ σ : GapColour len,
      x.1 0 = gapCentre σ 0 ∧ x.1 1 = gapCentre σ 1 ∧ -3 < x.1 2 ∧
        x.1 2 < 4 * (len 2 : ℝ) - 1 := by
  rw [(identity len θ).beadTangle_toFramedTangleSimplex]
  refine (identity len θ).fold.mem_tangle.trans ?_
  constructor
  · rintro ⟨hU, h0⟩
    have hU' := (Set.ext_iff.1 (identity len θ).fold_U x).1 hU
    obtain ⟨⟨σ, hσ⟩, h₁, h₂⟩ := (mem_identity_U θ).1 hU'
    have hψ := identity_ψ θ hU'
    have e := (identity len θ).fold_ψ hU' (hψ.symm ▸ hσ)
    rw [hψ] at e
    refine ⟨σ, ?_, ?_, h₁, h₂⟩
    · have := congrFun h0 0
      simp only [normalPart, e, Pi.zero_apply] at this
      exact sub_eq_zero.1 this
    · have := congrFun h0 1
      simp only [normalPart, e, Pi.zero_apply] at this
      exact sub_eq_zero.1 this
  · rintro ⟨σ, h₀, h₁, h₂, h₃⟩
    have hσ : InGap σ x.1 := fun i => by
      fin_cases i
      · simp [h₀]
      · simp [h₁]
    have hU' : x ∈ (identity len θ).picture.tube.U :=
      (mem_identity_U θ).2 ⟨⟨σ, hσ⟩, h₂, h₃⟩
    have hψ := identity_ψ θ hU'
    have e := (identity len θ).fold_ψ hU' (hψ.symm ▸ hσ)
    rw [hψ] at e
    refine ⟨(Set.ext_iff.1 (identity len θ).fold_U x).2 hU', funext fun i => ?_⟩
    simp only [normalPart, e]
    fin_cases i <;> simp [h₀, h₁]

/-- A point of the tangle is in the picture. -/
theorem mem_identity_U_of_mem {x : SpacePoint p}
    (hx : x ∈ (identity len θ).beadTangle.toTangleSimplex.points) :
    x ∈ (identity len θ).picture.tube.U := by
  obtain ⟨σ, h₀, h₁, h₂, h₃⟩ := (mem_beadTangle_identity θ).1 hx
  exact (mem_identity_U θ).2 ⟨⟨σ, fun i => by fin_cases i <;> simp [h₀, h₁]⟩, h₂, h₃⟩

/-- The colour of a line is its gap. -/
theorem beadTangle_identity_colour {x : SpacePoint p}
    (hx : x ∈ (identity len θ).beadTangle.toTangleSimplex.points) {σ : GapColour len}
    (h₀ : x.1 0 = gapCentre σ 0) (h₁ : x.1 1 = gapCentre σ 1) :
    (identity len θ).beadTangle.colour x = some σ := by
  have hU := mem_identity_U_of_mem θ hx
  rw [(identity len θ).beadTangle_toFramedTangleSimplex] at hx
  rw [(identity len θ).beadTangle_colour]
  refine (colourOn_of_mem _ hx).trans ((identity len θ).colour_of_inGap hU ?_)
  rw [identity_ψ θ hU]
  exact fun i => by fin_cases i <;> simp [h₀, h₁]

/-- The height of a line is a quarter of the last coordinate and a half. -/
theorem beadTangle_identity_height {x : SpacePoint p}
    (hx : x ∈ (identity len θ).beadTangle.toTangleSimplex.points) :
    (identity len θ).beadTangle.height x = x.1 2 / 4 + 1 / 2 := by
  have hU := mem_identity_U_of_mem θ hx
  rw [(identity len θ).beadTangle_toFramedTangleSimplex] at hx
  rw [(identity len θ).beadTangle_height]
  exact ((indicator_of_mem hx _).trans (indicator_of_mem hU _)).trans
    (congrArg (fun u : Fin 3 → ℝ => u 2 / 4 + 1 / 2) (identity_ψ θ hU))

/-- The frames of a line are one. -/
theorem beadTangle_identity_frame {x : SpacePoint p}
    (hx : x ∈ (identity len θ).beadTangle.toTangleSimplex.points) (t : unitInterval) :
    (identity len θ).beadTangle.frame x t = 1 := by
  have hU := mem_identity_U_of_mem θ hx
  have e := (identity len θ).beadTangle_toFramedTangleSimplex
  rw [e] at hx
  refine (congrArg (fun s : FramedTangleSimplex (Cell.standard len) p => s.frame x t) e).trans ?_
  refine (congrFun (indicator_of_mem hx _) t).trans ?_
  rw [PictureSimplex.pushedFrame, (identity len θ).fold_frame hU, identity_frame θ hU, mul_one]
  rw [pushThird, frameMatrix_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rowCross, planeRows_apply, cross_apply, Matrix.mulVec, dotProduct, Matrix.diagonal,
      Pi.single_apply, Matrix.vecHead, Matrix.vecTail]

end IntoSimplex

/-- A path of frames that stands still gives the standing path of planes. -/
theorem pathPlanes_eq_const (z : OneFramePath) (h : ∀ t, z.1.1.1 t = z.1.1.1 1) :
    pathPlanes z.1 = ContinuousMap.const _ (basePoint 0 2 1) :=
  ContinuousMap.ext fun t => (congrArg (fun v => normalPlane 2 1 (frameOfPair v))
    (Subtype.ext (funext fun i => congrFun (h t) i.castSucc) :
      timePair (z.1, t) = timePair (z.1, 1))).trans (pathPlanes_one_eq z)

/-- **In the model the lines have their gaps, their heights and constant paths of planes.** -/
theorem label_beadMembers_identity [TopologicalSpace (GapColour len)]
    (θ : Fin (p + 1) →o Fin ((Cell.standard len).dim + 1)) {x : SpacePoint p}
    (hx : x ∈ (IntoSimplex.identity len θ).beadTangle.toTangleSimplex.points) {σ : GapColour len}
    (h₀ : x.1 0 = gapCentre σ 0) (h₁ : x.1 1 = gapCentre σ 1) :
    (beadMembers (BeadLabelled.ofCell (IntoSimplex.identity len θ).beadTangle).beadLabel
        x.2).label (timesPoint x) =
      some (Bead.verticalLabel (σ, x.1 2 / 4 + 1 / 2)) := by
  have hM : ((0, x) : Total 0 3 p) ∈
      (BeadLabelled.ofCell (IntoSimplex.identity len θ).beadTangle).tangle.M := by
    exact hx
  refine (label_simplexMembers_timesPoint _ hM).trans (congrArg some ?_)
  refine Subtype.ext (Prod.ext ?_ ?_)
  · refine Prod.ext (Option.some_injective _ ?_) ?_
    · exact (Option.some_get _).trans
        (IntoSimplex.beadTangle_identity_colour θ hx h₀ h₁)
    · exact IntoSimplex.beadTangle_identity_height θ hx
  · refine pathPlanes_eq_const _ fun t => ?_
    exact (IntoSimplex.beadTangle_identity_frame θ hx t).trans
      (IntoSimplex.beadTangle_identity_frame θ hx 1).symm

end HigherFusion

end
