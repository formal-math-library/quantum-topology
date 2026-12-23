/-
The strands of the picture of the pairing in the chart of the drawing.
-/
import Canon.Bridge.Proofs.CGP.Graph.Embedded
import Canon.Homfly.GraphBasis.Proofs.Pairing.Branches
import Canon.Homfly.GraphBasis.Proofs.Pairing.DrawingChart
import Canon.Homfly.GraphBasis.Proofs.Pairing.Realisation

/-!
# The strands of the picture

In the chart of the drawing every strand of the realised picture is the drawn point of one curve,
run in the direction of its ribbon, with the drawn velocity and with a framing in the plane of
the drawing that points to the left.

## Main results

* `SkeinStructure.GraphBasis.Pairing.pictureStrand_spec`: a strand and its ribbon.
* `SkeinStructure.GraphBasis.Pairing.exists_pictureStrand`: every point of a curve is on a strand.
-/

open scoped ContDiff Topology Manifold
open RibbonGraphB Set CategoryTheory MonoidalCategory
open Canon Canon.Skein
open DGGPR.Spanning (rowObj)

noncomputable section

universe v u v' u'

namespace SkeinStructure.GraphBasis.Pairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {G : ℕ} {c : ℝ} (row : List (C × Bool)) (l m : Fin G → C)
  (φ : 𝟙_ C ⟶ rowObj (row ++ footEnds false l)) (ψ : rowObj (row ++ footEnds true m) ⟶ 𝟙_ C)
  (hc : c ∈ Icc (0 : ℝ) 1) (hc' : IsSmallTilt G c) {κ : Type u'}
  {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v'}
  (Λ : (pictureDiagram G row l m φ ψ c hc).graph.Labelling κ Coupon)

/-- The graph of the realised picture in the chart of the drawing. -/
def drawnPicture : Canon.ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  (pictureRealisation row l m φ ψ hc hc').embedded Λ isEmbeddingOn_drawingChart (subset_univ _)
    (pictureDiagram G row l m φ ψ c hc).not_isFree_empty

/-- **A strand is a ribbon**, read in the drawing, with the framing to the left. -/
theorem pictureStrand_spec (e : (drawnPicture row l m φ ψ hc hc' Λ).1.Strand) {t : ℝ}
    (ht : t ∈ (drawnPicture row l m φ ψ hc hc' Λ).1.domain e) :
    ∃ r : Fin (row.length + (G + G)), ∃ s ∈ Icc (0 : ℝ) 1,
      s = dirParam ((pictureGraph G row).dir r) t ∧
      (drawnPicture row l m φ ψ hc hc' Λ).1.curve e t =
        drawPoint G c (pictureCurve G row.length r s) ∧
      (drawnPicture row l m φ ψ hc hc' Λ).1.strandColour e = Λ.col r ∧
      ((drawnPicture row l m φ ψ hc hc' Λ).1.velocity e t : EuclideanSpace ℝ (Fin 3)) =
        !₂[(pictureVelocity G (fun i => (row.get i).2) r s).1 / tiltScale G,
          ((pictureVelocity G (fun i => (row.get i).2) r s).2.1 +
            c * (pictureVelocity G (fun i => (row.get i).2) r s).2.2) / tiltScale G,
          (pictureVelocity G (fun i => (row.get i).2) r s).2.2 / tiltScale G] ∧
      coord 2 ((drawnPicture row l m φ ψ hc hc' Λ).1.band e t) = 0 ∧
      0 < ((drawnPicture row l m φ ψ hc hc' Λ).1.velocity e t : EuclideanSpace ℝ (Fin 3)) 0 *
          coord 1 ((drawnPicture row l m φ ψ hc hc' Λ).1.band e t) -
        ((drawnPicture row l m φ ψ hc hc' Λ).1.velocity e t : EuclideanSpace ℝ (Fin 3)) 1 *
          coord 0 ((drawnPicture row l m φ ψ hc hc' Λ).1.band e t) := by
  rcases e with i | i
  · exact absurd (Diagram.Realisation.loopIndex (pictureDiagram G row l m φ ψ c hc) i).2
      Bool.false_ne_true
  have key : ∀ r : Fin (row.length + (G + G)), ∀ t ∈ Icc (0 : ℝ) 1,
      let R := pictureRealisation row l m φ ψ hc hc'
      let s := dirParam ((pictureGraph G row).dir r) t
      let v := pictureVelocity G (fun i => (row.get i).2) r s
      (R.band (𝓡 3) drawingChart r t).proj = drawPoint G c (pictureCurve G row.length r s) ∧
      (mfderivWithin 𝓘(ℝ) (𝓡 3) (fun u => (R.band (𝓡 3) drawingChart r u).proj) (Icc 0 1) t
          (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) =
        !₂[v.1 / tiltScale G, (v.2.1 + c * v.2.2) / tiltScale G, v.2.2 / tiltScale G] ∧
      coord 2 (R.band (𝓡 3) drawingChart r t) = 0 ∧
      0 < v.1 / tiltScale G * coord 1 (R.band (𝓡 3) drawingChart r t) -
        (v.2.1 + c * v.2.2) / tiltScale G *
          coord 0 (R.band (𝓡 3) drawingChart r t) := by
    intro r t ht R s v
    have hs : s ∈ Icc (0 : ℝ) 1 := dirParam_mem_Icc ht
    obtain ⟨hσ, hleft⟩ := pictureRealisation_left row hc' r hs
    refine ⟨drawingChart_tiltCube G c _, ?_, ?_⟩
    · rw [R.velocity_band isEmbeddingOn_drawingChart r (mem_univ _)
        (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt, mfderiv_eq_fderiv,
        dirVel_pictureDiagram]
      exact fderiv_drawingChart_tiltLinear G c _ _
    have hb : ((R.band (𝓡 3) drawingChart r t).2 : EuclideanSpace ℝ (Fin 3)) =
        !₂[(pictureSide G c (sideGain hc' row.length) (fun i => (row.get i).2) r s).1 / tiltScale G,
          ((pictureSide G c (sideGain hc' row.length) (fun i => (row.get i).2) r s).2.1 +
            c * (pictureSide G c (sideGain hc' row.length) (fun i => (row.get i).2) r s).2.2) /
              tiltScale G,
          (pictureSide G c (sideGain hc' row.length) (fun i => (row.get i).2) r s).2.2 /
            tiltScale G] := by
      show mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) drawingChart _ (R.side r s) = _
      rw [mfderiv_eq_fderiv]
      exact fderiv_drawingChart_tiltLinear G c _ _
    have hK := tiltScale_pos G
    have hcoord : ∀ i : Fin 3, coord i (R.band (𝓡 3) drawingChart r t) =
        EuclideanSpace.proj (𝕜 := ℝ) i _ := fun i => congrArg (EuclideanSpace.proj (𝕜 := ℝ) i) hb
    generalize pictureSide G c (sideGain hc' row.length) (fun i => (row.get i).2) r s = σ
      at hσ hleft hcoord
    refine ⟨by rw [hcoord]; simp [hσ], ?_⟩
    rw [hcoord, hcoord]
    simp only [v]
    generalize pictureVelocity G (fun i => (row.get i).2) r s = w at hleft ⊢
    simp [hσ]
    field_simp
    linarith
  set r : Fin (row.length + (G + G)) :=
    (Diagram.Realisation.edgeIndex (pictureDiagram G row l m φ ψ c hc) i).1
  obtain ⟨h1, h2, h3, h4⟩ := key r t ht
  refine ⟨r, _, dirParam_mem_Icc ht, rfl, h1, rfl, h2, h3, ?_⟩
  exact lt_of_lt_of_eq h4 (congrArg₂ (fun a b : ℝ => a * _ - b * _)
    (congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) h2).symm
    (congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) h2).symm)

/-- **Every point of a curve is on a strand.** -/
theorem exists_pictureStrand (r : Fin (row.length + (G + G))) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ e, ∃ t ∈ (drawnPicture row l m φ ψ hc hc' Λ).1.domain e,
      (drawnPicture row l m φ ψ hc hc' Λ).1.curve e t =
        drawPoint G c (pictureCurve G row.length r s) := by
  refine ⟨Sum.inr ((Diagram.Realisation.edgeIndex (pictureDiagram G row l m φ ψ c hc)).symm
    ⟨r, rfl⟩), dirParam ((pictureGraph G row).dir r) s, dirParam_mem_Icc hs, ?_⟩
  show drawingChart ((pictureDiagram G row l m φ ψ c hc).strand _ (dirParam _ _)) = _
  simp only [Equiv.apply_symm_apply]
  erw [dirParam_dirParam]
  exact drawingChart_tiltCube G c _

end SkeinStructure.GraphBasis.Pairing

end
