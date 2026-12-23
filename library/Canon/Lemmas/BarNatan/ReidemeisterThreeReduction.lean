import Canon.Lemmas.BarNatan.ModelReduction
import Canon.Lemmas.BarNatan.ReidemeisterThreeCheck
import Canon.Lemmas.BarNatan.TriangleNumNegative

/-!
# The reduction of the brackets of the two triangles

The matrices `(1 - h d) ι (1 - d' h')` and its mirror image built from the homotopies that
contract the circles of the two triangles of the third Reidemeister move are mutually inverse
homotopy equivalences of degree `0` between the cubes of the two triangles, in the form
`BarNatan.IsMatReduction` (`BarNatan.isMatReduction_triangle`).

The identities between cobordisms behind this are the identities `BarNatan.TriCheck` between the
models of the smoothings, which hold for each of the six orders of the heights of the three strands
(`BarNatan.triCheck`); they are carried to the smoothings of the triangles by
`BarNatan.TangleDiagram.IsModel.isMatReduction`.
-/

open CategoryTheory

namespace BarNatan

open TangleDiagram

/-- The decidable identities of the third Reidemeister move hold for the over strands of three
strands at three heights. -/
theorem triCheck_of_perm (h : Equiv.Perm (Fin 3)) :
    TriCheck ![decide (h 0 < h 1), decide (h 0 < h 2), decide (h 1 < h 2)] := by
  refine triCheck _ ?_
  change decide (h 0 < h 1) = decide (h 0 < h 2) ∨ decide (h 0 < h 2) = decide (h 1 < h 2)
  rw [decide_eq_decide, decide_eq_decide]
  omega

/-- The models `BarNatan.triModelL` are models of the smoothings of the triangle before the
move, whichever strands are over. -/
theorem triangle_isModel (h : Equiv.Perm (Fin 3)) : (triangle h).IsModel triModelL :=
  triModelL_isTriModel

/-- The models `BarNatan.triModelR` are models of the smoothings of the triangle after the
move, whichever strands are over. -/
theorem triangle'_isModel (h : Equiv.Perm (Fin 3)) : (triangle' h).IsModel triModelR :=
  triModelR_isTriModel

/-- **The chain maps of the third Reidemeister move form a reduction.** -/
theorem isMatReduction_triangle (h : Equiv.Perm (Fin 3)) :
    IsMatReduction (triangle h).smoothing (triangle' h).smoothing (fun a => (cubeHeight a : ℤ))
      (fun a => (cubeHeight a : ℤ)) 0 (cubeDiff (triangle h).cubeEdgeMap inferInstance)
      (circleHomotopy (triangle h).smoothing inferInstance
        (triangleEdge (triangle h).oddOver false) (triangleCircle (triangle h).oddOver)
        (triangleEdge (triangle h).oddOver true))
      (cubeDiff (triangle' h).cubeEdgeMap inferInstance)
      (circleHomotopy (triangle' h).smoothing inferInstance
        (triangleEdge (triangle h).oddOver false) (triangleCircle (triangle h).oddOver)
        (triangleEdge (triangle h).oddOver true))
      (circleIdent (triangle h).smoothing (triangle' h).smoothing
        (triangleEdge (triangle h).oddOver false) (triangleCircle (triangle h).oddOver)
        (triangleEdge (triangle h).oddOver true) (triangleIdent (triangle h).oddOver)
        (triangleSign (triangle h).oddOver))
      (circleIdentInv (triangle h).smoothing (triangle' h).smoothing
        (triangleEdge (triangle h).oddOver false) (triangleCircle (triangle h).oddOver)
        (triangleEdge (triangle h).oddOver true) (triangleIdent (triangle h).oddOver)
        (triangleSign (triangle h).oddOver)) := by
  obtain ⟨x, y, x', y', h1, h2, h3, h4, h5, h5'⟩ := triCheck_of_perm h
  have hL := triangle_isModel h
  have hR := triangle'_isModel h
  have hcobL : ∀ s s' : (triangle h).State, IsCubeEdge s s' →
      hL.cob ((triangle h).overState s) ((triangle h).overState s') =
        (triCubeL (triangle h).oddOver).cob s s' := fun s s' e =>
    triModelL_cob_eq _ _ (isCubeEdge_beq _ s s' e)
  have hcobR : ∀ s s' : (triangle' h).State, IsCubeEdge s s' →
      hR.cob ((triangle' h).overState s) ((triangle' h).overState s') =
        (triCubeR (triangle h).oddOver).cob s s' := fun s s' e =>
    triModelR_cob_eq _ _ (isCubeEdge_beq _ s s' e)
  have R := (triCubeL (triangle h).oddOver).isMatReduction (triCubeR (triangle h).oddOver)
    (hL.cubeDiff_comp_cubeDiff _ hcobL) (hR.cubeDiff_comp_cubeDiff _ hcobR) h1
    (c' := some (triangleEdge (triangle h).oddOver false, triangleCircle (triangle h).oddOver,
      triangleEdge (triangle h).oddOver true)) h2 h3 h4 h5 h5'
  exact R.transfer (fun s => hL.vertexIso s) (fun t => hR.vertexIso t)
    (fun s => hL.vertexIso_mem_homogeneous s) (fun t => hR.vertexIso_mem_homogeneous t)
    (hL.cubeDiff_comp _ hcobL) (hL.circleHomotopy_comp _ _ _)
    (hR.cubeDiff_comp _ hcobR) (hR.circleHomotopy_comp _ _ _)
    (hL.circleIdent_comp hR _ _ _ _ _) (hL.circleIdentInv_comp hR _ _ _ _ _)

end BarNatan
