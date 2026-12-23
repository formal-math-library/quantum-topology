/-
The reduction of the brackets of the two triangles cut at the crossing off the lowest strand.
-/
import Canon.ClarkMorrisonWalker.MoveThree
import Canon.Lemmas.BarNatan.ReidemeisterThreeReduction
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.RetractForm

/-!
# The third move cut at the apex

Bar-Natan's chain map of a third move cuts the two cubes at a crossing whose two strands are both
above or both below the third strand; Clark, Morrison and Walker always cut at the apex, the
crossing off the lowest strand.  The same reduction works at the apex: each triangle retracts onto
the states of the retract, which the slide matches.  The identities between the models behind it
hold for every cube with one circle; only the signs have to be compared.

## Main definitions and results

* `ClarkMorrisonWalker.Triangle.apexEdge`, `apexSign`: the cut at the apex;
* `ClarkMorrisonWalker.Triangle.isMatReduction_apex`: the reduction.
-/

open CategoryTheory BarNatan BarNatan.TangleDiagram

namespace ClarkMorrisonWalker.Triangle

variable (h : Equiv.Perm (Fin 3))

/-- The two states next to the state with the circle in the parallel layer. -/
def apexEdge (b : Bool) : Fin 3 → Bool :=
  fun x => if x = apex h then triangleCircle (heights h) x else b

/-- The signs of the matching of the two sides at the states of the retract: in the orthogonal
layer that of exchanging the two crossings on the lowest strand, at the straight state `-1` when
the apex is `1`-smoothed. -/
def apexSign (v : Fin 3 → Bool) : ℤ :=
  if v (apex h) = triangleCircle (heights h) (apex h) then if v (apex h) then -1 else 1
  else reorderSign (Equiv.swap (apex h + 1) (apex h + 2)) v

/-- The states next to the state with the circle are its neighbours in the cube. -/
theorem isCubeEdge_apexEdge : IsCubeEdge (apexEdge h false) (triangleCircle (heights h)) ∧
    IsCubeEdge (triangleCircle (heights h)) (apexEdge h true) := by
  revert h
  decide +kernel

/-- The slide is an involution of the states of the retract that keeps their heights and their
arcs. -/
theorem slideState_spec (a : Fin 3 → Bool) (ha : ¬ CobCube.Contracted
      (some (apexEdge h false, triangleCircle (heights h), apexEdge h true)) a) :
    ¬ CobCube.Contracted (some (apexEdge h false, triangleCircle (heights h), apexEdge h true))
        (slideState h a) ∧ slideState h (slideState h a) = a ∧
      cubeHeight (slideState h a) = cubeHeight a ∧ (apexSign h a = 1 ∨ apexSign h a = -1) ∧
      ∀ q, ((triCubeL (heights h)).X a).pair q =
        ((triCubeR (heights h)).X (slideState h a)).pair q := by
  revert h a
  decide +kernel

/-- The signs of the reduced differentials at the apex agree. -/
theorem signCheck_apex : CobCube.SignCheck (apexEdge h false) (triangleCircle (heights h))
    (apexEdge h true) (some (apexEdge h false, triangleCircle (heights h), apexEdge h true))
    (slideState h) (apexSign h) := by
  revert h
  decide +kernel

/-- The chain map of the third move cut at the apex, by its entries. -/
noncomputable def apexMap (s : (TangleDiagram.triangle h).State)
    (t : (TangleDiagram.triangle' h).State) :
    Cob3l.of ((TangleDiagram.triangle h).smoothing s) ⟶
      Cob3l.of ((TangleDiagram.triangle' h).smoothing t) :=
  reducedHom (cubeDiff (TangleDiagram.triangle h).cubeEdgeMap inferInstance)
    (circleHomotopy (TangleDiagram.triangle h).smoothing inferInstance (apexEdge h false)
      (triangleCircle (heights h)) (apexEdge h true))
    (cubeDiff (TangleDiagram.triangle' h).cubeEdgeMap inferInstance)
    (circleHomotopy (TangleDiagram.triangle' h).smoothing inferInstance (apexEdge h false)
      (triangleCircle (heights h)) (apexEdge h true))
    (circleIdent (TangleDiagram.triangle h).smoothing (TangleDiagram.triangle' h).smoothing
      (apexEdge h false) (triangleCircle (heights h)) (apexEdge h true) (slideState h)
      (apexSign h)) s t

/-- **The triangles cut at the apex form a reduction.** -/
theorem isMatReduction_apex :
    IsMatReduction (TangleDiagram.triangle h).smoothing (TangleDiagram.triangle' h).smoothing
      (fun a => (cubeHeight a : ℤ)) (fun a => (cubeHeight a : ℤ)) 0
      (cubeDiff (TangleDiagram.triangle h).cubeEdgeMap inferInstance)
      (circleHomotopy (TangleDiagram.triangle h).smoothing inferInstance (apexEdge h false)
        (triangleCircle (heights h)) (apexEdge h true))
      (cubeDiff (TangleDiagram.triangle' h).cubeEdgeMap inferInstance)
      (circleHomotopy (TangleDiagram.triangle' h).smoothing inferInstance (apexEdge h false)
        (triangleCircle (heights h)) (apexEdge h true))
      (circleIdent (TangleDiagram.triangle h).smoothing (TangleDiagram.triangle' h).smoothing
        (apexEdge h false) (triangleCircle (heights h)) (apexEdge h true) (slideState h)
        (apexSign h))
      (circleIdentInv (TangleDiagram.triangle h).smoothing (TangleDiagram.triangle' h).smoothing
        (apexEdge h false) (triangleCircle (heights h)) (apexEdge h true) (slideState h)
        (apexSign h)) := by
  obtain ⟨hb, ht⟩ := isCubeEdge_apexEdge h
  obtain ⟨_, _, h1⟩ := triCubeL_hasCircle (heights h) hb ht
  obtain ⟨_, _, h2⟩ := triCubeR_hasCircle (heights h) hb ht
  obtain ⟨h3, h4⟩ := h1.checks_of_involution h2 (slideState_spec h) (signCheck_apex h)
  have hL := triangle_isModel h
  have hR := triangle'_isModel h
  have hcobL : ∀ s s' : (TangleDiagram.triangle h).State, IsCubeEdge s s' →
      hL.cob ((TangleDiagram.triangle h).overState s) ((TangleDiagram.triangle h).overState s') =
        (triCubeL (heights h)).cob s s' := fun s s' e =>
    triModelL_cob_eq _ _ (isCubeEdge_beq _ s s' e)
  have hcobR : ∀ s s' : (TangleDiagram.triangle' h).State, IsCubeEdge s s' →
      hR.cob ((TangleDiagram.triangle' h).overState s) ((TangleDiagram.triangle' h).overState s') =
        (triCubeR (heights h)).cob s s' := fun s s' e =>
    triModelR_cob_eq _ _ (isCubeEdge_beq _ s s' e)
  have R := (triCubeL (heights h)).isMatReduction (triCubeR (heights h))
    (hL.cubeDiff_comp_cubeDiff _ hcobL) (hR.cubeDiff_comp_cubeDiff _ hcobR) h1.sideCheck
    (c' := some (apexEdge h false, triangleCircle (heights h), apexEdge h true)) h2.sideCheck
    h3 h4 h1.degree h2.degree
  exact R.transfer (fun s => hL.vertexIso s) (fun t => hR.vertexIso t)
    (fun s => hL.vertexIso_mem_homogeneous s) (fun t => hR.vertexIso_mem_homogeneous t)
    (hL.cubeDiff_comp _ hcobL) (hL.circleHomotopy_comp _ _ _)
    (hR.cubeDiff_comp _ hcobR) (hR.circleHomotopy_comp _ _ _)
    (hL.circleIdent_comp hR _ _ _ _ _) (hL.circleIdentInv_comp hR _ _ _ _ _)

end ClarkMorrisonWalker.Triangle
