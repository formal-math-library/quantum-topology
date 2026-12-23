/-
Triangulations of knot exteriors read from the layouts of their diagrams.
-/
import Canon.Bridge.Proofs.Diagram.Represents
import Canon.Bridge.Proofs.Knot.EssentialTorus
import Canon.Bridge.Proofs.Knot.SphereLink
import Canon.Bridge.Proofs.Knot.TubeExterior
import Canon.Lemmas.Diagram.CodeWord
import Canon.Diagram.KnotImage
import Canon.Triangulation.Basic
import Canon.Other.Proofs.Lemmas.Knot.ExteriorGroup.Triangulation
import Canon.Other.Proofs.Lemmas.Knot.SmoothTube

/-!
# Triangulations of exteriors from diagrams

A knot diagram in the sense of `Diagram.PD.IsDiagramOfKnot` has, through its translation
`Diagram.PD.toUnoriented`, a layout by straight runs, and the list of faces of the other part of the library
about these runs lists a triangulation of every exterior of the knot.

## Main results

* `Diagram.PD.exists_polynomial_length_code_le_of_isDiagramOfKnot`: the word of a knot diagram is
  polynomially long in its number of crossings.
* `Diagram.PD.IsDiagramOfKnot.exists_triangulationB_faceList`: the triangulation of an exterior.
-/

noncomputable section

open Metric Set
open scoped Manifold

namespace Diagram.PD

variable {P : PD} {K E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- A knot diagram of a knot of the sphere is, translated to fixed slots, a knot diagram. -/
theorem IsDiagramOfKnot.isKnotDiagram_toUnoriented (hP : P.IsDiagramOfKnot K) :
    P.toUnoriented.IsKnotDiagram := by
  obtain ⟨o, L₀, -, hD⟩ := hP
  obtain ⟨L, -, hrep⟩ := isDiagramOfSphere_iff_represents.1 hD
  exact (Canon.UnorientedDiagram.Represents.of_linkDiagram hrep
    (isIso_toLinkDiagram_toUnoriented P o)).numComponents_eq

/-- The word of a knot diagram is no longer than a polynomial in its number of crossings. -/
theorem exists_polynomial_length_code_le_of_isDiagramOfKnot :
    ∃ q : Polynomial ℕ, ∀ (P : PD) (K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      P.IsDiagramOfKnot K → P.code.length ≤ q.eval P.numCrossings :=
  ⟨Polynomial.C 20 * (Polynomial.X + Polynomial.C 2) ^ 2, fun P _ hP => by
    have hl : P.loops ≤ 1 := Canon.Complexity.numFreeCircles_le_one hP.isKnotDiagram_toUnoriented
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X]
    refine (CodeWord.length_code_le P).trans (le_trans (Nat.mul_le_mul
      (show 5 * P.numCrossings + P.loops + 1 ≤ 5 * (P.numCrossings + 2) by omega)
      (show 4 * P.numCrossings + 3 ≤ 4 * (P.numCrossings + 2) by omega)) (le_of_eq ?_))
    ring⟩

/-- Every exterior of a knot with a diagram is homeomorphic to the exterior of a smooth tube
about a knot of space that the diagram, translated to fixed slots, draws. -/
theorem IsDiagramOfKnot.exists_smoothTube_exterior (hP : P.IsDiagramOfKnot K)
    (hE : Knot.IsExterior K E) :
      ∃ (L : Canon.Link) (σ : Canon.SolidTorus → Canon.SphereThree),
        P.toUnoriented.Represents L ∧ Canon.IsSmoothTube σ ∧
          Canon.tubeCore σ = L.sphereImage ∧ Nonempty (Canon.knotExterior σ ≃ₜ ↥E) := by
  obtain ⟨o, L₀, ⟨h, -, -, hh⟩, hD⟩ := hP
  obtain ⟨L, hL, hrep⟩ := isDiagramOfSphere_iff_represents.1 hD
  have hU : P.toUnoriented.Represents L.toPeriodOne :=
    Canon.UnorientedDiagram.Represents.of_linkDiagram hrep (isIso_toLinkDiagram_toUnoriented P o)
  obtain ⟨k, hk⟩ := hL.areAmbientIsotopic_carrier.areHomeoEquivalent
  rw [← Knot.Link.sphereImage_toPeriodOne] at hk
  obtain ⟨f, hf, hfs, hfd, hfK⟩ := L.toPeriodOneKnot.exists_isSmoothTube
  let σ : Canon.SolidTorus → Canon.SphereThree := fun p => f (p.1, p.2)
  have hσ : Canon.IsSmoothTube σ := ⟨f, hf, hfs, hfd, fun _ => rfl⟩
  have hσK : Canon.tubeCore σ = L.toPeriodOne.sphereImage :=
    (congrArg range (funext fun _ => rfl)).trans hfK
  obtain ⟨τ, hτ, hτK, rfl⟩ := hE.exists_isTube
  let g : Canon.SphereThree ≃ₜ Canon.SphereThree := (h 1).trans k
  have hg : Canon.tubeCore (g ∘ τ) = Canon.tubeCore σ := by
    rw [Canon.tubeCore_homeomorph_comp, hτK, hσK, ← hk, ← hh, ← image_comp]
    rfl
  obtain ⟨e⟩ := (hτ.homeomorph_comp g).nonempty_homeomorph_knotExterior_of_isSmoothTube hσ hg
  exact ⟨L.toPeriodOne, σ, hU, hσ, hσK,
    ⟨e.symm.trans (Canon.knotExteriorHomeomorph g τ).symm⟩⟩

/-- Every exterior of a knot with a diagram of `n` crossings has a triangulation whose faces are
listed by `Canon.RunTube.faceList` of the layout of the diagram, with at most
`6000 * 1025 * (n + 1)` tetrahedra. -/
theorem IsDiagramOfKnot.exists_triangulationB_faceList (hP : P.IsDiagramOfKnot K)
    (hE : Knot.IsExterior K E) :
    ∃ T : TriangulationB ↥E,
      (Canon.RunTube.faceList P.toUnoriented.layoutRuns).1 = T.numVertices ∧
      (∀ l : List ℕ, l ∈ (Canon.RunTube.faceList P.toUnoriented.layoutRuns).2 ↔
        ∃ s ∈ T.faces, s.sort.map Fin.val = l) ∧
      Nat.card {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4} ≤
        6000 * 1025 * (P.numCrossings + 1) := by
  classical
  have hk := hP.isKnotDiagram_toUnoriented
  obtain ⟨L, σ, hU, hσ, hσK, ⟨e⟩⟩ := hP.exists_smoothTube_exterior hE
  have hpl := P.isPlanar_toUnoriented
  have hspec := (Canon.UnorientedDiagram.layoutRuns_spec hpl).2
  obtain ⟨T, ⟨hn, hl⟩, hnum⟩ := Canon.RunTube.exists_triangulation_exterior
    (R := P.toUnoriented.layoutRuns) (fun r hr => (hspec r hr).1) fun r hr => (hspec r hr).2
  obtain ⟨e'⟩ := hU.nonempty_homeomorph_exterior_layoutRuns hpl hk hσ hσK
  refine ⟨TriangulationB.ofHomeomorph T.complex (T.homeo.trans (e'.trans e)), hn, hl, ?_⟩
  · calc _ = T.numTetrahedra :=
          (Nat.card_eq_fintype_card).trans (Fintype.card_subtype _) |>.trans
            (congrArg Finset.card (Finset.ext fun s => by
              simp only [Canon.Triangulation.simplicesOfDim, Finset.mem_filter, Finset.mem_univ,
                true_and]
              rfl))
      _ ≤ _ := hnum.trans (by
          have := Canon.UnorientedDiagram.length_meetingPairs_le hpl hk
          show 6000 * (_ + 1) ≤ 6000 * 1025 * (P.numCrossings + 1)
          have hc : P.toUnoriented.numCrossings = P.numCrossings := rfl
          rw [hc] at this
          nlinarith)

end Diagram.PD

end
