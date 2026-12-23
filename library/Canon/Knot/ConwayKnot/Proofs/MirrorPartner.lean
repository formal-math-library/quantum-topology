/-
A knot with the mirror of the diagram of Piccirillo's knot.
-/
import Canon.Knot.ConwayKnot.Proofs.Rasmussen
import Canon.Knot.PiccirilloKnot
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Diagram.PresentsNatural
import Canon.Lemmas.Knot.PiccirilloPolygon
import Canon.Lemmas.Knot.PolygonChain.Drawing

/-!
# The mirror of Piccirillo's diagram

The partner of the Conway knot itself is the mirror image of Piccirillo's knot.

* `Knot.rasmussenInvariant_ne_zero_of_mirror_polygon`: granted that the invariant of Piccirillo's
  knot is not zero, neither is that of a component of a smooth link near an integer polygonal link
  in which the component is the polygon of the mirrored diagram.
-/

open scoped Manifold

namespace Knot

open Diagram PolyLink

/-- **A component along the mirrored polygon has nonzero invariant**, granted the nonvanishing for
Piccirillo's knot. -/
theorem rasmussenInvariant_ne_zero_of_mirror_polygon
    (hP : ∀ K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      IsPiccirilloKnot K → rasmussenInvariant K ≠ 0)
    {n : ℕ} {s : ℝ} (hs : 0 < s) {S : List (List PolygonChain.Point)}
    (hS : (PolygonChain.polyLink n s S).Embedded) {i : Fin n}
    (hu : (S.getD i []).IsRotated (List.ofFn PiccirilloPolygon.mirrorVertex))
    {L : Link 𝓘(ℝ, R3) R3 n} (hL : IsRoundedBy (PolygonChain.polyLink n s S) L) :
    rasmussenInvariant (L.toSphere.component i) ≠ 0 := by
  obtain ⟨o, M, hKM, hM⟩ :=
    PolygonChain.exists_isDiagramOfSphere_component_of_isDiagramOfPolygons hs hS
      (PiccirilloPolygon.isDiagramOfPolygons_mirror hs) hu hL
  have key : ∀ (P : PD) (o' : P.Orientation) (K : Link (𝓡 3)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1), P = piccirilloKnotDiagram →
      P.IsDiagramOfSphere o' K → IsPiccirilloKnot K := by
    rintro P o' K rfl h
    exact ⟨o', h⟩
  have hm : IsPiccirilloKnot (L.toSphere.component i).sphereMirror := by
    refine key piccirilloKnotDiagram.mirror.mirror ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩ _
      (PD.mirror_mirror _)
      ⟨M.mirror, ?_, hM.mirror⟩
    rw [Link.sphereMirror_eq_reflected, Braid.mirror_toSphere_eq_mapDiffeo]
    exact hKM.mapDiffeo _
  intro h0
  exact hP _ hm (by rw [rasmussenInvariant_sphereMirror, h0, neg_zero])

end Knot
