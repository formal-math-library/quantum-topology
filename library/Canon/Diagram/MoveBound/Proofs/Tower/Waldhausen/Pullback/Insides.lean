/-
The closed components of a pulled-back surface have insides.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.InsideBalls
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.InsideSetup
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.TargetCrossings

/-!
# Closed components have insides

When the surface of the numbers of discs has a split map over a null-detecting map by walks to a
cut of the target and discs retreat into it, every closed component bounds a ball, and the nodes
in these balls are insides from which the closed components are dropped.

## Main results

* `LowDimensionalTopology.Tower.exists_isInside_of_discsRetreat`: the insides.
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open NormalSurfaces.Knottedness NormalSurfaces.Knottedness.PatternedComplex
open Canon.Chartwise StateCircles

noncomputable section

namespace LowDimensionalTopology.Tower

/-- **Closed components of a pulled-back surface have insides.** -/
theorem exists_isInside_of_discsRetreat {s₀ j B L A : ℕ} {d dY : ℕ × List (List ℕ)}
    {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
    {σ : Fin (tetraList d).length → Equiv.Perm (Fin 4)}
    {V' : Fin (tetraList dY).length → Fin 4 → Fin (dY.1 + 1)}
    {y : Fin (tetraList dY).length × Fin 10 → ℕ} {pos : Fin (dY.1 + 1) → Fin (dY.1 + 1) → Prop}
    {x : Fin (tetraList d).length × Fin 10 → ℕ}
    (hd : IsTetrahedronList d)
    (hV : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
    (h : IsStageData fun t => V t ∘ σ t) (hvert : Injective h.vertexLabel)
    (hman : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d))
    (hemb : ∃ e : tetrahedraSpace d → EuclideanSpace ℝ (Fin 3), Topology.IsEmbedding e)
    (hirr : Manifold3.IsIrreducible (tetrahedraSpace d))
    (hY : IsTetrahedronList dY)
    (hmanY : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace dY))
    (hy : IsTargetCut s₀ j dY V' y)
    {f : Fin (d.1 + 1) → Fin (dY.1 + 1)}
    {π : Fin (d.1 + 1) → Fin (d.1 + 1) → List (Fin (dY.1 + 1))}
    (hπ : IsWalkMap (listFace d) (listFace dY) L A f π)
    (hnull : ∀ (a : Fin (d.1 + 1)) (w : List (Fin (d.1 + 1))),
      (a :: w).IsChain (fun x y => listFace d x x y) → (a :: w).getLast? = some a →
      IsNullPath dY (walkImage f π (a :: w)) → IsNullPath d (a :: w))
    (hx : IsLabelledNumbers (fun t => V t ∘ σ t) x)
    (hret : DiscsRetreat (tetrahedraSpace d) (placedBand (fun t => V t ∘ σ t) x {0}))
    {s : Point (h.numbersPattern hx).count → Bool} (hs : (h.numbersPattern hx).IsCoorientation s)
    {r : Point (h.numbersPattern hx).count → Fin (dY.1 + 1) × Fin (dY.1 + 1)}
    {τ : Point (h.numbersPattern hx).count → List (Fin (dY.1 + 1))}
    (hmap : (h.numbersPattern hx).IsSplitMap (stillFaces (listFace dY)) (IsCrossed V' y) pos
      (fun a => f (h.vertexLabel a)) (fun a b => π (h.vertexLabel a) (h.vertexLabel b)) B s r τ) :
    ∃ In, (h.numbersPattern hx).IsInside s In ∧
      ∀ p, (∀ q, Relation.ReflTransGen (h.numbersPattern hx).SurfaceStep p q →
        h.simplicialComplex.kind q.1 = .glued) → (h.numbersPattern hx).IsDropped In p := by
  have hlink := isEdgeLinked_perm (σ := σ) hd hV hman
  obtain ⟨ν, hν⟩ := h.exists_sideSign_eq hx hs
  subst hν
  have hT := isTriangular_perm hd hV hman h
  have hspace := space_eq_perm (σ := σ) hd hV
  have hmember := exists_member_perm (σ := σ) hd hV
  refine exists_isInside_of_balls hT hvert hs hspace hmember (fun m hm => ?_)
    (fun _ hz => exists_unmatched_face_of_mem_edgeSet hd hV hman hz) (fun _ he _ hw hw₀ =>
      placeMap_mem_edgeSet_of_ends hd hV hman he hw hw₀)
    (exists_reflTransGen_lake hd hV hman h hvert hemb)
    fun p hp => boundsBall_classPart hY hmanY hy hπ hnull hspace hmember hman hirr hret hT hvert
      (h.isEdgeSideChoice_of_sideSign hlink hx hs)
      (fun _ hz => exists_unmatched_face_of_mem_edgeSet hd hV hman hz) hs hmap hp
  obtain ⟨t, ht⟩ := exists_tetrahedron_of_mem hd hV hm
  exact ⟨t, fun i hi => (range_comp_perm t).symm ▸ (ht i).2 hi⟩

end LowDimensionalTopology.Tower
