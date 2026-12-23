/-
The polyhedral trace of a surgery on a link in the 3-sphere.
-/
import Canon.Bridge.Proofs.Kirby.SurgeryExistence
import Canon.Lemmas.Kirby.SurgeryFilling
import Canon.Lemmas.Knot.TubeExteriorManifold
import Canon.FurtherTheorems.TuraevShadow.Proofs.TraceOrientation

/-!
# The polyhedral trace of a surgery on a link

The result of integral surgery on a link in the 3-sphere bounds an orientable piecewise-linear
4-manifold that collapses onto a complex of dimension at most two.

## Main results

* `FurtherTheorems.ShadowExistence.exists_trace`: the trace of a surgery.
* `FurtherTheorems.ShadowExistence.exists_trace_of_connected`: every connected closed oriented
  3-manifold bounds one.
-/

open Set Metric PLBlob PLTopology Geometry Geometry.SimplicialComplex HandleCalculus Canon Kirby
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.ShadowExistence

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The boundary points of the exterior of a tube are the points of the attaching tori. -/
theorem boundary_exterior_attachingMap (T : Knot.Tube L) :
    TopManifold.boundary 3 (Trace.exterior (attachingMap T)) =
      {x : Trace.exterior (attachingMap T) | ∃ i a b, x.1 = attachingMap T i (a, toDisc b)} := by
  suffices ∀ X, X = T.exterior →
      TopManifold.boundary 3 X = {x : X | ∃ i a b, x.1 = attachingMap T i (a, toDisc b)} from
    this _ (exterior_attachingMap T)
  rintro _ rfl
  rw [T.boundary_exterior]
  ext x
  simp only [mem_preimage, mem_iUnion, mem_ofPred_eq]
  refine exists_congr fun i => ⟨?_, ?_⟩
  · rintro ⟨⟨s, w⟩, ⟨-, hw⟩, h⟩
    exact ⟨Circle.exp s, ⟨w, hw⟩, by rw [attachingMap_exp, ← h]; rfl⟩
  · rintro ⟨a, b, h⟩
    rw [h]
    exact T.apply_mem_boundaryTorus_iff.2 ⟨rfl, b.norm_coe⟩

/-- **The trace of a surgery on a link.**  The result of the surgery bounds an orientable
piecewise-linear 4-manifold that collapses onto a complex of dimension at most two. -/
theorem exists_trace (T : Knot.Tube L) :
    ∃ (N : ℕ) (W : Set (ℝ × (Fin N → ℝ) × (Fin 5 → ℝ))), IsCompactPolyhedron W ∧
      (∀ x ∈ W, IsLocallyCube 4 W x) ∧ HasOrientation W ∧
      (∃ K : SimplicialComplex ℝ (ℝ × (Fin N → ℝ) × (Fin 5 → ℝ)), K.faces.Finite ∧
        K.space.Nonempty ∧ (∀ s ∈ K.faces, s.card ≤ 3) ∧ PolyhedronCollapses W K.space) ∧
      Nonempty (boundarySet 4 W ≃ₜ Trace.surgeredSphere (attachingMap T)) := by
  obtain ⟨N, Q, hQp, hQm, hQb, hQ, ⟨e⟩, ⟨f⟩⟩ := exists_exteriorPolyhedron
    (continuous_attachingMap T) (attachingMap_injective T) (isClosed_exterior_attachingMap T)
    (exterior_attachingMap T ▸ T.isTopologicalManifold_exterior)
    (boundary_exterior_attachingMap T)
  obtain ⟨hW, hWb⟩ := isLocallyCube_trace hQp hQm hQb hQ e
  have hne : (spherePart n Q).Nonempty := by
    obtain ⟨x⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
    exact ⟨_, mem_image_of_mem _ (e.symm x).2⟩
  have hB := isCompactPolyhedron_coneOver (isCompactPolyhedron_spherePart (m := n) hQp) (1, 0)
  refine ⟨N, ballPart n Q ∪ handlePart N n, isCompactPolyhedron_of_isLocallyCube
    ((GluingSpines.isCompact_of_isCompactPolyhedron hB).union ((isCompact_prodSet
      (finite_heights n).isCompact isCompact_Icc).image (handleMap N).continuous)) hW, hW,
    hasOrientation_trace hQp hQ e, exists_core hQp hne hQ, ?_⟩
  · rw [hWb]
    exact ⟨((Function.LeftInverse.isEmbedding (f := ContinuousLinearMap.snd ℝ ℝ _) snd_levelMap
      (by fun_prop) (by fun_prop)).homeomorphImage _).symm.trans f⟩

/-- **Every connected closed oriented 3-manifold bounds** an orientable piecewise-linear 4-manifold
that collapses onto a complex of dimension at most two.

Route: the manifold is the result of a surgery on a link (Lickorish and Wallace). -/
theorem exists_trace_of_connected {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) :
    ∃ (N : ℕ) (W : Set (ℝ × (Fin N → ℝ) × (Fin 5 → ℝ))), IsCompactPolyhedron W ∧
      (∀ x ∈ W, IsLocallyCube 4 W x) ∧ HasOrientation W ∧
      (∃ K : SimplicialComplex ℝ (ℝ × (Fin N → ℝ) × (Fin 5 → ℝ)), K.faces.Finite ∧
        K.space.Nonempty ∧ (∀ s ∈ K.faces, s.card ≤ 3) ∧ PolyhedronCollapses W K.space) ∧
      Nonempty (boundarySet 4 W ≃ₜ M) := by
  let X : BordismB.ClosedOrientedManifold 3 := { carrier := M, orientation := o }
  have : ConnectedSpace X.carrier := ‹ConnectedSpace M›
  obtain ⟨_, _, -, T, -, h, -⟩ := Aarhus.exists_isSurgery X
  obtain ⟨N, W, hW, hWc, hWo, hK, ⟨e⟩⟩ := exists_trace T
  exact ⟨N, W, hW, hWc, hWo, hK, ⟨e.trans h.symm⟩⟩

end FurtherTheorems.ShadowExistence
