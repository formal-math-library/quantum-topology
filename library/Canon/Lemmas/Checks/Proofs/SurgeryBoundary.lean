/-
Surgery on a framed link as the boundary of the 4-ball with 2-handles.
-/
import Canon.Kirby.TwoHandlebody.Proofs.Existence
import Canon.Lemmas.Kirby.RoundedTraceBoundary

/-!
# The result of surgery is the boundary of the 4-manifold of the link

Lyubashenko (§7.1) glues 2-handles to the 4-ball along tubular neighbourhoods of the components of
a framed link `L` and takes the boundary `M_L = ∂W_L` of the resulting 4-manifold.
`Kirby.IsSurgery` names a subset of that space instead, the surgered sphere.  Here the subset is
shown to be the boundary, in a sense that depends on the topology of the space alone.

## Main results

* `Checks.SurgeryBoundary.boundary_trace`: the boundary of the 4-ball with handles attached along
  the tube of a link is the surgered sphere.
* `Checks.SurgeryBoundary.isSurgery_iff`: the results of surgery are the oriented 3-manifolds that
  are homeomorphic to this boundary, smoothly and with the orientation of `∂B⁴` off the handles.
* `Checks.SurgeryBoundary.exists_twoHandlebody`: a framed link has a compact smooth oriented
  4-manifold `W_L` whose boundary is homeomorphic to every result of surgery on it.
-/

open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace Checks.SurgeryBoundary

open Kirby

variable {n : ℕ}

/-- **The boundary of the trace.**  The 4-ball with 2-handles attached along the solid tori of a
tube of a link has the surgered sphere as its boundary. -/
theorem boundary_trace {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (T : Knot.Tube K) :
    TopManifold.boundary 4 (Trace (attachingMap T)) = Trace.surgeredSphere (attachingMap T) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [← TopManifold.preimage_boundary (Trace.emptyHomeomorph (attachingMap T)),
      TopManifold.boundary_closedBall]
    refine Subset.antisymm (fun z hz => ?_) ?_
    · obtain ⟨x, rfl⟩ | ⟨i, -⟩ := Trace.exists_ball_or_handle (attachingMap T) z
      · rw [mem_preimage, Trace.emptyHomeomorph_ball] at hz
        exact Or.inl ⟨⟨x, mem_sphere_zero_iff_norm.2 hz⟩,
          Trace.mem_exterior_of_fin_zero _ _, rfl⟩
      · exact i.elim0
    · rintro _ (⟨x, -, rfl⟩ | hz)
      · rw [mem_preimage, Trace.emptyHomeomorph_ball]
        exact norm_eq_of_mem_sphere x
      · exact (mem_iUnion.1 hz).choose.elim0
  have : NeZero n := ⟨hn⟩
  rw [← TopManifold.preimage_boundary (roundedTraceHomeomorph T)]
  refine Subset.antisymm (fun z hz => ?_) fun z hz => ?_
  · obtain ⟨w, hw, he⟩ := boundary_roundedGluing_subset T hz
    rwa [← (roundedTraceHomeomorph T).injective he]
  · have hcl : IsClosed (TopManifold.boundary 4 (roundedGluing T).Space) := by
      have := isManifold_roundedGluing T
      rw [TopManifold.boundary_eq_modelBoundary]
      exact (𝓡∂ 4).isClosed_boundary (n := ∞) (by simp)
    rw [mem_preimage, ← hcl.closure_eq]
    exact image_surgeredSphere_subset_closure_boundary T (roundedTraceHomeomorph T) ⟨z, hz, rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- **Surgery as a boundary.**  The smooth oriented manifold `(M, o)` is a result of surgery on the
framed link `L` exactly when it is homeomorphic to the boundary of the 4-ball with a 2-handle
attached along a tubular neighbourhood of each component, with parallels that link the components
as the framings say, by a homeomorphism that is on the part of the boundary that comes from `S³`
smooth and compatible with the orientation of `S³` as the boundary of the ball. -/
theorem isSurgery_iff (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (o : Manifold.Orientation I M) :
    IsSurgery L M o ↔ IsManifold I ∞ M ∧
      ∃ T : Knot.Tube L.toLink, (∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i) ∧
        ∃ (h : M ≃ₜ TopManifold.boundary 4 (Trace (attachingMap T)))
          (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M),
          (∀ x, x ∉ T.openTube → (h (g x) : Trace (attachingMap T)) =
            Trace.ball (attachingMap T) ⟨x, sphere_subset_closedBall x.2⟩) ∧
          ContMDiffOn (𝓡 3) I ∞ g T.closedTubeᶜ ∧
          ∀ x, x ∉ T.closedTube → (Manifold.sphereOrientation 3).PreservesAt o g x := by
  refine and_congr_right fun _ => exists_congr fun T => and_congr_right fun _ => ?_
  rw [boundary_trace T]

/-- **The 4-manifold of a framed link.**  Each framed link `L` in `S³ = ∂B⁴` has a compact smooth
oriented 4-manifold `W_L`, the ball with a 2-handle attached along each component, and every result
of surgery on `L` is homeomorphic to the boundary `∂W_L`. -/
theorem exists_twoHandlebody
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CompactSpace W)
      (_ : ChartedSpace (EuclideanHalfSpace 4) W) (_ : IsManifold (𝓡∂ 4) 1 W)
      (oW : Manifold.Orientation (𝓡∂ 4) W), IsTwoHandlebody L W oW ∧
        ∀ (M : Type) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
          (o : Manifold.Orientation I M), IsSurgery L M o →
            Nonempty (M ≃ₜ (𝓡∂ 4).boundary W) := by
  obtain ⟨W, _, _, _, _, hW, oW, T, g, η, hT, φ, hφ⟩ := exists_compact_twoHandlebodyData L
  refine ⟨W, _, inferInstance, inferInstance, _, _, oW, ⟨hW, T, hT, φ, g, η, hφ⟩, ?_⟩
  rintro M _ _ _ o ⟨-, T', hT', h, -⟩
  obtain ⟨e⟩ := Trace.nonempty_homeomorph_boundary_of_sphereLinkingNumber_eq T' T fun i =>
    (hT' i).trans (hT i).symm
  have hbd : φ '' Trace.surgeredSphere (attachingMap T) = (𝓡∂ 4).boundary W := by
    rw [← boundary_trace T, TopManifold.image_boundary, TopManifold.boundary_eq_modelBoundary]
  exact ⟨h.trans (e.trans ((φ.image _).trans (Homeomorph.setCongr hbd)))⟩

end Checks.SurgeryBoundary

end
