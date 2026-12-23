import Canon.CobordismSingularities.Structured.Proofs.Excision.OfShape
import Canon.Lemmas.Topology.OrthonormalFrameTrivial

/-!
# The spaces of frames of a structured shape

The matrices act continuously on the frames of every bundle of a structured shape, and over a
Hausdorff base the frames form a Hausdorff space.

## Main results

* `CobordismSingularities.Structured.Excision.continuousSMul_frame`: the continuous action.
* `CobordismSingularities.Structured.Excision.t2Space_frame`: frames over Hausdorff bases.
-/

open Bundle Set

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k : ℕ} (X : StructuredShape n k) (j : Fin (k + 1))

/-- The matrices act continuously on the frames. -/
theorem continuousSMul_frame :
    ContinuousSMul (Matrix.orthogonalGroup (Fin (n - j)) ℝ) ((ofShape X).Frame j) :=
  OrthonormalFrameB.isPrincipalBundle_proj.continuousSMul

/-- The frames over a Hausdorff base form a Hausdorff space. -/
theorem t2Space_frame [T2Space (X.bundle j).Base] : T2Space ((ofShape X).Frame j) := by
  have hP : IsPrincipalBundle (Matrix.orthogonalGroup (Fin (n - j)) ℝ)
      (OrthonormalFrameB.proj (n := n - j) (E := (X.bundle j).Fiber)) :=
    OrthonormalFrameB.isPrincipalBundle_proj
  refine ⟨fun p q hpq ↦ ?_⟩
  by_cases he : OrthonormalFrameB.proj p = OrthonormalFrameB.proj q
  · obtain ⟨e, hx, -⟩ := hP (OrthonormalFrameB.proj p)
    have hp : p ∈ e.source := e.mem_source.2 hx
    have hq : q ∈ e.source := e.mem_source.2 (he ▸ hx)
    obtain ⟨u, v, hu, hv, hpu, hqv, huv⟩ :=
      t2_separation fun h ↦ hpq (e.toPartialEquiv.injOn hp hq h)
    exact ⟨e.source ∩ e ⁻¹' u, e.source ∩ e ⁻¹' v,
      e.toOpenPartialHomeomorph.isOpen_inter_preimage hu,
      e.toOpenPartialHomeomorph.isOpen_inter_preimage hv, ⟨hp, hpu⟩, ⟨hq, hqv⟩,
      (huv.preimage e).mono inter_subset_right inter_subset_right⟩
  · obtain ⟨u, v, hu, hv, hpu, hqv, huv⟩ := t2_separation he
    exact ⟨_, _, hu.preimage OrthonormalFrameB.continuous_proj,
      hv.preimage OrthonormalFrameB.continuous_proj, hpu, hqv, huv.preimage _⟩

end CobordismSingularities.Structured.Excision
