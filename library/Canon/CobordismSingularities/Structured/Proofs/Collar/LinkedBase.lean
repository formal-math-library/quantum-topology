import Canon.CobordismSingularities.Structured.Proofs.Collar.LinkedFrames
import Canon.CobordismSingularities.Structured.Proofs.Collar.SmoothingWalls
import Canon.CobordismSingularities.Structured.Proofs.Excision.FrameSpaces
import Canon.Lemmas.Topology.OrthonormalFrameTrivial

/-!
# The frames of the deepest bundle of a datum

Near every point of the base the links of a datum are a trivial family, so the points with a link
form a clopen part of the base, and a frame is linked exactly when it lies over this part.  The
frames form a Hausdorff space over a Hausdorff base, with continuous action of the matrices.

## Main definitions

* `CobordismSingularities.Collar.linkedBase X`: the points of the base with a link.

## Main results

* `CobordismSingularities.Collar.isLinked_ofShape_iff`: linked frames are those over it.
* `CobordismSingularities.Collar.isClopen_linkedBase`: it is clopen.
* `CobordismSingularities.Collar.continuousSMul_topFrame`, `t2Space_topFrame`: the frames.
-/

open Bundle Set Canon.Bordism
open CobordismSingularities.Structured.Excision (ofShape)

noncomputable section

namespace CobordismSingularities.Collar

open StructuredSingularityDatum

variable {n k : ℕ} (X : StructuredSingularityDatum n (k + 1))

/-- The points of the base of the deepest bundle with a link. -/
def linkedBase : Set (X.bundle (Fin.last k).succ).Base :=
  {x | ∃ j q, (x, q) ∈ X.toStructuredShape.linkVectors (Fin.last k) j}

/-- **A frame is linked exactly over the points with a link.** -/
theorem isLinked_ofShape_iff (f : (ofShape X.toStructuredShape).Frame (Fin.last k).succ) :
    IsLinked (ofShape X.toStructuredShape) f ↔ f.proj ∈ linkedBase X := by
  constructor
  · rintro ⟨j, ⟨e, r⟩, hr⟩
    exact ⟨j, _, ((exists_mem_span_iff f j e 0).1 ⟨r, hr, Submodule.zero_mem _⟩).1⟩
  · rintro ⟨j, ⟨e, u⟩, hu⟩
    obtain ⟨r, hr, -⟩ := (exists_mem_span_iff f j e (u, 0)).2 ⟨hu, fun _ _ ↦ rfl⟩
    exact ⟨j, _, hr⟩

/-- **The points with a link form a clopen part of the base.** -/
theorem isClopen_linkedBase : IsClopen (linkedBase X) := by
  have h : ∀ x₀, ∃ U, IsOpen U ∧ x₀ ∈ U ∧ ∀ x ∈ U, x ∈ linkedBase X ↔ x₀ ∈ linkedBase X := by
    intro x₀
    obtain ⟨U, r, ε, hU, hx₀, -, htriv, -⟩ := (X.isLinkBundle (Fin.last k)).2.2.2 x₀
    refine ⟨U, hU, hx₀, fun x hx ↦ ⟨fun ⟨j, q, hq⟩ ↦ ?_, fun ⟨j, q, hq⟩ ↦ ?_⟩⟩ <;>
      obtain ⟨h, g, -, -, hhg, -⟩ := htriv j
    · exact ⟨j, _, ((hhg x hx).2 q hq).1⟩
    · exact ⟨j, _, ((hhg x hx).1 q hq).1⟩
  refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x₀ hx₀ ↦ ?_),
    isOpen_iff_mem_nhds.2 fun x₀ hx₀ ↦ ?_⟩ <;>
  obtain ⟨U, hU, hxU, hiff⟩ := h x₀
  · exact Filter.mem_of_superset (hU.mem_nhds hxU) fun x hx h' ↦ hx₀ ((hiff x hx).1 h')
  · exact Filter.mem_of_superset (hU.mem_nhds hxU) fun x hx ↦ (hiff x hx).2 hx₀

/-- The matrices act continuously on the frames. -/
theorem continuousSMul_topFrame :
    ContinuousSMul (Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ)
      ((ofShape X.toStructuredShape).Frame (Fin.last k).succ) :=
  Structured.Excision.continuousSMul_frame X.toStructuredShape (Fin.last k).succ

/-- The frames over a Hausdorff base form a Hausdorff space. -/
theorem t2Space_topFrame [T2Space (X.bundle (Fin.last k).succ).Base] :
    T2Space ((ofShape X.toStructuredShape).Frame (Fin.last k).succ) :=
  Structured.Excision.t2Space_frame X.toStructuredShape (Fin.last k).succ

end CobordismSingularities.Collar
