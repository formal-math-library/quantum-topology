/-
The reference chart in the rings of functions on intersections of charts does not matter.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Charts

/-!
# The reference chart of an intersection

The ring of functions on the intersection of a set of charts is a localisation of the ring of one
chart of the set.  Every chart of the set gives the same ring with the same universal chain, by
exactly one isomorphism.

## Main result

* `CautisKamnitzer.existsUnique_chartOverlap_algEquiv`
-/

noncomputable section

namespace CautisKamnitzer

variable {N n : ℕ}

/-- For every word `v` of `U`, exactly one isomorphism from the ring of functions on the
intersection of the charts of `U` to the localisation of the ring of the chart of `v` carries the
universal chain to the universal chain. -/
theorem existsUnique_chartOverlap_algEquiv (hn : n ≤ N) (U : ChartSet n) {v : Fin n → Fin 2}
    (hv : v ∈ U.1) :
    ∃! e : chartOverlap hn U ≃ₐ[ℂ] OverlapRing (wordFrame hn v) (chartFrames hn U),
      (chartChain hn U).map e.toAlgHom.toRingHom =
        overlapChain (wordFrame hn v) (chartFrames hn U) := by
  obtain ⟨e, he⟩ := (isUniversalFor_chartChain hn U).exists_algEquiv
    (isUniversalFor_overlapChain (Finset.mem_image_of_mem (wordFrame hn) hv))
  exact ⟨e, he, fun e' he' => AlgEquiv.coe_toAlgHom_injective
    ((isUniversalFor_chartChain hn U).algHom_ext (he'.trans he.symm))⟩

end CautisKamnitzer
