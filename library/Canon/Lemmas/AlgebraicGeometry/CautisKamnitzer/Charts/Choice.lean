/-
The universal chains over the intersections of the stack charts do not depend on a chart.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Charts

/-!
# The chart behind the universal chain of an intersection

The ring of the intersection of the charts of `U` is a localisation of the ring of one chart of
`U`.  Another chart of `U` gives a ring that is isomorphic to it by exactly one map that carries
one universal chain to the other.

## Main results

* `CautisKamnitzer.existsUnique_algEquiv_chartOverlap`: the same for every universal chain.
* `CautisKamnitzer.existsUnique_algEquiv_overlapRing`: any chart of `U` serves.
-/

namespace CautisKamnitzer

variable {N n : ℕ} (hn : n ≤ N) (U : ChartSet n)

/-- Exactly one isomorphism carries the chain `chartChain` to another universal chain for the same
frames. -/
theorem existsUnique_algEquiv_chartOverlap {A : Type} [CommRing A] [Algebra ℂ A]
    {L : Chain A N n} (hL : L.IsUniversalFor (chartFrames hn U)) :
    ∃! e : chartOverlap hn U ≃ₐ[ℂ] A, (chartChain hn U).map e.toAlgHom.toRingHom = L := by
  obtain ⟨e, he⟩ := (isUniversalFor_chartChain hn U).exists_algEquiv hL
  exact ⟨e, he, fun f hf => AlgEquiv.coe_toAlgHom_injective
    ((isUniversalFor_chartChain hn U).algHom_ext (Eq.trans hf he.symm))⟩

/-- The chain `chartChain` does not depend on the chart whose ring is localised: exactly one
isomorphism carries it to the chain made from any other chart of `U`. -/
theorem existsUnique_algEquiv_overlapRing {v : Fin n → Fin 2} (hv : v ∈ U.1) :
    ∃! e : chartOverlap hn U ≃ₐ[ℂ] OverlapRing (wordFrame hn v) (chartFrames hn U),
      (chartChain hn U).map e.toAlgHom.toRingHom =
        overlapChain (wordFrame hn v) (chartFrames hn U) :=
  existsUnique_algEquiv_chartOverlap hn U
    (isUniversalFor_overlapChain (Finset.mem_image_of_mem _ hv))

end CautisKamnitzer
