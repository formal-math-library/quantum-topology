/-
Bordisms mapped injectively onto a connected set.
-/
import Canon.Bordism.Basic

/-!
# Connected bordisms

A bordism is compact, so it is homeomorphic to its image under an injective continuous map to a
Hausdorff space, and connected when the image is.

## Main results

* `BordismB.connectedSpace_of_range`: a bordism with a connected image is connected.
-/

open Set

namespace BordismB

/-- A bordism mapped continuously and injectively onto a connected subset of a Hausdorff space
is connected, being compact. -/
theorem connectedSpace_of_range {m : ℕ} {M N : ClosedOrientedManifold m} (W : BordismB M N)
    {X : Type*} [TopologicalSpace X] [T2Space X] {ι : W.carrier → X} (hc : Continuous ι)
    (hinj : Function.Injective ι) (h : IsConnected (range ι)) : ConnectedSpace W.carrier := by
  have he := (hc.isClosedEmbedding hinj).isInducing
  have : PreconnectedSpace W.carrier :=
    ⟨by rw [← he.isPreconnected_image, image_univ]; exact h.isPreconnected⟩
  obtain ⟨_, x, -⟩ := h.nonempty
  exact ⟨⟨x⟩⟩

end BordismB
