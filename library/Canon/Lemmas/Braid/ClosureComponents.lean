/-
Closed braids with a given number of components.
-/
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Braid.ClosureBridge
import Canon.Lemmas.Diagram.FramedOfPresents
import Canon.Lemmas.Diagram.Presents

/-!
# Closed braids with a given number of components

* `Braid.ClosedBraid.exists_isClosedBraid_of_card`: a word whose closure diagram has `k`
  components has a closed braid with `k` components.
-/

open scoped Manifold ContDiff

namespace Braid

namespace ClosedBraid

variable {n : ℕ}

/-- A word whose closure diagram has `k` components has a closed braid that is a link with `k`
components: the closed braid has one component for each cycle of the permutation of the strands,
and its closure diagram has as many components as the link that it draws. -/
theorem exists_isClosedBraid_of_card {k : ℕ} (w : List (Fin (n - 1) × Bool))
    (hk : Fintype.card (closureDiagram w).Component = k) :
    ∃ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k,
      IsClosedBraid w K := by
  obtain ⟨L₀, hL₀⟩ := exists_isClosedBraid w
  have h := hL₀.isDiagramOf.toSphere.card_component
  rw [hk] at h
  subst h
  exact ⟨L₀, hL₀⟩

end ClosedBraid

end Braid
