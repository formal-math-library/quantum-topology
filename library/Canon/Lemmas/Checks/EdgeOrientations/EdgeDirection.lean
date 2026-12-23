/-
The edge directions of a state sum are the orientations of the edges.
-/
import Canon.Lemmas.Checks.EdgeOrientations
import Canon.RelativeModular.Spherical.StateSum

/-!
# Directed edges of a triangulation in their two uses

The state sum of a relative G-spherical category and the branchings of quantum hyperbolic
invariants both start from a direction for every edge of a triangulation.

* `Checks.EdgeOrientations.isOrientation_iff_exists_edgeDirection`: the two are the same.
-/

open TuraevViro

namespace Checks.EdgeOrientations

variable {M : Type*} [TopologicalSpace M] {L : Set M}

/-- **Directions of edges.** A relation on the vertices of the tetrahedra is a direction for every
edge exactly when it is the one of an `HTriangulation.EdgeDirection`. -/
theorem isOrientation_iff_exists_edgeDirection (H : HTriangulation M L)
    (o : H.tri.Tet → Fin 4 → Fin 4 → Prop) :
    IsOrientation H.tri o ↔ ∃ D : H.EdgeDirection, ∀ t a b, o t a b ↔ D.forward t a b = true := by
  classical
  refine ⟨fun h => ⟨⟨fun t a b => decide (o t a b), fun t a => by simpa using h.irrefl t a,
    fun t a b hab => ?_, fun f a b ha hb => ?_⟩, fun t a b => by simp⟩, ?_⟩
  · by_cases hb : o t a b <;> simp [hb, h.swap t a b hab]
  · simpa using h.glue f a b ha hb
  · rintro ⟨D, hD⟩
    refine ⟨fun t a => by simp [hD, D.forward_self], fun t a b hab => ?_, fun f a b ha hb => ?_⟩
    · rw [hD, hD, D.forward_swap t a b hab, Bool.not_eq_true', Bool.not_eq_true]
    · rw [hD, hD, D.forward_perm f a b ha hb]

end Checks.EdgeOrientations
