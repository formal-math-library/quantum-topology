/-
A manifold over a torus with a punctured Poincaré sphere in it is not flat.
-/
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Detection.TorusProjection
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Proofs.Projection

/-!
# Manifolds over a torus that are not flat

If the manifold `W` over the torus is, near one coordinate of the torus, the product of a punctured
Poincaré sphere and a plane, there is no flattening of `W`.

## Main results

* `KirbySiebenmann.not_isFlattening`.
-/

open Set PLBlob

namespace KirbySiebenmann

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {W : Set ((Fin 5 → ℝ) × V)}

/-- **A manifold with a punctured Poincaré sphere in it is not flat.** -/
theorem not_isFlattening {P : Set ((Fin 3 → ℝ) × V)} (hP : IsPuncturedPoincareSphere P)
    (hPW : ∀ x v, |x 3 - 1 / 2| < 1 / 10 → ((x, v) ∈ W ↔ (![x 0, x 1, x 4], v) ∈ P))
    (h : PLHomeo W (univ : Set (Fin 5 → ℝ))) : ¬ IsFlattening h := fun hh => by
  obtain ⟨M, _, _, _, o, m, hM, ⟨e⟩⟩ := hP
  obtain ⟨R, hR⟩ := hh.exists_torusProjection_eq
  obtain ⟨C, hC⟩ := hh.exists_norm_torusProjection_sub_le
  exact false_of_projection hM m (continuous_torusProjection h)
    (isAffineSelectionAt_torusProjection h) hR hC (by norm_num) (stripHomeomorph h e hPW)
    (torusProjection_stripHomeomorph e hPW)

end KirbySiebenmann
