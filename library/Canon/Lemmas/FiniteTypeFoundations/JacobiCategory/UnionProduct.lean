/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FiniteTypeFoundations.JacobiCategory.DiagramAlgebra

/-!
# The product of diagrams by disjoint union

Diagrams with coloured legs are multiplied by putting one beside the other.  This describes the
product on the classes of diagrams, and only one bilinear map is given by it.

## Main results

* `FiniteTypeFoundations.DiagramSpace.eq_mulHom_iff`: the bilinear map is determined by diagrams.
-/

namespace FiniteTypeFoundations.DiagramSpace

open Jacobi

/-- **The disjoint union** is the only bilinear map that carries two diagrams to the diagram that
consists of both, every leg with its colour. -/
theorem eq_mulHom_iff {k : Type*} [CommRing k] {C : Type}
    {B : DiagramSpace k C →ₗ[k] DiagramSpace k C →ₗ[k] DiagramSpace k C} :
    B = mulHom k C ↔ ∀ (m n : ℕ) (L M : Type) [Fintype L] [Fintype M] (G : Diagram (Fin m) L)
      (c : L → C) (H : Diagram (Fin n) M) (d : M → C),
        B (of k G c) (of k H d) = of k (G.sum H) (Sum.elim c d) := by
  refine ⟨?_, fun h => hom_ext fun m L _ _ G c => hom_ext fun n M _ _ H d => ?_⟩
  · rintro rfl m n L M _ _ G c H d
    exact mulHom_of_of G c H d
  · rw [h, mulHom_of_of]

end FiniteTypeFoundations.DiagramSpace
