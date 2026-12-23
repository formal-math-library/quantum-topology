/-
The identity cobordism is Lagrangian.
-/
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.Identity

/-!
# The identity is Lagrangian

The two ends of `F_g × [-1, 1]` induce one and the same isomorphism in first homology.

## Main results

* `FiniteTypeFoundations.Cobordism.isLagrangian_identity`.
-/

noncomputable section

namespace FiniteTypeFoundations.Cobordism

/-- The identity cobordism is Lagrangian. -/
theorem isLagrangian_identity (g : ℕ) : (Cobordism.identity g).IsLagrangian := by
  obtain ⟨ht, -, he⟩ := firstHomologyMap_identity_ends g
  exact ⟨by rw [LinearMap.range_eq_top.2 ht.2]; exact sup_top_eq _, by rw [he]⟩

end FiniteTypeFoundations.Cobordism

end
