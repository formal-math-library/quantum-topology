import Canon.Export.FiniteType.FramedBraidClosure
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Braid.Perm

/-!
# Existence of closures of framed braids

A braid with integers at its positions that are constant on the cycles has a framed closure.

## Main results

* `Export.exists_isFramedBraidClosure_of_constant`
-/

noncomputable section

open scoped Manifold
open Metric (sphere)

namespace Export

open Braid

/-- Integers constant on the cycles of a braid are framings of a closure of it. -/
theorem exists_isFramedBraidClosure_of_constant {n : ℕ} (β : BraidGroup n) (φ : Fin n → ℤ)
    (hφ : ∀ p q, (BraidGroup.toPerm n β).SameCycle p q → φ p = φ q) :
    ∃ (m : ℕ) (g : Fin n → Fin m)
      (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
      (IsBraidClosureThrough β g L.toLink ∧
         ∀ p, L.framing (g p) = φ p) := by
  obtain ⟨x, rfl⟩ := BraidGroup.mk_surjective n β
  obtain ⟨w, rfl⟩ : ∃ w, FreeGroup.mk w = x := Quot.exists_rep x
  have hf := ClosedBraid.existsUnique_sameCycle_cycleMin (strandPerm w)
  choose g hg using fun k => (hf k).exists
  have hcyc : ∀ p, (BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w))).SameCycle
      (ClosedBraid.cycleMin (strandPerm w) (g p)) p := fun p => by
    rw [← Equiv.Perm.sameCycle_inv, ← strandPerm_eq_toPerm_inv]
    exact hg p
  exact ⟨_, g, ⟨(ClosedBraid.closedBraid w (ClosedBraid.cycleMin (strandPerm w)) hf).toSphere,
      fun c => φ (ClosedBraid.cycleMin (strandPerm w) c)⟩, ⟨w, _, _, rfl,
    ClosedBraid.isClosedBraidFrom_closedBraid _ _ _, Knot.Link.IsotopicB.refl _, hcyc⟩,
    fun p => hφ _ _ (hcyc p)⟩

end Export
