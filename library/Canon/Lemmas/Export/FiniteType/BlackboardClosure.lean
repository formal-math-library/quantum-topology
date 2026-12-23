import Canon.Export.FiniteType.FramedBraidClosure
import Canon.Lemmas.Braid.ClosureFraming
import Canon.Lemmas.Export.FiniteType.CrossingLinking
import Canon.QuantumInvariant.ClosureSurgery

/-!
# The blackboard framing as a framed braid closure

A framed closure of a braid whose framing at each position is the crossing count of its
component with itself is a closure of some word with its blackboard framing, and conversely.

## Main results

* `Export.IsFramedBraidClosure.exists_isFramedClosure`: from writhes to the blackboard framing.
* `Export.exists_isFramedBraidClosure_of_isFramedClosure`: the converse.
-/

open scoped Manifold

namespace Export

open Braid
open ReshetikhinTuraev (Component linkingMatrix)

variable {n m : ℕ}

/-- For labels that name the components of a closed word, the diagonal linking entry is the
crossing count of the component with itself. -/
theorem linkingMatrix_self_eq_crossingCount {w : List (Fin (n - 1) × Bool)} {f : Fin m → Fin n}
    (hf : ∀ k : Fin n, ∃! c : Fin m, (strandPerm w).SameCycle (f c) k) {g : Fin n → Fin m}
    (hg : ∀ k, (strandPerm w).SameCycle (f (g k)) k) (c : Fin m) :
    linkingMatrix w (Component.mk w (f c)) (Component.mk w (f c)) =
      crossingCount (BraidGroup.mk n (FreeGroup.mk w)) g s(c, c) := by
  classical
  rw [crossingCount_mk_eq, linkingMatrix_self_eq_weightedExponent hf
    (fun k => (hf (strandPerm w k)).unique (hg _) ((hg k).apply_right))
    (fun c => (hf (f c)).unique (hg _) (Equiv.Perm.SameCycle.refl _ _)) c]
  congr 1
  funext x y
  simp

variable {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- A framed closure framed by the writhes is the blackboard closure of some word. -/
theorem IsFramedBraidClosure.exists_isFramedClosure {β : BraidGroup n} {g : Fin n → Fin m}
    (h : IsFramedBraidClosure β g L) :
    ∃ (w : List (Fin (n - 1) × Bool)) (e : Fin m → Component w),
      BraidGroup.mk n (FreeGroup.mk w) = β ∧ IsFramedClosure w L e := by
  obtain ⟨⟨w, f, L₀, rfl, hL₀, hiso, hfg⟩, hfr⟩ := h
  have hg : ∀ k, (strandPerm w).SameCycle (f (g k)) k := fun k => by
    rw [strandPerm_eq_toPerm_inv, Equiv.Perm.sameCycle_inv]
    exact hfg k
  refine ⟨w, fun c => Component.mk w (f c), rfl, f, L₀, hL₀, hiso, fun _ => rfl, fun c => ?_⟩
  have hc : g (f c) = c := (hL₀.1 (f c)).unique (hg _) (Equiv.Perm.SameCycle.refl _ _)
  have h2 := hfr (f c)
  simp only [hc] at h2
  rw [h2, linkingMatrix_self_eq_crossingCount hL₀.1 hg]

/-- The blackboard closure of a word is a framed closure of its braid framed by the writhes. -/
theorem exists_isFramedBraidClosure_of_isFramedClosure {w : List (Fin (n - 1) × Bool)}
    {e : Fin m → Component w} (h : IsFramedClosure w L e) :
    ∃ g : Fin n → Fin m, IsFramedBraidClosure (BraidGroup.mk n (FreeGroup.mk w)) g L := by
  obtain ⟨f, L₀, hL₀, hiso, he, hfr⟩ := h
  choose g hg using fun k => (hL₀.1 k).exists
  refine ⟨g, ⟨w, f, L₀, rfl, hL₀, hiso, fun p => ?_⟩, fun p => ?_⟩
  · rw [← Equiv.Perm.sameCycle_inv, ← strandPerm_eq_toPerm_inv]
    exact hg p
  · rw [hfr, he, linkingMatrix_self_eq_crossingCount hL₀.1 hg]

end Export
