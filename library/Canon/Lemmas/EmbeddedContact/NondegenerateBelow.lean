/-
Contact forms with nondegenerate short closed orbits.
-/
import Canon.Manifold3.ReebOrbit

/-!
# Nondegenerate short orbits

Estimates for holomorphic curves of bounded energy involve only the closed orbits of bounded period.

## Main definition

* `EmbeddedContact.IsNondegenerateBelow α L`: the closed orbits of period less than `L`, and their
  covers of period less than `L`, are nondegenerate.
-/

universe u

open Manifold3
open scoped ContDiff Manifold

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

variable (α) in
/-- The form `α` has a Reeb flow, and whenever it brings a point `x` back after a time less than
`L`, its differential fixes no non-zero vector of `ker α` at `x`. -/
def IsNondegenerateBelow (L : ℝ) : Prop :=
  ∃ φ, IsReebFlow α φ ∧ ∀ (x : M) (T : ℝ), 0 < T → T < L → φ T x = x →
    ∀ v : EuclideanSpace ℝ (Fin 3), α x (fun _ => v) = 0 → flowDifferential φ T x v = v → v = 0

theorem isNondegenerateBelow_of_isNondegenerateReeb (h : IsNondegenerateReeb α) (L : ℝ) :
    IsNondegenerateBelow α L := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨φ, hφ, fun x T hT _ => h x T hT.ne'⟩

theorem IsNondegenerateBelow.mono {L L' : ℝ} (h : IsNondegenerateBelow α L') (hL : L ≤ L') :
    IsNondegenerateBelow α L := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨φ, hφ, fun x T hT hTL => h x T hT (hTL.trans_le hL)⟩

end EmbeddedContact
