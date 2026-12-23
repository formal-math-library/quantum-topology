/-
The edges of the odd Khovanov cube are the pairs of neighbouring vertices.
-/
import Canon.Khovanov.Odd.EdgeMap

/-!
# Edges of the cube of oriented resolutions

An edge of the cube is usually given by its two ends: two vertices which agree but for one crossing,
where the first has the 0-resolution and the second the 1-resolution.  The library gives it by its
start and the crossing that changes.  Both descriptions have the same edges.

## Main results

* `Checks.OddCubeEdges.existsUnique_edge_iff`: which pairs of vertices are joined, and by how many
  edges.
* `Checks.OddCubeEdges.card_edge_mul_two`: a cube of dimension `n` has `n 2ⁿ⁻¹` edges.
-/

open Diagram OddKhovanov

namespace Checks.OddCubeEdges

variable {D : PD}

/-- **Edges as pairs of vertices.**  Exactly one edge of the cube runs from `I₀` to `I₁` if these
differ at a single crossing, with the value 0 at the start and 1 at the end; else there is none. -/
theorem existsUnique_edge_iff (I₀ I₁ : D.State) :
    ((∃! e : Edge D, e.source = I₀ ∧ e.target = I₁) ↔
        ∃ x, I₀ x = false ∧ I₁ x = true ∧ ∀ y, x ≠ y → I₀ y = I₁ y) ∧
      ((∃ e : Edge D, e.source = I₀ ∧ e.target = I₁) ↔
        ∃! e : Edge D, e.source = I₀ ∧ e.target = I₁) := by
  have huniq : ∀ e e' : Edge D, e.source = e'.source → e.target = e'.target → e = e' := by
    rintro ⟨⟨s, c⟩, h⟩ ⟨⟨s', c'⟩, h'⟩ (rfl : s = s') ht
    have hc : c = c' := by
      by_contra hne
      have h1 := congrFun ht c
      simp only [Edge.target, Function.update_self, Function.update_of_ne hne] at h1
      exact absurd (h1.trans h) (by decide)
    subst hc
    rfl
  have hex : (∃ e : Edge D, e.source = I₀ ∧ e.target = I₁) ↔
      ∃! e : Edge D, e.source = I₀ ∧ e.target = I₁ :=
    ⟨fun ⟨e, h₀, h₁⟩ => ⟨e, ⟨h₀, h₁⟩, fun e' h' =>
      huniq e' e (h'.1.trans h₀.symm) (h'.2.trans h₁.symm)⟩, fun h => h.exists⟩
  refine ⟨hex.symm.trans ⟨?_, ?_⟩, hex⟩
  · rintro ⟨e, rfl, rfl⟩
    exact ⟨e.crossing, e.2, Function.update_self .., fun y hy =>
      (Function.update_of_ne hy.symm ..).symm⟩
  · rintro ⟨x, h₀, h₁, h⟩
    refine ⟨⟨(I₀, x), h₀⟩, rfl, funext fun y => ?_⟩
    obtain rfl | hy := eq_or_ne x y
    · exact (Function.update_self ..).trans h₁.symm
    · exact (Function.update_of_ne hy.symm ..).trans (h y hy)

/-- A cube of dimension `n` has `n 2ⁿ⁻¹` edges. -/
theorem card_edge_mul_two : Fintype.card (Edge D) * 2 = D.numCrossings * 2 ^ D.numCrossings := by
  have e : Edge D × Bool ≃ (Fin D.numCrossings → Bool) × Fin D.numCrossings :=
    { toFun := fun p => (Function.update p.1.1.1 p.1.1.2 p.2, p.1.1.2)
      invFun := fun q => (⟨(Function.update q.1 q.2 false, q.2), Function.update_self ..⟩, q.1 q.2)
      left_inv := by
        rintro ⟨⟨⟨s, c⟩, h⟩, b⟩
        have hs : Function.update s c false = s := by
          rw [← show s c = false from h, Function.update_eq_self]
        simp [hs]
      right_inv := by
        rintro ⟨s, c⟩
        simp }
  have h := Fintype.card_congr e
  simpa [mul_comm] using h

end Checks.OddCubeEdges
