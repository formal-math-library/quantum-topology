/-
Every link of space has the closure diagram of a braid word among its diagrams.
-/
import Canon.Lemmas.Braid.BraidedClosure
import Canon.Lemmas.Braid.ClosureBridge
import Canon.Lemmas.Knot.Braided

/-!
# Links as closures of braid words

By Alexander's theorem a link of `ℝ³` with at least one component is the closure of a braid, and the
closure diagram of a word of the braid is a diagram of the link.

## Main result

* `Braid.exists_closureDiagram_isDiagramOf`
-/

open scoped Manifold

namespace Braid

/-- A link of `ℝ³` with at least one component has the closure diagram of a braid word on
`n + 1` strands among its diagrams: Alexander's theorem, and the closure diagram of a word is a
diagram of its closed braid. -/
theorem exists_closureDiagram_isDiagramOf {m : ℕ} (hm : 0 < m)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m) :
    ∃ (n : ℕ) (w : List (Fin (n + 1 - 1) × Bool)),
      (closureDiagram w).IsDiagramOf (closureOrientation w) L := by
  obtain ⟨L₁, h01, hbr⟩ := L.exists_isotopic_braided
  obtain ⟨n, β, hβ⟩ := IsBraided.exists_isClosure (K := L₁) hbr
  have hβL : IsClosure β L := hβ.of_isotopic h01.symm
  have hn : 0 < n := by
    obtain ⟨w₀, L₀, -, ⟨f, -⟩, -⟩ := hβL
    exact Nat.pos_of_ne_zero fun h0 => by subst h0; exact (f ⟨0, hm⟩).elim0
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨w, -, hQ⟩ := hβL.exists_isDiagramOf
  exact ⟨n, w, hQ⟩

end Braid
