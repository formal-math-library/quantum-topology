/-
Compact oriented surfaces by their boundary circles and their Euler characteristic.
-/
import Canon.Lemmas.Bordism.CompactSurfaceDiffeomorph
import Canon.Lemmas.Knot.SpanBordismLink
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.StandardModel
import Canon.Lemmas.Surface.TypeEuler
import Canon.Surface.CompactOriented

/-!
# The surface `Σ_{g,n}` by its Euler characteristic

Korinman's survey (page 3) calls `Σ_{g,n}` an oriented connected surface of genus `g` with `n`
boundary components.  The definition `Surface.CompactOriented` reads the genus through a model of
every type.  This file gives the numbers `g` and `n` a meaning which does not mention a model: a
smooth surface is a `Σ_{g,n}` exactly when it is compact, connected, Hausdorff and orientable, its
boundary has `n` connected components, and its Euler characteristic is `2 - 2 g - n`.

## Main statements

* `Checks.nonempty_compactOriented_iff`: the characterisation.
-/

open scoped Manifold ContDiff
open Set Surface AlgebraicTopology

namespace Checks

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {g n : ℕ}

/-- The boundary of a compact surface with `n` boundary circles has `n` connected components. -/
private theorem card_boundary (h : IsOfType S g n 0) :
    Nat.card (ConnectedComponents ((𝓡∂ 2).boundary S)) = n := by
  rw [boundary_eq_setOf_not_isPlanarAt (𝓡∂ 2) (by simp)]
  obtain ⟨D, P, hD, hdisj, hDP, -, ⟨e⟩⟩ := h
  exact card_connectedComponents_not_isPlanarAt_of_homeomorph D P (StandardModel.exists_chart g)
    (fun j => (hD j).continuous) (fun j => (hD j).injective) hdisj P.finite_toSet hDP e

/-- **The surfaces `Σ_{g,n}`.**  A smooth surface with boundary carries the structure of a compact
oriented surface of genus `g` with `n` boundary circles exactly when it is compact, connected,
Hausdorff and orientable, its boundary has `n` connected components and its Euler characteristic
is `2 - 2 g - n`. -/
theorem nonempty_compactOriented_iff [IsManifold (𝓡∂ 2) ∞ S] :
    Nonempty (CompactOriented S g n) ↔
      CompactSpace S ∧ ConnectedSpace S ∧ T2Space S ∧ Nonempty (Manifold.Orientation (𝓡∂ 2) S) ∧
        Nat.card (ConnectedComponents ((𝓡∂ 2).boundary S)) = n ∧
          eulerCharacteristic S = 2 - 2 * g - n := by
  constructor
  · rintro ⟨T⟩
    exact ⟨T.isOfType.compactSpace, T.isOfType.connectedSpace, T.isOfType.t2Space,
      ⟨T.orientation⟩, card_boundary T.isOfType, T.isOfType.eulerCharacteristic_eq_of_compact.2⟩
  · rintro ⟨_, _, _, ⟨o⟩, hn, hχ⟩
    obtain ⟨L, W, e, -⟩ := BordismB.exists_bordism_diffeomorph_of_compact o
    obtain ⟨g', n', h⟩ := W.exists_isOfType_of_connectedSpace e.toHomeomorph
    obtain rfl : n' = n := (card_boundary h).symm.trans hn
    have h1 := h.eulerCharacteristic_eq_of_compact.2
    obtain rfl : g' = g := by omega
    exact ⟨⟨o, h⟩⟩

end Checks
