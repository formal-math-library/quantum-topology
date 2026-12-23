/-
The invariant τ of the twice twisted positive Whitehead double of the trefoil, on grid diagrams.
-/
import Canon.KnotFloer.GridTau
import Canon.Lemmas.Grid.TauFunction
import Canon.Lemmas.Knot.TrefoilDouble.GridPresentation

/-!
# The grid invariant `τ` of the twice twisted positive double of the trefoil

The sixteen-crossing diagram of such a double is the picture of a grid of size eleven, whose
classes give `τ = 0`.

* `MixedLemmas.Knot.isGridTau_zero_of_isWhiteheadDouble_trefoil`.
-/

open scoped Manifold

namespace MixedLemmas.Knot

open _root_.Knot _root_.Knot.TrefoilDouble

/-- The grid diagrams of a 2-twisted positive Whitehead double of the right-handed trefoil, taken
with either orientation, give `τ = 0`. -/
theorem isGridTau_zero_of_isWhiteheadDouble_trefoil (h : Int.gcd 2 3 = 1)
    {D : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hD : IsWhiteheadDouble (Manifold.sphereOrientation 3) (torusKnot 2 3 h) 2 true D ∨
      IsWhiteheadDouble (Manifold.sphereOrientation 3) (torusKnot 2 3 h) 2 true D.reverse) :
    KnotFloer.IsGridTau D 0 := by
  obtain ⟨G₁, hG₁, hlev⟩ : ∃ G₁ : Grid.Diagram 11, G₁.Presents D ∧
      ∀ i, G₁.HasHatCycle i 0 ∧ ¬ G₁.HasHatCycle i (-1) := by
    rcases hD with hD | hD
    · exact ⟨_, codeGrid_presents h hD, hasHatCycle_codeGrid⟩
    · exact ⟨_, codeGridSwap_presents h hD, hasHatCycle_codeGridSwap⟩
  refine ⟨⟨_, G₁, hG₁⟩, fun n G hG => ?_⟩
  obtain ⟨m, rfl⟩ := hG.exists_add_two
  rw [Grid.Diagram.isHatTau_iff_hasHatCycle,
    Grid.Diagram.hasHatCycle_iff_of_presents hG hG₁ 0 0,
    Grid.Diagram.hasHatCycle_iff_of_presents hG hG₁ 0 0, zero_sub]
  exact hlev 0

end MixedLemmas.Knot
