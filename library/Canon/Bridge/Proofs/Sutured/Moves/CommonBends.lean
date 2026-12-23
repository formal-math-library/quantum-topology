/-
Two diagrams of a sutured manifold have bends with one lower side up to moves.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.Confluence
import Canon.Bridge.Proofs.Sutured.Moves.Germ
import Canon.Bridge.Proofs.Sutured.Moves.GradientLikeEndpoint
import Canon.Bridge.Proofs.Sutured.Moves.RelativeFlat
import Canon.Bridge.Proofs.Sutured.Moves.RelativeJoined

/-!
# Common bends of two diagrams

Two diagrams of one sutured manifold are carried to two whose heights have one germ at the
boundary. Their lower sides are splitting sets relative to this germ, so they are joined by moves
with compact support and bends, and have bends that are moved into one another with compact
support.

## Main results

* `Sutured.Moves.exists_bends_of_eventuallyEq`: for two diagrams with one germ.
* `Sutured.Moves.exists_common_bends`: for any two diagrams.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.Moves

open EndFlow

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {P : Type u} [TopologicalSpace P] [T2Space P]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P] {ι : P → M}

/-- The lower sides of two diagrams with one height near the boundary have bends which are moved
into one another with compact support. -/
theorem exists_bends_of_eventuallyEq (hι : IsInteriorModel (n := 3) ι) (D D' : BalancedDiagram γ)
    (h : D'.height =ᶠ[𝓝ˢ ((𝓡∂ 3).boundary M)] D.height) :
    ∃ W W', Relation.ReflTransGen Bridge.Stable.IsBend (lowerSide ι D.height) W ∧
      Relation.ReflTransGen Bridge.Stable.IsBend (lowerSide ι D'.height) W' ∧
      IsCompactlyMovable W W' := by
  obtain ⟨v₀, hB⟩ := D.isGradientLike.exists_isBoundaryPair D.tori_eq_empty hι
  obtain ⟨f₀, hf₀, hU⟩ := D.isGradientLike.exists_isRelSplittingSet hB EventuallyEq.rfl
  obtain ⟨f₁, hf₁, hV⟩ := D'.isGradientLike.exists_isRelSplittingSet hB h
  exact Bridge.Stable.exists_bends_of_eqvGen hU.isLocallyFlat
    (eqvGen_of_isRelSplittingSet hB hf₀ hf₁ hU hV)

/-- **Two diagrams have common bends.** Up to isotopies of the manifold that fix the
boundary and keep admissibility, any two diagrams of a sutured manifold have one height near the boundary and bends of their lower sides
which are moved into one another with compact support. -/
theorem exists_common_bends (hι : IsInteriorModel (n := 3) ι) (D D' : BalancedDiagram γ) :
    ∃ (D₁ D₁' : BalancedDiagram γ) (W W' : Set P),
      (D.IsCarriedTo D₁ ∧ (D.IsAdmissible → D₁.IsAdmissible)) ∧
      (D'.IsCarriedTo D₁' ∧ (D'.IsAdmissible → D₁'.IsAdmissible)) ∧
      D₁'.height =ᶠ[𝓝ˢ ((𝓡∂ 3).boundary M)] D₁.height ∧
      Relation.ReflTransGen Bridge.Stable.IsBend (lowerSide ι D₁.height) W ∧
      Relation.ReflTransGen Bridge.Stable.IsBend (lowerSide ι D₁'.height) W' ∧
      IsCompactlyMovable W W' := by
  obtain ⟨D₁, D₁', g, U, hd, hd', -, -, ⟨hg, -⟩, hg', -⟩ := exists_common_germ D D'
  obtain ⟨W, W', hW, hW', hm⟩ := exists_bends_of_eventuallyEq hι D₁ D₁' (hg'.trans hg.symm)
  exact ⟨D₁, D₁', W, W', hd, hd', hg'.trans hg.symm, hW, hW', hm⟩

end Sutured.Moves

end
