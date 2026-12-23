/-
Height systems: a height function on a space together with the neighbourhoods of an end.
-/
import Canon.Lemmas.Duality.CompactSupport
import Mathlib.Topology.Order.Compact

/-!
# Height systems

Let `E` be a space with a continuous height function `h : E → ℝ` and a family `𝒩` of open
subsets, the neighbourhoods of an end of `E`, such that the sets `Gᶜ ∩ {|h| ≤ a}` with `G ∈ 𝒩` are
compact and exhaust the compact subsets of `E` (`AlgebraicTopology.IsHeightSystem`).  The example
in view is an infinite cyclic cover `p : E → M ∖ Z` of the complement of a compact subset `Z` of a
compact space `M`, with a height function that the generator of the deck group raises by one, and
with `𝒩` the preimages of the punctured neighbourhoods `N ∖ Z` of `Z`.
-/

universe u

open Set

namespace AlgebraicTopology

variable {E : Type u} [TopologicalSpace E]

/-- A **height system** on a space `E`: a continuous function `h : E → ℝ`, the height, and a
non-empty family `𝒩` of open subsets of `E`, directed downwards, such that the sets
`Gᶜ ∩ {|h| ≤ a}` with `G ∈ 𝒩` are compact and every compact subset of `E` misses a member of
`𝒩`.  The members of `𝒩` are the neighbourhoods of the end of `E` that is not controlled by the
height. -/
structure IsHeightSystem (h : E → ℝ) (𝒩 : Set (Set E)) : Prop where
  /-- The height is continuous. -/
  continuous : Continuous h
  /-- There is a neighbourhood of the end. -/
  nonempty : 𝒩.Nonempty
  /-- The neighbourhoods of the end are open. -/
  isOpen : ∀ G ∈ 𝒩, IsOpen G
  /-- Two neighbourhoods of the end contain a third. -/
  directed : ∀ G₁ ∈ 𝒩, ∀ G₂ ∈ 𝒩, ∃ G ∈ 𝒩, G ⊆ G₁ ∩ G₂
  /-- Away from the end, the sets of bounded height are compact. -/
  isCompact : ∀ G ∈ 𝒩, ∀ a : ℝ, IsCompact (Gᶜ ∩ {x | |h x| ≤ a})
  /-- Every compact set misses a neighbourhood of the end. -/
  exists_disjoint : ∀ K : Set E, IsCompact K → ∃ G ∈ 𝒩, Disjoint K G

end AlgebraicTopology
