import Canon.AlgebraicTopology.ModelCategory.Equivariant.Family
import Canon.AlgebraicTopology.OrthogonalSpace.GlobalFamily
import Canon.AlgebraicTopology.Spectrum.Equivariant.Diagram.GSpace
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Shift.ShiftedHom

universe u

namespace FamilyPair.Widening

/-- As it stood:
The whole group as a closed subgroup. -/
def topC (G : Type u) [Group G] [TopologicalSpace G] : ClosedSubgroup G := ⟨⊤, isClosed_univ⟩

end FamilyPair.Widening

namespace ClosedSubgroup

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- Variant of `IsAdjacent` without the conditions that `𝒞` and `𝒞'` are families:
`(𝒞', 𝒞)` is an adjacent pair: `𝒞 ⊆ 𝒞'` and `𝒞' \ 𝒞` is exactly one conjugacy class
`{gHg⁻¹ | g ∈ G}` of closed subgroups (in particular it is non-empty). -/
def IsAdjacentOld (𝒞 𝒞' : Set (ClosedSubgroup G)) : Prop :=
  𝒞 ⊆ 𝒞' ∧ ∃ H ∈ 𝒞' \ 𝒞, ∀ K : ClosedSubgroup G,
    K ∈ 𝒞' \ 𝒞 ↔ ∃ g : G, K.toSubgroup = H.toSubgroup.map (MulAut.conj g).toMonoidHom

open FamilyPair.Widening in
/-- As it stood:
`(∅, {G})` is adjacent, `{G} \ ∅` being the conjugacy class of `G`. Catches a
conjugation condition that no pair satisfies (wrong direction of `map`, conjugacy read as equality
of `G`-sets). -/
theorem isAdjacent_empty_singleton_top_old (G : Type u) [Group G] [TopologicalSpace G] :
    IsAdjacentOld ∅ {topC G} := by
  refine ⟨Set.empty_subset _, topC G, ⟨rfl, id⟩, fun K => ?_⟩
  rw [Set.sdiff_empty, Set.mem_singleton_iff]
  constructor
  · rintro rfl
    exact ⟨1, (Subgroup.map_top_of_surjective _ (MulAut.conj 1).surjective).symm⟩
  · rintro ⟨g, hg⟩
    exact toSubgroup_injective
      (hg.trans (Subgroup.map_top_of_surjective _ (MulAut.conj g).surjective))

end ClosedSubgroup
