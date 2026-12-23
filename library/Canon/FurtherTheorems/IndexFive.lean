/-
The group–subgroup subfactor of a given subgroup of a finite group.
-/
import Canon.Subfactor.GroupSubgroup

/-!
# The group–subgroup subfactor of a subgroup

A subgroup `S` of a finite group `G` and an outer action of `G` on the hyperfinite factor `R` of
type II₁ give the inclusion `R ^ G ⊆ R ^ S` of fixed point algebras, whose index is `[G : S]`.
`Subfactor.IsGroupSubgroupSubfactor` says that an inclusion arises in this way from some pair with
a given index; here the pair itself is given, as the classification at index five needs it.

## Main definition

* `FurtherTheorems.IndexFive.IsGroupSubgroupSubfactorOf N M S`: the inclusion `N ⊆ M` is the
  group–subgroup subfactor of `S`.
-/

open Subfactor

universe u v

namespace FurtherTheorems.IndexFive

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The inclusion `N ⊆ M` is the group–subgroup subfactor of a subgroup `S` of a finite group `G`:
it is conjugate to the inclusion `R ^ G ⊆ R ^ S` of the fixed point algebras of an outer action of
`G` on a hyperfinite factor `R` of type II₁.

See more: jones-morrison-snyder-index-5 p.36
Convention: the fixed-point form `R ^ G ⊆ R ^ S`, as in `Subfactor.IsGroupSubgroupSubfactor`; `R ⋊ S ⊆ R ⋊ G` of p.3 is its dual. The subfactor is taken up to conjugacy. -/
def IsGroupSubgroupSubfactorOf (N M : VonNeumannAlgebra H) {G : Type v} [Group G]
    (S : Subgroup G) : Prop :=
  N ≤ M ∧ Finite G ∧ ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
    (_ : CompleteSpace K) (R P Q : VonNeumannAlgebra K)
    (α : G →* (R.toStarSubalgebra ≃⋆ₐ[ℂ] R.toStarSubalgebra)),
    R.IsIIOneFactor ∧ R.IsHyperfiniteB ∧ IsOuterAction R α ∧
      IsFixedPointAlgebra R α Set.univ P ∧ IsFixedPointAlgebra R α (S : Set G) Q ∧
      AreConjugate N M P Q

end FurtherTheorems.IndexFive
