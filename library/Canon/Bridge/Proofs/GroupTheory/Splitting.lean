import Canon.GroupTheory.Splitting
import Canon.Lemmas.GroupTheory.Splitting
import Canon.Other.Proofs.CharacterVariety.Splitting

/-!
# Splittings of groups in the two parts of the library

`Group.SplitsOver` is stated with subgroups of the group, and
`Canon.CharacterVariety.HasNontrivialSplittingOver` with an isomorphism from the group to an
abstract amalgam or HNN extension.

## Main results

* `Canon.CharacterVariety.HasNontrivialSplittingOver.splitsOver`.
-/

universe u

namespace Canon.CharacterVariety

variable {G : Type u} [Group G] {H : Subgroup G}

/-- A nontrivial splitting by an isomorphism with an abstract amalgam or HNN extension is a
splitting along subgroups of the group. -/
theorem HasNontrivialSplittingOver.splitsOver (h : HasNontrivialSplittingOver G H) :
    Group.SplitsOver H := by
  rcases h with ⟨K, _, C, _, φ, hφ, e, rfl⟩ | ⟨A, _, C₁, C₂, φ, e, rfl⟩
  · refine Or.inl ?_
    rw [Subgroup.comap_equiv_eq_map_symm' (f := e) (K := (Monoid.PushoutI.base φ).range)]
    exact Monoid.PushoutI.exists_subgroups_of_mulEquiv (fun i => (hφ i).1) (fun i => (hφ i).2)
      e.symm
  · refine Or.inr ?_
    rw [Subgroup.comap_equiv_eq_map_symm' (f := e) (K := C₁.map HNNExtension.of)]
    exact HNNExtension.exists_subgroup_of_mulEquiv e.symm

end Canon.CharacterVariety
