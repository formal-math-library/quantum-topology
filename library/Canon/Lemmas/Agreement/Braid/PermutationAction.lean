import Canon.Lemmas.Topology.UnorderedConfiguration
import Mathlib.Data.Finite.Perm

/-!
# Permutations act freely on configurations

A permutation that fixes a tuple of distinct points is the identity, so the tuples over one
unordered configuration correspond to the permutations of the indices: `n!` of them for `n`
points.

## Main results

* `RefAgreement.Braid.eq_one_of_comp_eq`: freeness.
* `RefAgreement.Braid.card_preimage_mk`: the number of tuples over an unordered configuration.
-/

universe u v

open Function Nat

namespace RefAgreement.Braid

section Library

variable {I : Type u} {M : Type v} [TopologicalSpace M]

/-- A permutation of the indices that fixes a tuple of distinct points is the identity. -/
theorem eq_one_of_comp_eq {σ : Equiv.Perm I} {x : TopCat.configurationSpace I M}
    (h : x.1 ∘ σ = x.1) : σ = 1 :=
  Equiv.ext fun i => x.2 (congrFun h i)

/-- The tuples over the unordered configuration of `x` are exactly the `x ∘ σ`, each for one
permutation `σ`. -/
theorem bijective_permute_fibre (x : TopCat.configurationSpace I M) :
    Bijective fun σ : Equiv.Perm I =>
      (⟨UnorderedConfigurationSpace.permute σ x, UnorderedConfigurationSpace.mk_permute σ x⟩ :
        UnorderedConfigurationSpace.mk ⁻¹' {UnorderedConfigurationSpace.mk x}) := by
  refine ⟨fun σ τ h => Equiv.ext fun i => x.2 (congrFun (congrArg (·.1.1) h) i), ?_⟩
  rintro ⟨y, hy⟩
  obtain ⟨σ, hσ⟩ := UnorderedConfigurationSpace.mk_eq_mk_iff.1 hy.symm
  exact ⟨σ, Subtype.ext (Subtype.ext hσ.symm)⟩

/-- Over every unordered configuration of finitely many points there are as many tuples as
permutations of the indices. -/
theorem card_preimage_mk [Finite I] (c : UnorderedConfigurationSpace I M) :
    Nat.card (UnorderedConfigurationSpace.mk ⁻¹' {c}) = (Nat.card I)! := by
  obtain ⟨x, rfl⟩ := UnorderedConfigurationSpace.mk_surjective c
  rw [← Nat.card_congr (Equiv.ofBijective _ (bijective_permute_fibre x)), Nat.card_perm]

end Library

end RefAgreement.Braid
