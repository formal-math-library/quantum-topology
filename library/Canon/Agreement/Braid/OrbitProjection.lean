import Canon.Lemmas.Topology.UnorderedConfiguration

/-!
# The projection from ordered to unordered configurations

For an index type `I` and a space `M`, the permutations of `I` act on the configurations
`I → M` by precomposition, and the unordered configurations are the orbits, with the quotient
topology. This file names the projection onto the orbits as a continuous map.

## Main definitions

* `RefAgreement.Braid.orbitProjection I M`: the configuration of a tuple, its order forgotten.
-/

universe u v

namespace RefAgreement.Braid

/-- The orbit projection `F(M; I) → F(M; I)/Σ_I` from ordered to unordered configurations: an
injective tuple goes to its orbit under the permutations of the indices. It is continuous, the
target having the quotient topology.

See more: birman-brendle-braids-survey p.4
See more: standard textbooks
See more: egno-tensor-categories p.215
Convention: any index type and any space are allowed; the sources take `I` finite with `n` elements and `M` a manifold, for instance the plane. -/
def orbitProjection (I : Type u) (M : Type v) [TopologicalSpace M] :
    C(TopCat.configurationSpace I M, UnorderedConfigurationSpace I M) :=
  ⟨UnorderedConfigurationSpace.mk, UnorderedConfigurationSpace.continuous_mk⟩

end RefAgreement.Braid
