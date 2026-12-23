/-
Moduli of flat connections with prescribed holonomies along the boundary.
-/
import Canon.AlgebraicGeometry.CharacterVariety.OutAction

/-!
# Prescribed holonomies along the boundary

A flat connection is given up to gauge equivalence by its holonomy up to conjugation. Those with
holonomy in given conjugacy classes along given loops form the relative moduli space.
-/

namespace FlatConnection

/-- The **moduli space of flat connections with holonomy in the classes `C` along the loops
`ℓ`**, through holonomies: the conjugacy classes of homomorphisms `φ : π → G` with `φ ℓⱼ ∈ Cⱼ`.
For a compact surface `S` with boundary and a compact connected group this is the space of the flat
connections on `S × G` with holonomies in `C` round the boundary circles, modulo the gauge group of
the maps `S → G` (`FlatConnection.boundaryHolonomyModuli.exists_isQuotientMap_trivial`).  For every
compact group it is the space of such connections on all principal bundles, up to gauge equivalence
(`FlatConnection.exists_homeomorph_boundaryHolonomyModuli`).

See more: amm-lie-group-valued p.19
Convention: a flat connection up to gauge is recorded by its holonomy up to conjugation; `π` is any group, the source's being the fundamental group of a surface and `ℓⱼ` its boundary loops. -/
def boundaryHolonomyModuli {π G : Type*} [Group π] [Group G] {ι : Type*} (ℓ : ι → π)
    (C : ι → ConjClasses G) : Set (CharacterVariety.HomConj π G) :=
  {q | ∃ φ : π →* G, CharacterVariety.HomConj.mk φ = q ∧ ∀ j, ConjClasses.mk (φ (ℓ j)) = C j}

end FlatConnection
