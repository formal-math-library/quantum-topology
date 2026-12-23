import Canon.Lemmas.EquivariantCohomology.OrbitMaps

/-!
# Bredon coefficient systems

A coefficient system, in the sense of Bredon, for a topological group `G` is a contravariant
functor from the homotopy category `hO` of the orbit category of `G` to abelian groups. The
objects of `hO` are the orbits `G/H` of the closed subgroups `H` of `G`, and its morphisms are the
`G`-homotopy classes of `G`-maps (`CategoryTheory.OrbitHomotopyCategory`).

## Main definitions

* `CategoryTheory.BredonCoefficientSystem G`: the coefficient systems for `G`.
* `CategoryTheory.BredonCoefficientSystem.onOrbits M`: the contravariant functor on the orbit
  category itself that underlies `M`, sending a `G`-map to the value of `M` on its `G`-homotopy
  class.
-/

universe u

open Opposite

namespace CategoryTheory

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A **coefficient system** for the topological group `G`, in the sense of Bredon: a contravariant
functor from `hO` to abelian groups, that is, a functor `hOᵒᵖ ⥤ Ab`. Here `hO` is the homotopy
category of the orbit category of `G`: its objects are the orbits `G/H` of the closed subgroups
`H`, and its morphisms `G/H → G/K` are the `G`-homotopy classes of `G`-maps. The source fixes a
compact Lie group `G`; nothing but the topological group is used, so `G` is any topological group
here.

See more: greenlees-may-equivariant-handbook p.9
See more: greenlees-may-equivariant-handbook p.8 -/
abbrev BredonCoefficientSystem : Type (u + 1) :=
  (OrbitHomotopyCategory G)ᵒᵖ ⥤ AddCommGrpCat.{u}

variable {G}

/-- The contravariant functor on the orbit category `O` of `G` that underlies a coefficient
system `M`: it has the value `M(G/H)` at the orbit `G/H`, and sends a `G`-map `f : G/H → G/K` to
the homomorphism `M(G/K) → M(G/H)` that `M` assigns to the `G`-homotopy class of `f`. -/
def BredonCoefficientSystem.onOrbits (M : BredonCoefficientSystem G) :
    (TopOrbitCategory G)ᵒᵖ ⥤ AddCommGrpCat.{u} :=
  (Quotient.functor (TopOrbitCategory.GHomotopic G)).op ⋙ M

end CategoryTheory
