import Canon.AlgebraicTopology.SingularCohomology
import Canon.Topology.MilnorJoin

/-!
# The group cohomology of a topological group

The group cohomology of a topological group `G` with coefficients in an abelian group `F` is the
singular cohomology `H^k(BG; F)` of a classifying space `BG` of `G`, the base of a universal
principal `G`-bundle `EG → BG`. The classifying space is taken in Milnor's model: `EG` is the
infinite join `G * G * ⋯` (`MilnorJoin G`), a contractible space with a free action of `G`, and
`BG` is its orbit space (the space `MilnorJoin.Base G`); for a topological group the projection
is a principal `G`-bundle (`MilnorJoin.isPrincipalBundle_proj`).

## Main definitions

* `AlgebraicTopology.classifyingSpaceCohomology G F k`: the group cohomology `H^k(BG; F)`.
-/

universe u v

namespace AlgebraicTopology

/-- The **group cohomology** `H^k(BG; F)` of a topological group `G` with coefficients in an
abelian group `F`: the `k`-th singular cohomology, with coefficients in `F`, of the classifying
space `BG` of `G`. Here `BG` is the base of Milnor's universal bundle `EG → BG`, the orbit space
of the infinite join `EG = G * G * ⋯` under the action of `G`. It is the cohomology of the
space `BG` and not that of the underlying space of `G`; the integral group cohomology `H^k(BG; ℤ)`
is the case `F = ℤ`. It is an abelian group, with the addition of singular cohomology classes.

See more: standard textbooks
Convention: the classifying space is Milnor's model, the orbit space of the infinite join `MilnorJoin G` under the action of `G` by left translation of the coordinates, with the quotient topology; the definition is made for every group with a topology, the case of the source being a topological group -/
noncomputable def classifyingSpaceCohomology (G : Type u) [Group G] [TopologicalSpace G]
    (F : Type v) [AddCommGroup F] (k : ℕ) : Type (max u v) :=
  singularCohomologyB ℤ (MulAction.orbitRel.Quotient G (MilnorJoin G)) F k

/-- The addition of group cohomology classes: that of the singular cohomology classes of the
classifying space. -/
noncomputable instance classifyingSpaceCohomology.instAddCommGroup (G : Type u) [Group G]
    [TopologicalSpace G] (F : Type v) [AddCommGroup F] (k : ℕ) :
    AddCommGroup (classifyingSpaceCohomology G F k) := by
  delta classifyingSpaceCohomology
  infer_instance

end AlgebraicTopology
