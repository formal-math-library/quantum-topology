/-
The Lagrangian relation of a bordism of surfaces, and subspaces carried along linear relations.
-/
import Canon.Bordism.Extended

/-!
# The Lagrangian relation of a bordism

A linear relation from a module `V` to a module `W` is a submodule of `V × W`.  It carries
submodules of `V` to submodules of `W` and back.  A bordism from `M` to `N` determines a relation
between the first real cohomologies of its two ends: the pairs of restrictions of one class of
the bordism.  It is a Lagrangian relation for the intersection forms of the two surfaces, and
carrying the Lagrangian subspaces of extended surfaces along it gives the correction of the
weight of a composite bordism.

## Main definitions

* `Export.relationImage R L`, `Export.relationPreimage R L`: a submodule carried forwards and
  backwards along a linear relation.
* `Export.IsLagrangianRelation β β' R`: `R` is Lagrangian for `-β ⊕ β'`.
* `Export.boundaryRelation W`: the relation of a bordism `W`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology

noncomputable section

namespace Export

section Relation

variable {K V W : Type*} [CommRing K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The **image** of the submodule `L` of `V` under the linear relation `R` from `V` to `W`, a
submodule of `V × W`: the elements of `W` which `R` relates to some element of `L`.

See more: standard textbooks
Convention: a relation from `V` to `W` is written with `V` as the first factor. -/
def relationImage (R : Submodule K (V × W)) (L : Submodule K V) : Submodule K W :=
  (R ⊓ L.prod ⊤).map (LinearMap.snd K V W)

/-- The **preimage** of the submodule `L` of `W` under the linear relation `R` from `V` to `W`, a
submodule of `V × W`: the elements of `V` which `R` relates to some element of `L`.

See more: standard textbooks
Convention: a relation from `V` to `W` is written with `V` as the first factor. -/
def relationPreimage (R : Submodule K (V × W)) (L : Submodule K W) : Submodule K V :=
  (R ⊓ Submodule.prod ⊤ L).map (LinearMap.fst K V W)

/-- A linear relation `R` from `V` to `W`, with bilinear forms `β` on `V` and `β'` on `W`, is a
**Lagrangian relation** when it is a Lagrangian subspace of `V × W` for the form `-β ⊕ β'`,
which sends `(v, w)` and `(v', w')` to `β' w w' - β v v'`.

See more: standard textbooks
Convention: the sign is changed on the first factor, the source of the relation. -/
def IsLagrangianRelation (β : LinearMap.BilinForm K V) (β' : LinearMap.BilinForm K W)
    (R : Submodule K (V × W)) : Prop :=
  LinearMap.BilinForm.IsLagrangianB
    ((-β).compl₁₂ (LinearMap.fst K V W) (LinearMap.fst K V W) +
      β'.compl₁₂ (LinearMap.snd K V W) (LinearMap.snd K V W)) R

end Relation

/-- The **relation determined by a bordism** `W` from `M` to `N`: the pairs of classes `(a, b)`
in the first real cohomology of `M` and of `N` which are the restrictions to the two ends of one
class of `W`.

See more: standard textbooks
Convention: the dimension is free; for surfaces, the case of the sources, homology classes are replaced by their Poincaré dual cohomology classes, as for `BordismB.pushLagrangian`: pairs of classes of the two ends homologous in `W` correspond to pairs of restrictions of classes of `W`. -/
def boundaryRelation {m : ℕ} {M N : BordismB.ClosedOrientedManifold m} (W : BordismB M N) :
    Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1 × singularCohomologyB ℝ N.carrier ℝ 1) :=
  LinearMap.range ((singularCohomologyB.map ℝ ℝ 1 W.inEnd).prod
    (singularCohomologyB.map ℝ ℝ 1 W.outEnd))

end Export

end
