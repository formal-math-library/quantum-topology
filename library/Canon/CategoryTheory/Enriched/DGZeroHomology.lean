import Canon.CategoryTheory.Enriched.DifferentialGraded

/-!
# The category `H₀` of a differential graded category

Let `C` be a differential graded category over a commutative ring `k`: each `Hom_C (X, Y)` is a
chain complex of `k`-modules, with differential of degree `-1`, and composition is a chain map.
The category `H₀C` has the objects of `C`; its morphisms from `X` to `Y` are the classes of the
closed morphisms of degree `0` modulo the boundaries, that is the homology `H₀ (Hom_C (X, Y))`,
and they compose as their representatives do in `C`.

It is built as the quotient of `Z⁰C = EnrichedDGCategory.ZeroCycles k C`, the category of the
closed morphisms of degree `0`, by the relation `EnrichedDGCategory.IsHomologous`.
-/

universe v u w

namespace CategoryTheory

namespace EnrichedDGCategory

variable (k : Type w) [CommRing k] (C : Type u) [EnrichedDGCategory.{v} k C]

/-- The boundaries of degree `0` of the complex `Hom_C (X, Y)`: the image of its differential
from degree `1` to degree `0`. -/
def zeroBoundaries (X Y : C) : Submodule k ((hom (k := k) X Y).X 0) :=
  LinearMap.range ((hom (k := k) X Y).d 1 0).hom

/-- Two closed morphisms of degree `0` from `X` to `Y` are homologous when their difference is a
boundary. -/
def IsHomologous : HomRel (ZeroCycles k C) := fun X Y f g ↦
  (Subtype.val f - Subtype.val g : (hom (k := k) X.as Y.as).X 0) ∈ zeroBoundaries k C X.as Y.as

/-- The category `H₀C` of a differential graded category `C` over `k`. Its objects are those of
`C`. Its morphisms from `X` to `Y` are the elements of `H₀ (Hom_C (X, Y))`: the closed morphisms
of degree `0` (the morphisms of `EnrichedDGCategory.ZeroCycles k C`), two of them being identified
when they are homologous. Composition is induced by the composition of `C`.

Convention: the source takes `C` differential graded symmetric monoidal over a field; the tensor product plays no part in `H₀`, so `C` is any differential graded category over a commutative ring.

See more: costello-tcft-calabi-yau p.21
See more: costello-tcft-calabi-yau p.22 -/
abbrev ZeroHomology : Type u := Quotient (IsHomologous k C)

end EnrichedDGCategory

end CategoryTheory
