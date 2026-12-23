import Canon.HigherCat.SingularGroup
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.Topology.Algebra.MulAction

/-!
# The simplicial action induced by a continuous group action

A continuous left action of a topological group `G` on a space `X` induces an action of the
simplicial group of `G` on the extended singular complex of `X`, the simplicial set
`ContinuousMap.yonedaPresheaf HigherCat.extSimplexTop X` of continuous maps from the extended
simplices to `X`: a module object structure in the cartesian monoidal category of simplicial
sets, in which simplices of a given dimension act pointwise on the extended simplex. It is the
instance through which a space with a continuous action of the orthogonal group, such as the
space of orthonormal frames of a vector bundle, enters statements about equivariant maps of
simplicial sets.

## Main definitions

* `HigherCat.extSing.modObj G X`: the action of the extended singular complex of `G` on that
  of `X`, an instance of Mathlib's `CategoryTheory.ModObj`.
-/

universe u

open CategoryTheory MonoidalCategory

namespace HigherCat

variable (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
variable (X : Type u) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- The pointwise action of a simplex of a topological group on a simplex of the same dimension
of a space on which the group acts continuously. -/
def extSing.smulSimplex {n : SimplexCategoryᵒᵖ}
    (g : C(HigherBord.ExtSimplex n.unop.len, G)) (x : C(HigherBord.ExtSimplex n.unop.len, X)) :
    C(HigherBord.ExtSimplex n.unop.len, X) :=
  ⟨fun s => g s • x s, g.continuous.smul x.continuous⟩

/-- The action of the extended singular complex of a topological group `G` on the extended
singular complex of a space `X` with a continuous left action of `G`: a simplex of `G` acts on
a simplex of `X` of the same dimension pointwise on the extended simplex. -/
instance extSing.modObj : ModObj (ContinuousMap.yonedaPresheaf extSimplexTop G)
    (ContinuousMap.yonedaPresheaf extSimplexTop X) where
  smul := { app := fun n => ↾fun p => extSing.smulSimplex G X p.1 p.2
            naturality := fun n m θ => by
              ext p
              rfl }
  one_smul := by
    ext n p
    exact ContinuousMap.ext fun s => one_smul _ _
  mul_smul := by
    ext n p
    exact ContinuousMap.ext fun s => mul_smul _ _ _

end HigherCat
