import Canon.HigherCat.ExtendedSingular
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.Monoidal.Grp
import Mathlib.Topology.Algebra.Group.Basic

/-!
# The simplicial group of a topological group

The extended singular complex of a topological group `G`, the simplicial set
`ContinuousMap.yonedaPresheaf HigherCat.extSimplexTop G` of continuous maps from the extended
simplices to `G`, is a group object of the cartesian monoidal category of simplicial sets:
simplices of a given dimension are multiplied and inverted pointwise on the extended simplex. In this form a topological group such as the orthogonal
group acts on simplicial sets of bordisms and on the simplicial sets of maps between them.

## Main definitions

* `HigherCat.extSing.grpObj G`: the group object structure on the extended singular complex
  of `G`.
-/

universe u

open CategoryTheory MonoidalCategory

namespace HigherCat

variable (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]

/-- The pointwise product of two simplices of the same dimension of a topological group. -/
def extSing.mulSimplex {n : SimplexCategoryᵒᵖ}
    (a b : C(HigherBord.ExtSimplex n.unop.len, G)) : C(HigherBord.ExtSimplex n.unop.len, G) :=
  ⟨fun s => a s * b s, a.continuous.mul b.continuous⟩

/-- The pointwise inverse of a simplex of a topological group. -/
def extSing.invSimplex {n : SimplexCategoryᵒᵖ}
    (a : C(HigherBord.ExtSimplex n.unop.len, G)) : C(HigherBord.ExtSimplex n.unop.len, G) :=
  ⟨fun s => (a s)⁻¹, a.continuous.inv⟩

/-- The structure of a group object of simplicial sets on the extended singular complex of a
topological group `G`: the product and the inverse of simplices of a given dimension are taken
pointwise on the extended simplex, and the unit is the constant simplex at `1`.

See more: lurie-classification-tft-cobordism-hypothesis p.46
See more: grady-pavlov-geometric-cobordism-hypothesis p.30
Convention: a topological group is replaced by the simplicial group of its simplices on extended simplices, with pointwise operations. -/
instance extSing.grpObj : GrpObj (ContinuousMap.yonedaPresheaf extSimplexTop G) where
  one := { app := fun n => ↾fun _ => ContinuousMap.const (HigherBord.ExtSimplex n.unop.len) (1 : G)
           naturality := fun n m θ => by
            ext x
            rfl }
  mul := { app := fun n => ↾fun p => extSing.mulSimplex G p.1 p.2
           naturality := fun n m θ => by
            ext p
            rfl }
  one_mul := by
    ext n p
    exact ContinuousMap.ext fun s => one_mul _
  mul_one := by
    ext n p
    exact ContinuousMap.ext fun s => mul_one _
  mul_assoc := by
    ext n p
    exact ContinuousMap.ext fun s => mul_assoc _ _ _
  inv := { app := fun n => ↾fun σ => extSing.invSimplex G σ
           naturality := fun n m θ => by
            ext p
            rfl }
  left_inv := by
    ext n σ
    exact ContinuousMap.ext fun s => inv_mul_cancel _
  right_inv := by
    ext n σ
    exact ContinuousMap.ext fun s => mul_inv_cancel _

end HigherCat
