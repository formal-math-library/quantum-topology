/-
Simplicial sets with an action of a simplicial monoid: equivariant mapping spaces,
the universal space and homotopy fixed points.
-/
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.Monoidal.Grp
import Mathlib.CategoryTheory.Monoidal.Mod

/-!
# Equivariant mapping spaces and homotopy fixed points of simplicial sets

A simplicial monoid (group) is a monoid (group) object of the cartesian monoidal category
of simplicial sets, in the sense of Mathlib's `MonObj` (`GrpObj`), and an action of it on a
simplicial set is a module object structure, `ModObj`. This file defines

* `HigherCat.equivariantHom G P Y`: the simplicial set of equivariant maps from `P` to `Y`,
  as a subcomplex of the internal hom;
* `HigherCat.homotopyFixedPoints.universalSpace G`: a contractible simplicial set on which `G`
  acts freely;
* `HigherCat.homotopyFixedPoints G Y`: the simplicial set of equivariant maps from the universal
  space to `Y`;
* `HigherCat.homotopyFixedPoints.forget G Y`: the underlying point of a homotopy fixed point.

The helpers `HigherCat.mulApp`, `HigherCat.oneApp` and `HigherCat.smulApp` are the multiplication,
the unit and the action on the simplices of a fixed dimension.
-/

open CategoryTheory MonoidalCategory Simplicial

universe u

namespace HigherCat

section Pointwise

variable (G : SSet.{u}) [MonObj G]

/-- The product of two simplices of the same dimension of a monoid object of simplicial sets. -/
def mulApp {n : SimplexCategoryᵒᵖ} (a b : G.obj n) : G.obj n :=
  (MonObj.mul (X := G)).app n (a, b)

/-- The unit simplex in a given dimension of a monoid object of simplicial sets. -/
def oneApp (n : SimplexCategoryᵒᵖ) : G.obj n :=
  (MonObj.one (X := G)).app n PUnit.unit

variable (P : SSet.{u}) [ModObj G P]

/-- The action of a simplex of a monoid object on a simplex of the same dimension of a
simplicial set on which it acts. -/
def smulApp {n : SimplexCategoryᵒᵖ} (g : G.obj n) (p : P.obj n) : P.obj n :=
  (ModObj.smul (M := G) (X := P)).app n (g, p)

end Pointwise

/-- The simplicial set `map(P, Y)^G` of equivariant maps between two simplicial sets `P` and `Y`
with an action of a simplicial monoid `G`, as a subcomplex of the internal hom from `P` to `Y`.
An `n`-simplex of the internal hom is a family of maps `P.obj c ⟶ Y.obj c` indexed by the
simplicial operators `b : n ⟶ c` (equivalently a map from the product of `P` with the standard
`n`-simplex to `Y`, the monoid acting trivially on the simplex); it belongs to the subcomplex
when each of these maps commutes with the action of the simplices of `G` of that dimension.
The vertices are the equivariant maps from `P` to `Y`, the edges the equivariant homotopies.

With `P` the universal space of a simplicial group this is the simplicial set of homotopy fixed
points, `HigherCat.homotopyFixedPoints`. No base points are given. A base point fixed by a group
is an action of the group with a zero adjoined, the zero sending every simplex to the base
point, and the maps equivariant for this monoid are the equivariant maps that preserve the base
point: this is why the acting object is a monoid.

See more: standard textbooks
Convention: formed for every simplicial monoid acting on two simplicial sets, with no base points, as `map(EG, X)^G` is for a `G`-simplicial set `X`; the pointed equivariant maps of pointed simplicial sets are the case of a group with a zero adjoined that sends everything to the base point. -/
def equivariantHom (G P Y : SSet.{u}) [MonObj G] [ModObj G P] [ModObj G Y] :
    ((ihom P).obj Y).Subcomplex where
  obj n := {a | ∀ (c : SimplexCategoryᵒᵖ) (b : n ⟶ c) (g : G.obj c) (p : P.obj c),
    a.app c b (smulApp G P g p) = smulApp G Y g (a.app c b p)}
  map θ _ ha c b g p := ha c (θ ≫ b) g p

/-- The universal space of a simplicial set `G`: its `q`-simplices are the families of `q + 1`
simplices of `G` of dimension `q`, indexed by the vertices of the `q`-simplex, and a simplicial
operator acts on the entries and reindexes the family. This is the diagonal of the two-sided bar
construction `B(G, G, ∗)` formed in every simplicial degree of `G`, in its homogeneous form. For
a simplicial group it is weakly contractible, and the group acts freely on it by left
multiplication on every entry. -/
def homotopyFixedPoints.universalSpace (G : SSet.{u}) : SSet.{u} where
  obj n := Fin n.unop.len.succ → G.obj n
  map θ := ↾fun g i => G.map θ (g (θ.unop.toOrderHom i))
  map_id n := by
    ext g i
    simp
  map_comp θ τ := by
    ext g i
    simp

/-- A simplicial monoid acts on its universal space by left multiplication on every entry. -/
instance homotopyFixedPoints.universalSpace.instModObj (G : SSet.{u}) [MonObj G] :
    ModObj G (homotopyFixedPoints.universalSpace G) where
  smul :=
    { app := fun n => ↾fun x i => mulApp G x.1 (x.2 i)
      naturality := fun n m θ => by
        ext x
        funext i
        exact (congrArg (fun f => f (x.1, x.2 (θ.unop.toOrderHom i)))
          ((MonObj.mul (X := G)).naturality θ)) }
  one_smul := by
    ext n x
    funext i
    exact congrArg (fun f => f.app n (PUnit.unit, x.2 i)) (MonObj.one_mul G)
  mul_smul := by
    ext n x
    funext i
    exact congrArg (fun f => f.app n ((x.1.1, x.1.2), x.2 i)) (MonObj.mul_assoc G)

/-- The homotopy fixed points of a simplicial set `Y` with an action of a simplicial group `G`:
the simplicial set of equivariant maps to `Y` from the universal space of `G`, whose simplices
are the families of simplices of `G` indexed by the vertices and on which `G` acts by left
multiplication on every entry; this action is free and the universal space is weakly
contractible.

See more: lurie-classification-tft-cobordism-hypothesis p.46
See more: schwede-symmetric-spectra p.432
Original citation: Riehl (2014), Categorical homotopy theory, p.109.
See more: Lurie, On the classification of topological field theories, arXiv:0905.0465, Definition
2.4.23; Guillou, Equivariant homotopy and cohomology
Convention: a topological group acting on a space is replaced by a simplicial group acting on a simplicial set, a space being a Kan complex; the same formula, with no fibrant replacement, is used for every simplicial set. -/
def homotopyFixedPoints (G Y : SSet.{u}) [GrpObj G] [ModObj G Y] : SSet.{u} :=
  (equivariantHom G (homotopyFixedPoints.universalSpace G) Y).toSSet

/-- The evaluation of the homotopy fixed points of `Y` at a vertex `x` of the universal space:
an equivariant map from the universal space, or a simplex of such maps, is evaluated at the
degenerate simplices on `x`. -/
def homotopyFixedPoints.evalAt (G Y : SSet.{u}) [GrpObj G] [ModObj G Y]
    (x : (homotopyFixedPoints.universalSpace G) _⦋0⦌) : homotopyFixedPoints G Y ⟶ Y where
  app n := ↾fun a => a.1.app n (𝟙 n)
    ((homotopyFixedPoints.universalSpace G).map (n.unop.const ⦋0⦌ 0).op x)
  naturality n m θ := by
    ext a
    have h : a.1.app m (𝟙 n ≫ θ) ((homotopyFixedPoints.universalSpace G).map θ
        ((homotopyFixedPoints.universalSpace G).map (n.unop.const ⦋0⦌ 0).op x)) =
        Y.map θ (a.1.app n (𝟙 n)
          ((homotopyFixedPoints.universalSpace G).map (n.unop.const ⦋0⦌ 0).op x)) :=
      congrArg (fun f => f ((homotopyFixedPoints.universalSpace G).map
        (n.unop.const ⦋0⦌ 0).op x)) (a.1.naturality θ (𝟙 n))
    have e : (homotopyFixedPoints.universalSpace G).map (m.unop.const ⦋0⦌ 0).op x =
        (homotopyFixedPoints.universalSpace G).map θ
          ((homotopyFixedPoints.universalSpace G).map (n.unop.const ⦋0⦌ 0).op x) :=
      Functor.map_comp_apply (homotopyFixedPoints.universalSpace G) (n.unop.const ⦋0⦌ 0).op θ x
    exact (congrArg₂ (fun b p => a.1.app m b p)
      ((Category.comp_id θ).trans (Category.id_comp θ).symm) e).trans h

/-- The underlying point of a homotopy fixed point: the map from the homotopy fixed points of
`Y` to `Y` that evaluates an equivariant map from the universal space, or a simplex of such
maps, at the unit vertex of the universal space, the family whose only entry is the unit of
`G`. A vertex of `Y` with the structure of a homotopy fixed point is a vertex of the homotopy
fixed points with that underlying point.

See more: dsps-dualizable-tensor-categories p.17
See more: lurie-classification-tft-cobordism-hypothesis p.47
Convention: the evaluation is taken at the unit vertex of the universal space; the evaluation at the vertex given by an element of the group is its translate by that element, and the two are joined by an edge. -/
def homotopyFixedPoints.forget (G Y : SSet.{u}) [GrpObj G] [ModObj G Y] :
    homotopyFixedPoints G Y ⟶ Y :=
  homotopyFixedPoints.evalAt G Y fun _ => oneApp G _

end HigherCat
