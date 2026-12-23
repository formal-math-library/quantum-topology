import Canon.HigherCat.NUple
import Mathlib.CategoryTheory.Subfunctor.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Representable n-uple simplicial spaces and their boundaries

A multi-index `a = (a₁, …, a_N)` represents a discrete `N`-uple simplicial space, the external
product of the standard simplices `Δ[a₁], …, Δ[a_N]`. Maps out of it are the points of the level
`a`. The category of multi-indices is a finite product of copies of the simplex category, hence
a Reedy category with the degree of a multi-index the sum of the lengths of its entries, and the
boundary of the representable consists of the multi-simplices that factor through a multi-index
of degree below that of `a`.

The multi-index `HigherCat.cellIndex N k`, with `k` ones followed by zeros, is the shape of the
`k`-morphisms of an `N`-fold Segal space; its representable is the walking `k`-cube with one
arrow in each of the first `k` directions.

## Main definitions

* `HigherCat.representable a`: the `N`-uple simplicial space represented by `a`.
* `HigherCat.representableBoundary a` and its inclusion `HigherCat.representableBoundaryι a`.
* `HigherCat.representable.desc`: the map out of the representable classifying a point of the
  level `a`.
* `HigherCat.cellIndex N k`: the multi-index `(1, …, 1, 0, …, 0)`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-- The multi-index `(1, …, 1, 0, …, 0)` of length `N` whose first `k` entries are `⦋1⦌` and
whose other entries are `⦋0⦌`. -/
def cellIndex (N k : ℕ) : Fin N → SimplexCategory :=
  fun i => if (i : ℕ) < k then ⦋1⦌ else ⦋0⦌

variable {N : ℕ}

/-- The presheaf of sets on multi-indices represented by `a`: its value at `m` is the set of
families of monotone maps from `m` to `a`. -/
def representablePresheaf (a : Fin N → SimplexCategory) :
    (Fin N → SimplexCategory)ᵒᵖ ⥤ Type u :=
  yoneda.obj a ⋙ uliftFunctor.{u, 0}

/-- The `N`-uple simplicial space represented by the multi-index `a`: its level at a multi-index
`m` is the discrete simplicial set on the set of morphisms from `m` to `a`, the families of
monotone maps from `m i` to `a i`, so it is the external product of the simplices `Δ[a i]`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.19
Convention: the represented multi-simplicial set is regarded as an N-uple simplicial space that is discrete in every level. -/
def representable (a : Fin N → SimplexCategory) : NUpleSimplicialSpace.{u} N :=
  representablePresheaf.{u} a ⋙ SimplicialObject.const (Type u)

/-- The sub-presheaf of the presheaf of vertices of the representable of `a` of the
multi-simplices that factor through a multi-index of lower degree: a family `f` of monotone maps
from `m` to `a` belongs to it when `f = g ≫ h` for morphisms of multi-indices `g : m ⟶ S` and
`h : S ⟶ a` such that the entries of `S` have total length less than those of `a`. -/
def representableBoundaryPresheaf (a : Fin N → SimplexCategory) :
    Subfunctor (representable.{u} a ⋙
      (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌)) where
  obj m := {f | ∃ (S : Fin N → SimplexCategory) (g : m.unop ⟶ S) (h : S ⟶ _),
    ∑ i, (S i).len < ∑ i, (a i).len ∧
      ULift.down (α := m.unop ⟶ _) f = g ≫ h}
  map := by
    rintro m m' u f ⟨S, g, h, hS, hf⟩
    refine ⟨S, u.unop ≫ g, h, hS, ?_⟩
    change u.unop ≫ ULift.down (α := m.unop ⟶ _) f = (u.unop ≫ g) ≫ h
    rw [hf, Category.assoc]

/-- The boundary of the representable of a multi-index `a`, for the category of multi-indices
as a Reedy category whose degree adds the lengths of the entries: the discrete sub-object of
`representable a` of the multi-simplices of degree less than that of `a`, that is, those that
factor through a multi-index of lower degree. A multi-simplex lies in it exactly when one of its
components is not surjective, so for `N = 1` it is the boundary `∂Δ[n]` of the simplex, and for
`a = cellIndex N k` with `k ≤ N` it is the union of the `2 k` facets of the cube.

Original citation: Riehl, Verity (2022), Elements of ∞-Category Theory, p.482.
See more: Riehl–Verity, The theory and practice of Reedy categories, arXiv:1304.6871, Observation 3.15,
Lemma 3.17
Original citation: Riehl (2014), Categorical homotopy theory, p.208.
See more: Riehl, Verity, The theory and practice of Reedy categories, arXiv:1304.6871, Observation 3.15;
Riehl, Inductive presentations of generalized Reedy categories, Definition 4.17
Original citation: Riehl (2014), Categorical homotopy theory, p.209.
See more: Riehl, Verity, The theory and practice of Reedy categories, arXiv:1304.6871, Observation 3.15,
Lemma 3.17; Riehl, Homotopical categories: from model categories to (∞,1)-categories,
arXiv:1904.00886, Definition 5.3.1; Riehl, Inductive presentations of generalized Reedy categories
Convention: the Reedy category is the product of N copies of the simplex category, of degree the sum of the coordinates; the boundary is taken among presheaves, as the subfunctor of the arrows into a of lower degree, and viewed as a levelwise discrete space. -/
def representableBoundary (a : Fin N → SimplexCategory) : NUpleSimplicialSpace.{u} N :=
  (representableBoundaryPresheaf.{u} a).toFunctor ⋙ SimplicialObject.const (Type u)

/-- The inclusion of the boundary of a representable into the representable. -/
def representableBoundaryι (a : Fin N → SimplexCategory) :
    representableBoundary.{u} a ⟶ representable.{u} a :=
  Functor.whiskerRight (representableBoundaryPresheaf.{u} a).ι (SimplicialObject.const (Type u))

/-- The map out of the representable of `a` that classifies a point `c` of the level `a` of an
`N`-uple simplicial space `C`: a multi-simplex `f`, a morphism of multi-indices from `m` to `a`,
goes to the image of `c` under the structure map of `C` along `f`, made degenerate in the
simplicial direction. -/
def representable.desc {a : Fin N → SimplexCategory} {C : NUpleSimplicialSpace.{u} N}
    (c : (C.obj (op a)) _⦋0⦌) : representable.{u} a ⟶ C where
  app m :=
    { app := fun n => TypeCat.ofHom fun (f : ULift.{u} (m.unop ⟶ a)) =>
        (C.obj m).map (n.unop.const ⦋0⦌ 0).op ((C.map f.down.op).app (op ⦋0⦌) c)
      naturality := fun n n' g => by
        ext f
        change (C.obj m).map (n'.unop.const ⦋0⦌ 0).op _ =
          (C.obj m).map g ((C.obj m).map (n.unop.const ⦋0⦌ 0).op _)
        rw [← Functor.map_comp_apply]
        rfl }
  naturality := fun m m' g => by
    ext n f
    change (C.obj m').map (n.unop.const ⦋0⦌ 0).op ((C.map (g.unop ≫ f.down).op).app (op ⦋0⦌) c) =
      (C.map g).app n ((C.obj m).map (n.unop.const ⦋0⦌ 0).op ((C.map f.down.op).app (op ⦋0⦌) c))
    rw [op_comp, Functor.map_comp]
    exact (NatTrans.naturality_apply (C.map g) (n.unop.const ⦋0⦌ 0).op _).symm

end HigherCat
