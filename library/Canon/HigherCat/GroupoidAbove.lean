import Canon.HigherCat.InvertibleTheory
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex

/-!
# The groupoid above the `k`-morphisms of a higher category

Let `C` be a `D`-category.  Its `D`-morphisms are invertible when they have an inverse for the
composition, and below the top a `j`-morphism `f : a ⟶ b` is invertible when there are a
`j`-morphism `g : b ⟶ a` and invertible `(j + 1)`-morphisms from `g ∘ f` to the identity of `a`
and from `f ∘ g` to the identity of `b`.  The groupoid above the `k`-morphisms `G^{>k} C` is what
is left of `C` when the `j`-morphisms that are not invertible are discarded for all `j > k`: it
has the objects of `C`, all its `j`-morphisms for `j ≤ k` and only its invertible `j`-morphisms
for `k < j ≤ D`, with the compositions and the identities of `C`.

In the model of `Canon.HigherCat`, `C` is an n-uple simplicial space `X` with `n = D`.  The
`j`-morphisms of `X` are the arrows of the simplicial space `X_{1, …, 1, •, 0, …, 0}` in which
the `j`-th index varies, and a `j`-morphism is invertible when it is an invertible arrow of that
simplicial space: composition and identities are taken up to paths in its levels, and in a
complete n-fold Segal space a path between two `j`-morphisms is an invertible
`(j + 1)`-morphism.  A simplex of a level `X_m` contains `j`-morphisms of `X`: the restrictions
of its vertices along the morphisms to `m` from the multi-index `(1, …, 1, 0, …, 0)` with `j`
entries `1`.  The simplex is kept when all of these are invertible for all `j > k`.

## Main definitions

* `HigherCat.NUpleSimplicialSpace.groupoidAbove k X`: the groupoid above the `k`-morphisms of
  `X`.
* `HigherCat.NUpleSimplicialSpace.groupoidAbove.inclusion k X`: its inclusion into `X`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

namespace NUpleSimplicialSpace

variable {n : ℕ}

/-- The point of the level `i` of `X` that a morphism `g` of multi-indices from `i` to `m` and
a vertex `v` cut out of a simplex `s` of the level `m`: the vertex `v` of `s`, restricted along
`g`. -/
def groupoidAbove.part (X : NUpleSimplicialSpace.{u} n) {m : (Fin n → SimplexCategory)ᵒᵖ}
    {Δ : SimplexCategoryᵒᵖ} {i : Fin n → SimplexCategory} (g : i ⟶ m.unop)
    (v : ⦋0⦌ ⟶ Δ.unop) (s : (X.obj m).obj Δ) : (X.obj (op i)) _⦋0⦌ :=
  (X.map g.op).app (op ⦋0⦌) ((X.obj m).map v.op s)

/-- The point cut out of a face or degeneracy of a simplex at a vertex is the point cut out of
the simplex at the image of that vertex. -/
theorem groupoidAbove.part_map (X : NUpleSimplicialSpace.{u} n)
    {m : (Fin n → SimplexCategory)ᵒᵖ} {Δ Δ' : SimplexCategoryᵒᵖ} {i : Fin n → SimplexCategory}
    (g : i ⟶ m.unop) (f : Δ ⟶ Δ') (v : ⦋0⦌ ⟶ Δ'.unop) (s : (X.obj m).obj Δ) :
    groupoidAbove.part X g v ((X.obj m).map f s) = groupoidAbove.part X g (v ≫ f.unop) s := by
  unfold groupoidAbove.part
  rw [op_comp, Functor.map_comp]
  rfl

/-- The point cut out of the image of a simplex under a map `h` of multi-indices by a morphism
`g` of multi-indices is the point cut out of the simplex by `g` followed by `h`. -/
theorem groupoidAbove.part_index (X : NUpleSimplicialSpace.{u} n)
    {m m' : (Fin n → SimplexCategory)ᵒᵖ} {Δ : SimplexCategoryᵒᵖ} {i : Fin n → SimplexCategory}
    (h : m ⟶ m') (g : i ⟶ m'.unop) (v : ⦋0⦌ ⟶ Δ.unop) (s : (X.obj m).obj Δ) :
    groupoidAbove.part X g v ((X.map h).app Δ s) = groupoidAbove.part X (g ≫ h.unop) v s := by
  unfold groupoidAbove.part
  have h1 : (X.obj m').map v.op ((X.map h).app Δ s) =
      (X.map h).app (op ⦋0⦌) ((X.obj m).map v.op s) :=
    (NatTrans.naturality_apply (X.map h) v.op s).symm
  rw [h1, op_comp, Functor.map_comp]
  rfl

/-- The part of the level `m` of `X` that is kept in the groupoid above the `k`-morphisms: the
simplices all of whose `j`-morphisms are invertible for `k < j ≤ n`.  These are cut out of a
simplex by a vertex of the simplex and a morphism to `m` from the multi-index
`(1, …, 1, 0, …, 0)` with `j` entries `1`. -/
def groupoidAbove.level (k : ℕ) (X : NUpleSimplicialSpace.{u} n)
    (m : (Fin n → SimplexCategory)ᵒᵖ) : (X.obj m).Subcomplex where
  obj Δ := {s | ∀ (v : ⦋0⦌ ⟶ Δ.unop) (j : ℕ), k < j → j ≤ n →
    ∀ g : (cellIndexFunctor j n).obj (⦋1⦌, ⦋0⦌) ⟶ m.unop,
      IsInvertible (X.cellLine j) (groupoidAbove.part X g v s)}
  map f s hs v j hkj hjn g := by
    rw [groupoidAbove.part_map]
    exact hs (v ≫ f.unop) j hkj hjn g

/-- The maps of `X` between its levels send kept simplices to kept simplices. -/
theorem groupoidAbove.range_index_le (k : ℕ) (X : NUpleSimplicialSpace.{u} n)
    {m m' : (Fin n → SimplexCategory)ᵒᵖ} (h : m ⟶ m') :
    SSet.Subcomplex.range ((groupoidAbove.level k X m).ι ≫ X.map h) ≤
      groupoidAbove.level k X m' := by
  rintro Δ _ ⟨s, rfl⟩ v j hkj hjn g
  rw [SSet.comp_app, ConcreteCategory.comp_apply, groupoidAbove.part_index]
  exact s.2 v j hkj hjn (g ≫ h.unop)

/-- The **groupoid above the `k`-morphisms** `G^{>k} X` of an n-uple simplicial space `X`: the
n-uple simplicial space that has, at each multi-index, the simplices of `X` all of whose
`j`-morphisms are invertible `j`-morphisms of `X` for every `j` with `k < j ≤ n`; the maps
between these levels are those of `X`.  A `j`-morphism of `X` is a point of the level
`(1, …, 1, 0, …, 0)` with `j` entries `1`, and it is invertible when it is an invertible arrow
(`HigherCat.IsInvertible`) of the simplicial space `X_{1, …, 1, •, 0, …, 0}` in which the
`j`-morphisms are composed: it has inverses up to paths in the levels of that simplicial space,
and in a complete n-fold Segal space such a path is an invertible `(j + 1)`-morphism.  It is what
is left of `X` when the `j`-morphisms that are not invertible are discarded for all `j > k`: the
objects and the `j`-morphisms with `j ≤ k` are all kept, and for `k ≥ n` nothing is discarded.

See more: teleman-five-lectures-tft p.24
See more: teleman-five-lectures-tft p.30
See more: teleman-five-lectures-tft p.24
See more: teleman-five-lectures-tft p.30
Convention: `D`-categories are complete `D`-fold Segal spaces; stated for every `D`-uple simplicial space; a `j`-morphism is invertible as an arrow of the simplicial space of `j`-morphisms, up to paths, there the invertible `(j + 1)`-morphisms; `k` is natural (`k < 0` is as `k = 0`); for `k ≥ D` all is kept. -/
def groupoidAbove (k : ℕ) (X : NUpleSimplicialSpace.{u} n) : NUpleSimplicialSpace.{u} n where
  obj m := (groupoidAbove.level k X m : SSet.{u})
  map h := SSet.Subcomplex.lift _ (groupoidAbove.range_index_le k X h)
  map_id m := by
    rw [← cancel_mono (groupoidAbove.level k X m).ι, SSet.Subcomplex.lift_ι,
      CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
  map_comp h h' := by
    rw [← cancel_mono (groupoidAbove.level k X _).ι, SSet.Subcomplex.lift_ι,
      Category.assoc, SSet.Subcomplex.lift_ι, SSet.Subcomplex.lift_ι_assoc,
      Functor.map_comp, Category.assoc]

/-- The inclusion of the groupoid above the `k`-morphisms `G^{>k} X` into `X`: the map of n-uple
simplicial spaces whose component at every multi-index is the inclusion of the simplicial subset
of the kept simplices of `X`. -/
def groupoidAbove.inclusion (k : ℕ) (X : NUpleSimplicialSpace.{u} n) : groupoidAbove k X ⟶ X where
  app m := (groupoidAbove.level k X m).ι
  naturality _ _ h := SSet.Subcomplex.lift_ι _ (groupoidAbove.range_index_le k X h)

end NUpleSimplicialSpace

end HigherCat
