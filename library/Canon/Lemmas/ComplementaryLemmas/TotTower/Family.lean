/-
The tower of total spaces of a cosimplicial space.
-/
import Canon.Topology.PointedTop
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.CategoryTheory.Limits.Cones
import Mathlib.Data.ENat.Basic
import Mathlib.Topology.CompactOpen

/-!
# The tower of total spaces of a cosimplicial space

A point of the total space of a cosimplicial space `Y` is a family of maps `Δᵏ → Yᵏ` that is
compatible with the cosimplicial operators. We use the version in which only the cofaces are asked
for. It needs no fibrancy: restricting a family to the levels below `k` is a fibration for every `Y`.

## Main definitions

* `ComplementaryLemmas.TotFamily`: the families of maps `Δᵏ → Yᵏ` for all `k < N`, as a space.
* `ComplementaryLemmas.totTower`: the tower of these spaces, based at the restrictions of a given family.
* `ComplementaryLemmas.totCone`: the total space over this tower.
-/

universe u

open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

namespace ComplementaryLemmas

/-- The space of families of maps `f_k : Δᵏ → Yᵏ` for `k < N` that agree along the cofaces: on the
`i`-th face of `Δᵏ⁺¹` the map `f_{k+1}` is `f_k` followed by the `i`-th coface of `Y`. For `N = ⊤` it
is the total space of `Y`, for `N = m + 1` its `m`-th stage and for `N = 0` a point. Nothing is asked
about the codegeneracies. -/
def TotFamily (Y : CosimplicialObject TopCat.{u}) (N : ℕ∞) : Type u :=
  {f : ∀ k : {k : ℕ // (k : ℕ∞) < N}, C(stdSimplex ℝ (Fin (k.1 + 1)), Y.obj ⦋k.1⦌) //
    ∀ (k : ℕ) (h : ((k + 1 : ℕ) : ℕ∞) < N) (i : Fin (k + 2)) (z : stdSimplex ℝ (Fin (k + 1))),
      f ⟨k + 1, h⟩ (stdSimplex.map i.succAbove z) =
        (Y.δ i).hom (f ⟨k, (Nat.cast_lt.2 k.lt_succ_self).trans h⟩ z)}

namespace TotFamily

variable {Y : CosimplicialObject TopCat.{u}} {L M N : ℕ∞}

instance : TopologicalSpace (TotFamily Y N) := instTopologicalSpaceSubtype

/-- The restriction of a family to fewer levels. -/
def restrict (h : M ≤ N) : C(TotFamily Y N, TotFamily Y M) :=
  ⟨fun f => ⟨fun k => f.1 ⟨k.1, k.2.trans_le h⟩, fun k hk => f.2 k (hk.trans_le h)⟩,
    Continuous.subtype_mk (continuous_pi fun k => (continuous_apply (A := fun
      k : {k : ℕ // (k : ℕ∞) < N} => C(stdSimplex ℝ (Fin (k.1 + 1)), Y.obj ⦋k.1⦌))
        ⟨k.1, k.2.trans_le h⟩).comp continuous_subtype_val) _⟩

/-- Restricting in two steps is restricting once. -/
@[simp]
theorem restrict_restrict (h : M ≤ N) (h' : L ≤ M) (f : TotFamily Y N) :
    restrict h' (restrict h f) = restrict (h'.trans h) f := rfl

end TotFamily

/-- The family of constant maps at the base points of a pointed cosimplicial space: the base point of
its total space. -/
def TotFamily.ofPointed (Y : CosimplicialObject PointedTopCat.{u}) (N : ℕ∞) :
    TotFamily (((CosimplicialObject.whiskering _ _).obj (Under.forget _)).obj Y) N :=
  ⟨fun k => .const _ (Y.obj ⦋k.1⦌).pt,
    fun k _ i _ => (ConcreteCategory.congr_hom (Under.w (Y.δ (n := k) i)) PUnit.unit).symm⟩

/-- The tower of total spaces of a cosimplicial space `Y`, based at a family `b` of maps `Δᵏ → Yᵏ`,
`k < N`. Its `m`-th space consists of the families for `k < m` as long as `m ≤ N`, and the tower is
constant from `m = N` on. -/
def totTower {Y : CosimplicialObject TopCat.{u}} {N : ℕ∞} (b : TotFamily Y N) :
    ℕᵒᵖ ⥤ PointedTop.{u} where
  obj m := ⟨TotFamily Y (min m.unop N), TotFamily.restrict (min_le_right _ _) b⟩
  map g := ⟨TotFamily.restrict (min_le_min_right N (Nat.cast_le.2 (leOfHom g.unop))), rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The space of all families for `k < N`, over the tower based at one of them. For `N = ⊤` this is the
total space of `Y` over its tower. -/
def totCone {Y : CosimplicialObject TopCat.{u}} {N : ℕ∞} (b : TotFamily Y N) :
    Limits.Cone (totTower b) where
  pt := ⟨TotFamily Y N, b⟩
  π := { app := fun _ => ⟨TotFamily.restrict (min_le_right _ _), rfl⟩ }

end ComplementaryLemmas
