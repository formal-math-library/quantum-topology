import Canon.InfinityCat.OperadAlgebra

/-!
# Fibrations of ∞-operads

A map of ∞-operads is a fibration of ∞-operads if it is a categorical fibration. Between
∞-categories the categorical fibrations are the isofibrations: the inner fibrations along which
invertible edges lift.

## Main definitions

* `InfinityCat.IsIsofibration`: a map of simplicial sets is an isofibration of ∞-categories.
* `InfinityCat.IsOperadFibration`: a map over `N(Fin_*)` is a fibration of ∞-operads.
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

variable {C D : SSet.{u}}

/-- A map `F : C ⟶ D` of simplicial sets is an *isofibration* of ∞-categories if `C` and `D` are
∞-categories (quasi-categories), `F` is an inner fibration, and every invertible edge of `D`
whose source is the image of a vertex `x` of `C` is the image of an invertible edge of `C` with
source `x`. An edge is invertible if it has an inverse: an edge in the opposite direction and
two `2`-simplices exhibiting the two composites as degenerate edges. -/
def IsIsofibration (F : C ⟶ D) : Prop :=
  Quasicategory C ∧ Quasicategory D ∧ InnerFibration F ∧
    ∀ (x : C _⦋0⦌) (y : D _⦋0⦌) (f : Edge (F.app _ x) y), Nonempty f.InvStruct →
      ∃ (x' : C _⦋0⦌) (e : Edge x x'), Nonempty e.InvStruct ∧ F.app _ e.edge = f.edge

/-- A map `F : C ⟶ D` is a *fibration of ∞-operads* from `p : C ⟶ N(Fin_*)` to
`q : D ⟶ N(Fin_*)` if it is a map of ∞-operads, that is `F` followed by `q` is `p` and `F` sends
the inert edges for `p` to inert edges for `q`, and it is a categorical fibration.

See more: lurie-ha p.180
See more: lurie-ha p.180
Convention: the condition to be a categorical fibration is stated in its form for maps between ∞-categories, as an isofibration (Lurie, Higher Topos Theory, Corollary 2.4.6.5): `C` and `D` are quasi-categories, `F` is an inner fibration and invertible edges lift along `F`. The maps `p` and `q` are not asked to be ∞-operads; if `C` or `D` is not a quasi-category no map is a fibration. -/
def IsOperadFibration (p : C ⟶ NFin.{u}) (q : D ⟶ NFin.{u}) (F : C ⟶ D) : Prop :=
  IsOperadMap p q F ∧ IsIsofibration F

end InfinityCat
