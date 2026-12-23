import Canon.InfinityCat.Equivalence
import Canon.InfinityCat.FullSubcomplex
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Basic

/-!
# Localisations of infinity-categories

## Main definitions

* `InfinityCat.invertingFunctors W E`: the functors into `E` that carry every edge of `W` to an
  invertible edge.
* `InfinityCat.IsLocalization f W`: `f` exhibits its target as the localisation of its source at
  the edges `W`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed

namespace InfinityCat

variable {C D : SSet.{u}}

/-- A map `G : C ⟶ E` carries the edge `e` of `C` to an invertible edge of `E`. -/
def InvertsEdge {E : SSet.{u}} (G : C ⟶ E) (e : C _⦋1⦌) : Prop :=
  IsInvertibleEdge (Edge.mk' (G.app _ e))

/-- The functors `C ⟶ E`, as vertices of the simplicial set of functors, that carry every edge
in `W` to an invertible edge. -/
noncomputable def invertingFunctors (W : Set (C _⦋1⦌)) (E : SSet.{u}) :
    Set (((ihom C).obj E) _⦋0⦌) :=
  {g | ∀ e ∈ W, InvertsEdge
    (lift (𝟙 C) (stdSimplex.isTerminalObj₀.from C) ≫ uncurry (yonedaEquiv.symm g)) e}

/-- A map `f : C ⟶ D` exhibits the quasicategory `D` as the localisation of `C` at the set of
edges `W`: for every quasicategory `E`, composition with `f` is an equivalence from the functor
category `Fun (D, E)` to the full subcategory of `Fun (C, E)` on the functors that carry each
edge in `W` to an invertible edge.

See more: lurie-ha p.108
Convention: fully faithful with this essential image is said as an equivalence onto the full subcategory of inverting functors. The quasicategories E are those in the universe of C and D, and the source C may be any simplicial set. -/
def IsLocalization (f : C ⟶ D) (W : Set (C _⦋1⦌)) : Prop :=
  Quasicategory D ∧ ∀ E : SSet.{u}, Quasicategory E →
    ∃ R : (ihom D).obj E ⟶ (fullSubcomplex ((ihom C).obj E) (invertingFunctors W E) : SSet.{u}),
      R ≫ (fullSubcomplex _ (invertingFunctors W E)).ι = (pre f).app E ∧ IsEquivalence R

end InfinityCat
