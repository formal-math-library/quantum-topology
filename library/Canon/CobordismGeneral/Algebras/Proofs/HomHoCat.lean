import Canon.CobordismGeneral.Algebras.Proofs.ArrowClasses
import Canon.CobordismGeneral.Algebras.Proofs.HomCategory
import Canon.CobordismGeneral.Algebras.Proofs.NerveHomSpace
import Canon.Lemmas.HigherCat.HomSpaceKan

/-!
# The homotopy category of a space of arrows of a simplicial category

When the ends of chains of one step lift isomorphisms, the category of chains of one step with
given ends is equivalent to the homotopy category of the space of arrows between the two objects,
a chain going to the class of its arrow.

## Main definitions and results

* `CobordismGeneral.Algebras.fibreToHoCat`: the functor.
* `CobordismGeneral.Algebras.fibreToHoCat_obj`: its values.
* `CobordismGeneral.Algebras.isEquivalence_fibreToHoCat`: it is an equivalence.
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace CobordismGeneral.Algebras

open HigherCat HigherCat.NUpleSimplicialSpace

variable {G : SimplexCategoryᵒᵖ ⥤ Cat.{u, u}}

/-- A chain with given ends goes to the object of its arrow in the homotopy category of the space
of arrows. -/
def fibreToHoCat (a b : G.obj (op ⦋0⦌)) :
    HomFibre G a b ⥤
      hoCat ((doubleNerve G).homSpace (doubleNervePoint G a) (doubleNervePoint G b)) :=
  isoNerveHo _ ⋙ hoCat.map (homNerveMap G a b)

/-- The functor sends a chain to the class of its arrow. -/
theorem fibreToHoCat_obj {a b : G.obj (op ⦋0⦌)} (e : HomFibre G a b) :
    (fibreToHoCat a b).obj e = hoCat.mk (chainArrow e.obj e.fst e.snd) := by
  refine congrArg hoCat.mk ?_
  change ((homNerveMap G a b).app (op (zeroIndex 1))).app (op ⦋0⦌) (isoNervePoint e) = _
  refine (hoPullback_lift_app (congrArg (fun t => t.app (op (zeroIndex 1)))
    (homNerveIncl_arrowEnds G a b)) (isoNervePoint e)).trans (congrArg SSet.yonedaEquiv ?_)
  refine hoPullback.lift_congr _ ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact (SSet.const_comp _ _).trans (congrArg SSet.const (isoNerveMap_app_isoNervePoint _ e))

/-- **The homotopy category of a space of arrows**: when the ends lift isomorphisms it is the
category of chains with these ends. -/
theorem isEquivalence_fibreToHoCat (hG : LiftsIsoPairs (vertexPull G 1 0) (vertexPull G 1 1))
    (a b : G.obj (op ⦋0⦌)) : (fibreToHoCat a b).IsEquivalence :=
  isEquivalence_isoNerveHo_comp_map _
    (kanComplex_homSpace_obj (fun M => kanComplex_doubleNerve_obj G M.unop) _ _)
    (isWeakEquivalence_homNerveMap_app a b hG)

end CobordismGeneral.Algebras
