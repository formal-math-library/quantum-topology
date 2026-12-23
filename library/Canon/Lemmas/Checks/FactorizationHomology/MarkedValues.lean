import Canon.FactorizationHomology.MarkedPointSurface
import Canon.Lemmas.InfinityCat.LeftKanExtensionAlong

/-!
# Values of factorization homology of marked surfaces

Factorization homology of marked surfaces is determined by its restriction to the marked discs.

## Main results

* `Checks.MarkedValues.exists_isInvertibleEdge`: its values are unique up to equivalence.
-/

open CategoryTheory FactorizationHomology InfinityCat Simplicial SSet

universe u v

namespace Checks.MarkedValues

/-- Two factorization homologies of marked surfaces with the same restriction to the marked discs
have equivalent values at every marked surface with a small set of points. -/
theorem exists_isInvertibleEdge {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}
    {G G' : (Mkd2Op.{u}).1 ⟶ V} (h : IsMarkedSurfaceFactorizationHomology.{u, v} q G)
    (h' : IsMarkedSurfaceFactorizationHomology.{u, v} q G')
    (hD : (Disk2MkdOp.{u}).ι ≫ G = (Disk2MkdOp.{u}).ι ≫ G') (S : MarkedPointSurface.{u})
    [hS : Small.{v} S.surface] :
    ∃ e : Edge ((underlyingMap G h.2.2.1.1).app _ (Mkd2Op.vertex S))
      ((underlyingMap G' h'.2.2.1.1).app _ (Mkd2Op.vertex S)), IsInvertibleEdge e :=
  exists_isInvertibleEdge_of_isColimitCocone_subcomplexOverCocone (Mkd2Op.vertex S)
    (preimage_ι_comp_underlyingMap G _)
    ((preimage_ι_comp_underlyingMap G' _).trans (congrArg _ hD.symm))
    ((isColimitCocone_subcomplexOverCocone_underlyingMap_iff _ G _).2 (h.2.2.2 S hS))
    ((isColimitCocone_subcomplexOverCocone_underlyingMap_iff _ G' _).2 (h'.2.2.2 S hS))

end Checks.MarkedValues
