import Canon.DerivedGeometry.Prestack
import Canon.Lemmas.DerivedGeometry.DGCatCont.Equivalences
import Canon.Lemmas.InfinityCat.CoherentNerveOpEdge

/-!
# Functors from prestacks to DG categories

A simplicial functor from the opposite of the category of prestacks to DG categories gives a functor
of infinity-categories.  It inverts a map of prestacks whose linear functor is an equivalence of the
underlying infinity-categories.

## Main results

* `DerivedGeometry.CocompleteDGCategory.isInvertibleEdge_mapOfEnriched`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat
open SimplicialCategory (homEquiv')

namespace DerivedGeometry.CocompleteDGCategory

variable {k : Type u} [CommRing k]
  (G : EnrichedFunctor SSet.{u + 1} (Prestack k)ᵒᵖ (subcategory k).Obj)

/-- The DG category that a simplicial functor gives to a prestack. -/
abbrev valueAt (Y : Prestack k) : CocompleteDGCategory k := G.obj (op Y)

variable {G} {X Y : Prestack k} {f : X ⟶ Y}

/-- A map of prestacks is inverted if its linear functor is an equivalence. -/
theorem isInvertibleEdge_mapOfEnriched {F : (valueAt G Y).toOver ⟶ (valueAt G X).toOver}
    (hF : ((G.map (op Y) (op X)).app _ (homEquiv' X Y f)).1 = homEquiv' _ _ F)
    {e : F.left ≫ (valueAt G X).toBase = (valueAt G Y).toBase}
    (h : IsEquivalence (fibreMap F.left e (NMarked.pt 0))) :
    IsInvertibleEdge ((Edge.mk' (X := (prestacks k).op)
      (opObjEquiv.symm (CoherentNerve.nerveEdge f).edge)).map
        ((CoherentNerve.opNerveIso (Prestack k)).inv ≫ CoherentNerve.mapOfEnriched G)) := by
  have e₁ : ((CoherentNerve.underlying G).map f.op).1 = F :=
    (homEquiv' _ _).injective ((congrArg Subtype.val
      (CoherentNerve.map_app_homEquiv' G f.op)).symm.trans hF)
  have e₂ : ((Edge.mk' (X := (prestacks k).op)
      (opObjEquiv.symm (CoherentNerve.nerveEdge f).edge)).map
        ((CoherentNerve.opNerveIso (Prestack k)).inv ≫ CoherentNerve.mapOfEnriched G)).edge =
          (CoherentNerve.nerveEdge ((CoherentNerve.underlying G).map f.op)).edge :=
    CoherentNerve.opNerveIso_inv_mapOfEnriched_nerveEdge G f
  subst e₁
  exact isInvertibleEdge_of_edge_eq e₂.symm (isInvertibleEdge_nerveEdge _
    ((homEquiv'_mem_mappingSpace_iff _).1 ((CoherentNerve.underlying G).map f.op).2) h)

end DerivedGeometry.CocompleteDGCategory
