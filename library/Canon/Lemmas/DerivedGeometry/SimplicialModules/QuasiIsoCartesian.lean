import Canon.Lemmas.DerivedGeometry.SimplicialModules.RestrictionCartesian
import Canon.Lemmas.DerivedGeometry.SimplicialModules.WeakEquivalenceUnit
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# Total quasi-isomorphisms over maps of algebras give Cartesian edges

A total quasi-isomorphism of tuples over a map of simplicial algebras differs from the map from
the resolution of a restricted complex by vertical quasi-isomorphisms, so its edge in the family
of modules is Cartesian.

## Main results

* `DerivedGeometry.SimplicialModuleTuple.isCartesianEdge_of_isTotalQuasiIso`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  InfinityCat.RelativeLocalization SimplicialDifferential
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

/-- The second edge of a triangle with invertible first edge is Cartesian when the long edge is. -/
theorem IsCartesianEdge.second_of_invertible_first {X S : SSet.{u}} [Quasicategory X]
    [Quasicategory S] {q : X ⟶ S} (hq : InnerFibration q) {x y z : X _⦋0⦌} {f : Edge x y}
    {g : Edge y z} {h : Edge x z} (c : Edge.CompStruct f g h) (hf : X.IsInvertibleEdge f.edge)
    (hh : SSet.IsCartesianEdge q h.edge) : SSet.IsCartesianEdge q g.edge := by
  have : IsIso (HomotopyCategory.homMk f.toTruncated) :=
    (SSet.isInvertibleEdge_iff_isIso_homMk f).1 hf
  obtain ⟨l, hl⟩ := TwoCells.exists_homMk_eq (inv (HomotopyCategory.homMk f.toTruncated))
  have hc : HomotopyCategory.homMk f.toTruncated ≫ HomotopyCategory.homMk g.toTruncated =
      HomotopyCategory.homMk h.toTruncated := (TwoCells.nonempty_compStruct_iff f g h).1 ⟨c⟩
  obtain ⟨c'⟩ := (TwoCells.nonempty_compStruct_iff l h g).2
    (by rw [hl, ← hc, IsIso.inv_hom_id_assoc])
  have hl' : X.IsInvertibleEdge l.edge :=
    (SSet.isInvertibleEdge_iff_isIso_homMk l).2 (hl ▸ inferInstance)
  rw [← c'.d₁]
  exact IsCartesianEdge.long_of_triangle hq c'.simplex (c'.d₀ ▸ hh)
    (c'.d₂ ▸ isCartesianEdge_of_isInvertibleEdge hq l ((isInvertibleEdge_iff_edge l).2 hl'))

end InfinityCat

namespace DerivedGeometry.SimplicialModuleTuple

variable {k : Type u} [CommRing k] {A B : SimplicialObject (CommAlgCat.{u} k)} {φ : A ⟶ B}

/-- **A total quasi-isomorphism over a map of algebras gives a Cartesian edge.** -/
theorem isCartesianEdge_of_isTotalQuasiIso {X : (base k).Fiber (singleBase A)}
    {Y : (base k).Fiber (singleBase B)} (h : X.1 ⟶ Y.1)
    [hh : (base k).IsHomLift (pushBase φ) h] (hq : IsTotalQuasiIso h) :
    SSet.IsCartesianEdge (simplicialModuleFamilyProj k)
      ((relativeLocalization.unit (proj k) (quasiIsoEdges k)).app _
        (ComposableArrows.mk₁ h)) := by
  have : IsIso (nerveBase k) := isIso_lift_nerveMap_fst_nerveSnd
  have : Quasicategory ((nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) ⊗
      NFin.{u + 1}) := quasicategory_of_iso (asIso (nerveBase k))
  have hp : InnerFibration (simplicialModuleFamilyProj k) :=
    (isCoCartesianFibration_of_isStableVertical k (isStableVertical_verticalQuasiIso k)).1
  have : Quasicategory (simplicialModuleFamily k) :=
    quasicategory_of_innerFibration (simplicialModuleFamilyProj k)
  let L : nerve (SimplicialModuleTuple k) ⟶ simplicialModuleFamily k :=
    relativeLocalization.unit (proj k) (quasiIsoEdges k)
  have hL : IsLocalizationAt (nerveEdges (verticalQuasiIso k)) L := by
    rw [show nerveEdges (verticalQuasiIso k) = verticalClass (proj k) (quasiIsoEdges k) from
      funext fun x => propext (nerveEdges_verticalQuasiIso_iff k x)]
    exact isLocalizationAt_relativeLocalization_unit (proj k) (quasiIsoEdges k)
  let r := (fibreResolution A).map (flatHom φ h hh)
  have hflat : totalQuasiIsos (algebraRing A) (flatHom φ h hh) :=
    totalQuasiIsos_flatHom h hh (((isTotalQuasiIso_iff_isHomologyEquiv h).1 hq).2 _ _ _)
  have hτ : verticalQuasiIso k (tupleCounit X).1 :=
    (verticalQuasiIso_iff_fibreComplex (tupleCounit X)).2 (by
      rw [fibreComplex_map_tupleCounit]
      exact quasiIso_le_totalQuasiIsos _ (quasiIso_resolutionCounit _))
  obtain ⟨c⟩ := (nerve.nonempty_compStruct_iff r.1 (restrictCounit φ Y)
    ((tupleCounit X).1 ≫ h)).2 (fibreResolution_map_flatHom_comp_restrictCounit φ h hh)
  obtain ⟨d⟩ := (nerve.nonempty_compStruct_iff (tupleCounit X).1 h
    ((tupleCounit X).1 ≫ h)).2 rfl
  refine IsCartesianEdge.second_of_invertible_first hp (d.map L) (hL.1 _ hτ) ?_
  have hr : SSet.IsCartesianEdge (simplicialModuleFamilyProj k) ((nerve.edgeMk r.1).map L).edge :=
    isCartesianEdge_of_isInvertibleEdge hp ((nerve.edgeMk r.1).map L)
      ((isInvertibleEdge_iff_edge _).2 (hL.1 _ (verticalQuasiIso_fibreResolution_map hflat)))
  rw [← (c.map L).d₁]
  exact IsCartesianEdge.long_of_triangle hp (c.map L).simplex
    ((c.map L).d₀ ▸ isCartesianEdge_restrictCounit φ Y) ((c.map L).d₂ ▸ hr)

end DerivedGeometry.SimplicialModuleTuple
