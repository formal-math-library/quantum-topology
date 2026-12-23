import Canon.Lemmas.DerivedGeometry.SimplicialModules.FreeSection
import Canon.Lemmas.DerivedGeometry.SimplicialModules.QuasiIsoCartesian

/-!
# CoCartesian edges and total quasi-isomorphisms

In the family of modules over simplicial algebras, the coCartesian edges given by maps of tuples do
not change along total quasi-isomorphisms.

## Main results

* `InfinityCat.IsCoCartesianEdge.first_of_invertible_second`;
* `DerivedGeometry.SimplicialModuleTuple.isCoCartesianEdge_unit_app_iff_of_square`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat InfinityCat.RelativeLocalization
  MonoidalCategory CartesianMonoidalCategory
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

/-- The first edge of a triangle is coCartesian when the second is invertible and the long one is
coCartesian. -/
theorem IsCoCartesianEdge.first_of_invertible_second {X S : SSet.{u}} {q : X ⟶ S} [Quasicategory X]
    [Quasicategory S] (hq : InnerFibration q) {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z}
    {h : Edge x z} (c : f.CompStruct g h) (hg : X.IsInvertibleEdge g.edge)
    (hh : IsCoCartesianEdge q h.edge) : IsCoCartesianEdge q f.edge := by
  have : IsIso (HomotopyCategory.homMk g.toTruncated) :=
    (SSet.isInvertibleEdge_iff_isIso_homMk g).1 hg
  obtain ⟨l, hl⟩ := TwoCells.exists_homMk_eq (inv (HomotopyCategory.homMk g.toTruncated))
  have hc : HomotopyCategory.homMk f.toTruncated ≫ HomotopyCategory.homMk g.toTruncated =
      HomotopyCategory.homMk h.toTruncated := (TwoCells.nonempty_compStruct_iff f g h).1 ⟨c⟩
  obtain ⟨c'⟩ := (TwoCells.nonempty_compStruct_iff h l f).2
    (by rw [hl, ← hc, Category.assoc, IsIso.hom_inv_id, Category.comp_id])
  have hl' : X.IsInvertibleEdge l.edge :=
    (SSet.isInvertibleEdge_iff_isIso_homMk l).2 (hl ▸ inferInstance)
  rw [← c'.d₁]
  exact IsCoCartesianEdge.long_of_triangle hq c'.simplex (c'.d₂ ▸ hh)
    (c'.d₀ ▸ isCoCartesianEdge_of_isInvertibleEdge hq l hl')

end InfinityCat

namespace DerivedGeometry.SimplicialModuleTuple

variable {k : Type u} [CommRing k]

/-- **The coCartesian edges do not change along total quasi-isomorphisms.** -/
theorem isCoCartesianEdge_unit_app_iff_of_square {X X' Y Y' : SimplicialModuleTuple k}
    {f : X ⟶ X'} {g : Y ⟶ Y'} {w : X ⟶ Y} {w' : X' ⟶ Y'} (hw : verticalQuasiIso k w)
    (hw' : verticalQuasiIso k w') (e : f ≫ w' = w ≫ g) :
    IsCoCartesianEdge (simplicialModuleFamilyProj k)
        ((relativeLocalization.unit (proj k) (quasiIsoEdges k)).app (op ⦋1⦌)
          (ComposableArrows.mk₁ f)) ↔
      IsCoCartesianEdge (simplicialModuleFamilyProj k)
        ((relativeLocalization.unit (proj k) (quasiIsoEdges k)).app (op ⦋1⦌)
          (ComposableArrows.mk₁ g)) := by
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
  have hinv {Z Z' : SimplicialModuleTuple k} {v : Z ⟶ Z'} (hv : verticalQuasiIso k v) :
      IsCoCartesianEdge (simplicialModuleFamilyProj k) ((nerve.edgeMk v).map L).edge :=
    isCoCartesianEdge_of_isInvertibleEdge hp _ (hL.1 _ hv)
  obtain ⟨c⟩ := (nerve.nonempty_compStruct_iff f w' (f ≫ w')).2 rfl
  obtain ⟨d⟩ := (nerve.nonempty_compStruct_iff w g (f ≫ w')).2 e.symm
  change IsCoCartesianEdge _ ((nerve.edgeMk f).map L).edge ↔
    IsCoCartesianEdge _ ((nerve.edgeMk g).map L).edge
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' := IsCoCartesianEdge.long_of_triangle hp (c.map L).simplex ((c.map L).d₂ ▸ h)
      ((c.map L).d₀ ▸ hinv hw')
    exact (d.map L).d₀ ▸ IsCoCartesianEdge.second_of_triangle hp (d.map L).simplex
      ((d.map L).d₂ ▸ hinv hw) ((d.map L).d₁.trans (c.map L).d₁.symm ▸ h')
  · have h' := IsCoCartesianEdge.long_of_triangle hp (d.map L).simplex ((d.map L).d₂ ▸ hinv hw)
      ((d.map L).d₀ ▸ h)
    exact IsCoCartesianEdge.first_of_invertible_second hp (c.map L) (hL.1 _ hw')
      ((d.map L).d₁ ▸ h')

end DerivedGeometry.SimplicialModuleTuple
