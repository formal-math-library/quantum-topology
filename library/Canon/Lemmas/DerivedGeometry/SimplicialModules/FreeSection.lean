/-
The free modules over all simplicial algebras as a section of the family of modules.
-/
import Canon.DerivedGeometry.SimplicialModuleFamily
import Canon.Lemmas.DerivedGeometry.SimplicialModules.FreeTuples
import Canon.Lemmas.DerivedGeometry.SimplicialModules.UnitDetection
import Canon.Lemmas.InfinityCat.RelativeLocalization.UnitEdges

/-!
# The section of free modules

The free modules on a family of sets over all simplicial algebras form a coCartesian section of the
family of modules over simplicial algebras.

## Main definitions and results

* `DerivedGeometry.SimplicialModuleTuple.freeSection ι`: the section of free modules.
* `DerivedGeometry.SimplicialModuleTuple.isCoCartesianEdge_freeSection`: it is coCartesian.
-/

universe u

open CategoryTheory Opposite Simplicial CartesianMonoidalCategory SSet InfinityCat
  InfinityCat.RelativeLocalization

noncomputable section

namespace DerivedGeometry.SimplicialModuleTuple

variable {k : Type u} [CommRing k]

/-- Free modules as a section of the family over simplicial algebras. -/
def freeSection {n : ℕ} (ι : Fin n → Type u) :
    (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) ⟶ simplicialModuleFamily k :=
  nerveMap (freeTuples ι) ≫ relativeLocalization.unit _ _

/-- The section of free modules lies over every simplicial algebra, with constant length. -/
theorem freeSection_proj {n : ℕ} (ι : Fin n → Type u) :
    freeSection (k := k) ι ≫ simplicialModuleFamilyProj k =
      lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} n)) := by
  refine (Category.assoc _ _ _).trans
    ((congrArg (nerveMap (freeTuples ι) ≫ ·) unit_comp_proj).trans ?_)
  rw [proj, comp_lift]
  congr 1

/-- Strongly coCartesian maps of tuples give coCartesian edges of the family. -/
theorem isCoCartesianEdge_unit_app {X X' : SimplicialModuleTuple k} (φ : X ⟶ X')
    (hφ : (base k).IsStronglyCocartesian ((base k).map φ) φ) :
    IsCoCartesianEdge (simplicialModuleFamilyProj k)
      ((relativeLocalization.unit (proj k) (quasiIsoEdges k)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ φ)) := by
  have : IsIso (nerveBase k) := isIso_lift_nerveMap_fst_nerveSnd
  refine RelativeLocalization.isCoCartesianEdge_unit
    (fun X {i} f => X.exists_isStronglyCocartesian f) (isStableVertical_verticalQuasiIso k)
    (nerveBase k) (proj k) (nerveMap_base_comp k) (quasiIsoEdges k)
    (nerveEdges_verticalQuasiIso_iff k) φ hφ

/-- The free section sends every map of algebras to a coCartesian edge. -/
theorem isCoCartesianEdge_freeSection {n : ℕ} (ι : Fin n → Type u)
    (e : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋1⦌) :
    IsCoCartesianEdge (simplicialModuleFamilyProj k) ((freeSection (k := k) ι).app _ e) := by
  obtain ⟨A, B, φ, rfl⟩ := ComposableArrows.mk₁_surjective e
  rw [show (freeSection (k := k) ι).app (op ⦋1⦌) (ComposableArrows.mk₁ φ) =
      (relativeLocalization.unit (proj k) (quasiIsoEdges k)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ ((freeTuples ι).map φ)) from
    congrArg ((relativeLocalization.unit (proj k) (quasiIsoEdges k)).app (op ⦋1⦌))
      (nerveMap_app_mk₁ (F := freeTuples ι) φ)]
  exact isCoCartesianEdge_unit_app _ (isStronglyCocartesian_freeTuples ι φ)

end DerivedGeometry.SimplicialModuleTuple

end
