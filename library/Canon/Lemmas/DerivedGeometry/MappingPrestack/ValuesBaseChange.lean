import Canon.Lemmas.DerivedGeometry.MappingPrestack.PointValues
import Canon.Lemmas.InfinityCat.CoCartesianSections

/-!
# The values of a sheaf on the point are base changes of one another

The family of modules of a quasi-coherent sheaf on the point sends every map of semifree algebras
to a coCartesian edge of the family of modules, so its value at any algebra is the base change of
its value at the ground algebra.

Route: membership in the coCartesian sections, read at the dg point over an algebra.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- On an edge a constant map is the degenerate edge. -/
private theorem const_app_edge {K L : SSet.{u + 1}} (y : L _⦋0⦌) (e : K _⦋1⦌) :
    (SSet.const y : K ⟶ L).app _ e = L.σ 0 y :=
  congrArg (fun φ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ ↦ L.map φ.op y) (Subsingleton.elim _ _)

/-- The modules of a sheaf on the point send every map of algebras to a coCartesian edge: the
base change. -/
theorem isCoCartesianEdge_valuesOnPointFamily (s : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌)
    (e : (DGAlgebra k) _⦋1⦌) :
    InfinityCat.IsCoCartesianEdge (moduleFamilyProj k) ((valuesOnPointFamily s).app _ e) := by
  have h := InfinityCat.isCoCartesianEdge_uncurry_coCartesianSections
    (q := moduleFamilyProj k) (g := dgPoints.algebra (point k) ▷ InfinityCat.NFin.{u + 1})
    (𝟙 (QCohTensor (point k) : SSet.{u + 1})) ((pointOfAlgebra (k := k)).app _ e) s.1
  rw [← const_app_edge (K := DGAlgebra k) s.1 e] at h
  erw [Category.id_comp] at h
  exact h

end DerivedGeometry.Prestack
