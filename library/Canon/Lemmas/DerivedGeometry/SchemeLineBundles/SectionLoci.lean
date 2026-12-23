import Canon.Lemmas.DerivedGeometry.SchemeLineBundles.LineSections
import Canon.Lemmas.DerivedGeometry.SchemeLineBundles.PointEdges
import Canon.Lemmas.DerivedGeometry.SchemeLineBundles.SectionEdges

/-!
# Sections of line bundles at affine points

The edge of modules of a section of a line bundle at an affine point of a scheme is coCartesian
exactly when the section has no zero on the point.

## Main results

* `DerivedGeometry.isCoCartesianEdge_tupleValues_multiples_iff`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  InfinityCat InfinityCat.RelativeLocalization SSet

noncomputable section

namespace DerivedGeometry

open Scheme.Modules (nonvanishingLocus multiples)

variable {k : Type u} [Field k] [CharZero k]
  (c : CocartesianLifts (Scheme.KFlatTuple.proj (P := qcsSchemes k)))
  {X : (qcsSchemes k).FullSubcategory} {M : X.obj.left.Modules}

/-- An isomorphism of tuples has a coCartesian edge of global sections. -/
theorem isCoCartesianEdge_sections_of_isIso {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
    {A B : Scheme.KFlatTuple P} (f : A ⟶ B) [IsIso f] :
    IsCoCartesianEdge (moduleFamilyProj k) (SemifreeTuples.edge
      ((ModuleTuple.toSemifreeTuples k).map (Scheme.KFlatTuple.sectionsTupleMap f))) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) := quasicategory_tensor_NFin _
  let a := (Scheme.KFlatTuple.globalSections P ⋙ ModuleTuple.toSemifreeTuples k).mapIso (asIso f)
  exact isCoCartesianEdge_of_isInvertibleEdge (innerFibration_moduleFamilyProj k)
    (SSet.Edge.mk' (SemifreeTuples.edge a.hom))
    (InfinityCat.LocalizationExistence.isInvertibleEdge_app (SemifreeTuples.toFamily k)
      (isInvertibleEdge_nerve_mk₁ a.hom))

/-- **A section of a line bundle is invertible at the affine points where it has no zero.** -/
theorem isCoCartesianEdge_tupleValues_multiples_iff (hM : M.IsInvertible)
    (hO : (Scheme.Modules.structureModule X.obj.left).IsInvertible) (s : Γ(M, ⊤))
    (x : ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements)
    (w : (nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements ⊗
      kFlatFibre X : SSet.{u + 1}) _⦋1⦌) (hx : w.1 = ComposableArrows.mk₁ (𝟙 x))
    (hs : w.2.1 = ComposableArrows.mk₁ ((Scheme.KFlatTuple.single X).map
      (Scheme.lineComplexMap (hM := hO) (hN := hM) (multiples s)))) :
    IsCoCartesianEdge (moduleFamilyProj k) ((tupleValues c X).app (op ⦋1⦌) w) ↔
      x.2.left ⁻¹ᵁ nonvanishingLocus M s = ⊤ := by
  rw [isCoCartesianEdge_tupleValues_single_iff c _ x w hx hs,
    ← Scheme.Modules.isIso_pullback_map_multiples_iff _ hM]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := quasiIso_sections_of_isCoCartesianEdge _ h
    have : ((affineSchemes k).obj x.1).unop.obj.left.IsSeparated :=
      inferInstanceAs (Spec (CommRingCat.of x.1)).IsSeparated
    exact Scheme.isIso_pullback_map_of_quasiIso_sections (hM := hO) (hN := hM)
      (affinePointHom x).hom.left (isAffineOpen_top (Spec (CommRingCat.of x.1))) (multiples s)
  · have := (Scheme.isIso_kFlatPullback_map_lineComplexMap_iff (hM := hO) (hN := hM)
      (affinePointHom x).hom.left (multiples s)).2 h
    exact isCoCartesianEdge_sections_of_isIso _

end DerivedGeometry
