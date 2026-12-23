import Canon.Lemmas.DerivedGeometry.Cells.PolynomialExtension
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.Invariance
import Canon.Lemmas.DerivedGeometry.Cells.Semifree

/-!
# The standard models of classical points

Over a `ℚ`-algebra the semifree resolutions of the algebras of classical points are models with
acyclic surjections to the algebras, functorially.

## Main definitions and results

* `DerivedGeometry.SmoothCrystals.PointModels.standard k R`;
* `DerivedGeometry.SmoothCrystals.PointModels.isResolved_standard`.
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry.SmoothCrystals.PointModels

variable (k R : Type u) [CommRing k] [Algebra ℚ k] [CommRing R] [Algebra k R]

/-- The algebra of a point, as a dg algebra in degree zero. -/
abbrev pointAlgebra (z : ClassicalPoint k R) : CommDGAlgCat.{u} k :=
  CommDGAlgCat.ofAlgebra k z.alg

variable {k R}

/-- A map of points on the algebras in degree zero. -/
def pointMap {z w : ClassicalPoint k R} (g : z ⟶ w) : pointAlgebra k R z ⟶ pointAlgebra k R w :=
  ObjectProperty.homMk (DGModule.degreeZeroHom g.toAlgHom)

omit [Algebra ℚ k] in
theorem pointMap_id (z : ClassicalPoint k R) : pointMap (𝟙 z) = 𝟙 (pointAlgebra k R z) :=
  ObjectProperty.hom_ext _ (DGModule.degreeZeroHom_id (k := k) (A := z.alg))

omit [Algebra ℚ k] in
theorem pointMap_comp {z w v : ClassicalPoint k R} (g : z ⟶ w) (h : w ⟶ v) :
    pointMap (g ≫ h) = pointMap g ≫ pointMap h :=
  ObjectProperty.hom_ext _ (DGModule.degreeZeroHom_comp g.toAlgHom h.toAlgHom)

variable (k R)

/-- The semifree resolutions of the algebras of the points, as a functor. -/
def standardAlg : ClassicalPoint k R ⥤ SemifreeAlgebraMaps k where
  obj z := ⟨semifreeResolution (pointAlgebra k R z), isSemifree_semifreeResolution _⟩
  map g := InducedCategory.homMk (resolutionMap (pointMap g))
  map_id z := InducedCategory.hom_ext
    ((congrArg resolutionMap (pointMap_id z)).trans (resolutionMap_id _))
  map_comp g h := InducedCategory.hom_ext
    ((congrArg resolutionMap (pointMap_comp g h)).trans (resolutionMap_comp _ _))

/-- The semifree resolutions of the algebras of the points. -/
def standard : PointModels k R where
  alg := standardAlg k R
  aug z := (resolutionProj (pointAlgebra k R z)).hom
  aug_natural g :=
    congrArg InducedCategory.Hom.hom (resolutionMap_proj (pointMap g))

/-- The standard models are resolved. -/
theorem isResolved_standard : (standard k R).IsResolved where
  surjective z := CellExtension.Factorization.exists_proj_eq (fromGround _)
    fun m hm _ h => CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg (k := k) (A := z.alg) hm.ne h
  acyclic_kernel z m a ha h hd := by
    obtain ⟨c, hc, hc₀, e⟩ := CellExtension.Factorization.exists_primitive (fromGround _)
      groundAlgebra_deg_eq_zero (m - 1) a ha h hd
    exact ⟨c, by rwa [sub_add_cancel] at hc, hc₀, e⟩

end DerivedGeometry.SmoothCrystals.PointModels
