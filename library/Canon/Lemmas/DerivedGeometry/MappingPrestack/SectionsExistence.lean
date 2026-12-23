import Canon.DerivedGeometry.PointPrestack
import Canon.InfinityCat.UnitVertex
import Canon.InfinityCat.RightAdjointValueAt
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.InfinityCat.RightAdjointValueExists
import Canon.Lemmas.InfinityCat.UnitVertexExists

/-!
# Existence of global sections of the structure sheaf

When modules form a coCartesian family over dg algebras, the quasi-coherent sheaves on a prestack
have a unit vertex.  When moreover those on the point form a presentable infinity-category, those
on the prestack have small mapping spaces and pullback to the prestack preserves small colimits,
the unit vertex has a value of the right adjoint of pullback: the global sections.

Route: the pointwise symmetric monoidal structure, then the existence of final objects in comma
categories of cocontinuous functors out of presentable infinity-categories.
-/

universe w u

open CategoryTheory Simplicial SSet InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k))

include hq

/-- Quasi-coherent sheaves on a prestack have a unit vertex, and the global sections of it exist
once pullback from the point is a cocontinuous functor out of a presentable infinity-category
into one with small mapping spaces. -/
theorem exists_unitVertex_sections {Z : Prestack k} (f : Z ⟶ point k)
    (hP : ∀ h : Quasicategory (QCoh (point k) : SSet.{u + 1}),
      @IsPresentable.{w} (QCoh (point k) : SSet.{u + 1}) h)
    (hZ : HasSmallFillers.{w} (QCoh Z : SSet.{u + 1}))
    (hf : PreservesSmallColimits.{w} (underlyingPullback f)) :
    ∃ (O : (QCoh Z : SSet.{u + 1}) _⦋0⦌) (s : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌),
      IsUnitVertex (qcohProj Z) O.1 ∧ IsRightAdjointValueAt (underlyingPullback f) O s := by
  have hQ (Y : Prestack k) : Quasicategory (QCoh Y : SSet.{u + 1}) :=
    have : InnerFibration (qcohProj Y) :=
      (isSymmetricMonoidal_qcohProj hq Y).isCoCartesianFibration.1
    quasicategory_fibre (qcohProj Y) _
  have := hQ Z
  have := hQ (point k)
  obtain ⟨O, hO⟩ := (isSymmetricMonoidal_qcohProj hq Z).exists_isUnitVertex
  obtain ⟨s, hs⟩ := exists_isRightAdjointValueAt (hP inferInstance) hZ hf O
  exact ⟨O, s, hO, hs⟩

end DerivedGeometry.Prestack
