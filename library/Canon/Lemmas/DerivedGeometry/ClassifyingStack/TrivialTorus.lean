import Canon.Lemmas.DerivedGeometry.ClassifyingStack.InitialPoint
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# The classifying stack of the trivial torus

The point is the classifying stack of the torus without characters.
-/

universe u

open CategoryTheory Limits

noncomputable section

namespace DerivedGeometry

/-- The point is the classifying stack of the torus whose group of characters is trivial. -/
theorem isClassifyingStack_trivialTorus (k : Type u) [CommRing k] :
    IsClassifyingStack k (AddMonoidAlgebra k PUnit.{1})
      (Over.homMk (classifyingPoints k (AddMonoidAlgebra k PUnit.{1})).hom (Category.comp_id _) :
        classifyingPoints k (AddMonoidAlgebra k PUnit.{1}) ⟶ (Prestack.point k).obj) := by
  have h (R : CommAlgCat.{u} k) :
      Subsingleton ((affineGroupFunctor k (AddMonoidAlgebra k PUnit.{1})).obj R) :=
    ⟨fun f g => Units.ext (WithConv.ofConv_injective (AddMonoidAlgebra.algHom_ext
      (fun _ => (map_one f.1.ofConv).trans (map_one g.1.ofConv).symm) (Subsingleton.elim _ _)))⟩
  let t : ActedFunctor.QuotientPoint
      (ActedFunctor.point (affineGroupFunctor k (AddMonoidAlgebra k PUnit.{1}))) :=
    ⟨CommAlgCat.of k k, PUnit.unit⟩
  exact isUniversalMapTo_point (t := t) (IsInitial.ofUniqueHom
    (fun a => ⟨CommAlgCat.ofHom (Algebra.ofId k a.base), 1, rfl⟩)
    fun a f => ActedFunctor.QuotientPoint.Hom.ext (CommAlgCat.hom_ext (Subsingleton.elim _ _))
      ((h a.base).elim _ _)) rfl

end DerivedGeometry
