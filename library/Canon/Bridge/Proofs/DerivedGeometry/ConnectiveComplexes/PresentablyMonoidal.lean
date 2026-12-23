import Canon.Bridge.Proofs.DerivedGeometry.ConnectiveComplexes.Presentable
import Canon.Bridge.Proofs.DerivedGeometry.ModuleTensorColimits
import Canon.Bridge.Proofs.InfinityCat.PresentablyMonoidalOfColimits
import Canon.InfinityCat.SymmetricMonoidalCategory
import Canon.Lemmas.DerivedGeometry.ConnectiveComplexes.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.TensorColimitsDetect

/-!
# The connective complexes are presentably symmetric monoidal

The inclusion of the connective complexes in all complexes is symmetric monoidal, and it preserves
and detects small colimits, so the tensor product of connective complexes preserves small colimits
in each variable, as that of all complexes does.

## Main results

* `DerivedGeometry.isCompatibleWithColimitsOfShape_connectiveVectProj`.
* `DerivedGeometry.isPresentablySymmetricMonoidal_connectiveVect`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat MonoidalCategory
  CartesianMonoidalCategory

namespace DerivedGeometry

variable (k : Type u) [Field k] [CharZero k]

/-- A cocone of connective complexes is a colimit exactly when it is one among all complexes. -/
theorem isColimitCocone_connectiveToModules_iff {K : SSet.{u + 1}}
    (hK : ∀ n, Small.{u} (K.obj n))
    (h : K ⊗ Δ[1] ⟶ (underlying (connectiveVectProj k) : SSet.{u + 1}))
    (x : (underlying (connectiveVectProj k) : SSet.{u + 1}) _⦋0⦌) :
    InfinityCat.IsColimitCocone h x ↔
      InfinityCat.IsColimitCocone (h ≫ connectiveToModules k)
        ((connectiveToModules k).app _ x) := by
  let R := groundSemifree k
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  have := quasicategory_moduleCategory R
  have := InfinityCat.quasicategory_fullSubcomplex (X := moduleCategory R)
    (connectiveModuleObjects R)
  obtain ⟨e, he⟩ := exists_iso_connectiveComplexes k
  rw [← isColimitCocone_comp_iso_iff e.hom h x, ← he, NatTrans.comp_app_apply, ← Category.assoc]
  refine ⟨fun hh => ?_, fun hh => isColimitCocone_of_comp_fullSubcomplex_ι _ _ hh⟩
  exact (preservesSmallColimits_iff _).1
    ((isClosedUnderSmallColimits_connective R).preservesSmallColimits_ι
      fun K hK p => moduleCategory_exists_isColimitCocone R K hK p) K hK _ _ hh

/-- The tensor product of connective complexes is compatible with small colimits. -/
theorem isCompatibleWithColimitsOfShape_connectiveVectProj (K : SSet.{u + 1})
    (hK : ∀ n, Small.{u} (K.obj n)) :
    IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u + 1}) (connectiveVectProj k) := by
  let R := groundSemifree k
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  obtain ⟨_, hU⟩ := isPresentable_underlying_connectiveVectProj k
  exact isCompatibleWithColimitsOfShape_of_detects (ι := PUnit.{1}) (q := fun _ => vectProj k)
    (F := fun _ => (connectiveVect k).ι) (isSymmetricMonoidal_connectiveVectProj k)
    (fun _ => isSymmetricMonoidal_modProj R) (fun _ => isSymMonFunctor_connectiveVect_ι k)
    (hU.hasColimitsOfShape hK) (fun _ => isCompatibleWithColimitsOfShape_modProj R K hK)
    fun h x _ => (isColimitCocone_connectiveToModules_iff k hK h x).trans
      ⟨fun hh _ => hh, fun hh => hh PUnit.unit⟩

/-- **The connective complexes are presentably symmetric monoidal.** -/
theorem isPresentablySymmetricMonoidal_connectiveVect :
    SymmetricMonoidalInfinityCategory.IsPresentablySymmetricMonoidal.{u}
      (⟨connectiveVect k, connectiveVectProj k, isSymmetricMonoidal_connectiveVectProj k⟩ :
        SymmetricMonoidalInfinityCategory.{u + 1}) := by
  obtain ⟨_, hU⟩ := isPresentable_underlying_connectiveVectProj k
  exact SymmetricMonoidalInfinityCategory.isPresentablySymmetricMonoidal_of_compatible
    (⟨connectiveVect k, connectiveVectProj k, isSymmetricMonoidal_connectiveVectProj k⟩ :
      SymmetricMonoidalInfinityCategory.{u + 1}) hU
    (isCompatibleWithColimitsOfShape_connectiveVectProj k)

end DerivedGeometry
