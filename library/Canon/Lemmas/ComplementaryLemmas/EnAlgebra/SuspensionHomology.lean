import Canon.Lemmas.TopologicalTheories.SkeinFloer.Quadratic.MappingConeHomology
import Canon.Lemmas.FurtherTheory.DerivedInfinityCategory.Stable
import Canon.Lemmas.InfinityCat.DerivedCategory.TStructure
import Canon.Lemmas.InfinityCat.SectionsTStructure
import Canon.Lemmas.InfinityCat.Stable.StableEquivalence

/-!
# Suspensions raise the degree of homology

In the derived infinity-category a suspension has the homology of the object, one degree higher, and
equivalences preserve suspensions.

## Main results

* `ComplementaryLemmas.EnAlgebra.nonempty_homology_iso_of_isSuspension`
* `ComplementaryLemmas.EnAlgebra.isSuspension_app_of_isEquivalence`
-/

universe v u

open CategoryTheory Simplicial SSet InfinityCat InfinityCat.DerivedHo

noncomputable section

namespace ComplementaryLemmas.EnAlgebra

/-- The homology of a suspension. -/
theorem nonempty_homology_iso_of_isSuspension {A : Type u} [Category.{v} A] [Abelian A]
    {x y : (derivedInfinityCategory A) _⦋0⦌}
    (h : InfinityCat.IsSuspension (derivedInfinityCategory A) x y) (n : ℤ) :
    Nonempty ((derivedUnderlying A y).homology (n + 1) ≅ (derivedUnderlying A x).homology n) := by
  obtain ⟨L, φ, hL, hi⟩ := exists_homology_iso_of_isSuspension
    (FurtherTheory.DerivedInfinityCategory.hasConeCofibres_derived A) h
  have := FarTopology.SkeinFloer.isIso_homologySequenceδ_mappingCone φ (-(n + 1))
    (hL _).isZero_homology (hL _).isZero_homology
  let e := HomotopyCategory.homologyFunctorFactors A (ComplexShape.up ℤ)
  exact ⟨(homologyReindexIso _ (-(n + 1)) (n + 1) (neg_neg _)).symm ≪≫ (hi _).some ≪≫
    ((e _).app _).symm ≪≫ @asIso _ _ _ _ _ this ≪≫ (e _).app _ ≪≫
      homologyReindexIso _ (-(n + 1) + 1) n (by omega)⟩

/-- Equivalences preserve suspensions. -/
theorem isSuspension_app_of_isEquivalence {X Y : SSet.{u}} {F : X ⟶ Y} (hF : IsEquivalence F)
    {x y : X _⦋0⦌} (h : InfinityCat.IsSuspension X x y) :
    InfinityCat.IsSuspension Y (F.app _ x) (F.app _ y) := by
  have := hF.1
  have := hF.2.1
  exact isSuspension_map (fun d v hc => (preservesSmallColimits_iff _).1
    hF.preservesSmallColimits.{u} (Λ[2, 0] : SSet) (fun n => inferInstance) d v hc)
    (fun v hv => hF.isZeroVertex_app hv) h

end ComplementaryLemmas.EnAlgebra

end
