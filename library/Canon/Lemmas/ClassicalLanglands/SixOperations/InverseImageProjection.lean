import Canon.ClassicalLanglands.DModule.InverseImage
import Canon.Lemmas.ClassicalLanglands.SixOperations.HomologyIn
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageProjectionHolonomic
import Canon.Lemmas.ClassicalLanglands.SixOperations.ComponentShiftHolonomic
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactPlus

/-!
# Inverse images along smooth morphisms keep complexes with holonomic cohomology

For a smooth morphism, such as a projection from a product with a smooth variety, `D_{X→Y}` is
flat from the right, so on bounded complexes `Lf^*` is computed by `D_{X→Y} ⊗ f⁻¹`, degree by
degree in cohomology, and `f^!` differs from it by a shift on each component. Both keep bounded
complexes with holonomic cohomology.

## Main results

* `ClassicalLanglands.holonomicComplexes_derivedInverseImage_of_smooth`.
* `ClassicalLanglands.holonomicComplexes_shriekPullback_of_smooth`.
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry

namespace DerivedCategory

universe w₁ w₂ v₁ v₂ u₁ u₂

/-- An exact functor keeps bounded objects with cohomology in classes it maps into each other. -/
theorem boundedHomologyIn_mapDerivedCategory {C : Type u₁} [Category.{v₁} C] [Abelian C]
    [HasDerivedCategory.{w₁} C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
    [HasDerivedCategory.{w₂} D] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {S : ObjectProperty C} {S' : ObjectProperty D}
    [S'.IsClosedUnderIsomorphisms] (h : ∀ Y, S Y → S' (F.obj Y)) {A : DerivedCategory C}
    (hA : boundedHomologyIn S A) : boundedHomologyIn S' (F.mapDerivedCategory.obj A) := by
  obtain ⟨⟨⟨a, ha⟩, b, hb⟩, hH⟩ := hA
  refine ⟨⟨⟨a, (isGE_iff _ _).2 fun i hi => ?_⟩, b, (isLE_iff _ _).2 fun i hi => ?_⟩,
    fun i => S'.prop_of_iso ((F.mapDerivedHomologyIso i).app A).symm (h _ (hH i))⟩
  · exact (F.map_isZero (isZero_of_isGE A a i hi (hX := ha))).of_iso
      ((F.mapDerivedHomologyIso i).app A)
  · exact (F.map_isZero (isZero_of_isLE A b i hi (hX := hb))).of_iso
      ((F.mapDerivedHomologyIso i).app A)

end DerivedCategory

namespace ClassicalLanglands

open DerivedCategory

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- **Inverse images along smooth morphisms keep bounded complexes with holonomic cohomology.** -/
theorem holonomicComplexes_derivedInverseImage_of_smooth (f : X ⟶ Y) [Smooth X.hom] [Smooth Y.hom]
    [Smooth f.left] {M : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y))}
    (hM : holonomicComplexes Y M) : holonomicComplexes X ((derivedInverseImage f).obj M) := by
  have hT := isStalkFlat_transferBimodule f
  have := hT.preservesFiniteLimits_sheafTensorOnSheaves
  have := hT.preservesFiniteColimits_sheafTensorOnSheaves
  refine (boundedHomologyIn _).prop_of_iso
    ((hT.derivedTensorIsoOfFlat (constantsHom Y)).app ⟨M, hM.1.2⟩).symm ?_
  exact boundedHomologyIn_mapDerivedCategory (transferBimodule f).sheafTensorOnSheaves
    (fun N hN => isHolonomicDModule_transferPullback f hN) hM

/-- **Extraordinary inverse images along smooth morphisms keep bounded complexes with holonomic
cohomology.** -/
theorem holonomicComplexes_shriekPullback_of_smooth (f : X ⟶ Y) [Smooth X.hom] [Smooth Y.hom]
    [QuasiCompact X.hom] [Smooth f.left]
    {M : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y))}
    (hM : holonomicComplexes Y M) : holonomicComplexes X ((shriekPullback f).obj M) :=
  haveI : CompactSpace X.left := compactSpace_of_quasiCompact X
  holonomicComplexes_componentShift (pairwise_disjoint_dimensionPairLocus f)
    (iSup_dimensionPairLocus f) (fun p : ℕ × ℕ => (p.1 : ℤ) - p.2)
    (holonomicComplexes_derivedInverseImage_of_smooth f hM)

end ClassicalLanglands
