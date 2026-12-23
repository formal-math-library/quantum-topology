import Canon.Lemmas.CategoryTheory.ObjectPropertyRestrict
import Canon.Lemmas.ClassicalLanglands.DModule.PullbackOperator
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.TransferPresentation
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.RightComparison

/-!
# The comparison with `g^!` on holonomic complexes

For a closed immersion `g` of smooth varieties holonomic complexes are bounded above, so the
comparison of the derived functor of `M ↦ Hom(D_{Y←X}, g⁻¹M)` with `g^!` holds on them once the top
cohomology of the homomorphisms out of `D_{Y←X}` is identified with `D_{X→Y}`.

## Main results

* `ClassicalLanglands.SixOperations.nonempty_holonomicRightComparison`
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite ComplexShape DerivedGeometry
  DerivedCategory

namespace ClassicalLanglands

namespace SixOperations

open RelativeBimodule SheafRightQuotient

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] (g : X ⟶ Y) [IsClosedImmersion g.left] [QuasiCompact X.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [(DerivedCategory.Qh (C := SheafOfModules.{u} (differentialOperatorSheaf Y))).IsLeftAdjoint]

/-- **`RHom(D_{Y←X}, g⁻¹-) ≅ g^!` on holonomic complexes.** -/
theorem nonempty_holonomicRightComparison
    (hiso : ∀ p, dimensionPairLocus g p ≠ ⊥ →
      ∀ {I : SheafOfModules.{u} (restrictSheafRing (dimensionPairLocus g p)
          (inverseImageRing g.left.base (differentialOperatorSheaf Y).obj)) ⥤
        CochainComplex (SheafOfModules.{u} (restrictSheafRing (dimensionPairLocus g p)
          (inverseImageRing g.left.base (differentialOperatorSheaf Y).obj))) ℤ}
      (η : HomologicalComplex.single _ (up ℤ) 0 ⟶ I) [∀ M, QuasiIso (η.app M)]
      (hI : ∀ M q, Injective ((I.obj M).X q)),
      Nonempty (IsoOn (topBimodule η hI
          (isPresentedByPullbacks_transferBimoduleLeft g p).exists_presentation)
        (((transferBimodule g).overInverseImage
            (functionSetting_isSheaf g)).restrictSheafOpen
          (id_comp_inclusion' (dimensionPairLocus g p))) ⊤)) :
    Nonempty ((holonomicComplexes Y).ι ⋙
        kInjectiveDerived (transferBimoduleLeft g).embeddingRestriction ≅
      (holonomicComplexes Y).ι ⋙ shriekPullback g) := by
  obtain ⟨e⟩ := nonempty_minusEmbeddingRestrictionShriekIso g (functionSetting_isSheaf g)
    (isPresentedByPullbacks_transferBimoduleLeft g) hiso
  let le : holonomicComplexes Y ≤ (TStructure.t
      (C := SheafOfModules.{u} (differentialOperatorSheaf Y))).minus := fun _ h => h.1.2
  exact ⟨ObjectProperty.isoOfLE le e⟩

end SixOperations

end ClassicalLanglands

end
