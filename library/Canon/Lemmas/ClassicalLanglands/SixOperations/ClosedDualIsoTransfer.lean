import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedDualInputs
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedDualIso
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.DirectImage

/-!
# Duality commutes with direct image along a closed immersion, from one quasi-isomorphism

For a closed immersion `g : X ⟶ Y` a quasi-isomorphism `D_{Y←X} ⊗ I_X ⟶ Hom(D_{Y←X}, g⁻¹I_Y)`
gives `g_* D_X ≅ D_Y g_*` on bounded complexes with coherent cohomology, and so on bounded
complexes with holonomic cohomology.

## Main results

* `ClassicalLanglands.nonempty_duality_embeddingImage_transfer`
* `ClassicalLanglands.ProperComparison.HolonomicPreservation.nonempty_holDual_holPush_of_quasiIso`
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  (g : X ⟶ Y) [IsClosedImmersion g.left]
  [PreservesFiniteLimits (transferBimoduleLeft g).embeddingImage]
  [PreservesFiniteColimits (transferBimoduleLeft g).embeddingImage]

/-- **The embedding image along a closed immersion commutes with the dualities on bounded coherent
complexes**, given a quasi-isomorphism of the complexes behind them. -/
theorem nonempty_duality_embeddingImage_transfer
    (b : transferDualityResolution g ⟶ embeddingDualityResolution g) [hb : QuasiIso b] :
    Nonempty ((DerivedCategory.boundedHomologyIn (IsCoherentDModule (X := X))).ι.op ⋙ duality X ⋙
        (transferBimoduleLeft g).embeddingImage.mapDerivedCategory ≅
      (DerivedCategory.boundedHomologyIn (IsCoherentDModule (X := X))).ι.op ⋙
        (transferBimoduleLeft g).embeddingImage.mapDerivedCategory.op ⋙ duality Y) := by
  have := isKInjective_firstFactor Y (dualityResolution Y)
  exact nonempty_duality_embeddingImage_iso (hasConstants_transferBimoduleLeft g)
    (isTensorPair_biOperators Y) (toE := toBiOperatorSheaf Y) (φ := firstFactor Y)
    (π := secondFactor Y) rfl rfl g.left.isClosedEmbedding
    (isStalkFlat_transferBimoduleLeft_of_isClosedImmersion g)
    (isAnnihilated_sheafTensor_transferBimoduleLeft g) (dualityResolution Y) b (hb := hb)
    (dualityQIso Y)

namespace ProperComparison.HolonomicPreservation

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- **`g_* D_X ≅ D_Y g_*` on holonomic complexes** along a closed immersion, given a
quasi-isomorphism of the complexes behind them. -/
theorem nonempty_holDual_holPush_of_quasiIso (P : HolonomicPreservation.{w} k)
    {X Y : SmoothVariety k} (g : X ⟶ Y) [IsClosedImmersion (toSchemeHom g)]
    (b : transferDualityResolution g.hom ⟶ embeddingDualityResolution g.hom) [hb : QuasiIso b] :
    Nonempty (P.holDual X ⋙ P.holPush g ≅ (P.holPush g).op ⋙ P.holDual Y) := by
  have : IsClosedImmersion g.hom.left := inferInstanceAs (IsClosedImmersion (toSchemeHom g))
  have hflat := isStalkFlat_transferBimoduleLeft_of_isClosedImmersion g.hom
  obtain ⟨h₁, h₂⟩ :=
    hflat.preservesFiniteLimits_colimits_embeddingImage g.hom.left.isClosedEmbedding
  obtain ⟨e⟩ := nonempty_duality_embeddingImage_transfer g.hom b
  have hm : holonomicComplexes X.obj ≤ DerivedCategory.TStructure.t.minus := fun _ h => h.1.2
  have hc : holonomicComplexes X.obj ≤
      DerivedCategory.boundedHomologyIn (IsCoherentDModule (X := X.obj)) :=
    fun _ h => ⟨h.1, fun n => (h.2 n).1⟩
  let eM : (holonomicComplexes X.obj).ι ⋙ directImage g.hom ≅
      (holonomicComplexes X.obj).ι ⋙
        (transferBimoduleLeft g.hom).embeddingImage.mapDerivedCategory :=
    Functor.isoWhiskerLeft (ObjectProperty.ιOfLE hm)
      (directImageIsoEmbeddingImage g.hom g.hom.left.isClosedEmbedding hflat)
  let e₁ : P.holDual X ⋙ (holonomicComplexes X.obj).ι ⋙ directImage g.hom ≅
      (holonomicComplexes X.obj).ι.op ⋙
        (transferBimoduleLeft g.hom).embeddingImage.mapDerivedCategory.op ⋙ duality Y.obj :=
    Functor.isoWhiskerLeft (P.holDual X) eM ≪≫
      Functor.isoWhiskerLeft (ObjectProperty.ιOfLE hc).op e
  exact ⟨((holonomicComplexes Y.obj).fullyFaithfulι.whiskeringRight _).preimageIso
    (e₁ ≪≫ Functor.isoWhiskerRight (NatIso.op eM) (duality Y.obj))⟩

end ProperComparison.HolonomicPreservation

end ClassicalLanglands

end
