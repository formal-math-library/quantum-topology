import Canon.Lemmas.Algebra.Homology.DerivedCategory.KInjectiveDerivedExact
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.Adjunction
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.Restriction
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.HolonomicFamily
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactAdjunction

/-!
# Direct image along a closed immersion as an exact functor

For a closed immersion `g : X ⟶ Y` with transfer bimodule `D_{Y←X}` flat from the right, the
direct image on objects bounded above is the exact functor `M ↦ g_*(D_{Y←X} ⊗ M)` on derived
categories.  So if the derived functor of `N ↦ Hom(D_{Y←X}, g⁻¹N)` is `g^!` on holonomic
complexes, then `g_*` is left adjoint to `g^!` there.

## Main results

* `ClassicalLanglands.directImageIsoEmbeddingImage`
* `ClassicalLanglands.ProperComparison.HolonomicPreservation.nonempty_holPush_adjunction`
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands

/-- An adjunction `G ⊣ R` restricts to full subcategories kept by `F` and `R'`, if `F` is `G` on a
larger subcategory and `R'` is `R` on the second one. -/
private theorem nonempty_adjunction_lift {C D : Type*} [Category C] [Category D]
    {P P' : ObjectProperty C} {Q : ObjectProperty D} {F G : C ⥤ D} {R R' : D ⥤ C} (adj : G ⊣ R)
    (le : P ≤ P') (e : P'.ι ⋙ F ≅ P'.ι ⋙ G) (e' : Q.ι ⋙ R ≅ Q.ι ⋙ R')
    (hF : ∀ M, Q ((P.ι ⋙ F).obj M)) (hR : ∀ N, P ((Q.ι ⋙ R').obj N)) :
    Nonempty (Q.lift (P.ι ⋙ F) hF ⊣ P.lift (Q.ι ⋙ R') hR) :=
  ⟨adj.restrictFullyFaithful P.fullyFaithfulι Q.fullyFaithfulι
    (Functor.isoWhiskerLeft (ObjectProperty.ιOfLE le) e).symm e'⟩

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] (f : X ⟶ Y)
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [PreservesFiniteLimits (transferBimoduleLeft f).embeddingImage]
  [PreservesFiniteColimits (transferBimoduleLeft f).embeddingImage]

/-- The direct image along a closed embedding with `D_{Y←X}` flat from the right is the exact
functor `g_*(D_{Y←X} ⊗ -)` on objects bounded above. -/
def directImageIsoEmbeddingImage (hf : Topology.IsClosedEmbedding f.left.base)
    (hflat : (transferBimoduleLeft f).IsStalkFlat) :
    (DerivedCategory.TStructure.t
        (C := SheafOfModules.{u} (differentialOperatorSheaf X))).minus.ι ⋙ directImage f ≅
      (DerivedCategory.TStructure.t
        (C := SheafOfModules.{u} (differentialOperatorSheaf X))).minus.ι ⋙
        (transferBimoduleLeft f).embeddingImage.mapDerivedCategory :=
  letI := HasDerivedCategory.standard
    (SheafOfModules.{u} (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj))
  haveI := isLeftAdjoint_Qh_sheafOfModules
    (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj)
  haveI := hflat.preservesFiniteLimits_sheafTensorOnSheaves
  haveI := hflat.preservesFiniteColimits_sheafTensorOnSheaves
  haveI := (preservesFiniteLimits_colimits_inverseImagePushforward
    (differentialOperatorSheaf Y) hf).1
  haveI := (preservesFiniteLimits_colimits_inverseImagePushforward
    (differentialOperatorSheaf Y) hf).2
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (hflat.derivedTensorIsoOfFlat (constantsHom X)) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _
      (Functor.isoWhiskerLeft _
          (DerivedCategory.kInjectiveDerivedIsoOfExact
            (inverseImagePushforward f.left.base (differentialOperatorSheaf Y))
            (exists_kInjective_resolution_sheafOfModules _)).symm ≪≫
        (Functor.mapDerivedComp _ _).symm)

end ClassicalLanglands

namespace ClassicalLanglands.ProperComparison.HolonomicPreservation

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k) {X Y : SmoothVariety k} (g : X ⟶ Y)
  [IsClosedImmersion (toSchemeHom g)]
  [(DerivedCategory.Qh (C := SheafOfModules.{u} (differentialOperatorSheaf Y.obj))).IsLeftAdjoint]

/-- **`g_* ⊣ g^!` on holonomic complexes along a closed immersion**, given that `D_{Y←X}` is flat
from the right, that its tensor products are killed by equations of `X`, and that the derived
functor of `N ↦ Hom(D_{Y←X}, g⁻¹N)` is `g^!` there. -/
theorem nonempty_holPush_adjunction (hflat : (transferBimoduleLeft g.hom).IsStalkFlat)
    (hT : ∀ N, IsAnnihilated ((transferBimoduleLeft g.hom).sheafTensorOnSheaves.obj N))
    (hR : Nonempty ((holonomicComplexes Y.obj).ι ⋙
        DerivedCategory.kInjectiveDerived (transferBimoduleLeft g.hom).embeddingRestriction ≅
      (holonomicComplexes Y.obj).ι ⋙ shriekPullback g.hom)) :
    Nonempty (P.holPush g ⊣ P.holPull g) := by
  have hf : Topology.IsClosedEmbedding g.hom.left.base :=
    (toSchemeHom g).isClosedEmbedding
  obtain ⟨h₁, h₂⟩ := hflat.preservesFiniteLimits_colimits_embeddingImage hf
  obtain ⟨e⟩ := hR
  exact nonempty_adjunction_lift ((transferBimoduleLeft g.hom).derivedEmbeddingAdjunction hf hT)
    (fun _ h => h.1.2) (directImageIsoEmbeddingImage g.hom hf hflat) e _ _

end ClassicalLanglands.ProperComparison.HolonomicPreservation

end
