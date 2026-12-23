import Canon.DerivedGeometry.SchemeStack.Proofs.AnimatedPoints
import Canon.DerivedGeometry.SchemeStack.Proofs.PointsClauses
import Canon.DerivedGeometry.SchemeStack.Proofs.QuasiCoherent
import Canon.DerivedGeometry.SchemeStack.Statements
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.FullyFaithful
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.Proofs.AffineEquivalence
import Canon.Lemmas.DerivedGeometry.SchemeStacks.Unit

/-!
# Ordinary schemes are derived stacks

Schemes over a field of characteristic zero embed fully faithfully in derived stacks, compatibly
with spectra, with points over ordinary algebras and with quasi-coherent sheaves.

## Main results

* `DerivedGeometry.classical_schemes_embed_proved`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  AlgebraicGeometry

namespace DerivedGeometry

/-- **Ordinary schemes are derived stacks.**

Route: the stack of a scheme is its functor of points over animated algebras, which its points on
ordinary algebras generate (`exists_toSchemeAnimatedPoints_unit`).
Its points over ordinary algebras are computed on the discrete animated algebras, a reflective
part to which universal maps restrict: the points of a scheme descend along étale coverings
(`isDerivedStack_nerveElements_schemePoints`) and discretisation keeps descent cones
(`isDerivedStack_pullback_discretePart`). Hence full faithfulness, by density of affine schemes,
and, as affine prestacks are derived stacks (`Prestack.isDerivedStack_spec`), the clause on
spectra. The sheaves are compared over the affine points: over spectra the family of derived
categories is the family of modules along semifree resolutions
(`exists_isDerivedQCohFamily_affineModules`), and transport from a scheme to its affine points is
an equivalence (`exists_qcoh_equivalences_of_family`, using flat descent for modules). -/
theorem classical_schemes_embed_proved (k : Type u) [Field k] [CharZero k] :
    ∃ (F : Over (Spec (CommRingCat.of k)) ⥤ Prestack k)
      (η : schemeAnimatedPoints k ⟶ F ⋙ ObjectProperty.ι _),
      (∀ X, IsUniversalMapTo IsDerivedStack (η.app X)) ∧
      IsFullyFaithfulToPrestacks F ∧
      (∀ R : CommAlgCat.{u} k,
        ∃ θ : Prestack.Spec ((animatedAlgebras.ofAlgebraFunctor k).app _
            (ComposableArrows.mk₀ R : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌)) ⟶
            F.obj ((algSpec (CommRingCat.of k)).obj (op R)),
          InfinityCat.IsEquivalence θ.hom.left ∧
            θ.hom.left.app _ (Prestack.Spec.identityPoint _) =
              (η.app ((algSpec (CommRingCat.of k)).obj (op R))).left.app (op ⦋0⦌)
                (specIdentityPoint R)) ∧
      (∀ X, InfinityCat.IsEquivalence (schemeToClassicalPoints (η.app X))) ∧
      ∃ (E : SSet.{u + 1})
        (L : nerve (Scheme.KFlatTuple
          (Scheme.quasicompactSeparated (Spec (CommRingCat.of k)))) ⟶ E)
        (q : E ⟶ Scheme.operatorBase
          (Scheme.quasicompactSeparated (Spec (CommRingCat.of k))))
        (Φ : ∀ X, (Scheme.schemeFibre q X : SSet.{u + 1}) ⟶
          (Prestack.QCohTensor (F.obj X.obj) : SSet.{u + 1})),
        Scheme.IsDerivedQCohFamily _ L q ∧ IsCoCartesianFibration q ∧
        (∀ X, IsSymmetricMonoidal (Scheme.schemeFibreProj q X) ∧
          IsSymMonFunctor (Scheme.schemeFibreProj q X) (Prestack.qcohProj (F.obj X.obj)) (Φ X) ∧
          InfinityCat.IsEquivalence (Φ X)) ∧
        (∀ X : (Scheme.quasicompactSeparated (Spec (CommRingCat.of k))).FullSubcategory,
          ∃ j : nerve (Scheme.isQuasicoherentComplex X.obj.left).FullSubcategory ⟶
            underlying (Scheme.schemeFibreProj q X),
          InfinityCat.IsLocalization j
            {e | ((HomologicalComplex.quasiIso X.obj.left.Modules _).inverseImage
              (ObjectProperty.ι _)) (e : ComposableArrows _ 1).hom} ∧
          AreNaturallyEquivalentOver q
            (nerveMap (ObjectProperty.ιOfLE (Scheme.isKFlatQuasicoherent_le X.obj.left)) ≫ j ≫
              (underlying (Scheme.schemeFibreProj q X)).ι ≫ (Scheme.schemeFibre q X).ι)
            (nerveMap (Scheme.KFlatTuple.single X) ≫ L)) ∧
        (∀ X Y (f : Y ⟶ X), (∃ G, Scheme.IsSymMonPullback q f G) ∧
          ∀ G, Scheme.IsSymMonPullback q f G →
            AreNaturallyEquivalentOver (Prestack.qcohProj (F.obj Y.obj)) (G ≫ Φ Y)
              (Φ X ≫ Prestack.pullback (F.map f.hom))) := by
  obtain ⟨u, hu⟩ := exists_toSchemeAnimatedPoints_unit k
  let F := Classical.choose (exists_isStackifiedKanExtension_schemePoints k)
  let v : schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _ := u
  have hv X : IsUniversalMapTo IsDerivedStack (v.app X) := (hu X).1
  have hT := isEquivalence_toAnimated k
  have hcl X : IsEquivalence (schemeOnClassicalPoints (v.app X)) :=
    isEquivalence_schemeOnClassicalPoints hT _ (hv X)
  have := animatedAlgebras.quasicategory k
  obtain ⟨E, L, q, hF, haff⟩ := exists_isDerivedQCohFamily_affineModules k
  refine ⟨F, 𝟙 _, fun X => isUniversalMapTo_id (hv X).1 (hv X).2.1,
    isFullyFaithfulToPrestacks_of_isEquivalence_schemeOnClassicalPoints F v hv hcl, fun R => ?_,
    fun X => ?_, exists_qcoh_equivalences_of_family hF
      (fun sq _ _ sq₀ => let ⟨e, _, _, he, _⟩ := haff sq sq₀; ⟨e, he⟩) F v hv⟩
  · obtain ⟨θ, hθ, e⟩ := exists_isEquivalence_spec R (Prestack.isDerivedStack_spec hT _) _ (hv _)
    exact ⟨θ, hθ, e.trans (ConcreteCategory.congr_hom
      (NatTrans.congr_app (hu _).2.1 (op ⦋0⦌)) (specOrdinaryPoint R))⟩
  · exact Eq.mp (congrArg (fun a => IsEquivalence (Over.Hom.left a))
      ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)).symm)
      ((hu X).2.2 (hcl X))

end DerivedGeometry
