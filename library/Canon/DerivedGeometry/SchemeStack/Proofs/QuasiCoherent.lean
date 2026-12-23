import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.DerivedGeometry.FlatDescent.Proofs
import Canon.Lemmas.ClassicalLanglands.KFlatFamily.QuasicoherentLocalization
import Canon.Lemmas.ClassicalLanglands.KFlatFamily.Segal
import Canon.Lemmas.ClassicalLanglands.KFlatFamily.SymMonPullback
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ResolvedPoints
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.Proofs.PointsEquivalence
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.SchemeQCoh
import Canon.Lemmas.DerivedGeometry.FlatDescent.DescentCones
import Canon.Lemmas.InfinityCat.PullbackNaturalEquivalence

/-!
# Quasi-coherent sheaves on the stacks of schemes

Suppose that a localisation of the K-flat tuples over the schemes restricts, over spectra, to
modules along semifree resolutions.  As transport from each scheme to its affine points is an
equivalence, its fibres are then the sheaves on the derived stacks that the schemes define.

## Main results

* `DerivedGeometry.exists_isEquivalenceOver_ofAlgebraFunctor`: the family along semifree
  resolutions is a base change of every model of the family of modules over animated algebras.
* `DerivedGeometry.exists_qcoh_equivalences_of_family`: the symmetric monoidal equivalences,
  compatible with pullback and with the localisation of complexes.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
open AlgebraicGeometry

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

/-- An equivalence to the base change of the family of modules along semifree resolutions gives
one to the base change of each of its models over animated algebras along the discrete algebras. -/
theorem exists_isEquivalenceOver_ofAlgebraFunctor {XM M M₀ M' : SSet.{u + 1}}
    {qM : XM ⟶ (animatedAlgebras k : SSet.{u + 1}) ⊗ NFin.{u + 1}}
    (hqM : IsCoCartesianFibration qM) {j : moduleFamily k ⟶ XM} (hj : InfinityCat.IsEquivalence j)
    (hw : j ≫ qM = moduleFamilyProj k ≫ toAnimated k ▷ NFin.{u + 1})
    {θ₀ : M₀ ⟶ moduleFamily k} {p₀ : M₀ ⟶ nerve (CommAlgCat.{u} k) ⊗ NFin.{u + 1}}
    (sq₀ : IsPullback θ₀ p₀ (moduleFamilyProj k) (resolvedPoints k ▷ NFin.{u + 1}))
    {θ' : M' ⟶ XM} {p' : M' ⟶ nerve (CommAlgCat.{u} k) ⊗ NFin.{u + 1}}
    (sq' : IsPullback θ' p' qM (animatedAlgebras.ofAlgebraFunctor k ▷ NFin.{u + 1}))
    {p : M ⟶ nerve (CommAlgCat.{u} k) ⊗ NFin.{u + 1}} (hp : IsCoCartesianFibration p) {e : M ⟶ M₀}
    (he : IsEquivalenceOver p p₀ e) : ∃ e' : M ⟶ M', IsEquivalenceOver p p' e' := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have := animatedAlgebras.quasicategory k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have : Quasicategory ((animatedAlgebras k : SSet.{u + 1}) ⊗ NFin.{u + 1}) :=
    quasicategory_tensor_NFin _
  have : Quasicategory (nerve (CommAlgCat.{u} k) ⊗ NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_tensor_NFin _
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have hp₀ := hM.of_isPullback sq₀
  have hp' := hqM.of_isPullback sq'
  have := hp.1
  have := hp₀.1
  have := hp'.1
  have := quasicategory_of_innerFibration p
  have := quasicategory_of_innerFibration p₀
  have := quasicategory_of_innerFibration p'
  have h : AreNaturallyEquivalent (resolvedPoints k ▷ NFin.{u + 1} ≫ toAnimated k ▷ NFin.{u + 1})
      (animatedAlgebras.ofAlgebraFunctor k ▷ NFin.{u + 1}) := by
    rw [← comp_whiskerRight]
    exact (areNaturallyEquivalent_resolvedPoints_toAnimated k).whiskerRight _
  obtain ⟨e₁, he₁, -⟩ := exists_isEquivalenceOver_of_isPullback_of_areNaturallyEquivalent hM hqM
    ((isEquivalence_toAnimated k).whiskerRight NFin.{u + 1}) hj hw h sq₀ sq'
  exact ⟨e ≫ e₁, (he.isEquivalence.comp he₁.isEquivalence).isEquivalenceOver hp hp'
    ((Category.assoc _ _ _).trans ((congrArg (e ≫ ·) he₁.1).trans he.1))⟩

/-- **Quasi-coherent sheaves on the stack of a scheme.**  A family of derived categories of
quasi-coherent sheaves, with an equivalence over spectra to the family of modules along semifree
resolutions, has symmetric monoidal equivalences with the sheaves on the stacks of the schemes,
compatible with pullback; on complexes it is their localisation. -/
theorem exists_qcoh_equivalences_of_family
    {E : SSet.{u + 1}} {L : nerve (Scheme.KFlatTuple (qcsSchemes k)) ⟶ E}
    {q : E ⟶ Scheme.operatorBase (qcsSchemes k)}
    (hF : Scheme.IsDerivedQCohFamily (qcsSchemes k) L q)
    (haff : ∀ {M M₀ : SSet.{u + 1}} {θ : M ⟶ E}
      {p : M ⟶ nerve (CommAlgCat.{u} k) ⊗ NFin.{u + 1}}, IsPullback θ p q affinesBase →
      ∀ {θ₀ : M₀ ⟶ moduleFamily k} {p₀ : M₀ ⟶ nerve (CommAlgCat.{u} k) ⊗ NFin.{u + 1}},
        IsPullback θ₀ p₀ (moduleFamilyProj k) (resolvedPoints k ▷ NFin.{u + 1}) →
          ∃ e : M ⟶ M₀, IsEquivalenceOver p p₀ e)
    (F : Over (Spec (CommRingCat.of k)) ⥤ Prestack k)
    (η : schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _)
    (hη : ∀ X, IsUniversalMapTo IsDerivedStack (η.app X)) :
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
  have hq := hF.isCoCartesianFibration
  have hT := isEquivalence_toAnimated k
  have hM := isCoCartesianFibration_moduleFamilyProj k
  obtain ⟨XM, qM, j, hqM, hj, hw⟩ :=
    IsCoCartesianFamily.exists_replacement (isCoCartesianFamily_moduleFamilyProj k) hT
  let sq := IsPullback.of_hasPullback q (affinesBase (k := k))
  let sq₀ := IsPullback.of_hasPullback (moduleFamilyProj k) (resolvedPoints k ▷ NFin.{u + 1})
  let sq' := IsPullback.of_hasPullback qM (animatedAlgebras.ofAlgebraFunctor k ▷ NFin.{u + 1})
  obtain ⟨e, he⟩ := haff sq sq₀
  obtain ⟨e', he'⟩ :=
    exists_isEquivalenceOver_ofAlgebraFunctor hqM.1 hj hw sq₀ sq' (hq.of_isPullback sq) he
  obtain ⟨Φ, hΦ, hΦe, hΦn⟩ := exists_schemeFibre_qcoh hT hM hqM.1 hj hw
    (isEquivalence_restrict_descentCone hT (fun R S φ hφ X hX hR =>
      (((modules_satisfy_flatDescent_proved k).2 R S φ hφ).2 X hX hR).2.2.2.1) hqM.1 hj hw)
    hq sq sq' he' F η hη
  refine ⟨E, L, q, Φ, hF, hq, fun X => ⟨hF.isSymmetricMonoidal_schemeFibreProj X, hΦ X,
    hΦe X fun _ _ h₁ h₀ hh he => isEquivalence_toPointsSections hF hq h₁ h₀ hh he⟩, fun X => ?_, fun X Y f =>
      ⟨Scheme.exists_isSymMonPullback hq f, fun G hG => hΦn X Y f G hG⟩⟩
  have := X.property.1
  have := X.property.2
  have : X.obj.left.IsSeparated := ⟨by
    rw [Limits.terminal.hom_ext (Limits.terminal.from X.obj.left)
      (X.obj.hom ≫ Limits.terminal.from _)]
    infer_instance⟩
  have : CompactSpace X.obj.left := QuasiCompact.compactSpace_of_compactSpace X.obj.hom
  exact hF.exists_isLocalization_quasicoherentComplexes X

end DerivedGeometry
