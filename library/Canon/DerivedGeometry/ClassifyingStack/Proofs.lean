import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.DerivedGeometry.FlatDescent.Proofs
import Canon.DerivedGeometry.ClassifyingStack.Statements
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Exists
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Model
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.OriginComparison
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.PointValue
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Proofs.ComparisonClauses
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Proofs.ExtensionEquivalence
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Proofs.ObjectClauses
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Proofs.Restriction
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Proofs.ValueDerived
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.ToPoint
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Tensor.Proofs.EveryLocalisation
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.VectorSpaces.Proofs.Equivalence
import Canon.Lemmas.DerivedGeometry.FlatDescent.DescentCones

/-!
# Sheaves on a classifying stack are representations: the proof

The stack with its point and the derived categories of representations are constructed; for any of
them, restriction to the trivial torsors and the extension of the sections of complexes of
representations are symmetric monoidal equivalences onto the same category of sections, and their
comparison is the equivalence.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite SSet InfinityCat

namespace DerivedGeometry

open ComoduleTuple TrivialTorsors

/-- Sheaves on a classifying stack are representations.

Route: the stack and both derived categories exist by `exists_classifyingStack_point` and
`exists_isDerivedRepresentationCategory`; `modules_satisfy_flatDescent_proved` and
`exists_restrict_torsorPoints_of_descent` identify sheaves with sections over the resolutions of
the trivial torsors.  Departure: instead of comonadicity of the pullback to the point, the sections
of complexes of comodules are shown to be an equivalence by the criterion on cofree comodules
(`Comod.exists_valueDerived`, `exists_equivalence_toSections`).  By the universal property of the
localisation of tuples of complexes restriction to the trivial group and back is symmetric monoidal
(`exists_restriction_extension`), and for the trivial group the localisation is `Vect`
(`exists_vectEquivalence_of_isLocalizationAt`).  `exists_equivalence_of_comparisons` assembles the
equivalence with `exists_originComparison`, and `exists_underlying_objectClauses` gives
t-exactness, compactness and dualisability.
-/
theorem qcoh_classifyingStack_equiv_representations_proved (k : Type u) [Field k] [CharZero k]
    (H : Type u) [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] :
    (∃ (Z : Prestack k) (η : classifyingPoints k H ⟶ Z.obj) (π : Prestack.point k ⟶ Z),
      IsClassifyingStack k H η ∧ IsTrivialTorsorPoint k H η π) ∧
    (∃ (L : SSet.{u + 1}) (p : L ⟶ NFin.{u + 1}) (l : nerve (ComoduleTuple k H) ⟶ L),
      IsSymmetricMonoidal p ∧ IsSymMonFunctor (ComoduleTuple.proj k H) p l ∧
        IsDerivedRepresentationCategory k H p l) ∧
    (∃ (L₀ : SSet.{u + 1}) (p₀ : L₀ ⟶ NFin.{u + 1}) (l₀ : nerve (ComoduleTuple k k) ⟶ L₀),
      IsSymmetricMonoidal p₀ ∧ IsSymMonFunctor (ComoduleTuple.proj k k) p₀ l₀ ∧
        IsDerivedRepresentationCategory k k p₀ l₀) ∧
    ∀ (Z : Prestack k) (η : classifyingPoints k H ⟶ Z.obj) (π : Prestack.point k ⟶ Z),
      IsClassifyingStack k H η → IsTrivialTorsorPoint k H η π →
    ∀ (L : SSet.{u + 1}) (p : L ⟶ NFin.{u + 1}) (l : nerve (ComoduleTuple k H) ⟶ L)
      (L₀ : SSet.{u + 1}) (p₀ : L₀ ⟶ NFin.{u + 1}) (l₀ : nerve (ComoduleTuple k k) ⟶ L₀),
      IsSymmetricMonoidal p → IsSymMonFunctor (ComoduleTuple.proj k H) p l →
      IsDerivedRepresentationCategory k H p l →
      IsSymmetricMonoidal p₀ → IsSymMonFunctor (ComoduleTuple.proj k k) p₀ l₀ →
      IsDerivedRepresentationCategory k k p₀ l₀ →
    let ground : (Prestack.dgPoints (Prestack.point k) : SSet.{u + 1}) _⦋0⦌ :=
      ⟨((toAnimated k).app _ (algebraVertex ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩),
        algebraVertex ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩), rfl⟩
    ∃ (F : (Prestack.QCohTensor Z : SSet.{u + 1}) ⟶ L) (Φ : L ⟶ L₀) (T : L₀ ⟶ L)
      (J : (Vect k : SSet.{u + 1}) ⟶ L₀),
      (IsSymMonFunctor p p₀ Φ ∧
        AreNaturallyEquivalentOver p₀ (l ≫ Φ)
          (nerveMap (ComoduleTuple.restrict (Bialgebra.counitBialgHom k H)) ≫ l₀)) ∧
      (IsSymMonFunctor p₀ p T ∧
        AreNaturallyEquivalentOver p (l₀ ≫ T)
          (nerveMap (ComoduleTuple.restrict (Bialgebra.unitBialgHom k H)) ≫ l)) ∧
      (IsSymMonFunctor (vectProj k) p₀ J ∧ IsEquivalence J ∧
        AreNaturallyEquivalentOver p₀ (constantForms ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩ ≫ J)
          (nerveMap (SemifreeOperators.toComoduleTuple k) ≫ l₀)) ∧
      IsLinearSymMonFunctor (Prestack.qcohProj Z) p (Prestack.pullback (Prestack.toPoint Z))
        (Prestack.evaluation (Prestack.point k) ground ≫ J ≫ T) F ∧ IsEquivalence F ∧
      AreNaturallyEquivalentOver p₀ (F ≫ Φ)
        (Prestack.pullback π ≫
          Prestack.evaluation (Prestack.point k) ground ≫ J) ∧
      ∃ F₁ : (Prestack.QCoh Z : SSet.{u + 1}) ⟶ (underlying p : SSet.{u + 1}),
        F₁ ≫ (underlying p).ι = (Prestack.QCoh Z).ι ≫ F ∧ IsEquivalence F₁ ∧
        IsTExact F₁ (Prestack.connectiveSheaves Z)
          (InfinityCat.rightOrthogonal (Prestack.QCoh Z : SSet.{u + 1})
            (Prestack.connectiveSheaves Z))
          (connectiveRepresentations p l) (coconnectiveRepresentations p l) ∧
        ∀ x : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌,
          (SSet.IsCardinalCompact.{u} Cardinal.aleph0 x ↔
            F₁.app (op ⦋0⦌) x ∈ finiteCohomologyRepresentations p l) ∧
          (IsDualisable (Prestack.qcohProj Z) x ↔
            F₁.app (op ⦋0⦌) x ∈ finiteCohomologyRepresentations p l) := by
  have hA : InfinityCat.IsEquivalence (toAnimated k) :=
    isEquivalence_toAnimated (k := k)
  refine ⟨exists_classifyingStack_point k H hA, ?_, ?_, ?_⟩
  · obtain ⟨L, p, l, -, hp, hl, h, -⟩ := exists_isDerivedRepresentationCategory k H
    exact ⟨L, p, l, hp, hl, h⟩
  · obtain ⟨L, p, l, -, hp, hl, h, -⟩ := exists_isDerivedRepresentationCategory k k
    exact ⟨L, p, l, hp, hl, h⟩
  intro Z η π hη hπ L p l L₀ p₀ l₀ hp hl h hp₀ hl₀ h₀ ground
  have hloc := isLocalizationAt_quasiIsos hp hl h
  have hloc₀ := isLocalizationAt_quasiIsos hp₀ hl₀ h₀
  obtain ⟨Φ, hΦ, hlΦ⟩ :=
    exists_restriction_extension (Bialgebra.counitBialgHom k H) hp hl hloc hp₀ hl₀ h₀
  obtain ⟨T, hT, hlT⟩ :=
    exists_restriction_extension (Bialgebra.unitBialgHom k H) hp₀ hl₀ hloc₀ hp hl h
  obtain ⟨J, hJ, hJe, hlJ⟩ := exists_vectEquivalence_of_isLocalizationAt hp₀ hl₀.1 hloc₀
  have hdesc : ∀ (X : SSet.{u + 1}) (q : X ⟶ (animatedAlgebras k : SSet.{u + 1}) ⊗ NFin.{u + 1})
      (j : moduleFamily k ⟶ X), IsCoCartesianFibration q → InfinityCat.IsEquivalence j →
        j ≫ q = moduleFamilyProj k ≫ toAnimated k ▷ NFin.{u + 1} →
        ∀ c : DescentCone k, InfinityCat.IsEquivalence
          (coCartesianSectionsRestrict q (c.cone.hom ▷ NFin.{u + 1} ≫ 𝟙 _) c.inclusion.left) := by
    let : Algebra ℚ k := DivisionRing.toRatAlgebra
    intro X q j hq hj hw c
    rw [Category.comp_id]
    exact isEquivalence_restrict_descentCone hA (fun R S φ hφ X hX hX' =>
      (((modules_satisfy_flatDescent_proved k).2 R S φ hφ).2 X hX hX').2.2.2.1) hq hj hw c
  obtain ⟨s, hs, hsη, hRe, hR⟩ := exists_restrict_torsorPoints_of_descent hA hdesc hη
  let := HasDerivedCategory.standard (Comod.{u, u, u} k H)
  let := HasDerivedCategory.standard (ModuleCat.{u} k)
  obtain ⟨U, hcons, hU⟩ := Comod.exists_valueDerived k H
  obtain ⟨Ĝ, -, -, hG, hGe, hlG, -⟩ := exists_equivalence_toSections hp hl h hcons hU
  obtain ⟨B, hBa, hB, hBe, hC₁⟩ := exists_originComparison k H
  obtain ⟨F, hF, hFe, hlin, hFΦ⟩ := exists_equivalence_of_comparisons π hp hp₀ hloc
    (fun e he => hloc₀.1 e he) hΦ hlΦ hT hlT hJ hJe hlJ hG hGe hlG hR hRe hB hBe hC₁
    (areNaturallyEquivalentOver_pullback_sectionsValue hA hπ hs hsη hBa hB)
    (fun E _ hE => areNaturallyEquivalentOver_pullback_toPoint s hs hE)
  exact ⟨F, Φ, T, J, ⟨hΦ, hlΦ⟩, ⟨hT, hlT⟩, ⟨hJ, hJe, hlJ⟩, ⟨hF, hlin⟩, hFe, hFΦ,
    exists_underlying_objectClauses hA hη hπ hp hl h h₀ hΦ.1 hlΦ hlJ hF hFe hFΦ⟩

end DerivedGeometry
