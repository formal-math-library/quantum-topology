import Canon.DerivedGeometry.DG.ModuleFamily.Proofs.OperatorsLocalization
import Canon.DerivedGeometry.ExteriorProduct
import Canon.Lemmas.DerivedGeometry.AffineSheaves.InitialPoint
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Value
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.VectorSpaces.Inverse
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.InfinityCat.CatTransfer.CommonFactor
import Canon.Lemmas.InfinityCat.CoherentNerveDiscrete
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.FamilyTransportUnique
import Canon.Lemmas.InfinityCat.LocalizationDeformation
import Canon.Lemmas.InfinityCat.LocalizationInverse
import Canon.Lemmas.SatakeTheory.RankOne.NerveFunctors

/-!
# The compatibilities of sheaves on a classifying stack with representations

An equivalence of sheaves on a classifying stack with representations that lifts restriction to
the sections over the trivial torsors carries pullback from the point to trivial representations
and pullback to the point to underlying complexes.

## Main results

* `DerivedGeometry.exists_equivalence_of_comparisons`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat
open CobordismGeneral.Localisation (natEquiv_symm natEquiv_trans natEquiv_comp_left
  natEquiv_comp_right natEquiv_of_comp natEquiv_of_areNaturallyEquivalent
  areNaturallyEquivalent_of_natEquiv)

noncomputable section

namespace InfinityCat

variable {C D : SSet.{u}} {p : C ⟶ NFin.{u}} {q : D ⟶ NFin.{u}}

/-- Natural equivalence over pointed finite sets gives isomorphic functors. -/
theorem natEquiv_of_over [Quasicategory C] [Quasicategory D] {F G : C ⟶ D}
    (h : AreNaturallyEquivalentOver q F G) : SSet.NatEquiv F G :=
  natEquiv_of_areNaturallyEquivalent h.areNaturallyEquivalent

/-- Isomorphic functors over pointed finite sets are naturally equivalent over them. -/
theorem areNaturallyEquivalentOver_of_natEquiv (hp : IsCoCartesianFibration p)
    (hq : IsCoCartesianFibration q) {F G : C ⟶ D} (hF : F ≫ q = p) (hG : G ≫ q = p)
    (h : SSet.NatEquiv F G) : AreNaturallyEquivalentOver q F G :=
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have := hp.1
  have := hq.1
  have := quasicategory_of_innerFibration p
  have := quasicategory_of_innerFibration q
  areNaturallyEquivalentOver_of_areNaturallyEquivalent hp hF hG
    (areNaturallyEquivalent_of_natEquiv h)

end InfinityCat

namespace DerivedGeometry

open ComoduleTuple TrivialTorsors

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {L : SSet.{u + 1}} {p : L ⟶ NFin.{u + 1}} {l : nerve (ComoduleTuple k H) ⟶ L}
  {L₀ : SSet.{u + 1}} {p₀ : L₀ ⟶ NFin.{u + 1}} {l₀ : nerve (ComoduleTuple k k) ⟶ L₀}

/-- **The equivalence and its two compatibilities**, from the comparisons with the sections over
the trivial torsors. -/
theorem exists_equivalence_of_comparisons {Z : Prestack k} (π : Prestack.point k ⟶ Z)
    (hp : IsSymmetricMonoidal p) (hp₀ : IsSymmetricMonoidal p₀)
    {W : (nerve (ComoduleTuple k H)) _⦋1⦌ → Prop} (hloc : IsLocalizationAt W l)
    (hloc₀ : ∀ e,
      nerveEdges ((fun _ _ f => ModuleTuple.IsQuasiIso f.1) :
        MorphismProperty (ComoduleTuple k k)) e →
      L₀.IsInvertibleEdge (l₀.app _ e))
    {Φ : L ⟶ L₀} (hΦ : IsSymMonFunctor p p₀ Φ)
    (hlΦ : AreNaturallyEquivalentOver p₀ (l ≫ Φ)
      (nerveMap (ComoduleTuple.restrict (Bialgebra.counitBialgHom k H)) ≫ l₀))
    {T : L₀ ⟶ L} (hT : IsSymMonFunctor p₀ p T)
    (hlT : AreNaturallyEquivalentOver p (l₀ ≫ T)
      (nerveMap (ComoduleTuple.restrict (Bialgebra.unitBialgHom k H)) ≫ l))
    {J : (Vect k : SSet.{u + 1}) ⟶ L₀} (hJ : IsSymMonFunctor (vectProj k) p₀ J)
    (hJe : InfinityCat.IsEquivalence J)
    (hlJ : AreNaturallyEquivalentOver p₀ (constantForms (groundSemifree k) ≫ J)
      (nerveMap (SemifreeOperators.toComoduleTuple k) ≫ l₀))
    {Ĝ : L ⟶ (TrivialTorsors.sections k H : SSet.{u + 1})}
    (hG : IsSymMonFunctor p (sectionsProj k H) Ĝ)
    (hGe : InfinityCat.IsEquivalence Ĝ)
    (hlG : AreNaturallyEquivalentOver (sectionsProj k H) (l ≫ Ĝ) (toSections k H))
    {R : (Prestack.QCohTensor Z : SSet.{u + 1}) ⟶ (TrivialTorsors.sections k H : SSet.{u + 1})}
    (hR : IsSymMonFunctor (Prestack.qcohProj Z) (sectionsProj k H) R)
    (hRe : InfinityCat.IsEquivalence R)
    {B : (Vect k : SSet.{u + 1}) ⟶ DerivedGeometry.Mod (algebraVertex (resolvedGround k))}
    (hB : IsSymMonFunctor (vectProj k) (modProj (algebraVertex (resolvedGround k))) B)
    (hBe : InfinityCat.IsEquivalence B)
    (hC₁ : AreNaturallyEquivalentOver (modProj (algebraVertex (resolvedGround k)))
      (toSections k H ≫ sectionsValue k H)
      (nerveMap (models k H) ≫ constantForms (groundSemifree k) ≫ B))
    (hC₃ : AreNaturallyEquivalentOver (modProj (algebraVertex (resolvedGround k)))
      (Prestack.pullback π ≫ Prestack.evaluation (Prestack.point k) (Prestack.groundPoint k) ≫ B)
      (R ≫ sectionsValue k H))
    (hC₂ : ∀ E : (Vect k : SSet.{u + 1}) ⟶ (Prestack.QCohTensor (Prestack.point k) : SSet.{u + 1}),
      E ≫ Prestack.qcohProj (Prestack.point k) = vectProj k →
      AreNaturallyEquivalentOver (vectProj k)
        (E ≫ Prestack.evaluation (Prestack.point k) (Prestack.groundPoint k)) (𝟙 _) →
      AreNaturallyEquivalentOver (sectionsProj k H)
        (constantForms (groundSemifree k) ≫ E ≫ Prestack.pullback (Prestack.toPoint Z) ≫ R)
        (nerveMap (SemifreeOperators.toComoduleTuple k ⋙
          ComoduleTuple.restrict (Bialgebra.unitBialgHom k H)) ≫ toSections k H)) :
    ∃ F : (Prestack.QCohTensor Z : SSet.{u + 1}) ⟶ L,
      IsSymMonFunctor (Prestack.qcohProj Z) p F ∧ InfinityCat.IsEquivalence F ∧
      AreNaturallyEquivalentOver p (Prestack.pullback (Prestack.toPoint Z) ≫ F)
        (Prestack.evaluation (Prestack.point k) (Prestack.groundPoint k) ≫ J ≫ T) ∧
      AreNaturallyEquivalentOver p₀ (F ≫ Φ)
        (Prestack.pullback π ≫
          Prestack.evaluation (Prestack.point k) (Prestack.groundPoint k) ≫ J) := by
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  have hM := isCoCartesianFamily_moduleFamilyProj k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have := quasicategory_dgAlgebra k
  have hL := hp.isCoCartesianFibration
  have hL₀ := hp₀.isCoCartesianFibration
  have hQ := (Prestack.isSymmetricMonoidal_qcohProj hM Z).isCoCartesianFibration
  have hP := (Prestack.isSymmetricMonoidal_qcohProj hM (Prestack.point k)).isCoCartesianFibration
  have hS : IsCoCartesianFibration (sectionsProj k H) :=
    (hM.isSymmetricMonoidal_sections (resolutionsMap k H)).isCoCartesianFibration
  have hv := isLocalization_constantForms (groundSemifree k)
  have hV : IsCoCartesianFibration (vectProj k) :=
    IsCoCartesianFibration.of_isPullback (Prestack.isPullback_mod _) hM.1
  have hR₀ : IsCoCartesianFibration (modProj (algebraVertex (resolvedGround k))) :=
    IsCoCartesianFibration.of_isPullback (Prestack.isPullback_mod _) hM.1
  have := hL.1
  have := hL₀.1
  have := hQ.1
  have := hP.1
  have := hS.1
  have := hV.1
  have := hR₀.1
  have := quasicategory_of_innerFibration p
  have := quasicategory_of_innerFibration p₀
  have := quasicategory_of_innerFibration (Prestack.qcohProj Z)
  have := quasicategory_of_innerFibration (Prestack.qcohProj (Prestack.point k))
  have := quasicategory_of_innerFibration (sectionsProj k H)
  have := quasicategory_of_innerFibration (vectProj k)
  have := quasicategory_of_innerFibration (modProj (algebraVertex (resolvedGround k)))
  obtain ⟨F, hF, hFc, hFe, hFG⟩ :=
    CatTransfer.exists_equivalence_factor hL hS hRe hR.1 hR.2 hGe hG.1
  refine ⟨F, ⟨hF, hFc⟩, hFe, ?_, ?_⟩
  · -- pullback from the point
    have hev := Prestack.isSymMonFunctor_evaluation hM (Prestack.point k) (Prestack.groundPoint k)
    have heve : InfinityCat.IsEquivalence
        (Prestack.evaluation (Prestack.point k) (Prestack.groundPoint k)) :=
      Prestack.isVectAtGround hM.1
    obtain ⟨-, -, E, hE, -, hEev, hevE⟩ := CatTransfer.exists_inverse_preserving hP hV
      (heve.isEquivalenceOver hP hV hev.1)
    refine CatTransfer.areNaturallyEquivalentOver_of_factor hL hS hGe hG.1 hFG ?_
    refine InfinityCat.areNaturallyEquivalentOver_of_natEquiv hP hS
      (by rw [Category.assoc, hR.1, Prestack.pullback_proj])
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hG.1).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
          ((congrArg (J ≫ ·) hT.1).trans hJ.1))).trans hev.1)))) ?_
    -- it is enough to compare after the inverse of evaluation
    have key : SSet.NatEquiv (E ≫ Prestack.pullback (Prestack.toPoint Z) ≫ R) (J ≫ T ≫ Ĝ) := by
      refine natEquiv_of_comp (isLocalizationAt_mem_of_isLocalization hv) inferInstance ?_
      have h₀ := InfinityCat.natEquiv_of_over (hC₂ E hE hevE)
      rw [SatakeTheory.RankOne.nerveMap_comp_eq, Category.assoc] at h₀
      refine natEquiv_trans h₀ (natEquiv_symm ?_)
      have h₁ := natEquiv_comp_right (InfinityCat.natEquiv_of_over hlJ) (T ≫ Ĝ)
      have h₂ := natEquiv_comp_left (nerveMap (SemifreeOperators.toComoduleTuple k))
        (natEquiv_comp_right (InfinityCat.natEquiv_of_over hlT) Ĝ)
      have h₃ := natEquiv_comp_left (nerveMap (SemifreeOperators.toComoduleTuple k) ≫
        nerveMap (ComoduleTuple.restrict (Bialgebra.unitBialgHom k H)))
          (InfinityCat.natEquiv_of_over hlG)
      simp only [Category.assoc] at h₁ h₂ h₃
      exact natEquiv_trans h₁ (natEquiv_trans h₂ h₃)
    have h := natEquiv_comp_left
      (Prestack.evaluation (Prestack.point k) (Prestack.groundPoint k)) key
    have h' := natEquiv_comp_right (InfinityCat.natEquiv_of_over hEev)
      (Prestack.pullback (Prestack.toPoint Z) ≫ R)
    simp only [Category.assoc, Category.id_comp] at h h' ⊢
    exact natEquiv_trans h' h
  · -- pullback to the point
    obtain ⟨K, hK, -, hKJ⟩ := CatTransfer.exists_factor hV hL₀
      (hJe.isEquivalenceOver hV hL₀ hJ.1) Φ hΦ.1 hΦ.2
    have h := CatTransfer.areNaturallyEquivalentOver_comp_of_factor hV hR₀ hL₀ hFG
      (sectionsValue_proj k H) hBe hB.1 hJ.1
      (a := Prestack.pullback π ≫
        Prestack.evaluation (Prestack.point k) (Prestack.groundPoint k)) hKJ ?_
      (Eq.mpr (congrArg (AreNaturallyEquivalentOver _ _) (Category.assoc _ _ _))
        (CatTransfer.areNaturallyEquivalentOver_symm hR₀ hC₃))
    · exact Eq.mp (congrArg (AreNaturallyEquivalentOver _ _) (Category.assoc _ _ _)) h
    refine InfinityCat.areNaturallyEquivalentOver_of_natEquiv hL hR₀
      (by rw [Category.assoc, sectionsValue_proj, hG.1]) (by rw [Category.assoc, hB.1, hK]) ?_
    -- it is enough to compare on complexes
    refine natEquiv_of_comp hloc inferInstance ?_
    have h₁ := natEquiv_comp_right (InfinityCat.natEquiv_of_over hlG) (sectionsValue k H)
    -- underlying complexes are the models
    have hres : SSet.NatEquiv
        (nerveMap (ComoduleTuple.restrict (Bialgebra.counitBialgHom k H)) ≫ l₀)
        ((nerveMap (models k H) ≫ constantForms (groundSemifree k)) ≫ J) := by
      have c := SatakeTheory.RankOne.natEquiv_nerveMap_comp_of_unit (loc := l₀) hloc₀
        (ComoduleTuple.restrict (Bialgebra.counitBialgHom k H)) (modelCounit k)
        fun X => isQuasiIso_modelCounit_app X
      have i := natEquiv_comp_right (natEquiv_of_areNaturallyEquivalent
        (CoherentNerve.areNaturallyEquivalent_nerveMap
          (restrictModelsIso (Bialgebra.counitBialgHom k H))))
        (nerveMap (SemifreeOperators.toComoduleTuple k) ≫ l₀)
      have j := natEquiv_comp_left (nerveMap (models k H))
        (natEquiv_symm (InfinityCat.natEquiv_of_over hlJ))
      simp only [Category.assoc] at j ⊢
      exact natEquiv_trans c (natEquiv_trans i j)
    have h₂ : SSet.NatEquiv (l ≫ K) (nerveMap (models k H) ≫ constantForms (groundSemifree k)) := by
      obtain ⟨-, -, g, -, -, hJg, -⟩ := CatTransfer.exists_inverse_preserving hV hL₀
        (hJe.isEquivalenceOver hV hL₀ hJ.1)
      have a := natEquiv_comp_right (natEquiv_trans
        (natEquiv_comp_left l (InfinityCat.natEquiv_of_over hKJ))
        (natEquiv_trans (InfinityCat.natEquiv_of_over hlΦ) hres)) g
      have b := natEquiv_comp_left (l ≫ K) (InfinityCat.natEquiv_of_over hJg)
      have c := natEquiv_comp_left (nerveMap (models k H) ≫ constantForms (groundSemifree k))
        (natEquiv_symm (InfinityCat.natEquiv_of_over hJg))
      simp only [Category.assoc, Category.comp_id] at a b c
      exact natEquiv_trans b (natEquiv_trans a c)
    have h₃ := natEquiv_comp_right h₂ B
    simp only [Category.assoc] at h₁ h₃ ⊢
    exact natEquiv_trans h₁ (natEquiv_trans (InfinityCat.natEquiv_of_over hC₁) (natEquiv_symm h₃))

end DerivedGeometry
