import Canon.Bridge.Proofs.DerivedGeometry.ModuleCompact
import Canon.Bridge.Proofs.DerivedGeometry.ModulePresentable
import Canon.Bridge.Proofs.InfinityCat.SymMonExtension
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.HomotopyEquivalence
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Proofs.ComparisonClauses
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Proofs.DerivedColimits
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Proofs.ShortExactHomotopy
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Proofs.SymmetricMonoidal
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Tensor.Proofs.EveryLocalisation
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Tensor.Proofs.Extension
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.VectorSpaces.Proofs.Equivalence
import Canon.Lemmas.DerivedGeometry.DGModule.ShiftDetection
import Canon.Lemmas.InfinityCat.EquivalenceOfHomotopyCategory
import Canon.Lemmas.InfinityCat.Monadicity.InvertibleArrows
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousEquivalence
import Canon.Lemmas.InfinityCat.Segal.UnderlyingCriterion
import Canon.Lemmas.SatakeTheory.RankOne.NerveFunctors

/-!
# The derived category of representations is the sections over the trivial torsors

The sections of complexes extend to a symmetric monoidal functor out of the derived category of
representations.  Its value at the origin is the underlying complex moved to the resolution of the
field, so it preserves colimits of boundaries, and it is an equivalence as soon as the value at the
origin has the adjunction property of the cofree objects.

## Main results

* `DerivedGeometry.ComoduleTuple.exists_extension_toSections`: the extension and its value;
* `DerivedGeometry.ComoduleTuple.exists_equivalence_toSections`: the extension is an equivalence.
-/

universe w u

open CategoryTheory Simplicial Opposite SSet InfinityCat InfinityFoundations
open CobordismGeneral.Localisation (natEquiv_symm natEquiv_trans natEquiv_comp_left
  natEquiv_comp_right natEquiv_of_areNaturallyEquivalent)

noncomputable section

namespace InfinityCat

/-- Natural equivalence does not affect the colimits preserved. -/
theorem preservesColimitsOfShape_of_areNaturallyEquivalent {K X Y : SSet.{u}} [Quasicategory Y]
    {F G : X ⟶ Y} (h : AreNaturallyEquivalent F G) (hF : PreservesColimitsOfShape K F) :
    PreservesColimitsOfShape K G := fun c x hc =>
  (IsColimitCocone.comp_iff_of_areNaturallyEquivalent h hc.1).1 (hF c x hc)

end InfinityCat

namespace DerivedGeometry.ComoduleTuple

open TrivialTorsors

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {L : SSet.{u + 1}} {p : L ⟶ NFin.{u + 1}} {l : nerve (ComoduleTuple k H) ⟶ L}

/-- The modules over every semifree algebra are presentable. -/
theorem isPresentable_moduleCategory_all (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    ∃ h : Quasicategory (moduleCategory R), @IsPresentable.{u} (moduleCategory R) h :=
  isPresentable_moduleCategory_of_detecting R Cardinal.isRegular_aleph0 _
    (Set.forall_mem_range.2 (isCardinalCompact_shift_unit R)) (detectsInvertible_unitShifts R)

omit [CharZero k] in
/-- Underlying complexes by models agree with forgetting the coactions. -/
theorem natEquiv_models_forget {L₀ : SSet.{u + 1}} [Quasicategory L₀]
    {l₀ : nerve (ComoduleTuple k k) ⟶ L₀}
    (hloc : IsLocalizationAt (nerveEdges (comoduleTupleQuasiIsos k k)) l₀) :
    SSet.NatEquiv (nerveMap (models k H) ≫ nerveMap (SemifreeOperators.toComoduleTuple k) ≫ l₀)
      (nerveMap (restrict (Bialgebra.counitBialgHom k H)) ≫ l₀) := by
  have c := SatakeTheory.RankOne.natEquiv_nerveMap_comp_of_unit (loc := l₀) hloc.1
    (restrict (Bialgebra.counitBialgHom k H)) (modelCounit k) fun X => isQuasiIso_modelCounit_app X
  have i := natEquiv_comp_right (natEquiv_of_areNaturallyEquivalent
    (CoherentNerve.areNaturallyEquivalent_nerveMap
      (restrictModelsIso (Bialgebra.counitBialgHom k H))))
    (nerveMap (SemifreeOperators.toComoduleTuple k) ≫ l₀)
  exact natEquiv_symm (natEquiv_trans c i)

/-- **The sections of complexes extend to the derived category of representations**, and the value
at the origin of the extension is the underlying complex moved to the resolution of the field,
a map that preserves all colimits of the derived category. -/
theorem exists_extension_toSections (hp : IsSymmetricMonoidal p)
    (hl : IsSymMonFunctor (proj k H) p l) (hd : IsDerivedRepresentationCategory k H p l) :
    ∃ (Ĝ : L ⟶ (TrivialTorsors.sections k H : SSet.{u + 1})) (K : L ⟶ (Vect k : SSet.{u + 1}))
      (B : (Vect k : SSet.{u + 1}) ⟶ DerivedGeometry.Mod (algebraVertex (resolvedGround k)))
      (hG : IsSymMonFunctor p (sectionsProj k H) Ĝ),
      AreNaturallyEquivalentOver (sectionsProj k H) (l ≫ Ĝ) (toSections k H) ∧
      IsSymMonFunctor p (vectProj k) K ∧
      AreNaturallyEquivalentOver (vectProj k) (l ≫ K)
        (nerveMap (models k H) ≫ constantForms (groundSemifree k)) ∧
      IsSymMonFunctor (vectProj k) (modProj (algebraVertex (resolvedGround k))) B ∧
      InfinityCat.IsEquivalence B ∧
      AreNaturallyEquivalentOver (modProj (algebraVertex (resolvedGround k)))
        (Ĝ ≫ sectionsValue k H) (K ≫ B) ∧
      ∀ S : SSet.{u + 1}, InfinityCat.PreservesColimitsOfShape S
        (InfinityCat.fibreMap Ĝ hG.1 (NFin.pt 1) ≫ sectionsValueUnderlying k H) := by
  have hloc := isLocalizationAt_quasiIsos hp hl hd
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have hL := hp.isCoCartesianFibration
  have := hL.1
  have := quasicategory_of_innerFibration p
  have hS := (isSymmetricMonoidal_sectionsProj k H).isCoCartesianFibration
  have := hS.1
  have := quasicategory_of_innerFibration (sectionsProj k H)
  have hVm : IsSymmetricMonoidal (vectProj k) := isSymmetricMonoidal_modProj (groundSemifree k)
  have hV := hVm.isCoCartesianFibration
  have := hV.1
  have := quasicategory_of_innerFibration (vectProj k)
  have hR := (isSymmetricMonoidal_modProj (resolvedGround k)).isCoCartesianFibration
  have := hR.1
  have := quasicategory_of_innerFibration (modProj (algebraVertex (resolvedGround k)))
  obtain ⟨Ĝ, hG, hlG⟩ := ComoduleTuple.exists_symMonFunctor_extension hp hl hloc
    (isSymmetricMonoidal_sectionsProj k H) (isSymMonFunctor_toSections k H)
    fun e he => invertsEdges_toSections k H _ he
  obtain ⟨K, hK, hlK⟩ :=
    ComoduleTuple.exists_symMonFunctor_extension hp hl hloc hVm
    (isSymMonFunctor_models k H) fun e he => invertsEdges_models k H _ he
  obtain ⟨B, -, hB, hBe, hC⟩ := exists_originComparison k H
  have hGv : AreNaturallyEquivalentOver (modProj (algebraVertex (resolvedGround k)))
      (Ĝ ≫ sectionsValue k H) (K ≫ B) := by
    refine InfinityCat.areNaturallyEquivalentOver_of_comp_localization (C := FinPtd.{u + 1}) hloc
      (p := p) hR ((Category.assoc _ _ _).trans
        ((congrArg (Ĝ ≫ ·) (sectionsValue_proj k H)).trans hG.1))
      ((Category.assoc _ _ _).trans ((congrArg (K ≫ ·) hB.1).trans hK.1)) ?_
    have h₁ := CatTransfer.areNaturallyEquivalentOver_comp_right (sectionsValue k H)
      (sectionsValue_proj k H) hlG
    have h₂ := CatTransfer.areNaturallyEquivalentOver_comp_right B hB.1 hlK
    simp only [Category.assoc] at h₁ h₂
    exact CatTransfer.areNaturallyEquivalentOver_trans hR
      (CatTransfer.areNaturallyEquivalentOver_trans hR h₁ hC)
      (CatTransfer.areNaturallyEquivalentOver_symm hR h₂)
  refine ⟨Ĝ, K, B, hG, hlG, hK, hlK, hB, hBe, hGv, fun S => ?_⟩
  -- through the derived category of vector spaces
  obtain ⟨L₀, p₀, l₀, hqL₀, hp₀, hl₀, hd₀, -⟩ := exists_isDerivedRepresentationCategory k k
  have hloc₀ := isLocalizationAt_quasiIsos hp₀ hl₀ hd₀
  obtain ⟨J, hJ, hJe, hlJ⟩ := exists_vectEquivalence_of_isLocalizationAt hp₀ hl₀.1 hloc₀
  have hL₀ := hp₀.isCoCartesianFibration
  have := hL₀.1
  obtain ⟨-, -, g, hg, -, hJg, hgJ⟩ := CatTransfer.exists_inverse_preserving hV hL₀
    (hJe.isEquivalenceOver hV hL₀ hJ.1)
  have hKJ : (K ≫ J) ≫ p₀ = p := by rw [Category.assoc, hJ.1, hK.1]
  have hΦ : AreNaturallyEquivalentOver p₀ (l ≫ K ≫ J)
      (nerveMap (restrict (Bialgebra.counitBialgHom k H)) ≫ l₀) := by
    refine areNaturallyEquivalentOver_of_natEquiv (isCoCartesianFibration_proj k H) hL₀
      (by rw [Category.assoc, hKJ, hl.1]) (by
        rw [Category.assoc, hl₀.1]
        have h : restrict (Bialgebra.counitBialgHom k H) ⋙ toFinPtd k k = toFinPtd k H := rfl
        exact SatakeTheory.RankOne.nerveMap_comp_eq_of_app fun _ x => congrArg (x ⋙ ·) h) ?_
    have a := natEquiv_comp_right (natEquiv_of_over hlK) J
    have b := natEquiv_comp_left (nerveMap (models k H)) (natEquiv_of_over hlJ)
    simp only [Category.assoc] at a b
    exact natEquiv_trans a (natEquiv_trans b (natEquiv_models_forget hloc₀))
  have hΦ' := hd.preservesColimitsOfShape_fibreMap hd₀ hl.1 hKJ hΦ S
  have hgB : (g ≫ B) ≫ modProj (algebraVertex (resolvedGround k)) = p₀ := by
    rw [Category.assoc, hB.1, hg]
  have hge : InfinityCat.IsEquivalence g :=
    ⟨inferInstance, inferInstance, J, hgJ.areNaturallyEquivalent.symm,
      hJg.areNaturallyEquivalent.symm⟩
  have heq : InfinityCat.IsEquivalence (InfinityCat.fibreMap (g ≫ B) hgB (NFin.pt 1)) :=
    ((hge.comp hBe).isEquivalenceOver hL₀ hR hgB).isEquivalence_fibreMap _
  have hqR : Quasicategory (underlying (modProj (algebraVertex (resolvedGround k))) :
      SSet.{u + 1}) := quasicategory_fibre _ _
  have hqL₀' : Quasicategory (underlying p₀ : SSet.{u + 1}) := quasicategory_fibre _ _
  have hpre : InfinityCat.PreservesColimitsOfShape S
      (InfinityCat.fibreMap (K ≫ J) hKJ (NFin.pt 1) ≫
        InfinityCat.fibreMap (g ≫ B) hgB (NFin.pt 1)) := fun c x hc =>
    preservesColimitsOfShape_of_isEquivalence heq S _ _ (hΦ' c x hc)
  refine InfinityCat.preservesColimitsOfShape_of_areNaturallyEquivalent ?_ hpre
  have hcomp : AreNaturallyEquivalentOver (modProj (algebraVertex (resolvedGround k)))
      ((K ≫ J) ≫ g ≫ B) (Ĝ ≫ sectionsValue k H) := by
    refine CatTransfer.areNaturallyEquivalentOver_trans hR ?_
      (CatTransfer.areNaturallyEquivalentOver_symm hR hGv)
    have h := CatTransfer.areNaturallyEquivalentOver_comp_right B hB.1
      (CatTransfer.areNaturallyEquivalentOver_comp_left K hJg)
    simp only [Category.assoc, Category.comp_id] at h ⊢
    exact CatTransfer.areNaturallyEquivalentOver_symm hR h
  have h := hcomp.fibreMap (p := p) (hF := by rw [Category.assoc, hgB, hKJ])
    (hG := by rw [Category.assoc, sectionsValue_proj, hG.1]) (NFin.pt 1)
  convert h using 1 <;>
    simp [← cancel_mono (underlying (modProj (algebraVertex (resolvedGround k)))).ι,
      sectionsValueUnderlying, InfinityCat.fibreMap]

variable [Algebra.FiniteType k H]
  [HasDerivedCategory.{w} (Comod.{u, u, u} k H)] [HasDerivedCategory.{w} (ModuleCat.{u} k)]

/-- **The derived category of representations is equivalent to the sections over the trivial
torsors**, if the value at the origin has the adjunction property of the cofree objects. -/
theorem exists_equivalence_toSections (hp : IsSymmetricMonoidal p)
    (hl : IsSymMonFunctor (proj k H) p l) (hd : IsDerivedRepresentationCategory k H p l)
    {U : hoFunctor.obj (underlying (sectionsProj k H) : SSet.{u + 1}) ⥤
      DerivedCategory (ModuleCat.{u} k)}
    (hcons : ∀ {X Y} (f : X ⟶ Y), IsIso (U.map f) → IsIso f)
    (hU : ∀ (Φ : DerivedCategory (Comod.{u, u, u} k H) ⥤
        hoFunctor.obj (underlying (sectionsProj k H) : SSet.{u + 1})),
      Nonempty (toCochainFunctor k H ⋙ DerivedCategory.Q ⋙ Φ ≅ toSectionsHo k H) →
      ∃ α : Φ ⋙ U ≅ Comod.forgetDerived k H, ∀ X W, Function.Bijective
        (Comod.valueAtCofree Φ α : (X ⟶ Φ.obj ((Comod.cofreeDerived k H).obj W)) → _)) :
    ∃ (Ĝ : L ⟶ (sections k H : SSet.{u + 1})) (K : L ⟶ (Vect k : SSet.{u + 1}))
      (B : (Vect k : SSet.{u + 1}) ⟶ Mod (algebraVertex (resolvedGround k))),
      IsSymMonFunctor p (sectionsProj k H) Ĝ ∧ InfinityCat.IsEquivalence Ĝ ∧
      AreNaturallyEquivalentOver (sectionsProj k H) (l ≫ Ĝ) (toSections k H) ∧
      IsSymMonFunctor p (vectProj k) K ∧
      AreNaturallyEquivalentOver (vectProj k) (l ≫ K)
        (nerveMap (models k H) ≫ constantForms (groundSemifree k)) ∧
      IsSymMonFunctor (vectProj k) (modProj (algebraVertex (resolvedGround k))) B ∧
      InfinityCat.IsEquivalence B ∧
      AreNaturallyEquivalentOver (modProj (algebraVertex (resolvedGround k)))
        (Ĝ ≫ sectionsValue k H) (K ≫ B) := by
  obtain ⟨Ĝ, K, B, hG, hlG, hK, hlK, hB, hBe, hGv, hpc⟩ := exists_extension_toSections hp hl hd
  refine ⟨Ĝ, K, B, hG, ?_, hlG, hK, hlK, hB, hBe, hGv⟩
  have := hp.isCoCartesianFibration.1
  have := (isSymmetricMonoidal_sectionsProj k H).isCoCartesianFibration.1
  have hqL : Quasicategory (underlying p : SSet.{u + 1}) := quasicategory_fibre _ _
  have hqS : Quasicategory (underlying (sectionsProj k H) : SSet.{u + 1}) := quasicategory_fibre _ _
  let Ĝ₁ : (underlying p : SSet.{u + 1}) ⟶ (underlying (sectionsProj k H) : SSet.{u + 1}) :=
    InfinityCat.fibreMap Ĝ hG.1 (NFin.pt 1)
  refine hG.isEquivalence_of_underlying hp (isSymmetricMonoidal_sectionsProj k H) ?_
  obtain ⟨l₁, h₁, -⟩ := id hd
  have hg : AreNaturallyEquivalent (((underlyingIso k H).hom ≫ l₁) ≫ Ĝ₁)
      (toSectionsUnderlying k H) := by
    have h := (hlG.fibreMap (p := proj k H) (hF := by rw [Category.assoc, hG.1, hl.1])
      (hG := toSections_proj k H) (NFin.pt 1)).comp_left (underlyingIso k H).hom
    convert h using 1
    · rw [← cancel_mono (underlying (sectionsProj k H)).ι]
      simp only [Ĝ₁, InfinityCat.fibreMap, Category.assoc, Subcomplex.lift_ι, reassoc_of% h₁]
    · rfl
  have hho := isEquivalence_mapHomotopyCategory hd l₁ h₁ Ĝ₁ hg
    (isStableCategory_sections k H isPresentable_moduleCategory_all) hcons hU
    fun Φ hΦ _ _ φ => exactness_of_iso isPresentable_moduleCategory_all hΦ.some φ
  let LA : SSet.QCat.{u + 1} := ⟨_, hqL⟩
  let LB : SSet.QCat.{u + 1} := ⟨_, hqS⟩
  exact InfinityCat.isEquivalence_of_homotopyCategory
    (C := LA) (D := LB) (ObjectProperty.homMk Ĝ₁) hd.hasColimitsOfShape_boundary
    (fun n => preservesColimitsOfShape_of_comp_sectionsValueUnderlying
      isPresentable_moduleCategory_all (fun _ => inferInstance) (hpc _))
    hho

end DerivedGeometry.ComoduleTuple

end
