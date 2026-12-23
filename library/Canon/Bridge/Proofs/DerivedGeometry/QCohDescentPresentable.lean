import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.Pushforward
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Bridge.Proofs.DerivedGeometry.ModuleTensorColimits
import Canon.Bridge.Proofs.InfinityCat.PrLimits.SectionsPresentable
import Canon.Lemmas.DerivedGeometry.DG.ModuleSections
import Canon.Lemmas.InfinityCat.MarkedDescent.Restriction
import Canon.Lemmas.InfinityCat.TransportCalculus

/-!
# Presentable categories of sheaves on prestacks with small atlases

When the sheaves on a prestack are the coCartesian sections over a small diagram of its dg points,
they are the limit of the presentable categories of modules along cocontinuous base changes, so
they are presentable and presentably symmetric monoidal, although the dg points form a large
simplicial set.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3.1.

## Main results

* `DerivedGeometry.Prestack.exists_isPresentable_qcoh_of_descends`
* `DerivedGeometry.Prestack.isPresentablySymmetricMonoidal_qcoh_of_descends`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  Limits

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {Z : Prestack k}
  {C : SSet.{u + 1}} [Quasicategory C] (hC : ∀ d, Small.{u} (C.obj d))
  (s : C ⟶ (dgPoints Z : SSet.{u + 1}))
  (hs : MarkedPair.Descends (moduleOneProj k) (dgPoints.algebra Z) s)

include hC hs

/-- **Sheaves that descend to a small diagram of points form a presentable infinity-category.** -/
theorem exists_isPresentable_qcoh_of_descends :
    ∃ h : Quasicategory (QCoh Z : SSet.{u + 1}),
      @IsPresentable.{u} (QCoh Z : SSet.{u + 1}) h := by
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have hq : IsCoCartesianFibration (moduleOneProj k) := hM.of_isPullback isPullback_moduleOneProj
  let v : C ⟶ DGAlgebra k := s ≫ dgPoints.algebra Z
  have sq := IsPullback.of_hasPullback (moduleOneProj k) v
  have hp : IsCoCartesianFibration (pullback.snd (moduleOneProj k) v) := hq.of_isPullback sq
  have := hp.1
  have := hq.1
  have hfib : ∀ c, ∃ _ : Quasicategory
      (InfinityCat.fibre (pullback.snd (moduleOneProj k) v) c : SSet.{u + 1}),
      InfinityCat.IsPresentable.{u}
        (InfinityCat.fibre (pullback.snd (moduleOneProj k) v) c : SSet.{u + 1}) := fun c => by
    obtain ⟨_, hc⟩ := isPresentable_moduleOne exists_isPresentable_moduleCategory (v.app _ c)
    have := quasicategory_of_iso (fibreIsoOfIsPullback sq c).symm
    exact ⟨this,
      (isEquivalence_of_isIso_map (fibreIsoOfIsPullback sq c).hom).isPresentable_iff.2 hc⟩
  have hF : ∀ (a b : C _⦋0⦌) (f : Edge a b)
      (T : (InfinityCat.fibre (pullback.snd (moduleOneProj k) v) a : SSet.{u + 1}) ⟶
        InfinityCat.fibre (pullback.snd (moduleOneProj k) v) b),
      IsAssociatedFunctor (pullback.snd (moduleOneProj k) v) f T →
        SSet.PreservesSmallColimits.{u} T := fun a b f T hT => by
    obtain ⟨F, hF, hFc, -⟩ :=
      exists_isAssociatedFunctor_moduleOne_field exists_isPresentable_moduleCategory (f.map v)
    obtain ⟨_, hb⟩ := hfib b
    obtain ⟨_, ha⟩ := hfib a
    have := quasicategory_moduleOne exists_isPresentable_moduleCategory (v.app _ a)
    have := quasicategory_moduleOne exists_isPresentable_moduleCategory (v.app _ b)
    have hFp : SSet.PreservesSmallColimits.{u} F :=
      (preservesSmallColimits_iff F).2 fun L hL => hFc L hL
    exact preservesSmallColimits_of_areNaturallyEquivalent
      (fun L hL => hb.hasColimitsOfShape hL)
      (PresentableObj.preservesSmallColimits_comp
        (isEquivalence_of_isIso_map (fibreIsoOfIsPullback sq a).hom).preservesSmallColimits
        (PresentableObj.preservesSmallColimits_comp hFp
          (isEquivalence_of_isIso_map (fibreIsoOfIsPullback sq b).inv).preservesSmallColimits))
      (IsAssociatedFunctor.areNaturallyEquivalent hp rfl (hF.of_isPullback sq f) hT)
  obtain ⟨_, hsec⟩ := isPresentable_coCartesianSections_of_small hC hp hfib hF
  obtain ⟨ψ, hψ, -⟩ := exists_isIso_coCartesianSections_of_isPullback sq hq
    (fst C (Δ[0] : SSet.{u + 1}))
  have := isIso_fibre_ι_point (coCartesianSectionsProj (moduleOneProj k)
    (fst C (Δ[0] : SSet.{u + 1}) ≫ v)) (stdSimplex.obj₀Equiv.symm 0)
  have := isIso_fibre_ι_point (coCartesianSectionsProj (moduleOneProj k)
    (fst _ (Δ[0] : SSet.{u + 1}) ≫ dgPoints.algebra Z)) (stdSimplex.obj₀Equiv.symm 0)
  obtain ⟨Ψ, -⟩ := exists_qcohIso hM Z
  have : Quasicategory (Δ[0] : SSet.{u + 1}) := HomInitial.quasicategory_point.{u + 1}
  have := quasicategory_coCartesianSections_of_innerFibration (moduleOneProj k)
    (fst C (Δ[0] : SSet.{u + 1}) ≫ v)
  obtain ⟨hK, hC', -⟩ := id hs
  have := quasicategory_coCartesianSections_of_innerFibration (moduleOneProj k)
    (fst _ (Δ[0] : SSet.{u + 1}) ≫ dgPoints.algebra Z)
  have := quasicategory_of_iso Ψ
  refine ⟨this, ?_⟩
  rw [← (isEquivalence_of_isIso_map Ψ.hom).isPresentable_iff,
    ← (isEquivalence_of_isIso_map (MarkedPair.sectionsAt (moduleOneProj k)
      (fst _ (Δ[0] : SSet.{u + 1}) ≫ dgPoints.algebra Z)
      (stdSimplex.obj₀Equiv.symm 0)).ι).isPresentable_iff,
    hs.isPresentable_iff,
    (isEquivalence_of_isIso_map (MarkedPair.sectionsAt (moduleOneProj k)
      (fst C (Δ[0] : SSet.{u + 1}) ≫ v) (stdSimplex.obj₀Equiv.symm 0)).ι).isPresentable_iff,
    ← (isEquivalence_of_isIso_map ψ).isPresentable_iff]
  exact hsec

/-- **Sheaves that descend to a small diagram of points are presentably symmetric monoidal.** -/
theorem isPresentablySymmetricMonoidal_qcoh_of_descends [Quasicategory (DGAlgebra k)]
    (hq : IsCoCartesianFamily (moduleFamilyProj k)) :
    (qcohMonoidal hq Z).IsPresentablySymmetricMonoidal.{u} := by
  obtain ⟨hQ, hpres⟩ := exists_isPresentable_qcoh_of_descends hC s hs
  have : Quasicategory (underlying (qcohMonoidal hq Z).proj : SSet.{u + 1}) := hQ
  obtain ⟨-, hcol, hdet⟩ := qcoh_stable_cocomplete hq.1 exists_isPresentable_moduleCategory
    (fun R => isStableCategory_moduleCategory R) exists_adjunction_baseChange Z
  exact (qcohMonoidal hq Z).isPresentablySymmetricMonoidal_of_compatible hpres fun K hK =>
    isCompatibleWithColimitsOfShape_qcohProj hq Z K
      (fun R => isCompatibleWithColimitsOfShape_modProj R K hK)
      (fun R => isSymmetricMonoidal_modProj R) (hasColimitsOfShape_of_isCocomplete hcol hK)
      fun d x hx => hdet K hK d x hx

end DerivedGeometry.Prestack
