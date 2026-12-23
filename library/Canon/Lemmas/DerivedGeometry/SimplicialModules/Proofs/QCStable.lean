import Canon.Lemmas.DerivedGeometry.SimplicialModules.Proofs.FibreStable
import Canon.Lemmas.DerivedGeometry.SimplicialModules.QCEvaluation
import Canon.Lemmas.InfinityCat.FamilyMemberTransport
import Canon.Lemmas.InfinityCat.Stable.StablePullbacks
import Canon.Lemmas.InfinityCat.StableSections.CoCartesianSections

/-!
# Quasi-coherent sheaves form a stable cocomplete infinity-category, over any commutative ring

Quasi-coherent sheaves on a prestack are the coCartesian sections of the modules over simplicial
algebras, which are stable with exact base change.  So they form a stable infinity-category with
small colimits, detected at the simplicial points (Lurie, *Higher topos theory*, 5.1.2.2).

## Main results

* `DerivedGeometry.Prestack.qc_stable_cocomplete`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- **Quasi-coherent sheaves form a stable infinity-category with small colimits, detected by the
evaluations at simplicial points.** -/
theorem qc_stable_cocomplete (hq : IsCoCartesianFamily (simplicialModuleFamilyProj k))
    (Y : Prestack k) :
    IsStableCategory (QC Y : SSet.{u + 1}) ∧
      HasSmallColimits.{u} (QC Y : SSet.{u + 1}) ∧
      ∀ (K : SSet.{u + 1}) (_ : ∀ n, Small.{u} (K.obj n))
        (d : K ⊗ Δ[1] ⟶ (QC Y : SSet.{u + 1}))
        (x : (QC Y : SSet.{u + 1}) _⦋0⦌), ι₁ ≫ d = const x →
          (InfinityCat.IsColimitCocone d x ↔
            ∀ y, InfinityCat.IsColimitCocone
              (d ≫ fibreMap (qcEvaluation Y y) (qcEvaluation_proj Y y) (NFin.pt 1))
              ((fibreMap (qcEvaluation Y y) (qcEvaluation_proj Y y) (NFin.pt 1)).app _ x)) := by
  let q := simplicialModuleFamilyProj k
  let M := simplicialPointsOf.algebra Y
  have hp : IsCoCartesianFibration (familyAt q (NFin.pt.{u + 1} 1)) :=
    hq.1.of_isPullback (isPullback_familyAt q _)
  have hsmall : ∀ n, Small.{u} ((Λ[2, 0] : SSet.{u + 1}).obj n) := fun n => by
    have : Finite ((Λ[2, 0] : SSet.{u + 1}).obj n) := Subtype.finite
    exact Countable.toSmall _
  have hcol := fun (K : SSet.{u + 1}) (hK : ∀ n, Small.{u} (K.obj n)) =>
    hasColimitsOfShape_fibre_familyAt_simplicialModuleFamilyProj k K hK
  have hF := fun (K : SSet.{u + 1})
      {A B : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋0⦌} (φ : Edge A B) =>
    exists_isAssociatedFunctor_preservesColimitsOfShape_simplicialModuleFamilyProj k K φ
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : (coCartesianSections (familyAt q (NFin.pt.{u + 1} 1))
      (fst _ (Δ[0] : SSet.{u + 1}) ≫ M) : SSet.{u + 1}) ≅ (QC Y : SSet.{u + 1}),
      ∀ y, Ψ.hom ≫ (QC Y).ι ≫ coCartesianSectionsEval q (M ▷ NFin.{u + 1}) y =
        coCartesianSectionsEval (familyAt q (NFin.pt.{u + 1} 1)) (fst _ _ ≫ M) y ≫
          (InfinityCat.fibre (q ≫ snd _ _) (NFin.pt.{u + 1} 1)).ι :=
    exists_iso_fibre_coCartesianSections hq.1 (NFin.pt.{u + 1} 1) M
  have hS : IsStableCategory (QC Y : SSet.{u + 1}) :=
    isStableCategory_of_iso Ψ (isStableCategory_coCartesianSections hp rfl
      (isStableCategory_fibre_familyAt_simplicialModuleFamilyProj k)
      (fun A => exists_isFinalCone_of_isStableCategory
        (isStableCategory_fibre_familyAt_simplicialModuleFamilyProj k A))
      (hcol _ hsmall)
      (fun φ => exists_isAssociatedFunctor_exact_simplicialModuleFamilyProj k _ φ))
  refine ⟨hS, fun K hK p => ?_, fun K hK d x hx => ?_⟩
  · have := hS.quasicategory
    obtain ⟨h, x, rfl, hh⟩ := HasColimitsOfShape.of_iso Ψ
      (hasColimitsOfShape_coCartesianSections (L := K) hp rfl (hcol K hK) (hF K)) p
    obtain ⟨c, hc, ha⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ h) h x rfl hh.1
    rw [← hc, ← ha] at hh
    exact ⟨c, hh.sset⟩
  · let e := fun y => fibreFibreIso (q ≫ fst _ _) (q ≫ snd _ _) (M.app _ y) (NFin.pt.{u + 1} 1)
    let E := fun y => fibreMap (qcEvaluation Y y) (qcEvaluation_proj Y y) (NFin.pt.{u + 1} 1)
    rw [← isColimitCocone_comp_iso_iff Ψ.inv d x,
      isColimitCocone_coCartesianSections_iff (L := K) hp rfl (hcol K hK) (hF K)
        (fun y => Ψ.hom ≫ E y ≫ (e y).inv) (fun y => ?_) (ι₁_comp_comp_eq_const Ψ.inv hx)]
    · refine forall_congr' fun y => ?_
      rw [← isColimitCocone_comp_iso_iff (e y).inv (d ≫ E y) _]
      refine iff_of_eq (congrArg₂ InfinityCat.IsColimitCocone
        (by rw [Category.assoc, Iso.inv_hom_id_assoc, Category.assoc]) ?_)
      exact congrArg (fun z => (e y).inv.app _ ((E y).app _ z))
        (ConcreteCategory.congr_hom (NatTrans.congr_app Ψ.inv_hom_id (op ⦋0⦌)) x)
    · rw [← cancel_mono (InfinityCat.fibre (q ≫ snd _ _) (NFin.pt.{u + 1} 1)).ι]
      refine Eq.trans ?_ (hΨ y)
      simp only [Category.assoc]
      rw [← fibreFibreIso_hom_ι, Iso.inv_hom_id_assoc]
      exact congrArg (Ψ.hom ≫ ·) (fibreMap_qcEvaluation_ι Y y)

end DerivedGeometry.Prestack
