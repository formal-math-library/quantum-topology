import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.SectionsUniversal
import Canon.Lemmas.DerivedGeometry.QCohModel
import Canon.Lemmas.InfinityCat.CoCartesianSectionsComparison

/-!
# Quasi-coherent sheaves on stackifications, naturally

Let `qM` be a family over animated algebras and pointed finite sets modelling the family of
modules, with descent along the descent cones.  Symmetric monoidal functors into the coCartesian
sections of `qM` over simplicial sets `T i` over animated algebras become symmetric monoidal
functors into quasi-coherent sheaves on their stackifications, naturally in all maps under them,
and equivalences give equivalences: both are compared by restrictions, which commute strictly
with pullback, and by composition of sections with the model.

## Main results

* `DerivedGeometry.exists_isEquivalenceOver_qcohSections`: sheaves are sections of the model.
* `DerivedGeometry.exists_qcoh_of_sections`: the functors, with naturality.
-/

universe u v

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {XM : SSet.{u + 1}}
  {qM : XM ⟶ (animatedAlgebras k : SSet.{u + 1}) ⊗ NFin.{u + 1}} {j : moduleFamily k ⟶ XM}

/-- The model family over the dg points of a prestack. -/
abbrev dgPointsBase (Y : Prestack k) :
    (Prestack.dgPoints Y : SSet.{u + 1}) ⊗ NFin.{u + 1} ⟶
      (animatedAlgebras k : SSet.{u + 1}) ⊗ NFin.{u + 1} :=
  Prestack.dgPoints.algebra Y ▷ NFin.{u + 1} ≫ toAnimated k ▷ NFin.{u + 1}

omit [Algebra ℚ k] in
/-- The dg points of a prestack lie over its points. -/
theorem dgPointsToPoints_base (Y : Prestack k) :
    ((Prestack.dgPoints Y).ι ≫ fst _ _) ▷ NFin.{u + 1} ≫ Y.proj ▷ NFin.{u + 1} =
      dgPointsBase Y := by
  rw [← comp_whiskerRight, (Prestack.isPullback_dgPoints Y).w, comp_whiskerRight]

/-- Quasi-coherent sheaves are the sections of the model over the dg points, by composition. -/
theorem exists_isEquivalenceOver_qcohSections (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hM : IsCoCartesianFibration (moduleFamilyProj k)) (hq : IsCoCartesianFibration qM)
    (hj : InfinityCat.IsEquivalence j)
    (hw : j ≫ qM = moduleFamilyProj k ≫ toAnimated k ▷ NFin.{u + 1}) (Y : Prestack k) :
    ∃ J : (Prestack.QCohTensor Y : SSet.{u + 1}) ⟶
        (coCartesianSections qM (dgPointsBase Y) : SSet.{u + 1}),
      J ≫ (coCartesianSections qM (dgPointsBase Y)).ι =
        (Prestack.QCohTensor Y).ι ≫ (ihom _).map j ▷ NFin.{u + 1} ∧
      IsEquivalenceOver (Prestack.qcohProj Y) (coCartesianSectionsProj qM (dgPointsBase Y)) J := by
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  obtain ⟨-, hA, -⟩ := id (hT.whiskerRight NFin.{u + 1})
  obtain ⟨J, hJ, hJι⟩ := exists_isEquivalence_coCartesianSections_postcomp hM hq
    (hT.whiskerRight NFin.{u + 1}) hj hw (Prestack.dgPoints.algebra Y ▷ NFin.{u + 1})
  have := (hT.whiskerRight NFin.{u + 1}).1
  exact ⟨J, hJι, hJ.isEquivalenceOver hM.isCoCartesianFibration_familiesProj
    hq.isCoCartesianFibration_familiesProj (by
      rw [coCartesianSectionsProj, reassoc_of% hJι, whiskerRight_snd])⟩

/-- **Functors into sections over simplicial sets over animated algebras give functors into sheaves
on their stackifications, naturally.** -/
theorem exists_qcoh_of_sections (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hM : IsCoCartesianFibration (moduleFamilyProj k)) (hq : IsCoCartesianFibration qM)
    (hj : InfinityCat.IsEquivalence j)
    (hw : j ≫ qM = moduleFamilyProj k ≫ toAnimated k ▷ NFin.{u + 1})
    (hdesc : ∀ c : DescentCone k, InfinityCat.IsEquivalence
      (coCartesianSectionsRestrict qM (c.cone.hom ▷ NFin.{u + 1}) c.inclusion.left))
    {I : Type v} (C : I → SSet.{u + 1}) (r : ∀ i, C i ⟶ NFin.{u + 1})
    (T : I → Over (animatedAlgebras k)) (Y : I → Prestack k) (η : ∀ i, T i ⟶ (Y i).obj)
    (hη : ∀ i, IsUniversalMapTo IsDerivedStack (η i))
    (A : ∀ i, C i ⟶ (coCartesianSections qM ((T i).hom ▷ NFin.{u + 1}) : SSet.{u + 1}))
    (hA : ∀ i, IsSymMonFunctor (r i) (coCartesianSectionsProj qM ((T i).hom ▷ NFin.{u + 1}))
      (A i)) :
    ∃ Φ : ∀ i, C i ⟶ (Prestack.QCohTensor (Y i) : SSet.{u + 1}),
      (∀ i, IsSymMonFunctor (r i) (Prestack.qcohProj (Y i)) (Φ i)) ∧
      (∀ i, InfinityCat.IsEquivalence (A i) → InfinityCat.IsEquivalence (Φ i)) ∧
      ∀ i i' (ρ : C i ⟶ C i') (t : T i' ⟶ T i) (f : Y i' ⟶ Y i),
        t ≫ η i = η i' ≫ f.hom →
        AreNaturallyEquivalentOver (coCartesianSectionsProj qM ((T i').hom ▷ NFin.{u + 1}))
          (ρ ≫ A i') (A i ≫ coCartesianSectionsRestrictTo qM t.left
            (by rw [← comp_whiskerRight, Over.w t])) →
        AreNaturallyEquivalentOver (Prestack.qcohProj (Y i')) (ρ ≫ Φ i')
          (Φ i ≫ Prestack.pullback f) := by
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  obtain ⟨-, hB, -⟩ := id (hT.whiskerRight NFin.{u + 1})
  have := (hT.whiskerRight NFin.{u + 1}).1
  let R : ∀ i, (coCartesianSections qM ((Y i).proj ▷ NFin.{u + 1}) : SSet.{u + 1}) ⟶
      coCartesianSections qM ((T i).hom ▷ NFin.{u + 1}) := fun i =>
    coCartesianSectionsRestrictTo qM (η i).left (by rw [← comp_whiskerRight, Over.w (η i)])
  let S : ∀ i, (coCartesianSections qM ((Y i).proj ▷ NFin.{u + 1}) : SSet.{u + 1}) ⟶
      coCartesianSections qM (dgPointsBase (Y i)) := fun i =>
    coCartesianSectionsRestrictTo qM _ (dgPointsToPoints_base (Y i))
  choose J hJι hJ using exists_isEquivalenceOver_qcohSections hT hM hq hj hw
  have hR : ∀ i, IsEquivalenceOver (coCartesianSectionsProj qM ((Y i).proj ▷ NFin.{u + 1}))
      (coCartesianSectionsProj qM ((T i).hom ▷ NFin.{u + 1})) (R i) := fun i => by
    refine isEquivalenceOver_coCartesianSectionsRestrictTo hq _ _ ?_
    have h := isEquivalence_coCartesianSectionsRestrict_of_descent hq (𝟙 _)
      (fun c => by rw [Category.comp_id]; exact hdesc c) (hη i)
    rw [Category.comp_id] at h
    exact h
  have hS : ∀ i, IsEquivalenceOver (coCartesianSectionsProj qM ((Y i).proj ▷ NFin.{u + 1}))
      (coCartesianSectionsProj qM (dgPointsBase (Y i))) (S i) := fun i => by
    refine isEquivalenceOver_coCartesianSectionsRestrictTo hq _ _ ?_
    have := hq.1
    have := quasicategory_coCartesianSections_of_innerFibration qM ((Y i).proj ▷ NFin.{u + 1})
    have := quasicategory_coCartesianSections_of_innerFibration qM
      (((Prestack.dgPoints (Y i)).ι ≫ fst _ _) ▷ NFin.{u + 1} ≫ (Y i).proj ▷ NFin.{u + 1})
    exact (isEquivalenceOver_coCartesianSectionsRestrict_of_isEquivalence hq _
      (Prestack.isEquivalence_dgPoints_fst hT (Y i))).isEquivalence
  have hqΓ : ∀ {K : SSet.{u + 1}} (g : K ⊗ NFin.{u + 1} ⟶ _),
      IsCoCartesianFibration (coCartesianSectionsProj qM g) := fun g =>
    hq.isCoCartesianFibration_familiesProj
  have hQ : ∀ Z : Prestack k, IsCoCartesianFibration (Prestack.qcohProj Z) := fun Z =>
    hM.isCoCartesianFibration_familiesProj
  choose G hGp hGc hG using fun i =>
    CatTransfer.exists_factor (hqΓ _) (hqΓ _) (hR i) (A i) (hA i).1 (hA i).2
  have hSc := fun i => (CatTransfer.exists_inverse_preserving (hqΓ _) (hqΓ _) (hS i)).2.1
  choose Φ hΦp hΦc hΦ using fun i =>
    CatTransfer.exists_factor (hQ (Y i)) (hqΓ _) (hJ (Y i)) (G i ≫ S i)
      (by rw [Category.assoc, (hS i).1, hGp i]) fun a ha => hSc i _ (hGc i a ha)
  refine ⟨Φ, fun i => ⟨hΦp i, hΦc i⟩, fun i hAi => ?_, fun i i' ρ t f hf hAi => ?_⟩
  · have := hq.1
    have := hM.1
    have := quasicategory_coCartesianSections_of_innerFibration qM ((Y i).proj ▷ NFin.{u + 1})
    have := quasicategory_coCartesianSections_of_innerFibration qM ((T i).hom ▷ NFin.{u + 1})
    have := quasicategory_coCartesianSections_of_innerFibration qM (dgPointsBase (Y i))
    have : Quasicategory (Prestack.QCohTensor (Y i) : SSet.{u + 1}) :=
      quasicategory_coCartesianSections_of_innerFibration _ _
    have hRi : InfinityCat.IsEquivalence (R i) := (hR i).isEquivalence
    have hSi : InfinityCat.IsEquivalence (S i) := (hS i).isEquivalence
    have hJi : InfinityCat.IsEquivalence (J (Y i)) := (hJ (Y i)).isEquivalence
    have hGi := IsEquivalence.of_comp_right hRi
      (hAi.of_areNaturallyEquivalent (hG i).areNaturallyEquivalent.symm)
    exact IsEquivalence.of_comp_right hJi
      ((hGi.comp hSi).of_areNaturallyEquivalent (hΦ i).areNaturallyEquivalent.symm)
  · let P : (coCartesianSections qM ((Y i).proj ▷ NFin.{u + 1}) : SSet.{u + 1}) ⟶
        coCartesianSections qM ((Y i').proj ▷ NFin.{u + 1}) :=
      coCartesianSectionsRestrictTo qM (Prestack.Hom.points f)
        (by rw [← comp_whiskerRight, Prestack.Hom.points_proj])
    let Pd : (coCartesianSections qM (dgPointsBase (Y i)) : SSet.{u + 1}) ⟶
        coCartesianSections qM (dgPointsBase (Y i')) :=
      coCartesianSectionsRestrictTo qM (Prestack.dgPointsMap f)
        (by rw [← comp_whiskerRight_assoc, Prestack.dgPointsMap_algebra])
    have hG' : AreNaturallyEquivalentOver _ (ρ ≫ G i') (G i ≫ P) :=
      CatTransfer.areNaturallyEquivalentOver_factor_square (hqΓ _) (hqΓ _) (hR i')
        (β := coCartesianSectionsRestrictTo qM t.left (by rw [← comp_whiskerRight, Over.w t]))
        (coCartesianSectionsRestrictTo_proj _ _)
        (coCartesianSectionsRestrictTo_square (congrArg (fun φ => φ.left) hf) _ _ _ _) hAi
        (hG i) (hG i')
    have hPdp := coCartesianSectionsRestrictTo_proj (q := qM) (g := dgPointsBase (Y i))
      (g₁ := dgPointsBase (Y i')) (Prestack.dgPointsMap f)
      (by rw [← comp_whiskerRight_assoc, Prestack.dgPointsMap_algebra])
    have hsq : S i ≫ Pd = P ≫ S i' :=
      coCartesianSectionsRestrictTo_square (by
        rw [Prestack.dgPointsMap, Subcomplex.lift_ι_assoc, Category.assoc, whiskerRight_fst,
          Category.assoc]) _ _ _ _
    have hJsq : J (Y i) ≫ Pd = Prestack.pullback f ≫ J (Y i') :=
      (coCartesianSectionsRestrictTo_postcomp (p := moduleFamilyProj k) (Prestack.dgPointsMap f)
        (by rw [← comp_whiskerRight_assoc, Prestack.dgPointsMap_algebra])
        (by rw [← comp_whiskerRight, Prestack.dgPointsMap_algebra]) (hJι (Y i))
        (hJι (Y i'))).symm
    refine CatTransfer.areNaturallyEquivalentOver_factor_square (hQ _) (hqΓ _) (hJ (Y i'))
      (β := Pd) hPdp hJsq ?_ (hΦ i) (hΦ i')
    rw [Category.assoc, hsq, ← Category.assoc ρ, ← Category.assoc (G i)]
    have := (hqΓ (dgPointsBase (Y i'))).1
    exact CatTransfer.areNaturallyEquivalentOver_comp_right (S i') (hS i').1 hG'

end DerivedGeometry
