import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.DerivedGeometry.FlatDescent.Proofs
import Canon.Lemmas.DerivedGeometry.FlatDescent.DescentCones
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.KFlatTupleLocalization
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.QCohComparison.LiftedRestriction
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.QCohComparison.Proofs.PointModules
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.SectionsRestrictionReflects

/-!
# Families of inverse images localise complexes at quasi-isomorphisms

A family of modules over the dg points of the stacks of schemes that extends the inverse images at
lifted points localises the tuples of K-flat complexes on each scheme at quasi-isomorphisms:
sections over the dg points are those over the lifted points, hence over the affine points, and
there the complexes give the derived category of the scheme.

## Main results

* `DerivedGeometry.isLocalization_of_extends_family`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  InfinityCat InfinityCat.RelativeLocalization SSet CobordismGeneral.Localisation

noncomputable section

namespace InfinityCat

variable {A B Q T X Y Z Γ Γ' Γ'' : SSet.{u}} {q : X ⟶ B}

/-- The family of a restriction to a given name is the restricted family. -/
theorem familyOf_comp_restrictTo {g : Q ⊗ Z ⟶ B} {g₁ : T ⊗ Z ⟶ B} (a : T ⟶ Q)
    (h : a ▷ Z ≫ g = g₁) (f : Y ⟶ (coCartesianSections q g : SSet.{u})) :
    familyOf (f ≫ coCartesianSectionsRestrictTo q a h) = a ▷ Y ≫ familyOf f := by
  subst h
  refine Eq.trans ?_ (uncurry_comp_coCartesianSectionsRestrict a f)
  rw [coCartesianSectionsRestrictTo]
  rfl

/-- Maps into two families that become equivalent in a third one along equivalences over the base
both restrict to localisations over a vertex if one does. -/
theorem isLocalizationAt_fibre_of_equivalences {p : Γ ⟶ Z} {p' : Γ' ⟶ Z} {r : Γ'' ⟶ Z}
    [Quasicategory A] [InnerFibration p] [InnerFibration p']
    [InnerFibration r] {Ra : Γ ⟶ Γ''}
    {Rb : Γ' ⟶ Γ''}
    (ha : IsEquivalenceOver p r Ra) (hb : IsEquivalenceOver p' r Rb) {s : Z _⦋0⦌} {f : A ⟶ Γ}
    {g : A ⟶ Γ'} (hf : f ≫ p = SSet.const s)
    (h : AreNaturallyEquivalentOver r (f ≫ Ra) (g ≫ Rb)) {S : A _⦋1⦌ → Prop}
    {l : A ⟶ (fibre p s : SSet.{u})} (hl : l ≫ (fibre p s).ι = f)
    {n : A ⟶ (fibre p' s : SSet.{u})} (hn : n ≫ (fibre p' s).ι = g)
    (hloc : IsLocalizationAt S n) :
    IsLocalizationAt S l := by
  let ea := InfinityCat.fibreMap Ra ha.1 s
  let eb := InfinityCat.fibreMap Rb hb.1 s
  have hea : IsEquivalence ea := ha.isEquivalence_fibreMap s
  have heb : IsEquivalence eb := hb.isEquivalence_fibreMap s
  have hab : AreNaturallyEquivalent (l ≫ ea) (n ≫ eb) := by
    obtain ⟨H, h₀, h₁, hHp, hH⟩ := h.exists_invertibleTransformation
    refine areNaturallyEquivalent_fibre (q := r) H ?_ ?_ ?_ hH
    · rw [h₀, Category.assoc, Straightening.fibreMap_ι, reassoc_of% hl]
    · rw [h₁, Category.assoc, Straightening.fibreMap_ι, reassoc_of% hn]
    · rw [hHp, Category.assoc, ha.1, hf, SSet.comp_const]
  obtain ⟨hQ, hQ', ea', ha₁, ha₂⟩ := id hea
  have : Quasicategory (fibre r s : SSet.{u}) := hQ'
  have : Quasicategory (fibre p s : SSet.{u}) := hQ
  have hla := isLocalizationAt_of_natEquiv inferInstance inferInstance
    (isLocalizationAt_comp_of_isEquivalence hloc heb)
    (natEquiv_of_areNaturallyEquivalent hab.symm)
  have hea' : IsEquivalence ea' := ⟨hQ', hQ, ea, ha₂.symm, ha₁.symm⟩
  refine isLocalizationAt_of_natEquiv inferInstance inferInstance
    (isLocalizationAt_comp_of_isEquivalence hla hea')
    (natEquiv_of_areNaturallyEquivalent ?_)
  simpa only [Category.assoc, Category.comp_id] using (ha₁.comp_left l).symm

end InfinityCat

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
  {hP : P ≤ qcsSchemes k} {c : CocartesianLifts (Scheme.KFlatTuple.proj (P := qcsSchemes k))}
  {D : DiscreteHomotopy k} {F : P.FullSubcategory ⥤ Prestack k}
  {η : P.ι ⋙ schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _}

namespace liftedPoints

variable (D F η)

/-- The affine point of a lifted point, in the nerve of the points. -/
def sourceAt (X : P.FullSubcategory) : (liftsAt D F η X : SSet.{u + 1}) ⟶
    nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements :=
  pointwiseLifts.source

/-- The resolved algebras of the affine points are those of the lifted points. -/
theorem sourceAt_algebra (X : P.FullSubcategory) :
    sourceAt D F η X ▷ NFin.{u + 1} ≫
        (nerveMap (elementAlgebras X) ≫ resolvedPoints k) ▷ NFin.{u + 1} =
      algebra D F η X ▷ NFin.{u + 1} :=
  (comp_whiskerRight _ _ _).symm

/-- Sections over the affine points are those over the lifted points. -/
theorem isEquivalence_restrictTo_sourceAt (X : P.FullSubcategory) :
    InfinityCat.IsEquivalence (coCartesianSectionsRestrictTo (moduleFamilyProj k)
      (sourceAt D F η X) (sourceAt_algebra D F η X)) := by
  have hM : IsCoCartesianFibration (moduleFamilyProj k) := isCoCartesianFibration_moduleFamilyProj k
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) := quasicategory_tensor_NFin _
  have := hM.1
  have hb : trivialFibrations (sourceAt D F η X) := trivialFibrations_source D F η X
  have : Quasicategory (liftsAt D F η X : SSet.{u + 1}) := quasicategory_of_trivialFibrations hb
  have hθ : InfinityCat.IsEquivalence (sourceAt D F η X) := isEquivalence_of_trivialFibration _
    fun n => hb _ (MorphismProperty.monomorphisms.infer_property
      (∂Δ[n] : (Δ[n] : SSet.{u + 1}).Subcomplex).ι)
  have := isEquivalence_coCartesianSectionsRestrict_of_isLocalAlong (χ := 𝟙 _) hM
    (nerveMap (elementAlgebras X) ≫ resolvedPoints k) (sourceAt D F η X) fun z T => by
      rw [isLocalAlong_iff_isEquivalence_precomp]
      exact hθ.precomp
        (p := sourceAt D F η X ≫ nerveMap (elementAlgebras X) ≫ resolvedPoints k)
        rfl (leftFibrations_markedFamiliesProj hM _ T)
  rw [Category.comp_id] at this
  exact this.comp (isEquivalence_homOfLE_of_eq (sourceAt_algebra D F η X) _)

/-- The resolved algebras of lifted points, as a family. -/
theorem toDgPointsAt_algebra_whiskerRight (X : P.FullSubcategory) :
    toDgPointsAt D F η X ▷ NFin.{u + 1} ≫
        Prestack.dgPoints.algebra (F.obj X) ▷ NFin.{u + 1} =
      algebra D F η X ▷ NFin.{u + 1} :=
  (comp_whiskerRight _ _ _).symm.trans (congrArg (· ▷ _) (toDgPointsAt_algebra D F η X))

end liftedPoints

variable (hP c) in
/-- At lifted points a family extending the inverse images is the family at affine points. -/
theorem areNaturallyEquivalentOver_single {Φ : qcohPairs F ⟶ moduleFamily k}
    {Λ : ∀ X, kFlatFibre X ⟶ Prestack.QCohTensor (F.obj X)}
    (hΦ : IsFamilyOver Scheme.KFlatTuple.proj F Φ Λ)
    (h : AreNaturallyEquivalentOver (moduleFamilyProj k) (liftedPairs.toQCohPairs D F η ≫ Φ)
      (liftedPairs.family hP c D F η)) (X : P.FullSubcategory)
    {s : nerve (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory ⟶ kFlatFibre X}
    (hs : s ≫ (operatorFibre (Scheme.KFlatTuple.proj (P := P)) X).ι =
      nerveMap (Scheme.KFlatTuple.single X)) :
    AreNaturallyEquivalentOver (moduleFamilyProj k)
      (liftedPoints.toDgPointsAt D F η X ▷ _ ≫ familyOf (q := moduleFamilyProj k)
        (g := Prestack.dgPoints.algebra (F.obj X) ▷ NFin.{u + 1}) (s ≫ Λ X))
      (liftedPoints.sourceAt D F η X ▷ _ ≫ pointComplexes X ≫
        nerveMap (TuplePoint.single hP X) ≫ TuplePoint.family hP c) := by
  have h₂ := CatTransfer.areNaturallyEquivalentOver_comp_left (liftedPairs.single D F η X) h
  refine (congrArg₂ (AreNaturallyEquivalentOver (moduleFamilyProj k)) ?_ ?_).mp h₂
  · refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ Φ)
      (liftedPairs.single_toQCohPairs D F η X hs))).trans ((Category.assoc _ _ _).trans ?_)
    refine (congrArg (_ ≫ ·) (hΦ.restrict X).symm).trans ?_
    refine ((congrArg (· ≫ _) (MonoidalCategory.tensorHom_def _ s)).trans
      (Category.assoc _ _ _)).trans (congrArg (_ ≫ ·) ?_)
    exact (MonoidalClosed.uncurry_natural_left s _).symm.trans
      (congrArg MonoidalClosed.uncurry (Category.assoc _ _ _).symm)
  · refine (congrArg (liftedPairs.single D F η X ≫ ·) rfl).trans
      (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ pointPairs.family P hP c)
        (liftedPairs.single_toPointPairs D F η X))).trans ((Category.assoc _ _ _).trans ?_))
    refine congrArg (liftedPoints.sourceAt D F η X ▷ _ ≫ ·) ?_
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ TuplePoint.family hP c)
      (pointPairs.single_toTuplePoint hP X))).trans (Category.assoc _ _ _)

/-- **A family of inverse images localises complexes at quasi-isomorphisms.** -/
theorem isLocalization_of_extends_family (hη : ∀ X, IsUniversalMapTo IsDerivedStack (η.app X))
    {Φ : qcohPairs F ⟶ moduleFamily k}
    {Λ : ∀ X, kFlatFibre X ⟶ Prestack.QCohTensor (F.obj X)}
    (hΦ : IsFamilyOver Scheme.KFlatTuple.proj F Φ Λ)
    (h : AreNaturallyEquivalentOver (moduleFamilyProj k) (liftedPairs.toQCohPairs D F η ≫ Φ)
      (liftedPairs.family hP c D F η)) (X : P.FullSubcategory) :
    InfinityCat.IsLocalization (Λ X)
      {e | Scheme.KFlatTuple.quasiIso P (show ComposableArrows _ 1 from e.1).hom} := by
  have hT := isEquivalence_toAnimated k
  have hM : IsCoCartesianFibration (moduleFamilyProj k) := isCoCartesianFibration_moduleFamilyProj k
  obtain ⟨XM, qM, j, hqM, hj, hw⟩ :=
    IsCoCartesianFamily.exists_replacement (isCoCartesianFamily_moduleFamilyProj k) hT
  have hdesc := isEquivalence_restrict_descentCone hT (fun R S φ hφ X hX hR =>
    (((modules_satisfy_flatDescent_proved k).2 R S φ hφ).2 X hX hR).2.2.2.1) hqM.1 hj hw
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) := quasicategory_tensor_NFin _
  have := hM.1
  have hsingle : nerveMap (Scheme.KFlatTuple.single X) ≫
      operatorToBase (Scheme.KFlatTuple.proj.{u} (P := P)) =
        SSet.const (nerveEquiv.symm (op X)) := by
    ext d σ
    exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl
  obtain ⟨s, hs⟩ : ∃ s : nerve (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory ⟶
      kFlatFibre X, s ≫ (operatorFibre (Scheme.KFlatTuple.proj (P := P)) X).ι =
        nerveMap (Scheme.KFlatTuple.single X) :=
    ⟨Subcomplex.lift _ (range_le_fibre _ _ _ hsingle), Subcomplex.lift_ι _ _⟩
  have hsp : (s ≫ Λ X) ≫ Prestack.qcohProj (F.obj X) = SSet.const (NFin.pt 1) := by
    rw [Category.assoc, hΦ.proj, reassoc_of% hs]
    ext d σ
    exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl
  obtain ⟨m, hmp, hmF, hmloc⟩ := exists_pointModules k hP c X
  let Γ : (coCartesianSections (moduleFamilyProj k)
      (liftedPoints.algebra D F η X ▷ NFin.{u + 1}) : SSet.{u + 1}) ⟶ NFin.{u + 1} :=
    coCartesianSectionsProj (moduleFamilyProj k) _
  let gE := (nerveMap (elementAlgebras X) ≫ resolvedPoints k) ▷ NFin.{u + 1}
  let gQ : (Prestack.dgPoints (F.obj X) : SSet.{u + 1}) ⊗ NFin.{u + 1} ⟶
      DGAlgebra k ⊗ NFin.{u + 1} := Prestack.dgPoints.algebra (F.obj X) ▷ NFin.{u + 1}
  let f : nerve (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory ⟶
      (coCartesianSections (moduleFamilyProj k) gQ : SSet.{u + 1}) := s ≫ Λ X
  have hfp : f ≫ coCartesianSectionsProj (moduleFamilyProj k) gQ = SSet.const (NFin.pt 1) := hsp
  have hΓ : IsCoCartesianFibration Γ := hM.isCoCartesianFibration_familiesProj
  have hΓQ : IsCoCartesianFibration (coCartesianSectionsProj (moduleFamilyProj k) gQ) :=
    hM.isCoCartesianFibration_familiesProj
  have hΓE : IsCoCartesianFibration (coCartesianSectionsProj (moduleFamilyProj k) gE) :=
    hM.isCoCartesianFibration_familiesProj
  have : InnerFibration Γ := hΓ.1
  have : InnerFibration (coCartesianSectionsProj (moduleFamilyProj k) gQ) := hΓQ.1
  have : InnerFibration (coCartesianSectionsProj (moduleFamilyProj k) gE) := hΓE.1
  let a := liftedPoints.toDgPointsAt D F η X
  have ha : a ▷ NFin.{u + 1} ≫ gQ = liftedPoints.algebra D F η X ▷ NFin.{u + 1} :=
    liftedPoints.toDgPointsAt_algebra_whiskerRight D F η X
  have hQ : InfinityCat.IsEquivalence (coCartesianSectionsRestrictTo (moduleFamilyProj k) a ha) :=
    (liftedPoints.isEquivalence_restrict_toDgPointsAt D F η X hT hM hqM.1 hj hw hdesc
      (hη X)).comp (isEquivalence_homOfLE_of_eq ha _)
  have hQo := hQ.isEquivalenceOver hΓQ hΓ (coCartesianSectionsRestrictTo_proj a ha)
  have hEo := (liftedPoints.isEquivalence_restrictTo_sourceAt D F η X).isEquivalenceOver hΓE hΓ
    (coCartesianSectionsRestrictTo_proj (liftedPoints.sourceAt D F η X)
      (liftedPoints.sourceAt_algebra D F η X))
  have hfm : AreNaturallyEquivalentOver Γ (f ≫ coCartesianSectionsRestrictTo _ a ha)
      (m ≫ coCartesianSectionsRestrictTo _ (liftedPoints.sourceAt D F η X)
        (liftedPoints.sourceAt_algebra D F η X)) := by
    refine areNaturallyEquivalentOver_of_familyOf ?_ ?_
    · exact ((Category.assoc _ _ _).trans ((congrArg (f ≫ ·) hQo.1).trans hfp)).trans
        ((Category.assoc _ _ _).trans ((congrArg (m ≫ ·) hEo.1).trans hmp)).symm
    refine CatTransfer.areNaturallyEquivalentOver_trans hM
      ((congrArg (AreNaturallyEquivalentOver (moduleFamilyProj k) · _)
        (familyOf_comp_restrictTo a ha f)).mpr (areNaturallyEquivalentOver_single hP c hΦ h X hs))
      (CatTransfer.areNaturallyEquivalentOver_symm hM
        ((congrArg (AreNaturallyEquivalentOver (moduleFamilyProj k) · _)
          (familyOf_comp_restrictTo _ _ m)).mpr
            (CatTransfer.areNaturallyEquivalentOver_comp_left _ hmF)))
  have : Quasicategory (nerve (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory) :=
    inferInstance
  let n : nerve (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory ⟶
      (fibre (coCartesianSectionsProj (moduleFamilyProj k) gE) (NFin.pt 1) : SSet.{u + 1}) :=
    Subcomplex.lift m (range_le_fibre _ _ _ hmp)
  have hl := isLocalizationAt_fibre_of_equivalences hQo hEo hfp hfm
    (Subcomplex.lift_ι f (range_le_fibre _ _ _ hfp)) (n := n) (Subcomplex.lift_ι _ _)
    (hmloc n (Subcomplex.lift_ι _ _))
  exact isLocalization_of_isFamilyOver_kFlatTuple hΦ X hs
    (Subcomplex.lift_ι (s ≫ Λ X) (range_le_fibre _ _ _ hsp)) hl

end DerivedGeometry

end
