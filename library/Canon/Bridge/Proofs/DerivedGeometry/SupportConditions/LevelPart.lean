import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.ThetaExact
import Canon.Bridge.Proofs.InfinityCat.FreeSections.CompactRestriction
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.SupportedFibre
import Canon.Lemmas.InfinityCat.FamilyTensor.MappedSections
import Canon.Lemmas.InfinityCat.FamilyTensor.PulledSections

/-!
# The supported part of the modules along the levels

Along a map `φ` into a diagram of affines smooth over a prestack, the modules over the algebras
that are coherent with support map to the pullback of a fibrewise completion of the supported
modules.  For a supported coherent sheaf the values of the sheaf lie in this part and go to the
values of its restriction.

## Main definitions and results

* `DerivedGeometry.Prestack.supportedLevelSet`, `DerivedGeometry.Prestack.supportedLevelMap`:
  the part and its map.
* `DerivedGeometry.Prestack.exists_levelPart_values`: the values of restricted sheaves.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
open CategoryTheory.Limits (HasPullback)
open InfinityCat.FreeSections
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} (N : SupportCondition Y)
  {B : Type (u + 1)} [Category.{0} B] (ψ : nerve B ⟶ (smoothPoints Y : SSet.{u + 1}))

/-- The algebras along a map to the smooth points. -/
abbrev levelBase : nerve B ⟶ DGAlgebra k :=
  (ψ ≫ (smoothPoints Y).ι) ≫ dgPoints.algebra Y

/-- The modules along the map, coherent with the prescribed support. -/
def supportedLevelSet :
    Set ((familyOver (moduleFamilyProj k) (levelBase ψ) (NFin.pt.{u + 1} 1)) _⦋0⦌) :=
  {v | IsCoherentWithSupport
    (algebraOf ((smoothPoints.algebra Y).app _ (ψ.app _ ((familyOver.proj _ _ _).app _ v))))
    (N (ψ.app _ ((familyOver.proj _ _ _).app _ v)))
    ((familyOver.toTotal (moduleFamilyProj k) (levelBase ψ) (NFin.pt.{u + 1} 1)).app _ v)}

omit [CharZero k] in
/-- The part, as modules over points. -/
theorem range_le_modulesOverPoints :
    Subcomplex.range (lift (familyOver.proj (moduleFamilyProj k) (levelBase ψ)
        (NFin.pt.{u + 1} 1) ≫ ψ ≫ (smoothPoints Y).ι)
      (familyOver.toTotal (moduleFamilyProj k) (levelBase ψ) (NFin.pt.{u + 1} 1))) ≤
      modulesOverPoints Y := by
  have h := familyOver.toTotal_comp (q := moduleFamilyProj k) (f := levelBase ψ)
    (v := NFin.pt.{u + 1} 1)
  have h₁ := h =≫ fst _ _
  have h₂ := h =≫ snd _ _
  simp only [moduleFamilyProj, Category.assoc, lift_fst, lift_snd, comp_const] at h₁ h₂
  rintro d _ ⟨x, rfl⟩
  exact ⟨(ConcreteCategory.congr_hom (NatTrans.congr_app h₁ d) x).symm,
    InfinityCat.range_le_fibre (moduleFamilyToNFin k) _ _ h₂ d ⟨x, rfl⟩⟩

/-- The part, in the family of supported modules. -/
def levelPartModules :
    (InfinityCat.fullSubcomplex _ (supportedLevelSet N ψ) : SSet.{u + 1}) ⟶
      (supportedModules Y N : SSet.{u + 1}) :=
  Subcomplex.lift ((InfinityCat.fullSubcomplex _ (supportedLevelSet N ψ)).ι ≫
    Subcomplex.lift _ (range_le_modulesOverPoints ψ)) (by
      refine le_inf ?_ (InfinityCat.range_le_fullSubcomplex _ fun x =>
        ⟨(ψ.app _ ((familyOver.proj _ _ _).app _ x.1)).2,
          (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 x.2⟩)
      rintro d _ ⟨x, rfl⟩
      exact (ψ.app d ((familyOver.proj _ _ _).app d x.1)).2)

/-- The part lies over the points. -/
theorem levelPartModules_fst :
    levelPartModules N ψ ≫ (supportedModules Y N).ι ≫ (modulesOverPoints Y).ι ≫ fst _ _ =
      (InfinityCat.fullSubcomplex _ (supportedLevelSet N ψ)).ι ≫
        familyOver.proj _ _ _ ≫ ψ ≫ (smoothPoints Y).ι :=
  (Subcomplex.lift_ι_assoc _ _ _).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((Subcomplex.lift_ι_assoc _ _ _).trans (lift_fst _ _))))

/-- The modules of the part. -/
theorem levelPartModules_snd :
    levelPartModules N ψ ≫ (supportedModules Y N).ι ≫ (modulesOverPoints Y).ι ≫ snd _ _ =
      (InfinityCat.fullSubcomplex _ (supportedLevelSet N ψ)).ι ≫ familyOver.toTotal _ _ _ :=
  (Subcomplex.lift_ι_assoc _ _ _).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((Subcomplex.lift_ι_assoc _ _ _).trans (lift_snd _ _))))

omit [CharZero k] in
/-- The points of restrictions. -/
theorem supportedRestriction_fst [Algebra ℚ k] :
    supportedRestriction Y N ≫ (supportedModules Y N).ι ≫ (modulesOverPoints Y).ι ≫ fst _ _ =
      ((smoothPoints Y).ι ⊗ₘ (supportedCoherent Y N).ι) ≫ fst _ _ :=
  (Subcomplex.lift_ι_assoc _ _ _).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((Subcomplex.lift_ι_assoc _ _ _).trans (lift_fst _ _))))

omit [CharZero k] in
/-- The modules of restrictions. -/
theorem supportedRestriction_snd [Algebra ℚ k] :
    supportedRestriction Y N ≫ (supportedModules Y N).ι ≫ (modulesOverPoints Y).ι ≫ snd _ _ =
      ((smoothPoints Y).ι ⊗ₘ (supportedCoherent Y N).ι) ≫ qcohEvaluation Y :=
  (Subcomplex.lift_ι_assoc _ _ _).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((Subcomplex.lift_ι_assoc _ _ _).trans (lift_snd _ _))))

variable {N} {Z : SSet.{u + 1}} {q : Z ⟶ (smoothPoints Y : SSet.{u + 1})}
  {i : (supportedModules Y N : SSet.{u + 1}) ⟶ Z} (hi : i ≫ q = supportedModulesProj Y N)

/-- The part goes to the pullback of the completion. -/
def supportedLevelMap :
    (InfinityCat.fullSubcomplex _ (supportedLevelSet N ψ) : SSet.{u + 1}) ⟶ Limits.pullback q ψ :=
  Limits.pullback.lift (levelPartModules N ψ ≫ i)
    ((InfinityCat.fullSubcomplex _ (supportedLevelSet N ψ)).ι ≫ familyOver.proj _ _ _)
    (by
      rw [Category.assoc, hi, Category.assoc, ← cancel_mono (smoothPoints Y).ι]
      simp only [Category.assoc, Subcomplex.lift_ι]
      exact levelPartModules_fst N ψ)

/-- It lies over the indices. -/
theorem supportedLevelMap_snd :
    supportedLevelMap ψ hi ≫ Limits.pullback.snd q ψ =
      (InfinityCat.fullSubcomplex _ (supportedLevelSet N ψ)).ι ≫ familyOver.proj _ _ _ :=
  Limits.pullback.lift_snd _ _ _

variable {hq : IsCoCartesianFamily (moduleFamilyProj k)} [Quasicategory (DGAlgebra k)]
  {ρ : (QCohTensor Y : SSet.{u + 1}) ⟶
    (familyOver.sectionsCategory hq (levelBase ψ) (𝟙 (nerve B))).total}
  (hρ : ρ ≫ (familyOver.sectionsCategory hq (levelBase ψ) (𝟙 (nerve B))).proj = qcohProj Y)
  (hfam : nerve B ◁ ρ ≫ familiesMap (moduleFamilyProj k)
      ((𝟙 (nerve B)) ▷ NFin.{u + 1} ≫ levelBase ψ ▷ NFin.{u + 1}) =
    (ψ ≫ (smoothPoints Y).ι) ▷ _ ≫
      familiesMap (moduleFamilyProj k) (dgPoints.algebra Y ▷ NFin.{u + 1}))
  {Θ : (supportedCoherent Y N : SSet.{u + 1}) ⟶
    (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1})}
  (hΘ : Θ ≫ (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0])).ι ≫ fst _ _ =
    MonoidalClosed.curry (supportedRestriction Y N ≫ i))
  {v : (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1}) ⟶
    sectionsIn (Limits.pullback.snd q ψ) Set.univ}
  (hval : ∀ b, v ≫ value (Limits.pullback.snd q ψ) Set.univ b ≫
      (fibreIsoOfIsPullback (IsPullback.of_hasPullback q ψ) (nerveEquiv.symm b)).hom ≫
        (InfinityCat.fibre q (ψ.app _ (nerveEquiv.symm b))).ι =
    coCartesianSectionsEval q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0])
      (ψ.app _ (nerveEquiv.symm b)))
  (hsec : ∀ x, (homVertexEquiv _ (Limits.pullback q ψ)).symm (v.app _ x).1
    ≫ Limits.pullback.fst q ψ =
    ψ ≫ (homVertexEquiv (smoothPoints Y : SSet.{u + 1}) Z).symm x.1.1)

/-- The supported coherent sheaves as global sections along the map. -/
abbrev levelSections :
    (supportedCoherent Y N : SSet.{u + 1}) ⟶ (sectionsAt (moduleFamilyProj k)
      ((𝟙 (nerve B)) ▷ NFin.{u + 1} ≫ levelBase ψ ▷ NFin.{u + 1}) (NFin.pt 1) : SSet.{u + 1}) :=
  (supportedCoherent Y N).ι ≫ InfinityCat.underlyingMap ρ hρ

include hfam in
/-- The values of a sheaf along the map. -/
theorem sectionMap_levelSections (a : (supportedCoherent Y N : SSet.{u + 1}) _⦋0⦌) :
    familyOver.sectionMap (moduleFamilyProj k) (levelBase ψ) (NFin.pt 1) (𝟙 _)
        ((levelSections (N := N) ψ hρ).app _ a) ≫ familyOver.toTotal _ _ _ =
      (ψ ≫ (smoothPoints Y).ι) ≫ lift (𝟙 _) (SSet.const a.1) ≫ qcohEvaluation Y := by
  refine (familyOver.sectionMap_toTotal_pulled (f := dgPoints.algebra Y)
    (g := ψ ≫ (smoothPoints Y).ι) hρ hfam a.1).trans (congrArg ((ψ ≫ _) ≫ ·) ?_)
  refine Eq.trans ?_ (congrArg (lift (𝟙 _) (SSet.const a.1) ≫ ·)
    (uncurry_eq_familiesMap (QCoh Y).ι).symm)
  have e : (SSet.const a.1 : (dgPoints Y : SSet.{u + 1}) ⟶ (QCoh Y : SSet.{u + 1})) ≫ (QCoh Y).ι =
      SSet.const a.1.1 := const_comp _ _
  refine Eq.trans ?_ (lift_whiskerLeft_assoc (𝟙 (dgPoints Y : SSet.{u + 1}))
    (SSet.const a.1) (QCoh Y).ι _).symm
  rw [e]
  rfl

include hfam in
/-- The modules of the values at an index. -/
theorem levelSections_evalSection_toTotal (c : B) :
    levelSections (N := N) ψ hρ ≫ familyOver.evalSection (moduleFamilyProj k) (levelBase ψ)
        (NFin.pt 1) (𝟙 (nerve B)) (nerveEquiv.symm c) ≫ familyOver.toTotal _ _ _ =
      lift (SSet.const (ψ.app (op ⦋0⦌) (nerveEquiv.symm c)).1)
          ((supportedCoherent Y N).ι ≫ (QCoh Y).ι) ≫
        familiesMap (moduleFamilyProj k) (dgPoints.algebra Y ▷ NFin.{u + 1}) := by
  simp only [Category.assoc, familyOver.evalSection, familyOver.sectionFamily_toTotal,
    sectionsAt.family]
  rw [lift_whiskerLeft_assoc, Category.id_comp]
  have hu := InfinityCat.underlyingMap_ι ρ hρ
  have hx : ∀ {W : SSet.{u + 1}} (f : W ⟶ (QCoh Y : SSet.{u + 1})),
      f ≫ InfinityCat.underlyingMap ρ hρ ≫
        (sectionsAt (moduleFamilyProj k) ((𝟙 (nerve B)) ▷ NFin.{u + 1} ≫
          levelBase ψ ▷ NFin.{u + 1}) (NFin.pt 1)).ι = (f ≫ (QCoh Y).ι) ≫ ρ := fun f =>
    (congrArg (f ≫ ·) hu).trans (Category.assoc _ _ _).symm
  have hc : ∀ {W W' : SSet.{u + 1}} (f : W ⟶ W'),
      f ≫ (SSet.const (nerveEquiv.symm c) : W' ⟶ nerve B) = SSet.const (nerveEquiv.symm c) :=
    fun f => comp_const _ _
  rw [comp_lift_assoc, comp_lift_assoc, hc, hc, hx]
  refine Eq.trans (b := lift (SSet.const (nerveEquiv.symm c))
    ((supportedCoherent Y N).ι ≫ (QCoh Y).ι) ≫ (nerve B ◁ ρ ≫ familiesMap (moduleFamilyProj k)
      ((𝟙 (nerve B)) ▷ NFin.{u + 1} ≫ levelBase ψ ▷ NFin.{u + 1}))) ?_ ?_
  · exact (lift_whiskerLeft_assoc _ _ _ _).symm
  · rw [hfam]
    refine (lift_whiskerRight_assoc _ _ _ _).trans (congrArg (fun z => lift z _ ≫ _) ?_)
    exact const_comp _ _

include hfam in
/-- The values are supported. -/
theorem sectionMap_levelSections_mem (a : (supportedCoherent Y N : SSet.{u + 1}) _⦋0⦌)
    (b : (nerve B) _⦋0⦌) :
    (familyOver.sectionMap (moduleFamilyProj k) (levelBase ψ) (NFin.pt 1) (𝟙 _)
      ((levelSections (N := N) ψ hρ).app _ a)).app _ b ∈ supportedLevelSet N ψ := by
  let σ := familyOver.sectionMap (moduleFamilyProj k) (levelBase ψ) (NFin.pt 1) (𝟙 _)
    ((levelSections (N := N) ψ hρ).app _ a)
  have h₁ : (familyOver.toTotal _ _ _).app _ (σ.app _ b) = sectionValue Y a.1 (ψ.app _ b).1 := by
    refine Eq.trans ?_ ((ConcreteCategory.congr_hom (NatTrans.congr_app
      (sectionMap_levelSections ψ hρ hfam a) (op ⦋0⦌)) b).trans ?_)
    · rfl
    · exact congrArg ((qcohEvaluation Y).app _) (Prod.ext rfl
        (InfinityCat.const_app_vertex a.1 (ψ.app _ b).1))
  have h₂ : (familyOver.proj _ _ _).app (op ⦋0⦌) (σ.app _ b) = b :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (familyOver.sectionMap_proj (𝟙 (nerve B)) _) (op ⦋0⦌)) b
  have key : ∀ (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (m : (moduleFamily k) _⦋0⦌),
      y = ψ.app _ b → m = sectionValue Y a.1 (ψ.app _ b).1 →
        IsCoherentWithSupport (algebraOf ((smoothPoints.algebra Y).app _ y)) (N y) m := by
    rintro _ _ rfl rfl
    exact (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 a.2 _
  exact key _ _ (congrArg (ψ.app _) h₂) h₁

include hfam hΘ hval hsec in
/-- **The restrictions of supported sheaves are the images of their values.** -/
theorem exists_levelPart_values :
    ∃ E : ∀ c, (supportedCoherent Y N : SSet.{u + 1}) ⟶
        (familyOver.fibrePart (supportedLevelSet N ψ) (nerveEquiv.symm c) : SSet.{u + 1}),
      (∀ c, E c ≫ (familyOver.fibrePart (supportedLevelSet N ψ) (nerveEquiv.symm c)).ι ≫
          (InfinityCat.fibre (familyOver.proj (moduleFamilyProj k) (levelBase ψ) (NFin.pt 1))
            (nerveEquiv.symm c)).ι =
        levelSections (N := N) ψ hρ ≫ familyOver.evalSection (moduleFamilyProj k) (levelBase ψ)
          (NFin.pt 1)
          (𝟙 (nerve B)) (nerveEquiv.symm c)) ∧
      (∀ c, (Θ ≫ v) ≫ value (Limits.pullback.snd q ψ) Set.univ c =
        E c ≫ familyOver.mappedFibre (supportedLevelMap ψ hi) (supportedLevelMap_snd ψ hi)
          (nerveEquiv.symm c)) ∧
      ∀ a, (homVertexEquiv (nerve B) (Limits.pullback q ψ)).symm ((Θ ≫ v).app _ a).1 =
        familyOver.partSection ((levelSections (N := N) ψ hρ).app _ a)
          (sectionMap_levelSections_mem ψ hρ hfam a) ≫ supportedLevelMap ψ hi := by
  let ev := fun c => levelSections (N := N) ψ hρ ≫ familyOver.evalSection (moduleFamilyProj k)
    (levelBase ψ) (NFin.pt 1) (𝟙 (nerve B)) (nerveEquiv.symm c)
  have hev : ∀ c, ev c ≫ familyOver.proj _ _ _ = SSet.const (nerveEquiv.symm c) := fun c => by
    have h := familyOver.evalSection_proj (q := moduleFamilyProj k) (f := levelBase ψ)
      (v := NFin.pt.{u + 1} 1) (𝟙 (nerve B)) (nerveEquiv.symm c)
    refine (Category.assoc _ _ _).trans ((congrArg (levelSections (N := N) ψ hρ ≫ ·) h).trans ?_)
    rw [comp_const]
    rfl
  have hr : ∀ c, Subcomplex.range (Subcomplex.lift (ev c)
      (InfinityCat.range_le_fibre _ _ _ (hev c))) ≤
      familyOver.fibrePart (supportedLevelSet N ψ) (nerveEquiv.symm c) := fun c =>
    InfinityCat.range_le_fullSubcomplex _ fun a => by
      have h := sectionMap_levelSections_mem ψ hρ hfam a (nerveEquiv.symm c)
      have h' := Set.mem_of_eq_of_mem (familyOver.evalSection_app (q := moduleFamilyProj k)
        (f := levelBase ψ) (v := NFin.pt.{u + 1} 1) (𝟙 (nerve B)) (nerveEquiv.symm c) _) h
      exact h'
  refine ⟨fun c => Subcomplex.lift _ (hr c), fun c => ?_, fun c => ?_, fun a => ?_⟩
  · exact (Subcomplex.lift_ι_assoc _ _ _).trans (Subcomplex.lift_ι _ _)
  · -- values
    let p := Limits.pullback.snd q ψ
    refine (cancel_mono (InfinityCat.fibre p (nerveEquiv.symm c)).ι).1 ?_
    rw [Category.assoc, Category.assoc]
    refine Eq.trans ?_ (congrArg (Subcomplex.lift _ (hr c) ≫ ·) (show familyOver.mappedFibre
      (supportedLevelMap ψ hi) (supportedLevelMap_snd ψ hi) (nerveEquiv.symm c) ≫
        (InfinityCat.fibre p (nerveEquiv.symm c)).ι = _ from Subcomplex.lift_ι _ _)).symm
    have hE : Subcomplex.lift _ (hr c) ≫
        familyOver.fibrePartToPart (supportedLevelSet N ψ) (nerveEquiv.symm c) ≫
          (InfinityCat.fullSubcomplex _ (supportedLevelSet N ψ)).ι = ev c :=
      (congrArg (Subcomplex.lift _ (hr c) ≫ ·) (Subcomplex.lift_ι _ _)).trans
        ((Subcomplex.lift_ι_assoc _ _ _).trans (Subcomplex.lift_ι _ _))
    refine Limits.pullback.hom_ext ?_ ?_
    · have hv : v ≫ value (Limits.pullback.snd q ψ) Set.univ c ≫
          (InfinityCat.fibre p (nerveEquiv.symm c)).ι ≫ Limits.pullback.fst q ψ = _ :=
        (congrArg (fun z => v ≫ value (Limits.pullback.snd q ψ) Set.univ c ≫ z)
          (fibreIsoOfIsPullback_hom_ι (IsPullback.of_hasPullback q ψ)
            (nerveEquiv.symm c))).symm.trans (hval c)
      simp only [Category.assoc] at hv ⊢
      rw [hv, coCartesianSectionsEval_of_restriction_eq N _ hΘ, supportedLevelMap,
        Limits.pullback.lift_fst, ← Category.assoc (supportedRestrictionAt N _)]
      simp only [← Category.assoc]
      congr 1
      have hR : supportedRestrictionAt N (ψ.app (op ⦋0⦌) (nerveEquiv.symm c)) ≫
          (InfinityCat.fibre (supportedModulesProj Y N) _).ι =
            lift (SSet.const (ψ.app (op ⦋0⦌) (nerveEquiv.symm c))) (𝟙 _) ≫
              supportedRestriction Y N := Subcomplex.lift_ι _ _
      refine (cancel_mono (supportedModules Y N).ι).1 ((cancel_mono (modulesOverPoints Y).ι).1 ?_)
      rw [hR]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [Category.assoc, supportedRestriction_fst, levelPartModules_fst]
        rw [reassoc_of% hE, reassoc_of% hev c, tensorHom_fst, lift_fst_assoc, const_comp]
        exact (const_comp (nerveEquiv.symm c : (nerve B) _⦋0⦌) (ψ ≫ (smoothPoints Y).ι)).symm
      · simp only [Category.assoc, supportedRestriction_snd, levelPartModules_snd]
        rw [reassoc_of% hE]
        refine Eq.trans (b := lift (SSet.const (ψ.app (op ⦋0⦌) (nerveEquiv.symm c)).1)
          ((supportedCoherent Y N).ι ≫ (QCoh Y).ι) ≫
            familiesMap (moduleFamilyProj k) (dgPoints.algebra Y ▷ NFin.{u + 1})) ?_ ?_
        · refine (congrArg (fun z => lift _ (𝟙 _) ≫ (_ ⊗ₘ _) ≫ z)
            (uncurry_eq_familiesMap (QCoh Y).ι)).trans ?_
          rw [lift_map_assoc]
          refine (lift_whiskerLeft_assoc _ _ _ _).trans ?_
          rw [Category.id_comp, const_comp]
          rfl
        · exact (levelSections_evalSection_toTotal ψ hρ hfam c).symm.trans
            ((Category.assoc _ _ _).symm.trans rfl)
    · have hc : ∀ {W W' : SSet.{u + 1}} (f : W ⟶ W') (g : W' ⟶ nerve B),
          g = SSet.const (nerveEquiv.symm c) → f ≫ g = SSet.const (nerveEquiv.symm c) := by
        rintro W W' f _ rfl
        exact comp_const _ _
      refine Eq.trans (b := SSet.const (nerveEquiv.symm c)) ?_ (Eq.symm ?_)
      · exact (Category.assoc _ _ _).trans (hc Θ _ ((Category.assoc _ _ _).trans (hc v _
          ((Category.assoc _ _ _).trans (hc (value p Set.univ c) _
            (InfinityCat.fibre_ι_comp p (nerveEquiv.symm c)))))))
      · refine (Category.assoc _ _ _).trans ((congrArg (Subcomplex.lift _ (hr c) ≫ ·)
          ((Category.assoc _ _ _).trans (congrArg (familyOver.fibrePartToPart _ _ ≫ ·)
            (supportedLevelMap_snd ψ hi)))).trans ?_)
        rw [reassoc_of% hE]
        exact hev c
  · -- sections
    refine Limits.pullback.hom_ext ?_ ?_
    · refine (hsec (Θ.app _ a)).trans ?_
      rw [Category.assoc, supportedLevelMap, Limits.pullback.lift_fst]
      have hΘa : (homVertexEquiv (smoothPoints Y : SSet.{u + 1}) Z).symm (Θ.app _ a).1.1 =
          lift (𝟙 _) (SSet.const a) ≫ supportedRestriction Y N ≫ i := by
        refine (homVertexEquiv_symm_app_eq_lift_comp_uncurry
          ((coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0])).ι ≫ fst _ _)
            (Θ.app _ a)).trans ?_
        rw [← MonoidalClosed.uncurry_curry (supportedRestriction Y N ≫ i), ← hΘ,
          MonoidalClosed.uncurry_natural_left Θ, lift_whiskerLeft_assoc, const_comp]
      rw [hΘa]
      simp only [← Category.assoc]
      congr 1
      refine (cancel_mono (supportedModules Y N).ι).1 ((cancel_mono (modulesOverPoints Y).ι).1 ?_)
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [Category.assoc, supportedRestriction_fst, levelPartModules_fst]
        rw [familyOver.partSection, Subcomplex.lift_ι_assoc, ← Category.assoc
          (familyOver.sectionMap (moduleFamilyProj k) (levelBase ψ) (NFin.pt.{u + 1} 1)
            (𝟙 (nerve B)) _), familyOver.sectionMap_proj]
        simp
      · simp only [Category.assoc, supportedRestriction_snd, levelPartModules_snd]
        rw [familyOver.partSection, Subcomplex.lift_ι_assoc, sectionMap_levelSections ψ hρ hfam a]
        simp [lift_map_assoc, comp_lift_assoc, const_comp]
    · rw [Category.assoc, supportedLevelMap_snd, familyOver.partSection,
        Subcomplex.lift_ι_assoc, familyOver.sectionMap_proj]
      exact InfinityCat.sections_vertex_comp ((Subcomplex.homOfLE inf_le_left).app _
        ((Θ ≫ v).app _ a))

end DerivedGeometry.Prestack

end
