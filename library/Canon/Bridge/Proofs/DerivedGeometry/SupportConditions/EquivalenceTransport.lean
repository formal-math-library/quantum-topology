import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.AtlasMembership
import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.CriterionInputs
import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.ThetaExistence
import Canon.Bridge.Proofs.DerivedGeometry.SupportedCoherentQuasiSmooth
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.EquivalenceCancel
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.FibrewiseBaseChange
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.FilteredExtensionExists
import Canon.Bridge.Proofs.InfinityCat.Presheaves.ClassifiedInitial
import Canon.Lemmas.DerivedGeometry.ArtinStack.QuasiSmooth
import Canon.Lemmas.DerivedGeometry.BaseChange.Dictionary
import Canon.Lemmas.DerivedGeometry.PullbackEquivalence
import Canon.Lemmas.DerivedGeometry.SingularSupport.SupportedRetract
import Canon.Lemmas.DerivedGeometry.SmoothPoints.Equivalence
import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport
import Canon.Lemmas.InfinityCat.EquivalencePreimage

/-!
# Sections with prescribed support on equivalent prestacks

That sections over smooth affines exhibit Ind-completions of coherent sheaves with prescribed
support is invariant under equivalences of prestacks: supported modules and their fibrewise
Ind-completions are base changed along the equivalence of smooth points, and pullback matches the
coherent sheaves.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 8.

## Main results

* `DerivedGeometry.Prestack.exists_isIndCompletion_of_isEquivalence`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

section

variable {k : Type u} [CommRing k] {Y Y' : Prestack k} (G : Y' ⟶ Y)
  (hG : InfinityCat.IsEquivalence (Hom.points G))

/-- The inverse image of a support condition along an equivalence: on a smooth point it is the
subset on the image. -/
def comapSupport (N : SupportCondition Y) : SupportCondition Y' :=
  ⟨Quot.map (fun a => ⟨(smoothPointsMap G hG).app _ a.1, a.2⟩) (by
    rintro ⟨y, p⟩ ⟨y', q⟩ ⟨e, φ, hφ, h⟩
    exact ⟨e.map (smoothPointsMap G hG), φ, hφ, h⟩) ⁻¹' N.points⟩

/-- A conical support condition read along an equivalence is conical. -/
theorem isConicalSupportCondition_comapSupport {N : SupportCondition Y}
    (hN : IsConicalSupportCondition Y N) :
    IsConicalSupportCondition Y' (comapSupport G hG N) :=
  fun y => hN ((smoothPointsMap G hG).app _ y)

variable [Algebra ℚ k] (N : SupportCondition Y)

omit [Algebra ℚ k] in
/-- The supported modules of the source of an equivalence are the base change of those of the
target along the map of smooth points. -/
theorem exists_isPullback_supportedModules :
    ∃ s : (supportedModules Y' (comapSupport G hG N) : SSet.{u + 1}) ⟶
        (supportedModules Y N : SSet.{u + 1}),
      IsPullback s (supportedModulesProj Y' (comapSupport G hG N)) (supportedModulesProj Y N)
        (smoothPointsMap G hG) ∧
      s ≫ (supportedModules Y N).ι ≫ modulesOverPoints.module Y =
        (supportedModules Y' (comapSupport G hG N)).ι ≫ modulesOverPoints.module Y' := by
  let N' := comapSupport G hG N
  have hr₁ : Subcomplex.range ((modulesOverPoints Y').ι ≫ dgPointsMap G ▷ moduleFamily k) ≤
      modulesOverPoints Y := by
    rintro d _ ⟨x, rfl⟩
    exact ⟨(ConcreteCategory.congr_hom (NatTrans.congr_app (dgPointsMap_algebra G) d) x.1.1).trans
      x.2.1, x.2.2⟩
  let m : (modulesOverPoints Y' : SSet.{u + 1}) ⟶ modulesOverPoints Y := Subcomplex.lift _ hr₁
  have hr₂ : Subcomplex.range ((supportedModules Y' N').ι ≫ m) ≤ supportedModules Y N := by
    refine le_inf ?_ (range_le_fullSubcomplex _ fun z => ?_)
    · rintro d _ ⟨x, rfl⟩
      exact ((smoothPointsMap G hG).app d ⟨_, x.2.1⟩).2
    · obtain ⟨hz, h⟩ := (vertex_mem_fullSubcomplex_iff _).1 z.2.2
      exact ⟨((smoothPointsMap G hG).app _ ⟨_, hz⟩).2, h⟩
  refine ⟨Subcomplex.lift _ hr₂, IsPullback.mk' ?_ (fun C a b h₁ h₂ => ?_) (fun C a b w => ?_),
    ?_⟩
  · ext d x
    rfl
  · ext d c
    refine Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))
    · exact congrArg Subtype.val (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ d) c)
    · exact congrArg (fun z => z.1.1.2) (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ d) c)
  · let f : C ⟶ (dgPoints Y' : SSet.{u + 1}) ⊗ moduleFamily k :=
      lift (b ≫ (smoothPoints Y').ι)
        (a ≫ (supportedModules Y N).ι ≫ modulesOverPoints.module Y)
    have hwd : ∀ {d} (c : C.obj d), (smoothPointsMap G hG).app d (b.app d c) =
        (supportedModulesProj Y N).app d (a.app d c) := fun c =>
      (ConcreteCategory.congr_hom (NatTrans.congr_app w _) c).symm
    have hf : Subcomplex.range f ≤ modulesOverPoints Y' := by
      rintro d _ ⟨c, rfl⟩
      refine ⟨?_, (a.app d c).1.2.2⟩
      exact ((ConcreteCategory.congr_hom (NatTrans.congr_app (dgPointsMap_algebra G) d)
        (b.app d c).1).symm.trans (congrArg (fun z => (dgPoints.algebra Y).app d z.1)
          (hwd c))).trans (a.app d c).1.2.1
    have hf' : Subcomplex.range (Subcomplex.lift f hf) ≤ supportedModules Y' N' := by
      refine le_inf ?_ (range_le_fullSubcomplex _ fun c => ?_)
      · rintro d _ ⟨c, rfl⟩
        exact (b.app d c).2
      · obtain ⟨hz, h⟩ := (vertex_mem_fullSubcomplex_iff _).1 (a.app _ c).2.2
        refine ⟨(b.app _ c).2, ?_⟩
        have key : ∀ (p : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌), p = ⟨_, hz⟩ →
            IsCoherentWithSupport (algebraOf ((smoothPoints.algebra Y).app _ p)) (N p)
              ((modulesOverPoints.module Y).app _ (a.app _ c).1) := by
          rintro _ rfl
          exact h
        exact key _ (hwd c)
    refine ⟨Subcomplex.lift _ hf', ?_, ?_⟩
    · ext d c
      refine Subtype.ext (Subtype.ext (Prod.ext ?_ rfl))
      exact congrArg Subtype.val (hwd c)
    · ext d c
      rfl
  · ext d x
    rfl

/-- A sheaf on the target is coherent with support exactly when its pullback along the equivalence
is, as soon as coherence with support passes along smooth maps. -/
theorem mem_supportedCoherent_iff_underlyingPullback
    (hpush : ∀ {a b : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌} (_ : SSet.Edge a b)
      (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌),
      IsCoherentWithSupport (algebraOf ((smoothPoints.algebra Y).app _ a)) (N a)
          (sectionValue Y F a.1) →
        IsCoherentWithSupport (algebraOf ((smoothPoints.algebra Y).app _ b)) (N b)
          (sectionValue Y F b.1))
    (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    F ∈ (supportedCoherent Y N).obj (op ⦋0⦌) ↔ (underlyingPullback G).app _ F ∈
      (supportedCoherent Y' (comapSupport G hG N)).obj (op ⦋0⦌) := by
  have hval : ∀ y : (dgPoints Y' : SSet.{u + 1}) _⦋0⦌,
      sectionValue Y' ((underlyingPullback G).app _ F) y =
        sectionValue Y F ((dgPointsMap G).app _ y) := fun y =>
    congrArg (fun φ : (dgPoints Y' : SSet.{u + 1}) ⊗ (QCoh Y : SSet.{u + 1}) ⟶ moduleFamily k =>
      φ.app (op ⦋0⦌) (y, F)) (whiskerLeft_underlyingPullback G)
  refine ⟨fun h => (vertex_mem_fullSubcomplex_iff _).2 fun y => ?_,
    fun h => (vertex_mem_fullSubcomplex_iff _).2 fun y => ?_⟩
  · rw [hval]
    exact (vertex_mem_fullSubcomplex_iff F).1 h ((smoothPointsMap G hG).app _ y)
  · obtain ⟨y', e, -⟩ := (isEquivalence_smoothPointsMap G hG).exists_invertible_edge_to y
    have h' := (vertex_mem_fullSubcomplex_iff _).1 h y'
    rw [hval] at h'
    exact hpush e F h'

end

variable {k : Type u} [Field k] [CharZero k] {Y Y' : Prestack k}

/-- Coherence with support in a support condition passes along smooth maps of affines smooth over
a quasi-smooth stack. -/
theorem isCoherentWithSupport_sectionValue_of_edge (hY : IsQuasiSmoothStack Y)
    {N : SupportCondition Y} {a b : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌} (f : SSet.Edge a b)
    (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    (h : IsCoherentWithSupport (algebraOf ((smoothPoints.algebra Y).app _ a)) (N a)
      (sectionValue Y F a.1)) :
    IsCoherentWithSupport (algebraOf ((smoothPoints.algebra Y).app _ b)) (N b)
      (sectionValue Y F b.1) := by
  obtain ⟨φ, hφ⟩ := exists_algebraEdge_smoothPoints f
  obtain ⟨w, hw, hwp, hw₁, hw₀⟩ :=
    exists_isCoCartesianEdge_sectionValue F φ (f.map (smoothPoints Y).ι) hφ.symm
  obtain ⟨M, hM⟩ := exists_sectionValue_eq F (y := a.1)
    (R := algebraOf ((smoothPoints.algebra Y).app _ a)) (algebraVertex_algebraOf _).symm
  rw [hM] at h
  obtain ⟨hMc, hMs⟩ := (isCoherentWithSupport_moduleObject_iff M).1 h
  have := (noetherian_isCoherent_smoothPoints hY a).1
  have h' := (isCoherentWithSupport_δ_zero_iff_of_isCoCartesianEdge φ hw hwp
    (hw₁.trans hM) (N := N b)).2 (by
      exact isCoherent_and_mapSupport_baseChange
        (isFlatMap_and_smooth_of_smoothPoints f hφ).1
        (noetherian_isCoherent_smoothPoints hY a).2.2 hMc
        (tangentClassMap_bijective_of_smoothPoints Y (finiteType_zeroHomology_smoothPoints hY.2.1)
          hY.isQuasiSmoothAlgebra f φ hφ)
        (fun _ _ => N.mem_iff_of_liesOver f hφ) hMs)
  exact hw₀ ▸ h'

/-- Pullback along an equivalence is an equivalence of the coherent sheaves with support in a
support condition. -/
theorem exists_isEquivalence_supportedCoherent (G : Y' ⟶ Y)
    (hG : InfinityCat.IsEquivalence (Hom.points G)) (hY : IsQuasiSmoothStack Y)
    (N : SupportCondition Y) :
    ∃ P : (supportedCoherent Y N : SSet.{u + 1}) ⟶
        (supportedCoherent Y' (comapSupport G hG N) : SSet.{u + 1}),
      InfinityCat.IsEquivalence P ∧
        P ≫ (supportedCoherent Y' (comapSupport G hG N)).ι =
          (supportedCoherent Y N).ι ≫ underlyingPullback G := by
  have := quasicategory_moduleFamily k
  have := innerFibration_moduleFamilyProj k
  have := animatedAlgebras.quasicategory k
  have hov := hG.isEquivalenceOver (isCoCartesianFibration_of_leftFibrations Y'.property)
    (isCoCartesianFibration_of_leftFibrations Y.property) (Hom.points_proj G)
  have hP : InfinityCat.IsEquivalence (underlyingPullback G) :=
    isEquivalence_underlying_pullback_of_fibrewise G fun A =>
      hov.isWeakEquivalence_onFibre (SSet.const A)
  refine ⟨InfinityCat.fullMap (underlyingPullback G) fun F hF => ?_, ?_, fullMap_ι _ _⟩
  · exact (vertex_mem_fullSubcomplex_iff _).1 ((mem_supportedCoherent_iff_underlyingPullback G hG N
      (fun f => isCoherentWithSupport_sectionValue_of_edge hY f) F).1
        ((vertex_mem_fullSubcomplex_iff F).2 hF))
  · refine hP.fullMap (Set.ext fun F => ?_) fun a b g hg hb => ?_
    · exact ((vertex_mem_fullSubcomplex_iff F).symm.trans
        (mem_supportedCoherent_iff_underlyingPullback G hG N
          (fun f => isCoherentWithSupport_sectionValue_of_edge hY f) F)).trans
            (vertex_mem_fullSubcomplex_iff _)
    · have := hP.2.1
      have := (SSet.isInvertibleEdge_iff_isIso_homMk g).1
        ((InfinityCat.isInvertibleEdge_iff_edge g).1 hg)
      exact (vertex_mem_fullSubcomplex_iff a).1 (mem_supportedCoherent_of_iso
        (@asIso _ _ _ _ _ this) ((vertex_mem_fullSubcomplex_iff b).2 hb))

/-- **The sections clause is invariant under equivalences of prestacks.**  If on a prestack
equivalent to a quasi-smooth stack the sections over smooth affines exhibit Ind-completions of
the coherent sheaves with support in each conical support condition, they do so on the stack. -/
theorem exists_isIndCompletion_of_isEquivalence (G : Y' ⟶ Y)
    (hG : InfinityCat.IsEquivalence (Hom.points G)) (hY : IsQuasiSmoothStack Y)
    (hsec : ∀ (N : SupportCondition Y'), IsConicalSupportCondition Y' N →
      ∀ (Z : SSet.{u + 1}) (q : Z ⟶ (smoothPoints Y' : SSet.{u + 1}))
        (i : (supportedModules Y' N : SSet.{u + 1}) ⟶ Z),
        IsFibrewiseIndCompletion.{u} (supportedModulesProj Y' N) q i →
        ∃ Θ : (supportedCoherent Y' N : SSet.{u + 1}) ⟶
            (coCartesianSections q (fst (smoothPoints Y' : SSet.{u + 1}) Δ[0]) : SSet.{u + 1}),
          Θ ≫ (coCartesianSections q (fst (smoothPoints Y' : SSet.{u + 1}) Δ[0])).ι ≫ fst _ _ =
              MonoidalClosed.curry (supportedRestriction Y' N ≫ i) ∧
            IsIndCompletion.{u} Θ)
    (N : SupportCondition Y) (hN : IsConicalSupportCondition Y N) (Z : SSet.{u + 1})
    (q : Z ⟶ (smoothPoints Y : SSet.{u + 1}))
    (i : (supportedModules Y N : SSet.{u + 1}) ⟶ Z)
    (hi : IsFibrewiseIndCompletion.{u} (supportedModulesProj Y N) q i) :
    ∃ Θ : (supportedCoherent Y N : SSet.{u + 1}) ⟶
        (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1}),
      Θ ≫ (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0])).ι ≫ fst _ _ =
          MonoidalClosed.curry (supportedRestriction Y N ≫ i) ∧
        IsIndCompletion.{u} Θ := by
  have := quasicategory_smoothPoints Y
  have := quasicategory_smoothPoints Y'
  have : Quasicategory (Δ[0] : SSet.{u + 1}) :=
    ⟨fun _ _ _ _ _ => ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
  let ψ := smoothPointsMap G hG
  let N' := comapSupport G hG N
  obtain ⟨s, sq, hs⟩ := exists_isPullback_supportedModules G hG N
  obtain ⟨hiq, -⟩ := hi.2.2.2.1
  let sq' := IsPullback.of_hasPullback q ψ
  let i' := sq'.lift (s ≫ i) (supportedModulesProj Y' N')
    (by rw [Category.assoc, hiq]; exact sq.w)
  have hi' := hi.of_isPullback sq sq' (i' := i') (sq'.lift_snd _ _ _) (sq'.lift_fst _ _ _)
  obtain ⟨Θ', hΘ', hind⟩ :=
    hsec N' (isConicalSupportCondition_comapSupport G hG hN) _ _ i' hi'
  obtain ⟨Θ, hΘ⟩ := exists_sections_restriction_eq Y N hi
  obtain ⟨P, hP, hPι⟩ := exists_isEquivalence_supportedCoherent G hG hY N
  obtain ⟨J, hJ, hJι⟩ : ∃ J : (coCartesianSections (Limits.pullback.snd q ψ)
        (fst (smoothPoints Y' : SSet.{u + 1}) Δ[0]) : SSet.{u + 1}) ⟶
        coCartesianSections q (ψ ▷ Δ[0] ≫ fst _ _),
      IsIso J ∧ J ≫ (coCartesianSections q (ψ ▷ Δ[0] ≫ fst _ _)).ι =
        (coCartesianSections (Limits.pullback.snd q ψ) (fst _ _)).ι ≫
          (ihom _).map (Limits.pullback.fst q ψ) ▷ Δ[0] := by
    rw [whiskerRight_fst]
    exact exists_isIso_coCartesianSections_of_isPullback sq' hi.2.1 (fst _ _)
  have := hi.2.1.1
  have := quasicategory_coCartesianSections_of_innerFibration q
    (ψ ▷ (Δ[0] : SSet.{u + 1}) ≫ fst (smoothPoints Y : SSet.{u + 1}) Δ[0])
  let R := coCartesianSectionsRestrict q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) ψ
  have key : (smoothPoints Y' : SSet.{u + 1}) ◁ P ≫ supportedRestriction Y' N' ≫ s =
      ψ ▷ (supportedCoherent Y N : SSet.{u + 1}) ≫ supportedRestriction Y N := by
    ext d ⟨y, F⟩
    refine Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))
    · exact congrArg Subtype.val (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w d)
        ((supportedRestriction Y' N').app d (y, P.app d F)))
    · refine (congrArg (fun φ : (supportedModules Y' N' : SSet.{u + 1}) ⟶ moduleFamily k =>
        φ.app d ((supportedRestriction Y' N').app d (y, P.app d F))) hs).trans ?_
      refine Eq.trans ?_ (congrArg
        (fun φ : (dgPoints Y' : SSet.{u + 1}) ⊗ (QCoh Y : SSet.{u + 1}) ⟶ moduleFamily k =>
          φ.app d (y.1, F.1)) (whiskerLeft_underlyingPullback G))
      exact congrArg (fun z => (qcohEvaluation Y').app d (y.1, z))
        (ConcreteCategory.congr_hom (NatTrans.congr_app hPι d) F)
  have hcomp : Θ ≫ R = P ≫ Θ' ≫ J := by
    refine coCartesianSections_hom_ext ?_
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp only [R, Category.assoc, coCartesianSectionsRestrict, Subcomplex.lift_ι_assoc,
      whiskerRight_fst, reassoc_of% hJι, reassoc_of% hΘ, reassoc_of% hΘ']
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry]
    rw [MonoidalClosed.uncurry_pre, whisker_exchange_assoc, ← MonoidalClosed.uncurry_eq,
      MonoidalClosed.uncurry_curry, Category.assoc, sq'.lift_fst]
    exact (reassoc_of% key.symm) i
  refine ⟨Θ, hΘ, IsIndCompletion.of_comp_isEquivalence (e := R) ?_ ?_ ?_⟩
  · rw [hcomp]
    have hJ' : IsIndCompletion.{u} (Θ' ≫ J) :=
      hind.of_iso (Iso.refl _) (asIso J) (by simp)
    exact hJ'.equivalence_comp hP
  · have := hi.2.1.1
    have : Quasicategory Z := quasicategory_of_innerFibration q
    have := quasicategory_coCartesianSections_of_innerFibration q
      (fst (smoothPoints Y : SSet.{u + 1}) Δ[0])
    exact (isEquivalenceOver_coCartesianSectionsRestrict_of_isEquivalence hi.2.1 _
      (isEquivalence_smoothPointsMap G hG)).isEquivalence
  · intro K hK p _
    have hy := noetherian_isCoherent_smoothPoints hY
    obtain ⟨h, x, h₀, hh⟩ := hasColimitsOfShape_indSections hi hN (fun y => (hy y).1)
      (fun y => (hy y).2.2) (fun _ _ f φ hφ => tangentClassMap_bijective_of_smoothPoints Y
        (finiteType_zeroHomology_smoothPoints hY.2.1) hY.isQuasiSmoothAlgebra f φ hφ) hK p
    obtain ⟨c, hc, ha⟩ := exists_coconeCylinder_eq (p := p) h x h₀ hh.1
    rw [← hc, ← ha] at hh
    exact ⟨c, hh.sset⟩

end DerivedGeometry.Prestack

end
