import Canon.DerivedGeometry.ArtinStack
import Canon.DerivedGeometry.SupportedCoherent
import Canon.Lemmas.DerivedGeometry.BaseChange.Dictionary
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyLifts
import Canon.Lemmas.DerivedGeometry.MappingPrestack.SieveRestriction
import Canon.Lemmas.DerivedGeometry.QCohSections
import Canon.Lemmas.DerivedGeometry.SmoothDescent.Bridge
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothMapsLift
import Canon.Lemmas.InfinityCat.MarkedDescent.Homotopy

/-!
# Quasi-coherent sheaves as sections over the affines smooth over a prestack

When sheaves descend along the affines smooth over `Y` with the smooth maps between them, the
quasi-coherent sheaves on `Y` are the coCartesian sections of the modules over the smooth dg
points, and this carries a coherent sheaf with prescribed support to its restriction.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry*, I.3.1.5.

## Main results

* `DerivedGeometry.Prestack.descends_smoothPoints`: descent to the smooth dg points.
* `DerivedGeometry.Prestack.exists_isEquivalence_qcoh_sections_smoothPoints`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.MarkedPair (Descends baseAt sectionsAt sectionFamily exists_restrict
  exists_isIso_sectionsAt_of_isPullback)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] (Y : Prestack k)

/-- Sections descend to the smooth dg points when sheaves descend along the affines smooth over
the prestack with smooth maps. -/
theorem descends_smoothPoints
    (h : InfinityCat.IsEquivalence (diagramRestriction Y (smoothAffinesSmoothMaps Y).ι)) :
    Descends (moduleFamilyProj k)
      (baseAt (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1)) (smoothPoints Y).ι := by
  let a := (smoothAffinesSmoothMaps Y).ι
  have hr : Subcomplex.range (diagramPointsMap Y a) ≤ smoothPoints Y := by
    rintro d _ ⟨⟨⟨x, R⟩, hx⟩, rfl⟩
    exact fun e => x.2 e
  let e := Subcomplex.lift (diagramPointsMap Y a) hr
  have : IsIso e := by
    have : ∀ d, IsIso (e.app d) := fun d => (isIso_iff_bijective _).2
      ⟨fun x y hxy => Subtype.ext (Prod.ext (Subtype.ext (congrArg (fun z => z.1.1.1) hxy))
          (congrArg (fun z => z.1.1.2) hxy)),
        fun z => ⟨⟨(⟨z.1.1.1, fun e => z.2 e⟩, z.1.1.2), z.1.2⟩, rfl⟩⟩
    exact NatIso.isIso_of_isIso_app e
  obtain ⟨G, hG₀, hG⟩ := exists_equivalentPoints_lift_smoothAffinesSmoothMaps Y
  have h' := (isEquivalence_diagramRestriction_iff_of_lift Y a G hG₀ hG).1 h
  rw [← Subcomplex.lift_ι (diagramPointsMap Y a) hr] at h'
  exact Descends.of_comp_right
    (MarkedPair.descends_of_isIso (isCoCartesianFibration_moduleFamilyProj k).1 e) h'

/-- **Quasi-coherent sheaves are the coCartesian sections of the modules over the smooth dg
points**: a sheaf goes to the family of its values. -/
theorem exists_isEquivalence_qcoh_sections
    (hd : Descends (moduleFamilyProj k)
      (baseAt (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1)) (smoothPoints Y).ι) :
    ∃ E : (QCoh Y : SSet.{u + 1}) ⟶
        (coCartesianSections ((smoothPoints Y).fromPreimage (modulesOverPoints.proj Y))
          (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1}),
      InfinityCat.IsEquivalence E ∧
        MonoidalClosed.uncurry (E ≫ (coCartesianSections _ _).ι ≫ fst _ _) ≫
            ((smoothPoints Y).preimage (modulesOverPoints.proj Y)).ι ≫ modulesOverPoints.module Y =
          (smoothPoints Y).ι ▷ _ ≫ qcohEvaluation Y := by
  have := quasicategory_dgAlgebra k
  have hM := isCoCartesianFibration_moduleFamilyProj k
  let q := (smoothPoints Y).fromPreimage (modulesOverPoints.proj Y)
  let g := fst (smoothPoints Y : SSet.{u + 1}) (Δ[0] : SSet.{u + 1})
  let p₀ : (Δ[0] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have sq := (LeftLocalization.isPullback_fromPreimage (modulesOverPoints.proj Y)
    (smoothPoints Y)).paste_horiz (isPullback_modulesOverPoints Y)
  have hg : baseAt (smoothPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1) =
      (smoothPoints Y).ι ≫ baseAt (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [baseAt]
  obtain ⟨F, hF⟩ := exists_restrict (q := moduleFamilyProj k)
    (g := dgPoints.algebra Y ▷ NFin.{u + 1}) (t := NFin.pt.{u + 1} 1)
    (g' := smoothPoints.algebra Y ▷ NFin.{u + 1}) (t' := NFin.pt.{u + 1} 1) (smoothPoints Y).ι
    hg.symm
  obtain ⟨φ, hφ, hφf⟩ := exists_isIso_sectionsAt_of_isPullback sq hM g p₀
    (smoothPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1) (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [baseAt, g])
  let ι₀' := (sectionsAt q g p₀).ι
  have : IsIso ι₀' := ⟨Subcomplex.lift (𝟙 _) (range_le_fibre _ _ _
      (stdSimplex.isTerminalObj₀.hom_ext _ _)),
    (cancel_mono ι₀').1 (by rw [Category.assoc, Subcomplex.lift_ι, Category.comp_id,
      Category.id_comp]), Subcomplex.lift_ι _ _⟩
  have hφf' : (smoothPoints Y : SSet.{u + 1}) ◁ inv φ ≫ sectionFamily q g p₀ ≫
      ((smoothPoints Y).preimage (modulesOverPoints.proj Y)).ι ≫ modulesOverPoints.module Y =
        sectionFamily (moduleFamilyProj k) (smoothPoints.algebra Y ▷ NFin.{u + 1})
          (NFin.pt.{u + 1} 1) := by
    rw [← hφf, ← MonoidalCategory.whiskerLeft_comp_assoc, IsIso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  refine ⟨F ≫ inv φ ≫ ι₀', ?_, ?_⟩
  · have := MarkedPair.quasicategory_sectionsAt (q := moduleFamilyProj k)
      (g := smoothPoints.algebra Y ▷ NFin.{u + 1}) (t := NFin.pt.{u + 1} 1) hM.1
    have := quasicategory_of_iso (asIso (inv φ ≫ ι₀'))
    exact ((Descends.iff_isEquivalence hM.1 rfl hg hF).2 hd).comp
      (isEquivalence_of_isIso_map (inv φ ≫ ι₀'))
  · have hE : MonoidalClosed.uncurry ((F ≫ inv φ ≫ ι₀') ≫ (coCartesianSections q g).ι ≫ fst _ _) =
        (smoothPoints Y : SSet.{u + 1}) ◁ F ≫ (smoothPoints Y : SSet.{u + 1}) ◁ inv φ ≫
          sectionFamily q g p₀ := by
      simp only [Category.assoc, MonoidalClosed.uncurry_natural_left]
      rfl
    refine (congrArg (· ≫ ((smoothPoints Y).preimage (modulesOverPoints.proj Y)).ι ≫
      modulesOverPoints.module Y) hE).trans ?_
    simp only [Category.assoc]
    exact (congrArg ((smoothPoints Y : SSet.{u + 1}) ◁ F ≫ ·) hφf').trans hF

/-- A map to the coCartesian sections with these values carries a coherent sheaf with prescribed
support to its restriction. -/
theorem supportedCoherent_ι_comp_sections (N : SupportCondition Y)
    {E : (QCoh Y : SSet.{u + 1}) ⟶
      (coCartesianSections ((smoothPoints Y).fromPreimage (modulesOverPoints.proj Y))
        (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1})}
    (hE : MonoidalClosed.uncurry (E ≫ (coCartesianSections _ _).ι ≫ fst _ _) ≫
        ((smoothPoints Y).preimage (modulesOverPoints.proj Y)).ι ≫ modulesOverPoints.module Y =
      (smoothPoints Y).ι ▷ _ ≫ qcohEvaluation Y) :
    (supportedCoherent Y N).ι ≫ E ≫ (coCartesianSections _ _).ι ≫ fst _ _ =
      MonoidalClosed.curry (supportedRestriction Y N ≫
        (Subcomplex.homOfLE inf_le_left : (supportedModules Y N : SSet.{u + 1}) ⟶ _)) := by
  refine MonoidalClosed.uncurry_injective ?_
  rw [MonoidalClosed.uncurry_curry]
  have sq := (LeftLocalization.isPullback_fromPreimage (modulesOverPoints.proj Y)
    (smoothPoints Y)).paste_horiz (isPullback_modulesOverPoints Y)
  refine sq.hom_ext ?_ ?_
  · rw [MonoidalClosed.uncurry_natural_left, Category.assoc]
    refine (congrArg (_ ≫ ·) hE).trans ?_
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ qcohEvaluation Y)
      ((whisker_exchange _ _).trans (MonoidalCategory.tensorHom_def _ _).symm))).trans ?_
    change _ = supportedRestriction Y N ≫ (supportedModules Y N).ι ≫ modulesOverPoints.module Y
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ modulesOverPoints.module Y)
      (Subcomplex.lift_ι _ _)) |>.trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        ((Subcomplex.lift_ι_assoc _ _ _).trans (lift_snd _ _))))).symm
  · rw [← Category.assoc (supportedCoherent Y N).ι, uncurry_coCartesianSections_comp,
      whiskerLeft_fst, Category.assoc]
    exact (supportedRestriction_proj Y N).symm

/-- Quasi-coherent sheaves are these sections so that a coherent sheaf with prescribed support goes
to its restriction. -/
theorem exists_isEquivalence_qcoh_sections_smoothPoints (N : SupportCondition Y)
    (hd : Descends (moduleFamilyProj k)
      (baseAt (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1)) (smoothPoints Y).ι) :
    ∃ E : (QCoh Y : SSet.{u + 1}) ⟶
        (coCartesianSections ((smoothPoints Y).fromPreimage (modulesOverPoints.proj Y))
          (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1}),
      InfinityCat.IsEquivalence E ∧
        (supportedCoherent Y N).ι ≫ E ≫ (coCartesianSections _ _).ι ≫ fst _ _ =
          MonoidalClosed.curry (supportedRestriction Y N ≫
            (Subcomplex.homOfLE inf_le_left : (supportedModules Y N : SSet.{u + 1}) ⟶ _)) :=
  let ⟨E, hE, hEv⟩ := exists_isEquivalence_qcoh_sections Y hd
  ⟨E, hE, supportedCoherent_ι_comp_sections Y N hEv⟩

end DerivedGeometry.Prestack

end
