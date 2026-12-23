/-
The structure functors of nets satisfy their specifications.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.IdentitySectors
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.IdentityTwist
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.IdentityTwistRight
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.Vacuum
import Canon.FieldTheoryResults.ConformalNets.Functors

/-!
# Specifications of vacuum and identity sectors

Vacuum sectors with canonical unitaries form the vertical identity, and identity sectors read
through a collapse form left and right identities: morphisms of the latter lie over the
isomorphism and its fusion with identities and are maps of vacuum sectors under the twists.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.isVacuumFunctor`: the vertical identity.
* `FieldTheoryResults.ConformalNets.Operations.isLeftUnitFunctor`,
  `FieldTheoryResults.ConformalNets.Operations.isRightUnitFunctor`: the two identities.
-/

noncomputable section

open CategoryTheory ConformalNet VonNeumannAlgebra

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

namespace Operations

variable (O : Operations)

/-- **The vacuum sectors form the vertical identity.** -/
theorem isVacuumFunctor : IsVacuumFunctor O O.vacuumFunctor where
  map_eq f := ⟨_, rfl, rfl, (Category.comp_id _).trans (Category.id_comp _).symm,
    (O.exists_vacuumHom f).choose_spec.1, (O.exists_vacuumHom f).choose_spec.2.1,
    O.isVacuumMap_vacuumFunctor f⟩

/-- The twists of a family of twisted standard spaces carry maps of vacuum sectors to its
morphisms. -/
theorem Twisting.exists_vacuumMap {O : Operations} (T : O.Twisting) {X Y : DefectObj}
    (f : X ⟶ Y) :
    ∃ g : (O.vacuum X.defect).sector.space →L[ℂ] (O.vacuum Y.defect).sector.space,
      IsVacuumMap (X := (O.vacuum X.defect).sector.toBimodule)
          (X' := (O.vacuum Y.defect).sector.toBimodule) (f.iso.hom BiInterval.standard)
          (O.vacuumIso X.defect) (O.vacuumIso Y.defect) g ∧
        ∀ v, SectorHom.toCLM (T.functor.map f)
            (((O.vacuumIso X.defect).symm.trans (T.twist X.defect)) v) =
          ((O.vacuumIso Y.defect).symm.trans (T.twist Y.defect)) (g v) := by
  obtain ⟨W, hW⟩ := exists_isCanonicalUnitary (O.standard X.defect) (O.standard Y.defect)
    (f.iso.hom BiInterval.standard) (f.iso.bijective BiInterval.standard)
  refine ⟨(((O.vacuumIso X.defect).symm.trans W).trans
      (O.vacuumIso Y.defect)).toContinuousLinearEquiv,
    ⟨f.iso.bijective _, O.isBimoduleUnitary_vacuumIso _, O.isBimoduleUnitary_vacuumIso _, W, hW,
      fun v => congrArg (fun w => O.vacuumIso Y.defect (W w))
        ((O.vacuumIso X.defect).symm_apply_apply v)⟩, fun v => ?_⟩
  exact ((T.functor_map_spec f).2.2 hW _).trans
    (congrArg (T.twist Y.defect) ((O.vacuumIso Y.defect).symm_apply_apply _).symm)

/-- **The left identity sectors form the left identity.** -/
theorem isLeftUnitFunctor {Φ : ℝ → ℝ} (hΦ : Sector.IsLeftCollapse Φ)
    {u : ∀ {A B : FiniteNet} (D : Defect A B),
      (O.standard D).space ≃ₗᵢ[ℂ] (O.leftUnit D).sector.space}
    (hu : O.IsLeftTwist (isGapCollapse_of_isLeftCollapse hΦ) u) :
    IsLeftUnitFunctor O Φ (fun _ _ D => (O.vacuumIso D).symm.trans (u D))
      (O.leftTwisting hu).functor where
  isCollapse := hΦ
  twist := by
    refine ⟨fun D => ?_, fun {A A' B B' D D'} f => ?_⟩
    · obtain ⟨α, hα, hu₁, hu₂⟩ := hu D
      obtain ⟨α', hα', h₁, h₂⟩ := isLeftTwist_of_standard hα hu₁ hu₂
      have h {I J : BiInterval} (hI : I.IsUpper) (hJ : J.IsUpper) :=
        comp_upper_of_collapse hα'
          ((O.vacuumIso D).symm.trans (u D)).toContinuousLinearEquiv.toContinuousLinearMap
          (fun x => ContinuousLinearMap.ext (h₁ x)) (fun y => ContinuousLinearMap.ext (h₂ y)) hI hJ
      refine ⟨fun hI hJ l hl x v => DFunLike.congr_fun ((h hI hJ).1 l (fun t => ?_) x) v,
        fun hI hJ r hr y v => DFunLike.congr_fun ((h hI hJ).2 r hr y) v, fun hI hlo hhi x v => ?_⟩
      · exact (hl t).trans (congrArg Φ (by ring))
      · rw [← (O.vacuum D).sector.lower_incl hI BiInterval.isLower_standard_reverse hlo hhi,
          ← (O.leftUnit D).sector.lower_incl hI BiInterval.isLower_standard_reverse hlo hhi]
        exact h₂ _ v
    · obtain ⟨g, hg, hgv⟩ := (O.leftTwisting hu).exists_vacuumMap f
      exact ⟨(O.leftTwisting hu).functor.map f, (O.leftPairFunctor.map f).iso, g,
        rfl, rfl, (Category.comp_id _).trans (Category.id_comp _).symm,
        ((O.leftTwisting hu).functor_map_spec f).1, ((O.leftTwisting hu).functor_map_spec f).2.1,
        O.isFusedIso_compMap (X := identityFunctor.obj A) (Y := ⟨A, B, D⟩)
          (X' := identityFunctor.obj A') (Y' := ⟨A', B', D'⟩) rfl rfl (identityFunctor.map f.src) f
          (comp_eqToHom_refl _), hg, hgv⟩

/-- **The right identity sectors form the right identity.** -/
theorem isRightUnitFunctor {Φ : ℝ → ℝ} (hΦ : Sector.IsRightCollapse Φ)
    {v : ∀ {A B : FiniteNet} (D : Defect A B),
      (O.standard D).space ≃ₗᵢ[ℂ] (O.rightUnit D).sector.space}
    (hv : O.IsRightTwist (isGapCollapse_of_isLeftCollapse hΦ) v) :
    IsRightUnitFunctor O Φ (fun _ _ D => (O.vacuumIso D).symm.trans (v D))
      (O.rightTwisting hv).functor where
  exists_twist := by
    have hc := isGapCollapse_of_isLeftCollapse hΦ
    refine ⟨hc.1.mirror.standardEmb.comp BiInterval.standard.leftIncl,
      hc.1.mirror.standardEmb.compBlack BiInterval.standard.rightUnit,
      ⟨hΦ, fun t => ?_, fun t => ?_⟩, fun D => ?_, fun {A A' B B' D D'} f => ?_⟩
    · show - -Φ (-(-(t : ℝ) + 1 / 3)) = Φ ((t : ℝ) - 1 / 3)
      rw [neg_neg]
      congr 1
      ring
    · show - -Φ (-(-(BiInterval.standard.rightPart.sign * (t : ℝ) + (unitGap : ℝ)) + 1 / 3)) =
        Φ ((t : ℝ) + 1 / 3)
      rw [neg_neg, show BiInterval.standard.rightPart.sign = (1 : ℝ) from rfl, coe_unitGap]
      congr 1
      ring
    · obtain ⟨α, hα, hv₁, hv₂⟩ := hv D
      obtain ⟨α', hα', h₁, h₂⟩ := isRightTwist_of_standard hα hv₁ hv₂
      exact ⟨fun x w => (congrArg (fun z => ((O.vacuumIso D).symm.trans (v D))
          ((O.vacuum D).sector.upper _ BiInterval.isUpper_standard z w)) (hα'.2.1 x).symm).trans
            (h₁ _ w),
        fun y w => (congrArg (fun z => ((O.vacuumIso D).symm.trans (v D))
          ((O.vacuum D).sector.upper _ BiInterval.isUpper_standard z w)) (hα'.2.2 y).symm).trans
            (h₁ _ w), h₂⟩
    · obtain ⟨g, hg, hgv⟩ := (O.rightTwisting hv).exists_vacuumMap f
      exact ⟨(O.rightTwisting hv).functor.map f, (O.rightPairFunctor.map f).iso, g,
        rfl, rfl, (Category.comp_id _).trans (Category.id_comp _).symm,
        ((O.rightTwisting hv).functor_map_spec f).1, ((O.rightTwisting hv).functor_map_spec f).2.1,
        O.isFusedIso_compMap (X := ⟨A, B, D⟩) (Y := identityFunctor.obj B)
          (X' := ⟨A', B', D'⟩) (Y' := identityFunctor.obj B') rfl rfl f (identityFunctor.map f.tgt)
          (comp_eqToHom_refl _), hg, hgv⟩

end Operations

end FieldTheoryResults.ConformalNets

end
