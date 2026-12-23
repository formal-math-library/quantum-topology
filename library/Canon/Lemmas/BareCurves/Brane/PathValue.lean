/-
Lemmas only: the value of the curves between the zero section and the shifted conormal of a knot.
-/
import Canon.Lemmas.BareCurves.Brane.TubeCurves
import Canon.Lemmas.BareCurves.Brane.TubePart
import Canon.Lemmas.BareCurves.Brane.TubeValue
import Canon.Lemmas.BareCurves.ChainComp
import Canon.Lemmas.BareCurves.Tube.Count
import Canon.Lemmas.BareCurves.TubePath
import Canon.Lemmas.BareCurves.Value.LocalValue
import Canon.Lemmas.BareCurves.ValueTop
import Canon.Lemmas.FurtherProofs.SkeinCount.ConstantPerturbation

/-!
# The value of the curves between the zero section and the shifted conormal

The value does not change along the path of almost complex structures to that of a tube.  There the
curves lie in a standard tube, so the value is a combination of closed braids along the knot and in
the ring, with the coefficients of the tube.

## Main result

* `BareCurves.IsTubePath.exists_isValue`: the value at the start of the path.
-/

open Homfly hiding thickening
open AlgebraicTopology KnotContact Manifold Set SkeinCount Topology
open scoped ContDiff LaurentSeries

noncomputable section

namespace BareCurves

variable {K K₁ : SpaceKnot} {b g φ : ℝ → ℝ} {N N' : ℝ → Space} {β r κ h₀ A s δ : ℝ}
  {J : ℝ → EndoField Phase Phase} {V' : Set Phase} {ξ : Space → Space}
  {closes : C(Circle, OrientedFrameBundle (thickeningOrientation phaseRegion)) → Prop}
  {closes' : C(Circle, OrientedFrameBundle (thickeningOrientation tubeRegion)) → Prop}

/-- The annulus in the middle of the tube is compact. -/
theorem isCompact_tubeAnnulus :
    IsCompact {z : tube | z.1 1 = 0 ∧ z.1 2 = 0 ∧ ‖z.1 0‖ ∈ Icc 1 2} := by
  have h (k : Fin 3) : Continuous fun z : Fin 3 → ℂ => z k := continuous_apply k
  refine IsInducing.subtypeVal.isCompact_preimage'
    (K := {z : Fin 3 → ℂ | z 1 = 0 ∧ z 2 = 0 ∧ ‖z 0‖ ∈ Icc 1 2})
    (Metric.isCompact_of_isClosed_isBounded ((isClosed_eq (h 1) continuous_const).inter
      ((isClosed_eq (h 2) continuous_const).inter (isClosed_Icc.preimage (h 0).norm)))
        ((Metric.isBounded_closedBall (x := 0) (r := 2)).subset fun z hz => ?_)) fun z hz => ?_
  · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_two]
    intro k
    fin_cases k
    exacts [hz.2.2.2, by simp [hz.1], by simp [hz.2.1]]
  · rw [Subtype.range_val]
    exact ⟨⟨by linarith [hz.2.2.1], by linarith [hz.2.2.2]⟩, by simp [hz.1], by simp [hz.2.1]⟩

/-- The curves can be counted along the path. -/
theorem IsTubePath.isAdmissiblePath (hJ : IsTubePath K b g N N' φ K₁ β r κ h₀ A s δ J V')
    (h : IsConormalFrame K b g N N') (hcl : IsSpinTest closes) :
    IsAdmissiblePath closes phase J (phaseBrane K b g N N') where
  isSpinTest := hcl
  isSmoothFamily := hJ.isSmoothFamily
  isTamed := hJ.isTamed
  isLagrangianEmbedding := (isLagrangianEmbedding_phaseBrane h).1
  isClosed_range := (isLagrangianEmbedding_phaseBrane h).2.2
  exists_isLocalDiffeomorph := ⟨_, isLocalDiffeomorph_subtype_val (SkeinCount.thickening _)⟩
  exists_isRealVolumeForm t :=
    let ⟨Ω, hΩ⟩ := hJ.exists_isRealVolumeForm
    ⟨Ω t, hΩ t⟩
  exists_isSmoothEmbedding := ⟨Phase, _, _, inferInstance, id, .id⟩

/-- The value of the curves satisfies the relations at the nodes. -/
theorem IsPhaseValue.isCurveValue (h : IsConormalFrame K b g N N')
    (S : ChainSystem phasePart J (phaseBrane K b g N N')) {z : Scalarsˣ}
    (hz : (z : Scalars) = ↑rootVar - ↑rootVar⁻¹) {M P Φ} (hΦ : IsPhaseValue M P Φ) :
    IsCurveValue J (phaseBrane K b g N N') (thickeningOrientation phaseRegion)
      (S.value ![rootVar ^ M, framingVar] z 1 Φ) :=
  S.isCurveValue (isSmoothEmbedding_phaseBrane h) eventually_phasePart_eq' (hz ▸ hΦ.isSkeinValue)
    fun _ _ _ _ _ _ _ _ => rfl

/-- **The value of the curves** that wind `k` times around a knot, at the start of the path: a
combination of closed braids along the knot and in the ring, with the coefficients of the tube. -/
theorem IsTubePath.exists_isValue (hJ : IsTubePath K b g N N' φ K₁ β r κ h₀ A s δ J V')
    (h : IsConormalFrame K b g N N') (hφ : IsParameter K b φ K₁ β) (hξ : IsDualField K N N' ξ)
    (hcl : IsSpinTest closes) (hcl' : IsTubeTest K N N' b g φ K₁ β closes closes')
    {Ψ : YoungDiagram → YoungDiagram → ℚ⸨X⸩} (hΨ : IsTubeCount closes' Ψ) {z : Scalarsˣ}
    (hz : (z : Scalars) = ↑rootVar - ↑rootVar⁻¹) :
    ∃ r₀ > 0, ∀ r₁ ∈ Ioo 0 r₀, ∃ S : ChainSystem phasePart J (phaseBrane K b g N N'),
      IsSheetSystem K b g N N' ξ r₁ S ∧ ∀ {M P Φ}, IsPhaseValue M P Φ →
        ∀ {L T} (hT : IsTubularFamily L T), IsBackwards K N L →
        ∀ {k : ℕ} {H : Braid.BraidGroup k → Scalars}, IsBraidValue hT M H →
        k * (2 * Real.pi * β) ≤ A → ∀ m : ℤ, ∃ n₀ : ℤ, ∀ n ≤ n₀,
          ∀ (V : Type) [AddCommGroup V] [Module ℚ V] (π : CountSkein Annulus.region →+ V),
          (∀ x ∈ orderSubgroup Annulus.region (1 - n), π x = 0) →
          ∃ w : ℤ × Braid.BraidGroup k × Braid.BraidGroup k →₀ ℚ,
            IsValue closes (areaClass phase (k * (2 * Real.pi * β))) n phase (J 0)
              (fun u => π (S.value ![rootVar ^ M, framingVar] z 1 Φ (0, u)))
              (w.sum fun p q => q • π ((HahnSeries.single (-p.1) 1 * H p.2.1 : Scalars) •
                Annulus.braidClosure 1 framingVar⁻¹ _ p.2.2)) ∧
            (∀ p ∈ w.support, n ≤ p.1) ∧ ∀ χ, IsBraidCharacter k χ → ∀ μ ν : YoungDiagram,
              μ.card = k → ν.card = k → ∀ j < m, (pairCoeff χ w μ ν - Ψ μ ν).coeff j = 0 := by
  obtain ⟨r₀, hr₀, h1⟩ := exists_chainSystem_phaseBrane h hJ.isSmoothFamily hJ.isTamed hξ.1 hξ.2.1
    hξ.inner_eq
  obtain ⟨δ₁, hδ₁, h2⟩ := exists_forall_value_tubeMap h hφ hJ.scale_pos hJ.isTubeRadius hξ
    hJ.isTubeStructure
  obtain ⟨δ₂, hδ₂, h3⟩ := exists_isOpenPart_tube h hφ hJ.scale_pos hJ.isTubeRadius hJ.isOpen
    hJ.isTubeStructure hJ.mem
  refine ⟨min r₀ δ₁, lt_min hr₀ hδ₁, fun r₁ hr₁ => ?_⟩
  obtain ⟨S, hS⟩ := h1 r₁ ⟨hr₁.1, hr₁.2.trans_le (min_le_left _ _)⟩
  refine ⟨S, hS, fun {M P Φ} hΦ {L T} hT hL {k H} hH hk m => ?_⟩
  -- the standard tube
  obtain ⟨δ', hδ'⟩ := exists_between (lt_min hδ₁ hδ₂)
  obtain ⟨hV, σ', ψ, hσ', h4⟩ := h3 δ' ⟨hδ'.1, hδ'.2.trans_le (min_le_right _ _)⟩
  have hψ := h4 _ _ hcl'
  obtain ⟨n₀, h5⟩ := hΨ k m
  refine ⟨n₀, fun n hn V _ _ π hπ => ?_⟩
  have hp := hJ.isAdmissiblePath h hcl
  have hT' := fun (τ : ℝ → ℝ) (hτ : ContDiff ℝ ∞ τ) =>
    (hΦ.isCurveValue h (S.comp hτ) hz).map π
  simp only [S.value_comp] at hT'
  have h6 (q : ℝ × BareMap (range (phaseBrane K b g N N')))
      (hq : eulerCharacteristic q.2.carrier < n) :
      π (S.value ![rootVar ^ M, framingVar] z 1 Φ q) = 0 :=
    hπ _ (orderSubgroup_antitone _ (by omega) (hΦ.value_mem_orderSubgroup S hz q))
  -- the curves are confined
  obtain ⟨K₀, hK₀, ε, hε, h7⟩ := hJ.exists_isCompact
  have h8 (t) (ht : t ∈ Icc (0 : ℝ) 1) : IsConfined (L := range (phaseBrane K b g N N')) phase (J t)
      (areaClass phase (k * (2 * Real.pi * β))) n K₀ (k * (2 * Real.pi * β)) ε := by
    rintro u J' h1 h2 - ⟨B, hB, hu⟩
    have h3 := hB u h2.1 hu
    exact ⟨fun p => (h7 t ht u J' h1 h2 (h3.le.trans hk) p).1, h3.le⟩
  obtain ⟨Ω, hΩ⟩ := hJ.exists_isRealVolumeForm
  obtain ⟨d, hd⟩ := hp.exists_isLocalDiffeomorph
  obtain ⟨x, hx⟩ := BareCurves.exists_isValue hcl hJ.isSmoothFamily hJ.isTamed
    (isContinuousFamily_const hJ.isTamed) (fun _ => hp.isLagrangianEmbedding) hp.isClosed_range hd
    hΩ (w := id) .id hK₀ hε h8 (T := fun q => π (S.value ![rootVar ^ M, framingVar] z 1 Φ q)) hT' h6
  -- the value at the end of the path
  have h1' : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have : Nonempty (SkeinCount.thickening phaseRegion) :=
    ⟨⟨discInverse 0, mem_thickening_phaseRegion.2 (.inl (norm_shadow_discInverse_lt 0))⟩⟩
  have : Nonempty tube := ⟨⟨fun k => if k = 0 then 1 else 0, by simp [tube]; norm_num⟩⟩
  have h9 := IsValue.comp_push (hp.const 1) isSmoothRetract_self isSmoothRetract_opens hψ hK₀ hε
    (h8 1 h1') (isCompact_tubeAnnulus.image hψ.isLocalDiffeomorph.contMDiff.continuous)
    (image_subset_range _ _) (fun u hu _ ha p => ?_)
    (f := fun u => π (S.value ![rootVar ^ M, framingVar] z 1 Φ (1, u)))
    (hT' (fun _ => 1) contDiff_const) (fun u hu => h6 (1, u) hu) (hx 1 h1')
  swap
  · obtain ⟨y, hy⟩ := exists_tubeMap_eq h hφ hJ.scale_pos hJ.isTubeRadius δ' hJ.isTubeStructure hu
      (fun p => (h7 1 h1' u _ (fun p => isWithin_self (hJ.isTamed 1) ε _ _) hu (ha.le.trans hk)
        p).2.2 rfl) p
    exact ⟨y, ⟨hy.1, hy.2.1, hy.2.2.1⟩, hy.2.2.2⟩
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [show k * (2 * Real.pi * β) = k * (2 * Real.pi * Real.log 2 * (β / Real.log 2)) by
    field_simp] at h9
  obtain ⟨w, rfl, hw, hw'⟩ := h5 n hn _ _ _ σ' (by have := hJ.scale_pos; have := hφ.pos; positivity)
    hσ' V _ x h9 (fun e β₀ β₁ => π ((HahnSeries.single (-e) 1 * H β₀ : Scalars) •
      Annulus.braidClosure 1 framingVar⁻¹ _ β₁)) fun u β₀ β₁ hu hu' _ hb => congrArg π (h2 δ'
        ⟨hδ'.1, hδ'.2.trans_le (min_le_left _ _)⟩ hV r₁ ⟨hr₁.1, hr₁.2.trans_le (min_le_right _ _)⟩ S
          hS hψ hz hΦ hT hL hH u β₀ β₁ hu hu' hb)
  exact ⟨w, hx 0 ⟨le_rfl, zero_le_one⟩, hw, hw'⟩

end BareCurves
