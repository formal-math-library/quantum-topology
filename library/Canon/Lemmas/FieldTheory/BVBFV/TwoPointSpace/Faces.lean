/-
The points of the compactified pairs over the diagonal.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.GaugeChange.ModelChart
import Canon.Lemmas.FieldTheory.BVBFV.TwoPointSpace.Hausdorff
import Canon.Lemmas.FieldTheory.BVBFV.TwoPointSpace.SmoothForm

/-!
# The faces of the compactified pairs of points

Let `β : C → M × M` be the map of a Hausdorff manifold with corners to the pairs of points which has
the properties of a blow-up (`BVBFV.IsPairBlowDown`) and is injective over the pairs of distinct
points.  The points of `C` over the diagonal are determined.  Over a chart, `C` is the set of the
coordinates of nearby pairs up to translations along the boundary and scalings.  Over `(x, x)` lies
the sphere of directions if `x` is in the interior, and the compactified space of pairs of points of
the half space up to translations along the boundary and scalings if `x` is on the boundary.

## Main results

* `BVBFV.IsPairBlowDown.exists_quotient`: the manifold over a chart.
* `BVBFV.IsPairBlowDown.exists_fibre_homeomorph_sphere`,
  `BVBFV.IsPairBlowDown.exists_fibre_homeomorph_boundary`: the points over `(x, x)`.
* `BVBFV.TwoPointSpace.exists_quotient`, `BVBFV.TwoPointSpace.exists_fibre_homeomorph_sphere`,
  `BVBFV.TwoPointSpace.exists_fibre_homeomorph_boundary`: the case of the two-point space.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {x₀ : P.M}

/-- The model coordinates of the coordinates of a nearby pair have the same points. -/
theorem modelPair_nearbyModel {a : NearbyPair n} (ha : a ∈ nearbyScales n) :
    modelPair (nearbyModel a) = nearbyPairMap a := by
  have hD := (nearbyModel_denominator_pos ha).ne'
  have hw : ‖a.2.2.2.2‖ ≠ 0 := norm_ne_zero_iff.2 ha.2.2.1
  have hb : (nearbyModel a).1.1 0 * (nearbyModel a).1.2 = a.2.1 * (a.2.2.2.1 * ‖a.2.2.2.2‖) := by
    simp [nearbyModel, horizontalLift_apply_zero]
    field_simp
  have hu : (a.2.1 * (a.2.2.2.1 * ‖a.2.2.2.2‖)) • NormedSpace.normalize (nearbyModel a).2 =
      (a.2.1 * a.2.2.2.1) • a.2.2.2.2 := by
    rw [show NormedSpace.normalize (nearbyModel a).2 = ‖a.2.2.2.2‖⁻¹ • a.2.2.2.2 from
      NormedSpace.normalize_normalize _, smul_smul]
    congr 1
    field_simp
  rw [modelPair, hb, hu, nearbyPairMap_eq]
  simp only [nearbyModel, add_sub_cancel_right]
  simp only [smul_add, smul_smul, add_assoc]

/-- Model coordinates in the closed domain are coordinates of a nearby pair. -/
theorem toNearby_mem_nearbyScales {m : ModelPoint n} (hb : 0 ≤ m.1.1 0) (h0 : 0 ≤ m.1.2)
    (h1 : m.1.2 ≤ 1) (hu : m.2 ≠ 0) (hq : 0 ≤ (1 - m.1.2) * ‖m.2‖ + m.1.2 * m.2 0) :
    toNearby m ∈ nearbyScales n := by
  have hpos : 0 < ‖m.2‖ := norm_pos_iff.2 hu
  refine ⟨hb, h0, by simpa [toNearby] using hu, ?_, ?_, ?_⟩
  · simpa [toNearby] using h1
  · have e : ((toNearby m).2.2.1 + (toNearby m).2.2.2.1 • (toNearby m).2.2.2.2) 0 =
        ((1 - m.1.2) * ‖m.2‖ + m.1.2 * m.2 0) / ‖m.2‖ := by
      simp [toNearby, normalize_apply_zero]
      field_simp
    rw [e]
    exact div_nonneg hq hpos.le
  · rcases h0.eq_or_lt with h | h
    · left
      simp [toNearby, ← h]
    · exact Or.inr h

/-- The normalised coordinates of a nearby pair. -/
theorem toNearby_nearbyModel_mem {a : NearbyPair n} (ha : a ∈ nearbyScales n) :
    toNearby (nearbyModel a) ∈ nearbyScales n := by
  have hD := nearbyModel_denominator_pos ha
  obtain ⟨ht, hr, hw, hp, hq, -⟩ := ha
  have hW : 0 < ‖a.2.2.2.2‖ := norm_pos_iff.2 hw
  have hrW : 0 ≤ a.2.2.2.1 * ‖a.2.2.2.2‖ := mul_nonneg hr hW.le
  refine toNearby_mem_nearbyScales ?_ (div_nonneg hrW hD.le) ((div_le_one hD).2 (by linarith))
    (by simpa [nearbyModel] using hw) ?_
  · simp [nearbyModel, horizontalLift_apply_zero]
    positivity
  · have hq' : 0 ≤ a.2.2.1 0 + a.2.2.2.1 * a.2.2.2.2 0 := by simpa using hq
    have e : (1 - (nearbyModel a).1.2) * ‖(nearbyModel a).2‖ +
        (nearbyModel a).1.2 * (nearbyModel a).2 0 =
        (a.2.2.1 0 + a.2.2.2.1 * a.2.2.2.2 0) / (a.2.2.1 0 + a.2.2.2.1 * ‖a.2.2.2.2‖) := by
      simp only [nearbyModel]
      rw [NormedSpace.norm_normalize hw, normalize_apply_zero]
      field_simp
      ring
    rw [e]
    exact div_nonneg hq' hD.le

/-- Coordinates in normal form have the same points. -/
theorem toNearby_nearbyModel_mem_domain {a : NearbyPair n} (ha : a ∈ nearbyPairDomain P x₀) :
    toNearby (nearbyModel a) ∈ nearbyPairDomain P x₀ ∧
      nearbyPoints P x₀ (toNearby (nearbyModel a)) = nearbyPoints P x₀ a := by
  have ha' := nearbyPairDomain_subset _ ha
  have e : nearbyPairMap (toNearby (nearbyModel a)) = nearbyPairMap a := by
    rw [nearbyPairMap_toNearby, modelPair_nearbyModel ha']
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := toNearby_nearbyModel_mem ha'
  exact ⟨⟨h1, h2, h3, h4, h5, h6, by rw [e]; exact ha.2.2.2.2.2.2.1,
    by rw [e]; exact ha.2.2.2.2.2.2.2⟩, by simp only [nearbyPoints, e]⟩

/-- Normalised model coordinates are those of their coordinates of nearby pairs. -/
theorem nearbyModel_toNearby {m : ModelPoint n} (hu : ‖m.2‖ = 1) :
    nearbyModel (toNearby m) = m := by
  have hn : NormedSpace.normalize m.2 = m.2 := by simp [NormedSpace.normalize, hu]
  have hl : horizontalLift n (WithLp.toLp 2 fun i => m.1.1 i.succ) +
      m.1.1 0 • normalVector n = m.1.1 := horizontalLift_add_vertical m.1.1
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · simp only [nearbyModel, toNearby, hn, hu, mul_one]
    rw [add_assoc, smul_smul, ← add_smul, ← mul_add, sub_add_cancel, mul_one, hl]
  · simp [nearbyModel, toNearby, hn, hu]
  · simp [nearbyModel, toNearby, hn]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {C : Type*} [TopologicalSpace C] [ChartedSpace H C]
  {β : C → P.M × P.M}

/-- At positive scales the pair of points determines the model coordinates. -/
theorem nearbyModel_eq_of_nearbyPoints_eq {a b : NearbyPair n} (ha : a ∈ nearbyPairDomain P x₀)
    (hb : b ∈ nearbyPairDomain P x₀) (h : nearbyPoints P x₀ a = nearbyPoints P x₀ b)
    (hne : (nearbyPoints P x₀ a).1 ≠ (nearbyPoints P x₀ a).2) : nearbyModel a = nearbyModel b := by
  obtain ⟨ht, hr⟩ := pos_of_nearbyPoints_ne ha hne
  obtain ⟨ht', hr'⟩ := pos_of_nearbyPoints_ne hb (h ▸ hne)
  rw [← pairModel_nearbyPairMap ht hr, ← pairModel_nearbyPairMap ht' hr']
  rw [← extChartAt_prod_symm_nearbyPairMap, ← extChartAt_prod_symm_nearbyPairMap] at h
  exact congrArg _ ((extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀)).symm.injOn
    (nearbyPairMap_mem_target ha) (nearbyPairMap_mem_target hb) h)

/-- The shape of a nearby pair in its model coordinates. -/
theorem pairShape_eq_nearbyModel {a : NearbyPair n} (ha : a ∈ nearbyScales n) :
    pairShape a = ((nearbyModel a).2, 1 - (nearbyModel a).1.2) := by
  have hD := (nearbyModel_denominator_pos ha).ne'
  refine Prod.ext rfl ?_
  simp only [pairShape, nearbyModel]
  field_simp
  ring

/-- Coordinates of nearby pairs have the same model coordinates if they differ by a translation of
the base point along the boundary and by changes of the scales. -/
theorem nearbyModel_eq_iff {a b : NearbyPair n} (ha : a ∈ nearbyScales n)
    (hb : b ∈ nearbyScales n) : nearbyModel a = nearbyModel b ↔ IsRescaled a b := by
  constructor
  · intro h
    have hp : nearbyPairMap b = nearbyPairMap a := by
      rw [← modelPair_nearbyModel ha, ← modelPair_nearbyModel hb, h]
    have hab : a.2.1 * a.2.2.2.1 = 0 ↔ b.2.1 * b.2.2.2.1 = 0 := by
      rw [← TwoPointPiece.nearbyPairMap_fst_eq_snd_iff ha.2.2.1,
        ← TwoPointPiece.nearbyPairMap_fst_eq_snd_iff hb.2.2.1, hp]
    by_cases h0 : a.2.1 * a.2.2.2.1 = 0
    · exact isRescaled_of_pairShape_eq ha hb h0 (hab.1 h0) hp (by
        rw [pairShape_eq_nearbyModel ha, pairShape_eq_nearbyModel hb, h])
    · have h0' := h0 ∘ hab.2
      exact isRescaled_of_nearbyPairMap_eq (lt_of_le_of_ne ha.1 (left_ne_zero_of_mul h0).symm)
        (lt_of_le_of_ne ha.2.1 (right_ne_zero_of_mul h0).symm)
        (lt_of_le_of_ne hb.1 (left_ne_zero_of_mul h0').symm)
        (lt_of_le_of_ne hb.2.1 (right_ne_zero_of_mul h0').symm) hp
  · intro h
    have hs := h.pairShape_eq
    rw [pairShape_eq_nearbyModel ha, pairShape_eq_nearbyModel hb] at hs
    obtain ⟨hs1, hs2⟩ := Prod.ext_iff.1 hs
    refine Prod.ext (Prod.ext ?_ (sub_right_injective hs2.symm)) hs1.symm
    obtain ⟨hfoot, κ, μ, hκ, hμ, ht, h0, hw, hr⟩ := h
    have e (c : NearbyPair n) : (nearbyModel c).1.1 = horizontalLift n (footPoint c) +
        (c.2.1 * c.2.2.1 0) • EuclideanSpace.single 0 1 +
        (c.2.1 * (c.2.2.2.1 * ‖c.2.2.2.2‖)) • EuclideanSpace.single 0 1 := by
      rw [← nearbyPairMap_fst_eq, nearbyPairMap_eq]
      rfl
    have e1 : a.2.1 * a.2.2.1 0 = b.2.1 * b.2.2.1 0 := by
      rw [ht, h0]
      ring
    have e2 : a.2.1 * (a.2.2.2.1 * ‖a.2.2.2.2‖) = b.2.1 * (b.2.2.2.1 * ‖b.2.2.2.2‖) := by
      rw [ht, hw, norm_smul, Real.norm_of_nonneg hμ.le, ← mul_assoc b.2.2.2.1, hr]
      ring
    rw [e, e, hfoot, e1, e2]

/-- Coordinates over a point of the diagonal. -/
theorem toNearby_mem_nearbyPairDomain {x : P.M}
    (hx : x ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source) {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1)
    (hκ : extChartAt (𝓡∂ (n + 1)) x₀ x 0 * κ = 0) {u : Coord n} (hu : ‖u‖ = 1)
    (hq : 0 ≤ 1 - κ + κ * u 0) :
    toNearby ((extChartAt (𝓡∂ (n + 1)) x₀ x, κ), u) ∈ nearbyPairDomain P x₀ ∧
      nearbyPoints P x₀ (toNearby ((extChartAt (𝓡∂ (n + 1)) x₀ x, κ), u)) = (x, x) := by
  set φ := extChartAt (𝓡∂ (n + 1)) x₀
  have hr : 0 ≤ φ x 0 := by
    have := extChartAt_target_subset_range x₀ (φ.map_source hx)
    rwa [range_modelWithCornersEuclideanHalfSpace] at this
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu
  obtain ⟨a, b, c, d, e, f⟩ := toNearby_mem_nearbyScales (m := ((φ x, κ), u)) hr h0 h1 hu0
    (by simpa [hu] using hq)
  have hp : nearbyPairMap (toNearby ((φ x, κ), u)) = (φ x, φ x) := by
    simp [nearbyPairMap_toNearby, modelPair, hκ]
  refine ⟨⟨a, b, c, d, e, f, ?_, ?_⟩, ?_⟩
  · rw [hp]
    exact φ.map_source hx
  · rw [hp]
    exact φ.map_source hx
  · simp only [nearbyPoints, hp]
    rw [φ.left_inv hx]

/-- Model coordinates over a point of the diagonal. -/
theorem eq_of_nearbyPoints_toNearby {x : P.M} {m : ModelPoint n} (hu : ‖m.2‖ = 1)
    (hm : toNearby m ∈ nearbyPairDomain P x₀)
    (h : nearbyPoints P x₀ (toNearby m) = (x, x)) :
    m.1.1 = extChartAt (𝓡∂ (n + 1)) x₀ x ∧ extChartAt (𝓡∂ (n + 1)) x₀ x 0 * m.1.2 = 0 := by
  set φ := extChartAt (𝓡∂ (n + 1)) x₀
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  have e1 : (modelPair m).1 = φ x := by
    rw [← nearbyPairMap_toNearby]
    exact (φ.right_inv hm.2.2.2.2.2.2.1).symm.trans (congrArg φ h1)
  have e2 : (modelPair m).2 = φ x := by
    rw [← nearbyPairMap_toNearby]
    exact (φ.right_inv hm.2.2.2.2.2.2.2).symm.trans (congrArg φ h2)
  have hn : NormedSpace.normalize m.2 ≠ 0 := by
    simpa using norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)
  have h0 : m.1.1 0 * m.1.2 = 0 := by
    have := e2.trans e1.symm
    simp only [modelPair, add_eq_left, smul_eq_zero, or_iff_left hn] at this
    exact this
  have h3 : m.1.1 = φ x := by simpa [modelPair, h0] using e1
  exact ⟨h3, by rw [← h3, h0]⟩

/-- Two maps that are continuous on sets and inverse there give a homeomorphism of the sets. -/
theorem exists_homeomorph_of_continuousOn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} {t : Set Y} {f : X → Y} {g : Y → X} (hf : ContinuousOn f s)
    (hg : ContinuousOn g t) (hst : ∀ x ∈ s, f x ∈ t ∧ g (f x) = x)
    (hts : ∀ y ∈ t, g y ∈ s ∧ f (g y) = y) : ∃ e : s ≃ₜ t, ∀ x, (e x : Y) = f x :=
  ⟨{  toFun := fun x => ⟨f x, (hst x x.2).1⟩
      invFun := fun y => ⟨g y, (hts y y.2).1⟩
      left_inv := fun x => Subtype.ext (hst x x.2).2
      right_inv := fun y => Subtype.ext (hts y y.2).2
      continuous_toFun := (continuousOn_iff_continuous_domRestrict.1 hf).subtype_mk _
      continuous_invFun := (continuousOn_iff_continuous_domRestrict.1 hg).subtype_mk _ },
    fun _ => rfl⟩

namespace IsPairBlowDown

/-- A local lift of the pairs of points to the manifold. -/
theorem exists_local_lift (h : IsPairBlowDown J β) {a : NearbyPair n}
    (ha : a ∈ nearbyPairDomain P x₀) : ∃ (U : Set (NearbyPair n)) (q : NearbyPair n → C),
      IsOpen U ∧ a ∈ U ∧ ContinuousOn q (U ∩ nearbyPairDomain P x₀) ∧
        ∀ b ∈ U ∩ nearbyPairDomain P x₀, β (q b) = nearbyPoints P x₀ b := by
  by_cases h0 : a.2.1 * a.2.2.2.1 = 0
  · obtain ⟨c, U, ν, hU, haU, hν, hνD⟩ := h.exists_lift x₀ a ha h0
    exact ⟨U, fun b => (extChartAt J c).symm (ν b), hU, haU, (continuousOn_extChartAt_symm c).comp
      (hν.continuousOn.mono inter_subset_left) fun b hb => (hνD b hb).1, fun b hb => (hνD b hb).2⟩
  · have hne := nearbyPoints_fst_ne_snd ha (lt_of_le_of_ne ha.1 (left_ne_zero_of_mul h0).symm)
      (lt_of_le_of_ne ha.2.1 (right_ne_zero_of_mul h0).symm)
    obtain ⟨V, ℓ, hV, haV, hℓ, hβℓ⟩ := h.exists_inverse _ hne
    obtain ⟨U, hU, hUV⟩ := continuousOn_iff'.1 (continuousOn_nearbyPoints (P := P) x₀) V hV
    have hsub : ∀ b ∈ U ∩ nearbyPairDomain P x₀, nearbyPoints P x₀ b ∈ V := fun b hb =>
      (hUV.ge hb).1
    refine ⟨U, fun b => ℓ (nearbyPoints P x₀ b), hU, (hUV.le ⟨haV, ha⟩).1, ?_, fun b hb =>
      hβℓ _ (hsub b hb)⟩
    exact (ContinuousOn.comp (t := V) (fun y hy => (hℓ y hy).continuousAt.continuousWithinAt)
      ((continuousOn_nearbyPoints x₀).mono inter_subset_right) hsub)

/-- Over a chart the points of the manifold have coordinates of nearby pairs, continuous near a
given point. -/
theorem exists_coordinates (h : IsPairBlowDown J β) {c : C}
    (hc : β c ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source ×ˢ (extChartAt (𝓡∂ (n + 1)) x₀).source) :
    ∃ τ : C → NearbyPair n, ∀ᶠ y in 𝓝 c, ContinuousAt τ y ∧ τ y ∈ nearbyPairDomain P x₀ ∧
      nearbyPoints P x₀ (τ y) = β y := by
  set φ := extChartAt (𝓡∂ (n + 1)) x₀
  have hO : IsOpen (φ.source ×ˢ φ.source) :=
    (isOpen_extChartAt_source x₀).prod (isOpen_extChartAt_source x₀)
  have hβ (y : C) : ContinuousAt β y := h.contMDiff.continuous.continuousAt
  by_cases hne : (β c).1 = (β c).2
  · obtain ⟨x₁, U, σ, hU, hcU, hσ, hσD⟩ := h.exists_section c hne
    have hct := mem_extChartAt_target (I := J) c
    obtain ⟨ha, hap⟩ := hσD _ ⟨hcU, hct⟩
    rw [extChartAt_to_inv] at hap
    have h0 : (σ (extChartAt J c c)).2.1 * (σ (extChartAt J c c)).2.2.2.1 = 0 := by
      by_contra h0
      exact nearbyPoints_fst_ne_snd ha (lt_of_le_of_ne ha.1 (left_ne_zero_of_mul h0).symm)
        (lt_of_le_of_ne ha.2.1 (right_ne_zero_of_mul h0).symm) (by rw [hap]; exact hne)
    obtain ⟨G, R, V, hV, haV, -, hR, hGR, hRD⟩ := exists_nearbyLift (x₀ := x₀)
      (O := φ.source ×ˢ φ.source) (fun z hz => hz) ⟨ha, by rw [mem_preimage, hap]; exact hc⟩ h0
    have hτ : ContinuousAt (fun y => σ (extChartAt J c y)) c :=
      (hσ.continuousOn.continuousAt (hU.mem_nhds hcU)).comp (continuousAt_extChartAt c)
    refine ⟨fun y => R (σ (extChartAt J c y)), ?_⟩
    filter_upwards [extChartAt_source_mem_nhds (I := J) c,
      (continuousAt_extChartAt (I := J) c).preimage_mem_nhds (hU.mem_nhds hcU),
      hτ.preimage_mem_nhds (hV.mem_nhds haV), (hβ c).preimage_mem_nhds (hO.mem_nhds hc)]
      with y hys hyU hyV hyO
    obtain ⟨hy, hyp⟩ := hσD _ ⟨hyU, (extChartAt J c).map_source hys⟩
    rw [(extChartAt J c).left_inv hys] at hyp
    obtain ⟨hRy, -, hev⟩ := hRD _ ⟨hyV, hy, by rw [mem_preimage, hyp]; exact hyO⟩
    refine ⟨hR.continuous.continuousAt.comp ((hσ.continuousOn.continuousAt
      (hU.mem_nhds hyU)).comp (continuousAt_extChartAt' hys)), hRy.1, ?_⟩
    have hr : nearbyPairMap (σ (extChartAt J c y)) ∈ range ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) := by
      rw [ModelWithCorners.range_prod]
      exact nearbyPairMap_mem_range (nearbyPairDomain_subset _ hy)
    obtain ⟨e1, e2⟩ := hev.self_of_nhdsWithin hr
    have hyO' : nearbyPoints P x₁ (σ (extChartAt J c y)) ∈ φ.source ×ˢ φ.source := by
      rw [hyp]
      exact hyO
    rw [← hyp]
    simp only [nearbyPoints, hGR _ hyV]
    exact Prod.ext ((congrArg φ.symm e1).trans (φ.left_inv hyO'.1))
      ((congrArg φ.symm e2).trans (φ.left_inv hyO'.2))
  · have h1 (y : C) (hy : β y ∈ φ.source ×ˢ φ.source) :
        ContinuousAt (fun y => (φ (β y).1, φ (β y).2)) y :=
      (ContinuousAt.comp (f := fun y => (β y).1) (continuousAt_extChartAt' hy.1) (hβ y).fst).prodMk
        (ContinuousAt.comp (f := fun y => (β y).2) (continuousAt_extChartAt' hy.2) (hβ y).snd)
    have hmem : ∀ p : P.M × P.M, p ∈ φ.source ×ˢ φ.source → p.1 ≠ p.2 →
        (φ p.1, φ p.2).1 ≠ (φ p.1, φ p.2).2 ∧
          (φ p.1, φ p.2).1 0 + ‖(φ p.1, φ p.2).2 - (φ p.1, φ p.2).1‖ ≠ 0 ∧
          toNearby (pairModel (φ p.1, φ p.2)) ∈ nearbyPairDomain P x₀ ∧
          nearbyPoints P x₀ (toNearby (pairModel (φ p.1, φ p.2))) = p := fun p hp hpne => by
      obtain ⟨⟨⟨-, hb⟩, k0, k1, -, hu, hq⟩, hden, hne'⟩ := pairModel_chart_mem (U := univ) (ε := 2)
        ⟨hp.1, hp.2, mem_univ _, Or.inr one_lt_two⟩ hpne
      rw [range_modelWithCornersEuclideanHalfSpace] at hb
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := toNearby_mem_nearbyScales hb k0 k1 hu hq
      have hm : nearbyPairMap (toNearby (pairModel (φ p.1, φ p.2))) = (φ p.1, φ p.2) := by
        rw [nearbyPairMap_toNearby, modelPair_pairModel hden.ne']
      refine ⟨hne', hden.ne', ⟨a1, a2, a3, a4, a5, a6, ?_, ?_⟩, ?_⟩
      · rw [hm]
        exact φ.map_source hp.1
      · rw [hm]
        exact φ.map_source hp.2
      · simp only [nearbyPoints, hm]
        rw [φ.left_inv hp.1, φ.left_inv hp.2]
    refine ⟨fun y => toNearby (pairModel (φ (β y).1, φ (β y).2)), ?_⟩
    filter_upwards [(hβ c).preimage_mem_nhds (hO.mem_nhds hc),
      (hβ c).preimage_mem_nhds (isClosed_diagonal.isOpen_compl.mem_nhds hne)] with y hy hyne
    obtain ⟨g1, g2, g3⟩ := hmem _ hy hyne
    refine ⟨ContinuousAt.comp (g := toNearby) (contDiffAt_toNearby ?_).continuousAt
      (ContinuousAt.comp (g := pairModel) (contDiffAt_pairModel g1 g2).continuousAt (h1 y hy)), g3⟩
    simpa [pairModel] using sub_ne_zero.2 (Ne.symm g1)

variable [T2Space C]

/-- Lifts of the pairs of points agree at the limits. -/
theorem eq_of_lifts (hinj : InjOn β (β ⁻¹' {z | z.1 ≠ z.2})) {f g : NearbyPair n → C}
    {a : NearbyPair n} (ha : a ∈ nearbyPairDomain P x₀)
    (hf : ContinuousWithinAt f (nearbyPairDomain P x₀) a)
    (hg : ContinuousWithinAt g (nearbyPairDomain P x₀) a)
    (hfg : ∀ᶠ b in 𝓝[nearbyPairDomain P x₀] a, β (f b) = nearbyPoints P x₀ b ∧
      β (g b) = nearbyPoints P x₀ b) : f a = g a := by
  obtain ⟨hlim, hpos⟩ := eventually_scalesUp P x₀ ha
  refine tendsto_nhds_unique (hf.tendsto.comp hlim) ((hg.tendsto.comp hlim).congr' ?_)
  filter_upwards [hlim.eventually hfg, hlim.eventually self_mem_nhdsWithin, hpos] with ε h1 h2 h3
  have hne := nearbyPoints_fst_ne_snd h2 h3.1 h3.2
  exact (hinj (by rw [mem_preimage, h1.1]; exact hne) (by rw [mem_preimage, h1.2]; exact hne)
    (h1.1.trans h1.2.symm)).symm

/-- The coordinates of nearby pairs map continuously to the manifold, over the pairs of points. -/
theorem exists_nearbyPoint (h : IsPairBlowDown J β) (hinj : InjOn β (β ⁻¹' {z | z.1 ≠ z.2}))
    (x₀ : P.M) : ∃ Q : NearbyPair n → C, ContinuousOn Q (nearbyPairDomain P x₀) ∧
      ∀ a ∈ nearbyPairDomain P x₀, β (Q a) = nearbyPoints P x₀ a := by
  have : Nonempty C := by
    obtain ⟨hm, -⟩ := toNearby_mem_nearbyPairDomain (x₀ := x₀) (mem_extChartAt_source x₀) le_rfl
      zero_le_one (mul_zero _) (u := EuclideanSpace.single 0 1) (by simp) (by simp)
    obtain ⟨-, q, -⟩ := h.exists_local_lift hm
    exact ⟨q 0⟩
  choose! U q hU haU hq hqβ using fun a (ha : a ∈ nearbyPairDomain P x₀) => h.exists_local_lift ha
  have hmem : ∀ a ∈ nearbyPairDomain P x₀, ∀ b ∈ U a ∩ nearbyPairDomain P x₀,
      ContinuousWithinAt (q a) (nearbyPairDomain P x₀) b ∧
        ∀ᶠ d in 𝓝[nearbyPairDomain P x₀] b, β (q a d) = nearbyPoints P x₀ d := fun a ha b hb => by
    have hn : U a ∩ nearbyPairDomain P x₀ ∈ 𝓝[nearbyPairDomain P x₀] b :=
      inter_mem (mem_nhdsWithin_of_mem_nhds ((hU a ha).mem_nhds hb.1)) self_mem_nhdsWithin
    exact ⟨(hq a ha b hb).mono_of_mem_nhdsWithin hn, eventually_of_mem hn (hqβ a ha)⟩
  have key : ∀ a ∈ nearbyPairDomain P x₀, EqOn (fun b => q b b) (q a)
      (U a ∩ nearbyPairDomain P x₀) := fun a ha b hb => by
    obtain ⟨h1, h2⟩ := hmem b hb.2 b ⟨haU b hb.2, hb.2⟩
    obtain ⟨h3, h4⟩ := hmem a ha b hb
    exact eq_of_lifts hinj hb.2 h1 h3 (h2.and h4)
  refine ⟨fun a => q a a, fun a ha => ?_, fun a ha => hqβ a ha a ⟨haU a ha, ha⟩⟩
  have hn : U a ∩ nearbyPairDomain P x₀ ∈ 𝓝[nearbyPairDomain P x₀] a :=
    inter_mem (mem_nhdsWithin_of_mem_nhds ((hU a ha).mem_nhds (haU a ha))) self_mem_nhdsWithin
  exact (hmem a ha a ⟨haU a ha, ha⟩).1.congr_of_eventuallyEq (eventually_of_mem hn (key a ha))
    rfl

/-- Continuous coordinates of nearby pairs undo the map from these. -/
theorem eventually_nearbyPoint_eq (h : IsPairBlowDown J β)
    (hinj : InjOn β (β ⁻¹' {z | z.1 ≠ z.2})) {Q : NearbyPair n → C}
    (hQ : ContinuousOn Q (nearbyPairDomain P x₀))
    (hQβ : ∀ a ∈ nearbyPairDomain P x₀, β (Q a) = nearbyPoints P x₀ a) {c : C}
    {τ : C → NearbyPair n} (hτ : ∀ᶠ y in 𝓝 c, ContinuousAt τ y ∧ τ y ∈ nearbyPairDomain P x₀ ∧
      nearbyPoints P x₀ (τ y) = β y) : ∀ᶠ y in 𝓝 c, Q (τ y) = y := by
  filter_upwards [eventually_eventually_nhds.2 hτ] with y hy
  obtain ⟨h1, h2, -⟩ := hy.self_of_nhds
  have : (𝓝[β ⁻¹' {z | z.1 ≠ z.2}] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (h.dense y)
  have hlim : Tendsto (fun z => Q (τ z)) (𝓝 y) (𝓝 (Q (τ y))) :=
    (hQ _ h2).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h1, hy.mono fun z hz => hz.2.1⟩)
  refine tendsto_nhds_unique (hlim.mono_left (nhdsWithin_le_nhds (s := β ⁻¹' {z | z.1 ≠ z.2})))
    ((tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hy, self_mem_nhdsWithin] with z hz hzne
  have e : β (Q (τ z)) = β z := (hQβ _ hz.2.1).trans hz.2.2
  exact (hinj (by rw [mem_preimage, e]; exact hzne) hzne e).symm

omit [T2Space C] in
/-- Continuous coordinates at the point with given coordinates have the same model coordinates. -/
theorem nearbyModel_coordinates_eq {Q : NearbyPair n → C}
    (hQ : ContinuousOn Q (nearbyPairDomain P x₀))
    (hQβ : ∀ a ∈ nearbyPairDomain P x₀, β (Q a) = nearbyPoints P x₀ a) {a : NearbyPair n}
    (ha : a ∈ nearbyPairDomain P x₀) {τ : C → NearbyPair n}
    (hτ : ∀ᶠ y in 𝓝 (Q a), ContinuousAt τ y ∧ τ y ∈ nearbyPairDomain P x₀ ∧
      nearbyPoints P x₀ (τ y) = β y) : nearbyModel (τ (Q a)) = nearbyModel a := by
  obtain ⟨hlim, hpos⟩ := eventually_scalesUp P x₀ ha
  obtain ⟨h1, h2, -⟩ := hτ.self_of_nhds
  have hQl := (hQ a ha).tendsto.comp hlim
  have hc {b : NearbyPair n} (hb : b ∈ nearbyPairDomain P x₀) : ContinuousAt nearbyModel b :=
    (contDiffAt_nearbyModel (nearbyPairDomain_subset _ hb)).continuousAt
  refine tendsto_nhds_unique (((hc h2).tendsto.comp h1.tendsto).comp hQl)
    (((hc ha).tendsto.comp (hlim.mono_right nhdsWithin_le_nhds)).congr' ?_)
  filter_upwards [hQl.eventually hτ, hlim.eventually self_mem_nhdsWithin, hpos] with ε e1 e2 e3
  exact nearbyModel_eq_of_nearbyPoints_eq e2 e1.2.1 ((hQβ _ e2).symm.trans e1.2.2.symm)
    (nearbyPoints_fst_ne_snd e2 e3.1 e3.2)

/-- **The compactified pairs of points in a chart.**  Over the chart at `x₀` the manifold is
homeomorphic to the set of all model coordinates `((b, κ), u)` with `u` a unit vector. -/
theorem exists_model (h : IsPairBlowDown J β) (hinj : InjOn β (β ⁻¹' {z | z.1 ≠ z.2})) (x₀ : P.M) :
    ∃ (f : C → ModelPoint n) (g : ModelPoint n → C),
      ContinuousOn f (β ⁻¹' ((extChartAt (𝓡∂ (n + 1)) x₀).source ×ˢ
        (extChartAt (𝓡∂ (n + 1)) x₀).source)) ∧
      ContinuousOn g {m | ‖m.2‖ = 1 ∧ toNearby m ∈ nearbyPairDomain P x₀} ∧
      (∀ c, β c ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source ×ˢ (extChartAt (𝓡∂ (n + 1)) x₀).source →
        ‖(f c).2‖ = 1 ∧ toNearby (f c) ∈ nearbyPairDomain P x₀ ∧
          nearbyPoints P x₀ (toNearby (f c)) = β c ∧ g (f c) = c) ∧
      ∀ m, ‖m.2‖ = 1 → toNearby m ∈ nearbyPairDomain P x₀ →
        β (g m) = nearbyPoints P x₀ (toNearby m) ∧ f (g m) = m := by
  set φ := extChartAt (𝓡∂ (n + 1)) x₀
  obtain ⟨Q, hQ, hQβ⟩ := h.exists_nearbyPoint hinj x₀
  choose! τ hτ using fun (c : C) (hc : β c ∈ φ.source ×ˢ φ.source) => h.exists_coordinates hc
  have hO : IsOpen (φ.source ×ˢ φ.source) :=
    (isOpen_extChartAt_source x₀).prod (isOpen_extChartAt_source x₀)
  have hscale {a : NearbyPair n} (ha : a ∈ nearbyPairDomain P x₀) : a ∈ nearbyScales n :=
    nearbyPairDomain_subset _ ha
  have hmodel {a : NearbyPair n} (ha : a ∈ nearbyPairDomain P x₀) :
      ContinuousAt nearbyModel a := (contDiffAt_nearbyModel (hscale ha)).continuousAt
  have hsource {a : NearbyPair n} (ha : a ∈ nearbyPairDomain P x₀) :
      nearbyPoints P x₀ a ∈ φ.source ×ˢ φ.source :=
    ⟨φ.map_target ha.2.2.2.2.2.2.1, φ.map_target ha.2.2.2.2.2.2.2⟩
  have hN {a : NearbyPair n} (ha : a ∈ nearbyPairDomain P x₀) := toNearby_nearbyModel_mem_domain ha
  have hu (a : NearbyPair n) (ha : a ∈ nearbyPairDomain P x₀) : ‖(nearbyModel a).2‖ = 1 :=
    NormedSpace.norm_normalize ha.2.2.1
  have hto {m : ModelPoint n} (hm : ‖m.2‖ = 1) : ContinuousAt toNearby m :=
    (contDiffAt_toNearby (norm_ne_zero_iff.1 (by rw [hm]; exact one_ne_zero))).continuousAt
  have hQN {a : NearbyPair n} (ha : a ∈ nearbyPairDomain P x₀) :
      Q (toNearby (nearbyModel a)) = Q a := by
    refine eq_of_lifts (f := fun a => Q (toNearby (nearbyModel a))) hinj ha ?_ (hQ a ha)
      (eventually_of_mem self_mem_nhdsWithin fun b hb => ⟨?_, hQβ b hb⟩)
    · have h1 : ContinuousAt (fun a => toNearby (nearbyModel a)) a :=
        (hto (hu a ha)).comp (hmodel ha)
      exact ContinuousWithinAt.comp (g := Q) (f := fun a => toNearby (nearbyModel a))
        (hQ _ (hN ha).1) h1.continuousWithinAt fun b hb => (hN hb).1
    · rw [hQβ _ (hN hb).1, (hN hb).2]
  refine ⟨fun c => nearbyModel (τ c c), fun m => Q (toNearby m), fun c hc => ?_, fun m hm => ?_,
    fun c hc => ?_, fun m hm hmD => ⟨hQβ _ hmD, ?_⟩⟩
  · obtain ⟨h1, h2, -⟩ := (hτ c hc).self_of_nhds
    refine (((hmodel h2).comp h1).congr ?_).continuousWithinAt
    filter_upwards [hτ c hc, h.eventually_nearbyPoint_eq hinj hQ hQβ (hτ c hc),
      h.contMDiff.continuous.continuousAt.preimage_mem_nhds (hO.mem_nhds hc)] with y e1 e2 e3
    have e4 := hτ y e3
    rw [← e2] at e4
    have := nearbyModel_coordinates_eq hQ hQβ e1.2.1 (τ := τ y) (by rw [e2]; exact hτ y e3)
    rw [e2] at this
    exact this.symm
  · exact (hQ _ hm.2).comp (hto hm.1).continuousWithinAt fun m' hm' => hm'.2
  · obtain ⟨-, h2, h3⟩ := (hτ c hc).self_of_nhds
    exact ⟨hu _ h2, (hN h2).1, (hN h2).2.trans h3, (hQN h2).trans
      (h.eventually_nearbyPoint_eq hinj hQ hQβ (hτ c hc)).self_of_nhds⟩
  · have hs : β (Q (toNearby m)) ∈ φ.source ×ˢ φ.source := by
      rw [hQβ _ hmD]
      exact hsource hmD
    exact (nearbyModel_coordinates_eq hQ hQβ hmD (hτ _ hs)).trans (nearbyModel_toNearby hm)

/-- **The compactified pairs of points over a chart are the coordinates of nearby pairs up to
translations along the boundary and scalings.** -/
theorem exists_quotient (h : IsPairBlowDown J β) (hinj : InjOn β (β ⁻¹' {z | z.1 ≠ z.2}))
    (x₀ : P.M) : ∃ Q : NearbyPair n → C, ContinuousOn Q (nearbyPairDomain P x₀) ∧
      (∀ a ∈ nearbyPairDomain P x₀, β (Q a) = nearbyPoints P x₀ a) ∧
      (∀ c, β c ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source ×ˢ (extChartAt (𝓡∂ (n + 1)) x₀).source →
        ∃ a ∈ nearbyPairDomain P x₀, Q a = c) ∧
      ∀ a ∈ nearbyPairDomain P x₀, ∀ b ∈ nearbyPairDomain P x₀, Q a = Q b ↔ IsRescaled a b := by
  obtain ⟨f, g, -, hg, hfg, hgf⟩ := h.exists_model hinj x₀
  have hscale {a : NearbyPair n} (ha : a ∈ nearbyPairDomain P x₀) : a ∈ nearbyScales n :=
    nearbyPairDomain_subset _ ha
  have hN {a : NearbyPair n} (ha : a ∈ nearbyPairDomain P x₀) :
      ‖(nearbyModel a).2‖ = 1 ∧ toNearby (nearbyModel a) ∈ nearbyPairDomain P x₀ :=
    ⟨NormedSpace.norm_normalize ha.2.2.1, (toNearby_nearbyModel_mem_domain ha).1⟩
  refine ⟨fun a => g (nearbyModel a), ?_, fun a ha => ?_, fun c hc => ?_, fun a ha b hb => ?_⟩
  · exact hg.comp (fun a ha => (contDiffAt_nearbyModel (hscale ha)).continuousAt.continuousWithinAt)
      fun a ha => hN ha
  · exact (hgf _ (hN ha).1 (hN ha).2).1.trans (toNearby_nearbyModel_mem_domain ha).2
  · obtain ⟨h1, h2, -, h4⟩ := hfg c hc
    exact ⟨_, h2, (congrArg g (nearbyModel_toNearby h1)).trans h4⟩
  · rw [← nearbyModel_eq_iff (hscale ha) (hscale hb)]
    refine ⟨fun hab => ?_, fun hab => congrArg g hab⟩
    rw [← (hgf _ (hN ha).1 (hN ha).2).2, ← (hgf _ (hN hb).1 (hN hb).2).2]
    exact congrArg f hab

omit [T2Space C] in
/-- The model coordinates of a point are the limit of those of pairs of distinct points. -/
theorem tendsto_pairModel (h : IsPairBlowDown J β) {f : C → ModelPoint n}
    (hf : ContinuousOn f (β ⁻¹' ((extChartAt (𝓡∂ (n + 1)) x₀).source ×ˢ
      (extChartAt (𝓡∂ (n + 1)) x₀).source)))
    (hfm : ∀ c, β c ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source ×ˢ
      (extChartAt (𝓡∂ (n + 1)) x₀).source → ‖(f c).2‖ = 1 ∧
        toNearby (f c) ∈ nearbyPairDomain P x₀ ∧ nearbyPoints P x₀ (toNearby (f c)) = β c)
    {c : C} (hc : β c ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source ×ˢ
      (extChartAt (𝓡∂ (n + 1)) x₀).source) :
    Tendsto (fun y => pairModel (extChartAt (𝓡∂ (n + 1)) x₀ (β y).1,
      extChartAt (𝓡∂ (n + 1)) x₀ (β y).2)) (𝓝[β ⁻¹' {z | z.1 ≠ z.2}] c) (𝓝 (f c)) := by
  set φ := extChartAt (𝓡∂ (n + 1)) x₀
  have hO : β ⁻¹' (φ.source ×ˢ φ.source) ∈ 𝓝 c :=
    h.contMDiff.continuous.continuousAt.preimage_mem_nhds
      (((isOpen_extChartAt_source x₀).prod (isOpen_extChartAt_source x₀)).mem_nhds hc)
  refine ((hf.continuousAt hO).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds hO, self_mem_nhdsWithin] with y hy hyne
  obtain ⟨hu, hm, hmβ⟩ := hfm y hy
  obtain ⟨ht, hr⟩ := pos_of_nearbyPoints_ne hm (by rw [hmβ]; exact hyne)
  have e : (φ (β y).1, φ (β y).2) = modelPair (f y) := by
    rw [← hmβ, ← nearbyPairMap_toNearby]
    exact Prod.ext (φ.right_inv hm.2.2.2.2.2.2.1) (φ.right_inv hm.2.2.2.2.2.2.2)
  rw [e, pairModel_modelPair (norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)) ht hr]
  exact Prod.ext rfl (by simp [NormedSpace.normalize, hu])

/-- **The points over an interior point.**  Over `(x, x)`, for `x` in the interior, lies the sphere
of the directions in which the two points run together in the chart at `x`. -/
theorem exists_fibre_homeomorph_sphere (h : IsPairBlowDown J β)
    (hinj : InjOn β (β ⁻¹' {z | z.1 ≠ z.2})) {x : P.M} (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) :
    ∃ e : β ⁻¹' {(x, x)} ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      ∀ c : β ⁻¹' {(x, x)}, Tendsto (fun y => NormedSpace.normalize
        (extChartAt (𝓡∂ (n + 1)) x (β y).2 - extChartAt (𝓡∂ (n + 1)) x (β y).1))
        (𝓝[β ⁻¹' {z | z.1 ≠ z.2}] (c : C)) (𝓝 (e c)) := by
  obtain ⟨f, g, hf, hg, hfg, hgf⟩ := h.exists_model hinj x
  set φ := extChartAt (𝓡∂ (n + 1)) x
  have hxs : x ∈ φ.source := mem_extChartAt_source x
  have hx0 : φ x 0 ≠ 0 := fun h0 =>
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint x).1 hx
      ((Manifold.isBoundaryPoint_iff_extChartAt_apply_zero hxs).2 h0)
  have hs {c : C} (hc : c ∈ β ⁻¹' {(x, x)}) : β c ∈ φ.source ×ˢ φ.source := by
    rw [show β c = (x, x) from hc]
    exact ⟨hxs, hxs⟩
  have hK {u : Coord n} (hu : u ∈ Metric.sphere (0 : Coord n) 1) := toNearby_mem_nearbyPairDomain
    (P := P) hxs le_rfl zero_le_one (mul_zero _) (mem_sphere_zero_iff_norm.1 hu) (by simp)
  have key : ∀ c ∈ β ⁻¹' {(x, x)}, (f c).2 ∈ Metric.sphere (0 : Coord n) 1 ∧
      g ((φ x, 0), (f c).2) = c := fun c hc => by
    obtain ⟨hu, hm, hmβ, hc'⟩ := hfg c (hs hc)
    obtain ⟨h1, h2⟩ := eq_of_nearbyPoints_toNearby hu hm (hmβ.trans hc)
    have e : ((φ x, 0), (f c).2) = f c :=
      Prod.ext (Prod.ext h1.symm ((mul_eq_zero.1 h2).resolve_left hx0).symm) rfl
    exact ⟨mem_sphere_zero_iff_norm.2 hu, by rw [e, hc']⟩
  obtain ⟨e, he⟩ := exists_homeomorph_of_continuousOn (s := β ⁻¹' {(x, x)})
    (t := Metric.sphere (0 : Coord n) 1) (f := fun c => (f c).2) (g := fun u => g ((φ x, 0), u))
    (continuous_snd.comp_continuousOn (hf.mono fun c hc => hs hc))
    (hg.comp (by fun_prop) fun u hu => ⟨mem_sphere_zero_iff_norm.1 hu, (hK hu).1⟩) key
    fun u hu => by
      obtain ⟨h1, h2⟩ := hgf ((φ x, 0), u) (mem_sphere_zero_iff_norm.1 hu) (hK hu).1
      exact ⟨h1.trans (hK hu).2, congrArg Prod.snd h2⟩
  refine ⟨e, fun c => ?_⟩
  have hlim := h.tendsto_pairModel hf
    (fun c hc => ⟨(hfg c hc).1, (hfg c hc).2.1, (hfg c hc).2.2.1⟩) (hs c.2)
  rw [he]
  exact ((continuous_snd.tendsto _).comp hlim).congr fun y => rfl

/-- **The points over a boundary point.**  Over `(x, x)`, for `x` on the boundary, lies the space of
the pairs of points of the half space modulo translations along the boundary and scalings, blown
up along the diagonal.  In normal form the two points are `(1 - κ) e₀` and `(1 - κ) e₀ + κ u` with
a unit vector `u`; here `κ` and `u` are the limits, in the chart at `x`, of the distance of the two
points, relative to the sum of this distance and that of the first point from the boundary, and of
the direction from the first to the second. -/
theorem exists_fibre_homeomorph_boundary (h : IsPairBlowDown J β)
    (hinj : InjOn β (β ⁻¹' {z | z.1 ≠ z.2})) {x : P.M} (hx : (𝓡∂ (n + 1)).IsBoundaryPoint x) :
    ∃ e : β ⁻¹' {(x, x)} ≃ₜ {q : ℝ × EuclideanSpace ℝ (Fin (n + 1)) |
        0 ≤ q.1 ∧ q.1 ≤ 1 ∧ ‖q.2‖ = 1 ∧ 0 ≤ 1 - q.1 + q.1 * q.2 0},
      ∀ c : β ⁻¹' {(x, x)}, Tendsto (fun y =>
        let X := extChartAt (𝓡∂ (n + 1)) x (β y).1
        let Y := extChartAt (𝓡∂ (n + 1)) x (β y).2
        (‖Y - X‖ / (X 0 + ‖Y - X‖), NormedSpace.normalize (Y - X)))
        (𝓝[β ⁻¹' {z | z.1 ≠ z.2}] (c : C)) (𝓝 (e c)) := by
  obtain ⟨f, g, hf, hg, hfg, hgf⟩ := h.exists_model hinj x
  set φ := extChartAt (𝓡∂ (n + 1)) x
  have hxs : x ∈ φ.source := mem_extChartAt_source x
  have hx0 : φ x 0 = 0 := (Manifold.isBoundaryPoint_iff_extChartAt_apply_zero hxs).1 hx
  have hs {c : C} (hc : c ∈ β ⁻¹' {(x, x)}) : β c ∈ φ.source ×ˢ φ.source := by
    rw [show β c = (x, x) from hc]
    exact ⟨hxs, hxs⟩
  have hK {q : ℝ × Coord n} (hq : 0 ≤ q.1 ∧ q.1 ≤ 1 ∧ ‖q.2‖ = 1 ∧ 0 ≤ 1 - q.1 + q.1 * q.2 0) :=
    toNearby_mem_nearbyPairDomain (P := P) hxs hq.1 hq.2.1 (by rw [hx0, zero_mul]) hq.2.2.1
      hq.2.2.2
  have key : ∀ c ∈ β ⁻¹' {(x, x)}, ((f c).1.2, (f c).2) ∈ {q : ℝ × Coord n | 0 ≤ q.1 ∧ q.1 ≤ 1 ∧
      ‖q.2‖ = 1 ∧ 0 ≤ 1 - q.1 + q.1 * q.2 0} ∧ g ((φ x, (f c).1.2), (f c).2) = c := fun c hc => by
    obtain ⟨hu, hm, hmβ, hc'⟩ := hfg c (hs hc)
    obtain ⟨h1, -⟩ := eq_of_nearbyPoints_toNearby hu hm (hmβ.trans hc)
    have hn : NormedSpace.normalize (f c).2 = (f c).2 := by simp [NormedSpace.normalize, hu]
    have e : ((φ x, (f c).1.2), (f c).2) = f c := Prod.ext (Prod.ext h1.symm rfl) rfl
    refine ⟨⟨hm.2.1, ?_, hu, ?_⟩, by rw [e, hc']⟩
    · simpa [toNearby] using hm.2.2.2.1
    · simpa [toNearby, hn] using hm.2.2.2.2.1
  obtain ⟨e, he⟩ := exists_homeomorph_of_continuousOn (s := β ⁻¹' {(x, x)})
    (f := fun c => ((f c).1.2, (f c).2)) (g := fun q => g ((φ x, q.1), q.2))
    ((continuous_fst.snd.prodMk continuous_snd).comp_continuousOn (hf.mono fun c hc => hs hc))
    (hg.comp (by fun_prop) fun q hq => ⟨hq.2.2.1, (hK hq).1⟩) key fun q hq => by
      obtain ⟨h1, h2⟩ := hgf ((φ x, q.1), q.2) hq.2.2.1 (hK hq).1
      exact ⟨h1.trans (hK hq).2, by rw [h2]⟩
  refine ⟨e, fun c => ?_⟩
  have hlim := h.tendsto_pairModel hf
    (fun c hc => ⟨(hfg c hc).1, (hfg c hc).2.1, (hfg c hc).2.2.1⟩) (hs c.2)
  rw [he]
  exact (((continuous_fst.snd.prodMk continuous_snd).tendsto _).comp hlim).congr fun y => rfl

end IsPairBlowDown

namespace TwoPointSpace

/-- Over the chart at `x₀` the points of the two-point space are the coordinates of nearby pairs up
to translations along the boundary and scalings. -/
theorem exists_quotient (x₀ : P.M) : ∃ Q : NearbyPair n → TwoPointSpace n P.M,
    ContinuousOn Q (nearbyPairDomain P x₀) ∧
      (∀ a ∈ nearbyPairDomain P x₀, blowDown n P.M (Q a) = nearbyPoints P x₀ a) ∧
      (∀ c, blowDown n P.M c ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source ×ˢ
        (extChartAt (𝓡∂ (n + 1)) x₀).source → ∃ a ∈ nearbyPairDomain P x₀, Q a = c) ∧
      ∀ a ∈ nearbyPairDomain P x₀, ∀ b ∈ nearbyPairDomain P x₀, Q a = Q b ↔ IsRescaled a b :=
  isPairBlowDown_blowDown.exists_quotient (injOn_blowDown n P.M) x₀

/-- Over `(x, x)`, for `x` in the interior, the points of the two-point space are the directions in
which two points run together at `x`. -/
theorem exists_fibre_homeomorph_sphere {x : P.M} (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) :
    ∃ e : blowDown n P.M ⁻¹' {(x, x)} ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      ∀ c : blowDown n P.M ⁻¹' {(x, x)}, Tendsto (fun y => NormedSpace.normalize
        (extChartAt (𝓡∂ (n + 1)) x (blowDown n P.M y).2 -
          extChartAt (𝓡∂ (n + 1)) x (blowDown n P.M y).1))
        (𝓝[blowDown n P.M ⁻¹' {z | z.1 ≠ z.2}] (c : TwoPointSpace n P.M)) (𝓝 (e c)) :=
  isPairBlowDown_blowDown.exists_fibre_homeomorph_sphere (injOn_blowDown n P.M) hx

/-- Over `(x, x)`, for `x` on the boundary, the points of the two-point space are the pairs of
points of the half space up to translations along the boundary and scalings, blown up along the
diagonal. -/
theorem exists_fibre_homeomorph_boundary {x : P.M} (hx : (𝓡∂ (n + 1)).IsBoundaryPoint x) :
    ∃ e : blowDown n P.M ⁻¹' {(x, x)} ≃ₜ {q : ℝ × EuclideanSpace ℝ (Fin (n + 1)) |
        0 ≤ q.1 ∧ q.1 ≤ 1 ∧ ‖q.2‖ = 1 ∧ 0 ≤ 1 - q.1 + q.1 * q.2 0},
      ∀ c : blowDown n P.M ⁻¹' {(x, x)}, Tendsto (fun y =>
        let X := extChartAt (𝓡∂ (n + 1)) x (blowDown n P.M y).1
        let Y := extChartAt (𝓡∂ (n + 1)) x (blowDown n P.M y).2
        (‖Y - X‖ / (X 0 + ‖Y - X‖), NormedSpace.normalize (Y - X)))
        (𝓝[blowDown n P.M ⁻¹' {z | z.1 ≠ z.2}] (c : TwoPointSpace n P.M)) (𝓝 (e c)) :=
  isPairBlowDown_blowDown.exists_fibre_homeomorph_boundary (injOn_blowDown n P.M) hx

end TwoPointSpace

end BVBFV
