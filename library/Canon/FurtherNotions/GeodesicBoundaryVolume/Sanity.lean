/-
Tests for the volume of hyperbolic structures with totally geodesic boundary, and for Borel
fundamental sets.
-/
import Canon.Hyperbolic.GeodesicBoundary.Atlas.Sanity
import Canon.Lemmas.GeodesicBoundary.TopologicalBoundary
import Canon.Lemmas.GeodesicBoundary.Volume
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology
import Canon.Models.FurtherNotions.RightAngledManifold.Atlas
import Canon.FurtherNotions.GeodesicBoundaryVolume

/-!
# Tests for the volume of hyperbolic manifolds with totally geodesic boundary

For Borel fundamental sets:

* Existence: every structure that presents a manifold as an orbit space has one, and all of them
  have the volume of the structure; so has a fundamental domain up to null sets, in Mathlib's sense.
* Examples: the strip `0 ≤ Im z < 1` for the translations by the integral multiples of `i` in a
  half-space; a half-space for the reflection in its plane, which fixes points.
* Non-examples: the closed strip, with two points in some orbits, and a narrower strip, with none
  in some orbits.
* For the trivial group the region is the only one, if it is a Borel set.

For the volume measure:

* It exists, is unique, and is the same for another atlas whose charts differ by isometries.
* Non-examples: the other multiples of the volume measure.
* It is carried to the hyperbolic volume by each chart, as an equality of measures on `H³`.
* In the coordinates `(z, t)` of a chart it is the integral of `1 / t³`
  (`Supplements.isVolume_iff_lintegral`).
* Values: on a part of `H³` it is the hyperbolic volume; the total volume of an orbit space is the
  volume that the library gives it; the volume of a cusp is half the area of its boundary.
* It is finite near each point and positive on non-empty open sets.
* Example: copies of the right-angled dodecahedron, glued along all faces but one, are a compact
  connected 3-manifold with non-empty boundary and with a positive finite volume.
-/

namespace ComparisonTheorems.GeodesicBoundary.VolumeSanity

open MeasureTheory Set Topology
open Hyperbolic (GeodesicBoundaryStructure UpperHalfSpace planar reflection verticalPlane)
open Hyperbolic.GeodesicBoundaryStructure (halfSpace unitShift unitShift_zpow_apply)
open scoped Manifold

/-! ### Borel fundamental sets -/

/-- Every structure with totally geodesic boundary has a Borel fundamental set for its group in its
region. -/
theorem exists_isBorelFundamentalSet {M : Type*} [TopologicalSpace M]
    (Q : GeodesicBoundaryStructure M) : ∃ F, IsBorelFundamentalSet Q.Γ (region Q) F := by
  let := Q.domainAction
  have : ContinuousConstSMul Q.Γ Q.domain :=
    ⟨fun g => (g.1.continuous.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨F, hFm, hF⟩ := MulAction.exists_measurableSet_forall_existsUnique_smul_mem
    Q.isQuotientCoveringMap_mk.disjoint
  refine ⟨Subtype.val '' F, Q.isClosed.measurableSet.subtype_image hFm, ?_, fun x hx => ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact x.2
  · obtain ⟨g, hg, huniq⟩ := hF ⟨x, hx⟩
    refine ⟨g.1 x, ⟨⟨_, hg, rfl⟩, g, g.2, rfl⟩, ?_⟩
    rintro _ ⟨⟨y, hy, hyk⟩, k, hk, rfl⟩
    have h : (⟨k, hk⟩ : Q.Γ) • (⟨x, hx⟩ : Q.domain) = y := Subtype.ext hyk.symm
    rw [← huniq ⟨k, hk⟩ (show _ ∈ F by rwa [h])]

section

variable {M : Type*} [TopologicalSpace M] {Q : GeodesicBoundaryStructure M} {F : Set H3}

/-- A Borel fundamental set is disjoint from its translates. -/
theorem disjoint_image (hF : IsBorelFundamentalSet Q.Γ (region Q) F) {g : H3 ≃ᵢ H3} (hg : g ∈ Q.Γ)
    (h1 : g ≠ 1) : Disjoint (g '' F) F := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨x, hx, rfl⟩ hgx
  exact h1 (Q.free g hg x ((hF.existsUnique x (hF.subset hx)).unique ⟨hgx, g, hg, rfl⟩
    ⟨hx, 1, one_mem _, rfl⟩))

/-- **All Borel fundamental sets of a structure have the same hyperbolic volume**, the volume of the
structure. -/
theorem volume_eq (hF : IsBorelFundamentalSet Q.Γ (region Q) F) : volume F = Q.volume :=
  (Q.volume_eq_of_fundamentalDomain hF.measurableSet hF.subset
    (fun _ hg h1 => disjoint_image hF hg h1) fun p hp => by
      obtain ⟨_, hy, g, hg, rfl⟩ := (hF.existsUnique p hp).exists
      exact ⟨g, hg, hy⟩).symm

/-- A Borel fundamental set is a fundamental domain in Mathlib's sense, for the hyperbolic volume in
the region. -/
theorem isFundamentalDomain (hF : IsBorelFundamentalSet Q.Γ (region Q) F) :
    IsFundamentalDomain Q.Γ F ((volume : Measure UpperHalfSpace).restrict Q.domain) where
  nullMeasurableSet := hF.measurableSet.nullMeasurableSet
  ae_covers := by
    filter_upwards [ae_restrict_mem Q.isClosed.measurableSet] with p hp
    obtain ⟨_, hy, g, hg, rfl⟩ := (hF.existsUnique p hp).exists
    exact ⟨⟨g, hg⟩, hy⟩
  aedisjoint := (pairwise_disjoint_smul_of_forall_ne_one fun g h1 =>
    disjoint_image hF g.2 fun h => h1 (Subtype.ext h)).mono fun _ _ h => h.aedisjoint

/-- **Fundamental domains up to null sets**: a fundamental domain in Mathlib's sense that lies in
the region, such as a fundamental polyhedron, has the volume of the Borel fundamental sets. -/
theorem volume_eq_of_isFundamentalDomain (hF : IsBorelFundamentalSet Q.Γ (region Q) F) {E : Set H3}
    (hE : E ⊆ Q.domain)
    (h : IsFundamentalDomain Q.Γ E ((volume : Measure UpperHalfSpace).restrict Q.domain)) :
    volume E = volume F := by
  have := GeodesicBoundaryStructure.countable_group Q
  have : MeasurableConstSMul Q.Γ UpperHalfSpace := ⟨fun g => g.1.continuous.measurable⟩
  have : SMulInvariantMeasure Q.Γ UpperHalfSpace
      ((volume : Measure UpperHalfSpace).restrict Q.domain) := ⟨fun g s _ => by
    have h1 : (g • ·) ⁻¹' s ∩ Q.domain = g.1 ⁻¹' (s ∩ Q.domain) := by
      refine Set.ext fun x => and_congr_right fun _ => ?_
      conv_rhs => rw [← Q.image_domain g g.2]
      exact (g.1.injective.mem_set_image).symm
    have h2 : g.1 ⁻¹' (s ∩ Q.domain) = g.1.symm '' (s ∩ Q.domain) :=
      (g.1.toEquiv.image_symm_eq_preimage _).symm
    rw [Measure.restrict_apply' Q.isClosed.measurableSet,
      Measure.restrict_apply' Q.isClosed.measurableSet, h1, h2,
      UpperHalfSpace.volume_image_isometryEquiv]⟩
  have key := h.measure_eq (isFundamentalDomain hF)
  have hFD : F ⊆ Q.domain := hF.subset
  rwa [Measure.restrict_apply' Q.isClosed.measurableSet, inter_eq_left.2 hE,
    Measure.restrict_apply' Q.isClosed.measurableSet, inter_eq_left.2 hFD] at key

end

/-- For the trivial group the only fundamental set is the region. -/
theorem isBorelFundamentalSet_bot_iff {D F : Set H3} :
    IsBorelFundamentalSet ⊥ D F ↔ MeasurableSet D ∧ F = D := by
  constructor
  · intro h
    have hF : F = D := Subset.antisymm h.subset fun x hx => by
      obtain ⟨_, hy, g, hg, rfl⟩ := (h.existsUnique x hx).exists
      rwa [Subgroup.mem_bot.1 hg] at hy
    exact ⟨hF ▸ h.measurableSet, hF⟩
  · rintro ⟨h, rfl⟩
    refine ⟨h, subset_rfl, fun x hx => ⟨x, ⟨hx, 1, one_mem _, rfl⟩, ?_⟩⟩
    rintro _ ⟨-, g, hg, rfl⟩
    rw [Subgroup.mem_bot.1 hg]
    rfl

/-- The group of the translations `(z, t) ↦ (z + n i, t)`, `n` an integer. -/
noncomputable def shifts : Subgroup (H3 ≃ᵢ H3) := Subgroup.zpowers (planar unitShift)

/-- Two points are in one orbit of the translations when they differ by an integral multiple
of `i`. -/
theorem exists_mem_shifts_iff {p q : H3} :
    (∃ g ∈ shifts, g p = q) ↔ ∃ n : ℤ, q.z = p.z + n * Complex.I ∧ q.t = p.t := by
  have key : ∀ n : ℤ, ((planar unitShift ^ n) p).z = p.z + n * Complex.I ∧
      ((planar unitShift ^ n) p).t = p.t := fun n => by
    rw [← map_zpow]
    exact ⟨unitShift_zpow_apply n p.z, rfl⟩
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, key n⟩
  · rintro ⟨n, hz, ht⟩
    exact ⟨_, ⟨n, rfl⟩, UpperHalfSpace.ext ((key n).1.trans hz.symm) ((key n).2.trans ht.symm)⟩

/-- **Example**: the strip `0 ≤ Im z < 1` is a Borel fundamental set for the translations by the
integral multiples of `i` in the half-space `Re z ≤ 0`. -/
theorem isBorelFundamentalSet_strip :
    IsBorelFundamentalSet shifts halfSpace {p | p.z.re ≤ 0 ∧ p.z.im ∈ Ico 0 1} where
  measurableSet := by
    have hz : Continuous fun p : UpperHalfSpace => p.z := UpperHalfSpace.continuous_fst_coord
    exact (measurableSet_Iic.preimage (Complex.continuous_re.comp hz).measurable).inter
      (measurableSet_Ico.preimage (Complex.continuous_im.comp hz).measurable)
  subset _ hp := hp.1
  existsUnique p hp := by
    refine ⟨.mk (p.z + (-⌊p.z.im⌋ : ℤ) * Complex.I) p.t p.t_pos, ⟨⟨?_, ?_⟩,
      exists_mem_shifts_iff.2 ⟨_, rfl, rfl⟩⟩, ?_⟩
    · have hp' : p.z.re ≤ 0 := hp
      simpa using hp'
    · have h : (p.z + (-⌊p.z.im⌋ : ℤ) * Complex.I).im = p.z.im - ⌊p.z.im⌋ := by
        simp [sub_eq_add_neg]
      rw [UpperHalfSpace.mk_z, h]
      exact ⟨sub_nonneg.2 (Int.floor_le _), sub_lt_iff_lt_add'.2 (Int.lt_floor_add_one _)⟩
    · rintro q ⟨⟨-, hq⟩, h⟩
      obtain ⟨n, hz, ht⟩ := exists_mem_shifts_iff.1 h
      have hn : n = -⌊p.z.im⌋ := by
        have him : q.z.im = p.z.im + n := by simp [hz]
        rw [him] at hq
        rw [eq_neg_iff_add_eq_zero, ← Int.floor_intCast_add, Int.floor_eq_zero_iff, add_comm]
        exact hq
      exact UpperHalfSpace.ext (hn ▸ hz) ht

/-- The closed strip `0 ≤ Im z ≤ 1` has two points in some orbits. -/
theorem not_isBorelFundamentalSet_closedStrip :
    ¬ IsBorelFundamentalSet shifts halfSpace {p | p.z.re ≤ 0 ∧ p.z.im ∈ Icc 0 1} := fun h => by
  have h1 := (h.existsUnique (.mk 0 1 one_pos) (le_refl (0 : ℝ))).unique
    (y₁ := .mk 0 1 one_pos) (y₂ := .mk Complex.I 1 one_pos)
    ⟨by simp, exists_mem_shifts_iff.2 ⟨0, by simp, rfl⟩⟩
    ⟨by simp, exists_mem_shifts_iff.2 ⟨1, by simp, rfl⟩⟩
  exact Complex.I_ne_zero (congrArg UpperHalfSpace.z h1).symm

/-- The half strip `0 ≤ Im z < 1 / 2` has no point in some orbits. -/
theorem not_isBorelFundamentalSet_halfStrip :
    ¬ IsBorelFundamentalSet shifts halfSpace {p | p.z.re ≤ 0 ∧ p.z.im ∈ Ico 0 (1 / 2)} :=
  fun h => by
  obtain ⟨q, ⟨-, hq⟩, h1⟩ := (h.existsUnique (.mk (3 / 4 * Complex.I) 1 one_pos) (by
    show (3 / 4 * Complex.I).re ≤ 0
    simp)).exists
  obtain ⟨n, hz, -⟩ := exists_mem_shifts_iff.1 h1
  have him : q.z.im = 3 / 4 + n := by simp [hz]
  rw [him] at hq
  have h2 : (-1 : ℝ) < n := by linarith [hq.1]
  have h3 : (n : ℝ) < 0 := by linarith [hq.2]
  have h2' : -1 < n := by exact_mod_cast h2
  have h3' : n < 0 := by exact_mod_cast h3
  omega

/-- **Example**: a closed half-space is a Borel fundamental set in `H³` for the group of order two
that the reflection in its plane generates.  A point of the plane is fixed by both elements of the
group, and it is the only point of its orbit. -/
theorem isBorelFundamentalSet_zpowers_reflection :
    IsBorelFundamentalSet (Subgroup.zpowers reflection) univ {p | 0 ≤ p.z.im} where
  measurableSet := measurableSet_Ici.preimage
    (Complex.continuous_im.comp UpperHalfSpace.continuous_fst_coord).measurable
  subset := subset_univ _
  existsUnique p _ := by
    have h2 : reflection ^ (2 : ℤ) = 1 := IsometryEquiv.ext fun q =>
      UpperHalfSpace.ext (Complex.conj_conj q.z) rfl
    have hG : ∀ g ∈ Subgroup.zpowers reflection, g p = p ∨ g p = reflection p := by
      rintro _ ⟨n, rfl⟩
      rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
      · exact Or.inl (by simp [zpow_mul, h2])
      · exact Or.inr (by simp [zpow_add, zpow_mul, h2])
    rcases le_or_gt 0 p.z.im with hp | hp
    · refine ⟨p, ⟨hp, 1, one_mem _, rfl⟩, ?_⟩
      rintro _ ⟨hq, g, hg, rfl⟩
      refine (hG g hg).elim id fun h => ?_
      rw [h] at hq ⊢
      have h0 : p.z.im = 0 := le_antisymm (neg_nonneg.1 hq) hp
      exact UpperHalfSpace.ext (Complex.conj_eq_iff_im.2 h0) rfl
    · refine ⟨reflection p, ⟨(neg_pos.2 hp).le, _, Subgroup.mem_zpowers _, rfl⟩, ?_⟩
      rintro _ ⟨hq, g, hg, rfl⟩
      refine (hG g hg).elim (fun h => ?_) id
      rw [h] at hq
      exact absurd hq (not_le.2 hp)

/-! ### The volume measure -/

section

variable {M : Type*} [TopologicalSpace M] {S : Atlas M}

/-- The image of a chart is a Borel set. -/
theorem measurableSet_target {φ : PartialEquiv M H3} (hφ : φ ∈ S.atlas) :
    MeasurableSet φ.target := by
  obtain ⟨P, ⟨g, rfl⟩, U, hU, h⟩ := S.exists_halfSpace φ hφ
  rw [h]
  exact hU.measurableSet.inter (g.toHomeomorph.isClosedMap _ isClosed_side).measurableSet

/-- The volume measure in the form the lemmas use. -/
theorem isVolume_toGXStructure {μ : @Measure M (borel M)} : S.IsVolume μ ↔
    ∀ φ ∈ S.toGXStructure.atlas, ∀ B ⊆ φ.source, MeasurableSet[borel M] B → μ B = volume (φ '' B) :=
  (Atlas.forall_mem_toGXStructure (P := fun φ => ∀ B ⊆ φ.source, MeasurableSet[borel M] B →
    μ B = volume (φ '' B))).symm

variable (S) in
/-- **The volume measure exists and is unique.** -/
theorem existsUnique_isVolume [SecondCountableTopology M] : ∃! μ, S.IsVolume μ := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  exact (existsUnique_congr fun _ => isVolume_toGXStructure).2 <|
    GeodesicVolume.existsUnique_volume S.toGXStructure.isOpen_source
      (fun φ hφ => measurableSet_target (φ := φ.toPartialEquiv) hφ)
      S.toGXStructure.exists_mem_source S.toGXStructure.transition

/-- **The image of the volume measure under each chart is the hyperbolic volume**, as an equality of
measures on `H³`. -/
theorem isVolume_iff_map (μ : @Measure M (borel M)) : S.IsVolume μ ↔
    let := borel M
    ∀ φ ∈ S.atlas, (μ.restrict φ.source).map φ =
      (volume : Measure UpperHalfSpace).restrict φ.target := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  exact forall₂_congr fun φ hφ => (GeodesicVolume.map_restrict_eq_iff (φ := S.chart hφ)
    (S.isOpen_source φ hφ).measurableSet (measurableSet_target hφ)).symm

/-- **The volume of a manifold is that of the library** for the orbit space of a region: the
supremum of the volumes of the Borel sets in the region that are disjoint from their translates. -/
theorem measure_univ_eq {μ : @Measure M (borel M)} (hμ : S.IsVolume μ)
    {Q : GeodesicBoundaryStructure M} (hQ : S.IsDevelopingMap (regionProj Q) Subtype.val) :
    μ univ = Q.volume := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  obtain ⟨F, hF⟩ := exists_isBorelFundamentalSet Q
  rw [← volume_eq hF]
  refine GeodesicVolume.measure_univ_eq_volume_of_orbits S.toGXStructure.isOpen_source
    S.toGXStructure.exists_mem_source (isVolume_toGXStructure.1 hμ) Q
    (fun x φ hφ hx => ?_) hF.measurableSet hF.subset hF.existsUnique
  obtain ⟨g, hg⟩ := hQ.isDevelopment x _ hφ hx
  refine ⟨g.symm, hg.mono fun y hy => ?_⟩
  rw [show (y : UpperHalfSpace) = g (φ (regionProj Q y)) from hy]
  exact (g.symm_apply_apply _).symm

/-- **The volume of a part of an orbit space** is the hyperbolic volume of a Borel set in the region
that the projection maps to this part injectively. -/
theorem measure_image_eq {μ : @Measure M (borel M)} (hμ : S.IsVolume μ)
    {Q : GeodesicBoundaryStructure M} (hQ : S.IsDevelopingMap (regionProj Q) Subtype.val)
    {C : Set H3} (hC : MeasurableSet C) (hCQ : C ⊆ region Q)
    (hinj : InjOn (regionProj Q) (Subtype.val ⁻¹' C)) :
    μ (regionProj Q '' (Subtype.val ⁻¹' C)) = volume C := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  refine GeodesicVolume.measure_image_eq_volume S.toGXStructure.isOpen_source
    S.toGXStructure.exists_mem_source (isVolume_toGXStructure.1 hμ) Q.isClosed.measurableSet
    (regionProj Q).continuous (fun x φ hφ hx => ?_) hC hCQ hinj
  obtain ⟨g, hg⟩ := hQ.isDevelopment x _ hφ hx
  refine ⟨g.symm, hg.mono fun y hy => ?_⟩
  rw [show (y : UpperHalfSpace) = g (φ (regionProj Q y)) from hy]
  exact (g.symm_apply_apply _).symm

/-- **Value**: the volume of a cusp is half the area of its boundary.  Here the cusp is the image of
the points above the height one over a set `A` of the plane, and no two of them have the same image;
so `A` is a fundamental region for the boundary of the cusp. -/
theorem measure_cusp {μ : @Measure M (borel M)} (hμ : S.IsVolume μ)
    {Q : GeodesicBoundaryStructure M} (hQ : S.IsDevelopingMap (regionProj Q) Subtype.val)
    {A : Set ℂ} (hA : MeasurableSet A) (hAQ : {p | p.z ∈ A ∧ 1 < p.t} ⊆ region Q)
    (hinj : InjOn (regionProj Q) (Subtype.val ⁻¹' {p | p.z ∈ A ∧ 1 < p.t})) :
    μ (regionProj Q '' (Subtype.val ⁻¹' {p | p.z ∈ A ∧ 1 < p.t})) = volume A / 2 := by
  rw [measure_image_eq hμ hQ (UpperHalfSpace.measurableSet_setOf_z_mem_and_lt_t hA 1) hAQ hinj,
    UpperHalfSpace.volume_setOf_z_mem_and_lt_t hA one_pos, one_pow, mul_one, one_div,
    ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat, div_eq_mul_inv]

/-- Two atlases whose charts differ by isometries have the same volume measure. -/
theorem IsVolume.congr {T : Atlas M} (h : ∀ φ ∈ S.atlas, ∀ ψ ∈ T.atlas, ∀ x ∈ φ.source ∩ ψ.source,
    ∃ g : H3 ≃ᵢ H3, ∀ᶠ y in 𝓝 x, ψ y = g (φ y)) [SecondCountableTopology M]
    {μ : @Measure M (borel M)} (hμ : S.IsVolume μ) : T.IsVolume μ := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  obtain ⟨ν, hν, -⟩ := existsUnique_isVolume T
  have hμν : μ = ν := Measure.ext fun s hs => GeodesicVolume.measure_eq_of_locally hs fun x _ => by
    obtain ⟨φ, hφ, hxφ⟩ := S.exists_mem_source x
    obtain ⟨ψ, hψ, hxψ⟩ := T.exists_mem_source x
    obtain ⟨g, hg⟩ := h φ hφ ψ hψ x ⟨hxφ, hxψ⟩
    refine ⟨_, Filter.inter_mem hg (Filter.inter_mem ((S.isOpen_source φ hφ).mem_nhds hxφ)
      ((T.isOpen_source ψ hψ).mem_nhds hxψ)), fun t ht htm => ?_⟩
    rw [hμ φ hφ t (fun y hy => (ht hy).1.2.1) htm, hν ψ hψ t (fun y hy => (ht hy).1.2.2) htm,
      image_congr (fun y hy => (ht hy).1.1), ← image_image g φ]
    exact (UpperHalfSpace.volume_image_isometryEquiv g _).symm
  exact hμν ▸ hν

/-- The volume measure is finite on a neighbourhood of each point. -/
theorem isLocallyFiniteMeasure {μ : @Measure M (borel M)} (hμ : S.IsVolume μ) :
    @IsLocallyFiniteMeasure M (borel M) _ μ := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  refine ⟨fun x => ?_⟩
  obtain ⟨φ, hφ, hx⟩ := S.exists_mem_source x
  have hU := (S.continuousOn φ hφ).isOpen_inter_preimage (S.isOpen_source φ hφ)
    (Metric.isOpen_ball (x := φ x) (ε := 1))
  refine ⟨_, hU.mem_nhds ⟨hx, Metric.mem_ball_self one_pos⟩, ?_⟩
  have hsub : φ '' (φ.source ∩ φ ⁻¹' Metric.ball (φ x) 1) ⊆ Metric.closedBall (φ x) 1 :=
    image_subset_iff.2 fun _ hy => Metric.ball_subset_closedBall hy.2
  rw [hμ φ hφ _ inter_subset_left hU.measurableSet]
  exact (measure_mono hsub).trans_lt (isCompact_closedBall (φ x) 1).measure_lt_top

/-- A non-empty open set has positive volume. -/
theorem isOpenPosMeasure {μ : @Measure M (borel M)} (hμ : S.IsVolume μ) :
    @Measure.IsOpenPosMeasure M _ (borel M) μ := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  refine ⟨fun V hV ⟨x, hx⟩ => ?_⟩
  obtain ⟨φ, hφ, hxφ⟩ := S.exists_mem_source x
  obtain ⟨W, hW, hVW⟩ := continuousOn_iff'.1 (S.continuousOn_symm φ hφ) V hV
  have hxW : φ x ∈ W := (hVW.subset ⟨by rwa [mem_preimage, φ.left_inv hxφ], φ.map_source hxφ⟩).1
  obtain ⟨y, hyW, hy⟩ := mem_closure_iff.1
    (S.toGXStructure.target_subset_closure_interior (S.chart hφ) hφ (φ.map_source hxφ)) W hW hxW
  have hsub : W ∩ interior φ.target ⊆ φ '' (V ∩ φ.source) := fun z hz =>
    ⟨φ.symm z, ⟨(hVW.superset ⟨hz.1, interior_subset hz.2⟩).1, φ.map_target (interior_subset hz.2)⟩,
      φ.right_inv (interior_subset hz.2)⟩
  refine fun h0 => (hW.inter isOpen_interior).measure_ne_zero volume ⟨y, hyW, hy⟩
    (measure_mono_null hsub ?_)
  rw [← hμ φ hφ _ inter_subset_right (hV.inter (S.isOpen_source φ hφ)).measurableSet]
  exact measure_mono_null inter_subset_left h0

/-- **Non-example**: no other multiple of the volume measure is a volume measure. -/
theorem IsVolume.eq_one_of_smul [Nonempty M] {μ : @Measure M (borel M)} (hμ : S.IsVolume μ)
    {c : ENNReal} (hc : S.IsVolume (c • μ)) : c = 1 := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have := isLocallyFiniteMeasure hμ
  have := isOpenPosMeasure hμ
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨φ, hφ, hx⟩ := S.exists_mem_source x
  obtain ⟨V, hxV, hV, hVtop⟩ := μ.exists_isOpen_measure_lt_top x
  have hW := hV.inter (S.isOpen_source φ hφ)
  have h := (hc φ hφ _ inter_subset_right hW.measurableSet).trans
    (hμ φ hφ _ inter_subset_right hW.measurableSet).symm
  rw [Measure.smul_apply, smul_eq_mul] at h
  have h0 : μ (V ∩ φ.source) ≠ 0 := hW.measure_ne_zero μ ⟨x, hxV, hx⟩
  have ht : μ (V ∩ φ.source) ≠ ⊤ := ((measure_mono inter_subset_left).trans_lt hVtop).ne
  exact (ENNReal.mul_eq_right h0 ht).1 h

end

/-- **Parts of hyperbolic space**: where the inclusion in `H³` is a development, the volume of a
Borel set is its hyperbolic volume. -/
theorem isVolume_iff_of_isDevelopment_val {D : Set H3} (hD : MeasurableSet D) {S : Atlas D}
    (hS : S.IsDevelopment (.id D) Subtype.val) {μ : @Measure D (borel D)} :
    S.IsVolume μ ↔ ∀ B, MeasurableSet[borel D] B → μ B = volume (Subtype.val '' B) := by
  let : MeasurableSpace D := borel D
  have : BorelSpace D := ⟨rfl⟩
  have hval : MeasurableEmbedding (Subtype.val : D → UpperHalfSpace) :=
    IsEmbedding.subtypeVal.measurableEmbedding (by rwa [Subtype.range_val])
  have key : ∀ {μ : Measure D}, S.IsVolume μ → μ = volume.comap Subtype.val := fun {μ} hμ => by
    refine Measure.ext fun s hs => GeodesicVolume.measure_eq_of_locally hs fun x _ => ?_
    obtain ⟨φ, hφ, hx⟩ := S.exists_mem_source x
    obtain ⟨g, hg⟩ := hS x φ hφ hx
    refine ⟨_, Filter.inter_mem hg ((S.isOpen_source φ hφ).mem_nhds hx), fun t ht htm => ?_⟩
    rw [hμ φ hφ t (fun y hy => (ht hy).1.2) htm, hval.comap_apply,
      image_congr (fun y hy => (ht hy).1.1)]
    exact (UpperHalfSpace.volume_image_isometryEquiv g _).symm.trans
      (congrArg volume (image_image g φ t))
  obtain ⟨ν, hν, -⟩ := existsUnique_isVolume S
  constructor
  · intro hμ B _
    rw [key hμ, hval.comap_apply]
  · intro h
    have : μ = ν := Measure.ext fun B hB => by rw [h B hB, key hν, hval.comap_apply]
    exact this ▸ hν

/-- A closed half-space has a structure for which the inclusion in `H³` is a development. -/
theorem exists_isDevelopment_side :
    ∃ S : Atlas {p : H3 | 0 ≤ p.z.re}, S.IsDevelopment (.id _) Subtype.val :=
  AtlasTests.exists_atlas_of_isClosedHalfSpace AtlasTests.isClosedHalfSpace_side

/-- A space with an atlas of half-space charts is a topological 3-manifold with boundary. -/
theorem nonempty_chartedSpace {M : Type*} [TopologicalSpace M] (S : Atlas M) :
    Nonempty (ChartedSpace (EuclideanHalfSpace 3) M) := by
  have h : ∀ x : M, ∃ Φ : OpenPartialHomeomorph M (EuclideanHalfSpace 3), x ∈ Φ.source := by
    intro x
    obtain ⟨φ, hφ, hx⟩ := S.exists_mem_source x
    obtain ⟨_, ⟨g, rfl⟩, U, hU, ht⟩ := S.exists_halfSpace φ hφ
    exact (exists_openPartialHomeomorph (φ := S.chart hφ) (S.isOpen_source φ hφ) hU ht hx).imp
      fun _ h => h.1
  choose c hc using h
  exact ⟨⟨range c, c, hc, fun x => ⟨x, rfl⟩⟩⟩

/-- **Example**: the copies of the right-angled dodecahedron that are glued along all faces but one
are a compact connected 3-manifold with non-empty boundary, and this manifold has a hyperbolic
structure with totally geodesic boundary of positive finite volume. -/
theorem exists_compact : ∃ (M : Type) (_ : TopologicalSpace M) (_ : CompactSpace M)
    (_ : ConnectedSpace M) (_ : T2Space M) (_ : ChartedSpace (EuclideanHalfSpace 3) M) (S : Atlas M)
    (μ : @Measure M (borel M)),
    ((𝓡∂ 3).boundary M).Nonempty ∧ S.IsVolume μ ∧ 0 < μ univ ∧ μ univ < ⊤ := by
  let S := RightAngled.dodecahedralManifold
  obtain ⟨hM⟩ := nonempty_chartedSpace S.toAtlas
  obtain ⟨μ, hμ, -⟩ := existsUnique_isVolume S.toAtlas
  have := S.connectedSpace
  let : MeasurableSpace RightAngled.DodecahedralSpace := borel _
  have := isLocallyFiniteMeasure hμ
  have := isOpenPosMeasure hμ
  exact ⟨_, _, inferInstance, S.connectedSpace, S.t2Space, hM, S.toAtlas, μ,
    AtlasTests.boundary_eq_modelBoundary (S := S.toAtlas) ▸ S.boundary_nonempty, hμ,
    isOpen_univ.measure_pos μ univ_nonempty,
    isCompact_univ.measure_lt_top⟩

end ComparisonTheorems.GeodesicBoundary.VolumeSanity

namespace Supplements

open MeasureTheory ComparisonTheorems ComparisonTheorems.GeodesicBoundary
open Hyperbolic (UpperHalfSpace)

/-- **The volume is computed in coordinates.**  A chart `φ` gives coordinates `(z, t)`, `z = x + i y`,
in which the metric is `(dx² + dy² + dt²) / t²`, and the volume of a Borel set `B` in its domain is
the integral of `1 / t³`. -/
theorem isVolume_iff_lintegral {M : Type*} [TopologicalSpace M] {S : Atlas M}
    {μ : @Measure M (borel M)} : S.IsVolume μ ↔
      ∀ φ ∈ S.atlas, ∀ B ⊆ φ.source, MeasurableSet[borel M] B →
        μ B = ∫⁻ q in {q : ℂ × ℝ | ∃ x ∈ B, (φ x).z = q.1 ∧ (φ x).t = q.2},
          ENNReal.ofReal (1 / q.2 ^ 3) := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  refine forall₂_congr fun φ hφ => forall₃_congr fun B hB hBm => ?_
  have hs : MeasurableSet (φ '' B) :=
    (GeodesicVolume.measurableSet_image (VolumeSanity.measurableSet_target hφ) hB hBm :
      MeasurableSet (S.chart hφ '' B))
  have hset : UpperHalfSpace.coords '' (φ '' B) =
      {q : ℂ × ℝ | ∃ x ∈ B, (φ x).z = q.1 ∧ (φ x).t = q.2} := by
    ext q
    simp [UpperHalfSpace.coords, Prod.ext_iff]
  rw [← hset, ← UpperHalfSpace.volume_eq_lintegral hs]

end Supplements
