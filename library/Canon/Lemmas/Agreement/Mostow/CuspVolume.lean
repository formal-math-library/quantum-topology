/-
The volume of hyperbolic space and of its cusp regions, in every dimension.
-/
import Canon.Agreement.Mostow.ManifoldLinks
import Canon.Lemmas.Hyperbolic.GeometricNearness.Isometry
import Canon.Lemmas.Hyperbolic.HalfSpaceModelProper
import Canon.Lemmas.Hyperbolic.HausdorffVolume
import Canon.Lemmas.Hyperbolic.PathDistance
import Canon.Lemmas.Hyperbolic.SegmentPath
import Canon.Lemmas.Hyperbolic.SpaceStructure
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Hyperbolic space has infinite volume and cusps have finite volume

The measure `dx₀ ⋯ dxₙ / xₙⁿ⁺¹` of the upper half-space is invariant under all isometries, so
hyperbolic space of dimension `n + 1` has infinite volume in the sense of
`RefAgreement.Mostow.HasFiniteTotalVolume`, for every `n`. The region over a set `A` of `ℝⁿ`
above height `1` has volume `vol(A) / n`; over a bounded open set it is an open manifold of finite
volume that is not compact.

## Main results

* `RefAgreement.Mostow.volume_coord_image_isometryEquiv`: isometries keep the measure.
* `RefAgreement.Mostow.not_hasFiniteTotalVolume_selfStructure`: hyperbolic space has infinite
  volume.
* `RefAgreement.Mostow.hasFiniteTotalVolume_openStructure_iff`: an open set has finite volume
  exactly when its measure is finite.
* `RefAgreement.Mostow.volume_cusp`: the region over `A` above height `1` has volume `vol(A) / n`.
* `RefAgreement.Mostow.hasFiniteTotalVolume_cusp`, `RefAgreement.Mostow.not_compactSpace_cusp`:
  an open cusp is of finite volume and not compact; `RefAgreement.Mostow.not_completeSpace_cusp`:
  nor is it complete.
-/

open Set Topology Filter MeasureTheory Hyperbolic
open scoped ENNReal

noncomputable section

namespace RefAgreement.Mostow

variable {n : ℕ}

/-- On a small ball an isometry multiplies the measure `dx₀ ⋯ dxₙ / xₙⁿ⁺¹` by little. -/
theorem volume_coord_image_le_of_subset_ball (g : Space (n + 1) ≃ᵢ Space (n + 1))
    (p : Space (n + 1)) {δ : ℝ} {A : Set (Space (n + 1))} (hsub : A ⊆ Metric.ball p δ) :
    (volume.withDensity fun z : EuclideanSpace ℝ (Fin (n + 1)) =>
        ENNReal.ofReal ((z (Fin.last n)) ^ (n + 1))⁻¹) (Space.coord '' (g '' A)) ≤
      ENNReal.ofReal (Real.exp (4 * (n + 1) * δ)) *
        (volume.withDensity fun z : EuclideanSpace ℝ (Fin (n + 1)) =>
          ENNReal.ofReal ((z (Fin.last n)) ^ (n + 1))⁻¹) (Space.coord '' A) := by
  set w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞ := fun z =>
    ENNReal.ofReal ((z (Fin.last n)) ^ (n + 1))⁻¹
  have hw : Measurable w := by fun_prop
  let h : Space (n + 1) → ℝ := fun x => HalfSpaceModel.height x
  have hpos : ∀ x, 0 < h x := fun x => (Space.toHalfSpaceModel x).2
  have key : ∀ q x : Space (n + 1), dist x q < δ →
      h q * Real.exp (-δ) ≤ h x ∧ h x ≤ h q * Real.exp δ := fun q x hx => by
    constructor
    · refine le_trans ?_ (HalfSpaceModel.height_mul_exp_neg_dist_le q x)
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hpos q).le
      exact neg_le_neg ((dist_comm (α := Space (n + 1)) q x).trans_le hx.le)
    · have h1 : h x * Real.exp (-δ) ≤ h q :=
        le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg hx.le)) (hpos x).le)
          (HalfSpaceModel.height_mul_exp_neg_dist_le x q)
      rwa [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos δ)] at h1
  set a := h p * Real.exp δ
  set a' := h p * Real.exp (-δ)
  set b := h (g p) * Real.exp δ
  set b' := h (g p) * Real.exp (-δ)
  have ha : 0 < a := mul_pos (hpos p) (Real.exp_pos _)
  have ha' : 0 < a' := mul_pos (hpos p) (Real.exp_pos _)
  have hb : 0 < b := mul_pos (hpos _) (Real.exp_pos _)
  have hb' : 0 < b' := mul_pos (hpos _) (Real.exp_pos _)
  have hgA : ∀ x ∈ A, dist (g x) (g p) < δ := fun x hx => by
    rw [g.dist_eq]
    exact hsub hx
  -- the image of a set of coordinates, as the image under a Lipschitz map of `ℝⁿ⁺¹`
  let F : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    Function.extend Space.coord (fun x => Space.coord (g x)) 0
  have hF : ∀ x, F (Space.coord x) = Space.coord (g x) := fun x =>
    Space.isOpenEmbedding_coord.injective.extend_apply _ _ x
  have hlip : LipschitzOnWith (b / a').toNNReal F (Space.coord '' A) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hF, hF, Real.coe_toNNReal _ (div_pos hb ha').le, dist_eq_norm, dist_eq_norm,
      div_mul_eq_mul_div, le_div_iff₀ ha']
    have hd : Real.cosh (dist (g x) (g y)) = Real.cosh (dist x y) := by rw [g.dist_eq]
    erw [HalfSpaceModel.cosh_dist, HalfSpaceModel.cosh_dist] at hd
    change 1 + ‖Space.coord (g x) - Space.coord (g y)‖ ^ 2 / (2 * h (g x) * h (g y)) =
      1 + ‖Space.coord x - Space.coord y‖ ^ 2 / (2 * h x * h y) at hd
    have hx0 := hpos x
    have hy0 := hpos y
    have hgx0 := hpos (g x)
    have hgy0 := hpos (g y)
    have hd' : ‖Space.coord (g x) - Space.coord (g y)‖ ^ 2 * (h x * h y) =
        ‖Space.coord x - Space.coord y‖ ^ 2 * (h (g x) * h (g y)) := by
      field_simp at hd
      linarith
    refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
    calc (‖Space.coord (g x) - Space.coord (g y)‖ * a') ^ 2
        = ‖Space.coord (g x) - Space.coord (g y)‖ ^ 2 * (a' * a') := by ring
      _ ≤ ‖Space.coord (g x) - Space.coord (g y)‖ ^ 2 * (h x * h y) := by
          gcongr
          · exact (key p x (hsub hx)).1
          · exact (key p y (hsub hy)).1
      _ = ‖Space.coord x - Space.coord y‖ ^ 2 * (h (g x) * h (g y)) := hd'
      _ ≤ ‖Space.coord x - Space.coord y‖ ^ 2 * (b * b) := by
          gcongr
          · exact (key (g p) _ (hgA x hx)).2
          · exact (key (g p) _ (hgA y hy)).2
      _ = (b * ‖Space.coord x - Space.coord y‖) ^ 2 := by ring
  have himg : Space.coord '' (g '' A) = F '' (Space.coord '' A) := by
    rw [image_image, image_image]
    exact image_congr fun x _ => (hF x).symm
  have h1 : (volume.withDensity w) (Space.coord '' (g '' A)) ≤
      ENNReal.ofReal (b' ^ (n + 1))⁻¹ * volume (Space.coord '' (g '' A)) := by
    rw [withDensity_apply', ← setLIntegral_const]
    refine setLIntegral_mono measurable_const ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ENNReal.ofReal_le_ofReal ?_
    gcongr
    exact (key (g p) _ (hgA x hx)).1
  have h2 : ENNReal.ofReal (a ^ (n + 1))⁻¹ * volume (Space.coord '' A) ≤
      (volume.withDensity w) (Space.coord '' A) := by
    rw [withDensity_apply', ← setLIntegral_const]
    refine setLIntegral_mono hw ?_
    rintro _ ⟨x, hx, rfl⟩
    refine ENNReal.ofReal_le_ofReal (inv_anti₀ (pow_pos (hpos x) _) ?_)
    exact pow_le_pow_left₀ (hpos x).le (key p x (hsub hx)).2 _
  have h3 : volume (F '' (Space.coord '' A)) ≤
      ENNReal.ofReal ((b / a') ^ (n + 1)) * volume (Space.coord '' A) := by
    rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume (n + 1),
      Measure.euclideanHausdorffMeasure_def, Measure.smul_apply, Measure.smul_apply]
    refine (smul_le_smul_of_nonneg_left
      (hlip.hausdorffMeasure_image_le (d := ((n + 1 : ℕ) : ℝ)) (Nat.cast_nonneg _))
        zero_le).trans_eq ?_
    rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow (div_pos hb ha').le, ENNReal.ofReal,
      ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul]
    ring
  calc (volume.withDensity w) (Space.coord '' (g '' A))
      ≤ ENNReal.ofReal (b' ^ (n + 1))⁻¹ *
          (ENNReal.ofReal ((b / a') ^ (n + 1)) * volume (Space.coord '' A)) :=
        h1.trans (mul_le_mul_right (himg ▸ h3) _)
    _ = ENNReal.ofReal (Real.exp (4 * (n + 1) * δ)) *
          (ENNReal.ofReal (a ^ (n + 1))⁻¹ * volume (Space.coord '' A)) := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        congr 2
        have he : Real.exp (4 * (n + 1) * δ) = (Real.exp δ ^ 4) ^ (n + 1) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
          push_cast
          ring_nf
        rw [he, ← inv_pow, ← inv_pow, ← mul_pow, ← mul_pow]
        congr 1
        have := hpos p
        have := hpos (g p)
        simp only [a, a', b, b', Real.exp_neg]
        field_simp
    _ ≤ _ := mul_le_mul_right h2 _

/-- An isometry of hyperbolic space does not increase the measure `dx₀ ⋯ dxₙ / xₙⁿ⁺¹`. -/
theorem volume_coord_image_isometryEquiv_le (g : Space (n + 1) ≃ᵢ Space (n + 1))
    {E : Set (Space (n + 1))} (hE : MeasurableSet (Space.coord '' E)) :
    (volume.withDensity fun z : EuclideanSpace ℝ (Fin (n + 1)) =>
        ENNReal.ofReal ((z (Fin.last n)) ^ (n + 1))⁻¹) (Space.coord '' (g '' E)) ≤
      (volume.withDensity fun z : EuclideanSpace ℝ (Fin (n + 1)) =>
        ENNReal.ofReal ((z (Fin.last n)) ^ (n + 1))⁻¹) (Space.coord '' E) := by
  set μ := volume.withDensity fun z : EuclideanSpace ℝ (Fin (n + 1)) =>
    ENNReal.ofReal ((z (Fin.last n)) ^ (n + 1))⁻¹
  refine UpperHalfSpace.le_of_forall_le_ofReal_exp_mul (k := 4 * (n + 1)) fun δ hδ => ?_
  have : SecondCountableTopology (Space (n + 1)) :=
    (Space.selfStructure (n + 1)).secondCountableTopology
  rcases E.eq_empty_or_nonempty with rfl | ⟨x₀, -⟩
  · simp
  obtain ⟨t, htc, ht⟩ := TopologicalSpace.countable_cover_nhds
    (f := fun x : Space (n + 1) => Metric.ball x δ) fun x => Metric.ball_mem_nhds x hδ
  obtain ⟨seq, rfl⟩ := htc.exists_eq_range (by
    obtain ⟨x, hx, -⟩ := mem_iUnion₂.1 (ht.symm.subset (mem_univ x₀))
    exact ⟨x, hx⟩)
  rw [biUnion_range] at ht
  set B : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    disjointed fun k => Space.coord '' Metric.ball (seq k) δ with hB
  let D : ℕ → Set (Space (n + 1)) := fun k => E ∩ Space.coord ⁻¹' B k
  have himg : ∀ k, Space.coord '' D k = Space.coord '' E ∩ B k := fun k =>
    image_inter_preimage _ _ _
  have hDm : ∀ k, MeasurableSet (Space.coord '' D k) := fun k => himg k ▸ hE.inter
    (MeasurableSet.disjointed
      (fun j => (Space.isOpenEmbedding_coord.isOpenMap _ Metric.isOpen_ball).measurableSet) k)
  have hsub : ∀ k, D k ⊆ Metric.ball (seq k) δ := fun k x hx =>
    Space.isOpenEmbedding_coord.injective.mem_set_image.1
      (disjointed_subset (fun j => Space.coord '' Metric.ball (seq j) δ) k hx.2)
  have hU : ⋃ k, D k = E := by
    rw [← inter_iUnion, ← preimage_iUnion, hB, iUnion_disjointed, ← image_iUnion, ht,
      preimage_image_eq _ Space.isOpenEmbedding_coord.injective, inter_univ]
  calc μ (Space.coord '' (g '' E)) = μ (⋃ k, Space.coord '' (g '' D k)) := by
        rw [← image_iUnion, ← image_iUnion, hU]
    _ ≤ ∑' k, μ (Space.coord '' (g '' D k)) := measure_iUnion_le _
    _ ≤ ∑' k, ENNReal.ofReal (Real.exp (4 * (n + 1) * δ)) * μ (Space.coord '' D k) :=
        ENNReal.tsum_le_tsum fun k =>
          volume_coord_image_le_of_subset_ball g (seq k) (hsub k)
    _ = ENNReal.ofReal (Real.exp (4 * (n + 1) * δ)) * μ (Space.coord '' E) := by
        rw [ENNReal.tsum_mul_left, ← measure_iUnion (fun i j hij => by
          rw [Function.onFun, himg, himg]
          exact (disjoint_disjointed _ hij).mono inter_subset_right inter_subset_right) hDm,
          ← image_iUnion, hU]

/-- The isometries of hyperbolic space preserve the measure `dx₀ ⋯ dxₙ / xₙⁿ⁺¹`. -/
theorem volume_coord_image_isometryEquiv (g : Space (n + 1) ≃ᵢ Space (n + 1))
    {E : Set (Space (n + 1))} (hE : MeasurableSet (Space.coord '' E)) :
    (volume.withDensity fun z : EuclideanSpace ℝ (Fin (n + 1)) =>
        ENNReal.ofReal ((z (Fin.last n)) ^ (n + 1))⁻¹) (Space.coord '' (g '' E)) =
      (volume.withDensity fun z : EuclideanSpace ℝ (Fin (n + 1)) =>
        ENNReal.ofReal ((z (Fin.last n)) ^ (n + 1))⁻¹) (Space.coord '' E) := by
  borelize (Space (n + 1))
  have hgE : MeasurableSet (Space.coord '' (g '' E)) :=
    Space.isOpenEmbedding_coord.measurableEmbedding.measurableSet_image.2
      (g.toHomeomorph.measurableEmbedding.measurableSet_image.2
        (Space.isOpenEmbedding_coord.measurableEmbedding.measurableSet_image.1 hE))
  refine le_antisymm (volume_coord_image_isometryEquiv_le g hE) ?_
  have h := volume_coord_image_isometryEquiv_le g.symm hgE
  rwa [← image_comp g.symm g, IsometryEquiv.symm_comp_self, image_id] at h

/-- In the structure pulled back by a local homeomorphism `f` a chart gives a set at least the
measure that `f` gives it. -/
theorem volume_coord_image_le_of_mem_atlas {M : Type*} [TopologicalSpace M]
    [SecondCountableTopology M] {f : M → Space (n + 1)} (hf : IsLocalHomeomorph f)
    {φ : OpenPartialHomeomorph M (Space (n + 1))}
    (hφ : φ ∈ (GX.Structure.ofLocalHomeomorph (Space (n + 1) ≃ᵢ Space (n + 1)) hf).atlas)
    {A : Set M} (hA : A ⊆ φ.source) :
    (volume.withDensity fun z : EuclideanSpace ℝ (Fin (n + 1)) =>
        ENNReal.ofReal ((z (Fin.last n)) ^ (n + 1))⁻¹) (Space.coord '' (f '' A)) ≤
      (volume.withDensity fun z : EuclideanSpace ℝ (Fin (n + 1)) =>
        ENNReal.ofReal ((z (Fin.last n)) ^ (n + 1))⁻¹) (Space.coord '' (φ '' A)) := by
  set μ := volume.withDensity fun z : EuclideanSpace ℝ (Fin (n + 1)) =>
    ENNReal.ofReal ((z (Fin.last n)) ^ (n + 1))⁻¹
  have hloc : ∀ x : φ.source, ∃ g : Space (n + 1) ≃ᵢ Space (n + 1),
      ∀ᶠ y in 𝓝 (x : M), f y = g • φ y := fun ⟨x, hx⟩ =>
    GX.Structure.eventually_eq_smul_of_mem_atlas_ofLocalHomeomorph hf hφ hx
  choose g hg using hloc
  choose V hVsub hVo hVx using fun x => mem_nhds_iff.1 (hg x)
  obtain ⟨t, htc, htU⟩ := TopologicalSpace.isOpen_iUnion_countable V hVo
  rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  have hcover : A ⊆ ⋃ x ∈ t, V x := fun x hx => by
    rw [htU]
    exact mem_iUnion.2 ⟨⟨x, hA hx⟩, hVx ⟨x, hA hx⟩⟩
  obtain ⟨seq, rfl⟩ := htc.exists_eq_range (by
    obtain ⟨x, hx, -⟩ := mem_iUnion₂.1 (hcover hx₀)
    exact ⟨x, hx⟩)
  set T := toMeasurable μ (Space.coord '' (φ '' A))
  -- disjoint pieces of the image, each carried into the values of `f` by one isometry
  let W : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    fun k => Space.coord '' (φ '' (φ.source ∩ V (seq k)))
  have hWo : ∀ k, IsOpen (W k) := fun k => Space.isOpenEmbedding_coord.isOpenMap _
    (φ.isOpen_image_of_subset_source (φ.open_source.inter (hVo _)) inter_subset_left)
  let B : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1))) := fun k => disjointed W k ∩ T
  have hBm : ∀ k, MeasurableSet (B k) := fun k =>
    (MeasurableSet.disjointed (fun j => (hWo j).measurableSet) k).inter
      (measurableSet_toMeasurable _ _)
  have himg : ∀ k, Space.coord '' (Space.coord ⁻¹' B k) = B k := fun k =>
    image_preimage_eq_of_subset fun z hz => by
      obtain ⟨x, -, rfl⟩ := disjointed_subset W k hz.1
      exact mem_range_self x
  have hAB : f '' A ⊆ ⋃ k, g (seq k) '' (Space.coord ⁻¹' B k) := by
    rintro _ ⟨x, hx, rfl⟩
    have h1 : Space.coord (φ x) ∈ ⋃ j, W j := by
      obtain ⟨_, ⟨j, rfl⟩, hj⟩ := mem_iUnion₂.1 (hcover hx)
      exact mem_iUnion.2 ⟨j, mem_image_of_mem _ (mem_image_of_mem _ ⟨hA hx, hj⟩)⟩
    rw [← iUnion_disjointed] at h1
    obtain ⟨k, hk⟩ := mem_iUnion.1 h1
    obtain ⟨_, ⟨y, hy, rfl⟩, hyx⟩ := disjointed_subset W k hk
    obtain rfl := φ.injOn hy.1 (hA hx) (Space.isOpenEmbedding_coord.injective hyx)
    exact mem_iUnion.2 ⟨k, φ y,
      ⟨hk, subset_toMeasurable _ _ (mem_image_of_mem _ (mem_image_of_mem _ hx))⟩,
      (hVsub _ hy.2).symm⟩
  calc μ (Space.coord '' (f '' A))
      ≤ μ (⋃ k, Space.coord '' (g (seq k) '' (Space.coord ⁻¹' B k))) := by
        rw [← image_iUnion]
        exact measure_mono (image_mono hAB)
    _ ≤ ∑' k, μ (Space.coord '' (g (seq k) '' (Space.coord ⁻¹' B k))) := measure_iUnion_le _
    _ = ∑' k, μ (B k) := tsum_congr fun k => by
        rw [volume_coord_image_isometryEquiv (g (seq k)) ((himg k).symm ▸ hBm k), himg]
    _ = μ (⋃ k, B k) := (measure_iUnion (fun i j hij =>
        (disjoint_disjointed W hij).mono inter_subset_left inter_subset_left) hBm).symm
    _ ≤ μ T := measure_mono (iUnion_subset fun k => inter_subset_right)
    _ = μ (Space.coord '' (φ '' A)) := measure_toMeasurable _

/-- In the structure pulled back by a local homeomorphism `f` the volumes of the pieces of a
covering have at least the measure of the values of `f` as their sum. -/
theorem volume_coord_range_le_tsum {M : Type*} [TopologicalSpace M] [SecondCountableTopology M]
    {f : M → Space (n + 1)} (hf : IsLocalHomeomorph f)
    {c : Set (OpenPartialHomeomorph M (Space (n + 1)) × Set M)} (hc : c.Countable)
    (hmem : ∀ p ∈ c, p.1 ∈ (GX.Structure.ofLocalHomeomorph
      (Space (n + 1) ≃ᵢ Space (n + 1)) hf).atlas ∧ p.2 ⊆ p.1.source)
    (hcov : ⋃ p ∈ c, p.2 = univ) :
    (volume.withDensity fun z : EuclideanSpace ℝ (Fin (n + 1)) =>
        ENNReal.ofReal ((z (Fin.last n)) ^ (n + 1))⁻¹) (Space.coord '' range f) ≤
      ∑' p : c, (volume.withDensity fun z : EuclideanSpace ℝ (Fin (n + 1)) =>
        ENNReal.ofReal ((z (Fin.last n)) ^ (n + 1))⁻¹) (Space.coord '' (p.1.1 '' p.1.2)) := by
  have := hc.to_subtype
  calc _ ≤ (volume.withDensity fun z : EuclideanSpace ℝ (Fin (n + 1)) =>
        ENNReal.ofReal ((z (Fin.last n)) ^ (n + 1))⁻¹)
          (⋃ p : c, Space.coord '' (f '' p.1.2)) := by
        refine measure_mono ?_
        rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
        obtain ⟨p, hp, hx⟩ := mem_iUnion₂.1 (hcov.symm.subset (mem_univ x))
        exact mem_iUnion.2 ⟨⟨p, hp⟩, f x, mem_image_of_mem _ hx, rfl⟩
    _ ≤ _ := (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun p =>
        volume_coord_image_le_of_mem_atlas hf (hmem p.1 p.2).1 (hmem p.1 p.2).2)

/-- The upper half-space has infinite measure for `dx₀ ⋯ dxₙ / xₙⁿ⁺¹`. -/
theorem volume_range_coord :
    (volume.withDensity fun z : EuclideanSpace ℝ (Fin (n + 1)) =>
      ENNReal.ofReal ((z (Fin.last n)) ^ (n + 1))⁻¹) (range (Space.coord (n := n))) = ⊤ := by
  set μ := volume.withDensity fun z : EuclideanSpace ℝ (Fin (n + 1)) =>
    ENNReal.ofReal ((z (Fin.last n)) ^ (n + 1))⁻¹
  let R : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1))) := fun k =>
    {z | (2 : ℝ) ^ k < z (Fin.last n) ∧ z (Fin.last n) < 2 ^ (k + 1)}
  have hRo : ∀ k, IsOpen (R k) := fun k =>
    (isOpen_lt continuous_const (EuclideanSpace.proj (Fin.last n)).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (Fin.last n)).continuous continuous_const)
  have hRr : ∀ k, R k ⊆ range (Space.coord (n := n)) := fun k z hz =>
    ⟨show Space (n + 1) from (⟨z, (pow_pos two_pos k).trans hz.1⟩ : HalfSpaceModel n), rfl⟩
  have hdisj : Pairwise (Function.onFun Disjoint R) := by
    refine (pairwise_disjoint_on R).2 fun i j hij => disjoint_left.2 ?_
    intro z hi hj
    have : (2 : ℝ) ^ (i + 1) ≤ 2 ^ j := pow_le_pow_right₀ one_le_two hij
    linarith [hi.2, hj.1]
  have hmeas : Measurable fun z : EuclideanSpace ℝ (Fin (n + 1)) =>
      ENNReal.ofReal ((z (Fin.last n)) ^ (n + 1))⁻¹ := by fun_prop
  have h0 : μ (R 0) ≠ 0 := by
    rw [Ne, withDensity_apply_eq_zero hmeas]
    have hsub : R 0 ⊆ {z | ENNReal.ofReal ((z (Fin.last n)) ^ (n + 1))⁻¹ ≠ 0} := fun z hz => by
      have : (0 : ℝ) < z (Fin.last n) := (pow_pos two_pos 0).trans hz.1
      simpa using pow_pos this (n + 1)
    rw [inter_eq_right.2 hsub]
    refine ((hRo 0).measure_pos volume ⟨EuclideanSpace.single (Fin.last n) (3 / 2 : ℝ), ?_⟩).ne'
    simp only [R, mem_ofPred_eq, PiLp.single_apply, if_true]
    norm_num
  have hscale : ∀ k, μ (R k) = μ (R 0) := fun k => by
    let g : Space (n + 1) ≃ᵢ Space (n + 1) :=
      HalfSpaceModel.dilation ((2 : ℝ) ^ k) (pow_pos two_pos k)
    have h1 : Space.coord '' (Space.coord ⁻¹' R 0) = R 0 :=
      image_preimage_eq_of_subset (hRr 0)
    have h2 : Space.coord '' (g '' (Space.coord ⁻¹' R 0)) = R k := by
      rw [image_image]
      change (fun x => (2 : ℝ) ^ k • Space.coord x) '' (Space.coord ⁻¹' R 0) = R k
      rw [← image_image (fun z => (2 : ℝ) ^ k • z) Space.coord, h1]
      ext z
      have hp : (0 : ℝ) < 2 ^ k := pow_pos two_pos k
      constructor
      · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
        simp only [R, mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, pow_succ] at hw1 hw2 ⊢
        constructor <;> nlinarith
      · rintro ⟨hz1, hz2⟩
        refine ⟨((2 : ℝ) ^ k)⁻¹ • z, ?_, smul_inv_smul₀ hp.ne' z⟩
        simp only [R, mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, pow_succ] at hz1 hz2 ⊢
        rw [← div_eq_inv_mul, lt_div_iff₀ hp, div_lt_iff₀ hp]
        constructor <;> linarith
    rw [← h2, volume_coord_image_isometryEquiv g (h1.symm ▸ (hRo 0).measurableSet), h1]
  refine top_le_iff.1 (le_trans ?_ (measure_mono (iUnion_subset hRr)))
  rw [measure_iUnion hdisj fun k => (hRo k).measurableSet, tsum_congr hscale,
    ENNReal.tsum_const_eq_top_of_ne_zero h0]

/-- Hyperbolic space of every dimension `n + 1` has infinite volume. -/
theorem not_hasFiniteTotalVolume_selfStructure (n : ℕ) :
    ¬ HasFiniteTotalVolume (Space.selfStructure (n + 1)) := by
  rintro ⟨c, hc, hmem, hcov, hsum⟩
  have : SecondCountableTopology (Space (n + 1)) :=
    (Space.selfStructure (n + 1)).secondCountableTopology
  have h := volume_coord_range_le_tsum (Homeomorph.refl (Space (n + 1))).isLocalHomeomorph
    hc hmem hcov
  rw [show range (Homeomorph.refl (Space (n + 1))) = univ from range_id, image_univ,
    volume_range_coord] at h
  exact hsum.ne (top_le_iff.1 h)

/-- An open subset of hyperbolic space of finite measure for `dx₀ ⋯ dxₙ / xₙⁿ⁺¹` has finite
volume. -/
theorem hasFiniteTotalVolume_openStructure {U : Set (Space (n + 1))} (hU : IsOpen U)
    (h : (volume.withDensity fun z : EuclideanSpace ℝ (Fin (n + 1)) =>
      ENNReal.ofReal ((z (Fin.last n)) ^ (n + 1))⁻¹) (Space.coord '' U) < ⊤) :
    HasFiniteTotalVolume (Space.openStructure hU) := by
  rcases isEmpty_or_nonempty U with hE | hne
  · exact ⟨∅, countable_empty, by simp, by simp [Set.eq_empty_of_isEmpty], by simp⟩
  set i := hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : U → Space (n + 1))
  refine ⟨{(i, univ)}, countable_singleton _, ?_, by simp, ?_⟩
  · rintro _ rfl
    exact ⟨Space.mem_atlas_openStructure hU fun _ _ => rfl, fun _ _ => mem_univ _⟩
  · rw [tsum_singleton (i, univ) fun p : OpenPartialHomeomorph U (Space (n + 1)) × Set U =>
      (volume.withDensity fun z : EuclideanSpace ℝ (Fin (n + 1)) =>
        ENNReal.ofReal ((z (Fin.last n)) ^ (n + 1))⁻¹) (Space.coord '' (p.1 '' p.2))]
    refine lt_of_le_of_lt (measure_mono (image_mono ?_)) h
    rintro _ ⟨x, -, rfl⟩
    exact x.2

/-- An open subset of hyperbolic space has finite volume exactly when its measure for
`dx₀ ⋯ dxₙ / xₙⁿ⁺¹` is finite. -/
theorem hasFiniteTotalVolume_openStructure_iff {U : Set (Space (n + 1))} (hU : IsOpen U) :
    HasFiniteTotalVolume (Space.openStructure hU) ↔
      (volume.withDensity fun z : EuclideanSpace ℝ (Fin (n + 1)) =>
        ENNReal.ofReal ((z (Fin.last n)) ^ (n + 1))⁻¹) (Space.coord '' U) < ⊤ := by
  refine ⟨?_, hasFiniteTotalVolume_openStructure hU⟩
  rintro ⟨c, hc, hmem, hcov, hsum⟩
  have : SecondCountableTopology U := (Space.openStructure hU).secondCountableTopology
  have h := volume_coord_range_le_tsum hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    hc hmem hcov
  rw [Subtype.range_coe] at h
  exact h.trans_lt hsum

/-- The region over `A` above height `1` has volume `vol(A) / n` in hyperbolic space of dimension
`n + 1`, `n ≥ 1`: half the area of `A` in dimension three. -/
theorem volume_cusp (hn : 0 < n) {A : Set (Fin n → ℝ)} (hA : MeasurableSet A) :
    (volume.withDensity fun z : EuclideanSpace ℝ (Fin (n + 1)) =>
      ENNReal.ofReal ((z (Fin.last n)) ^ (n + 1))⁻¹)
        {z | (fun i => z (Fin.castSucc i)) ∈ A ∧ 1 < z (Fin.last n)} =
      volume A / n := by
  let ψ : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵐ ℝ × (Fin n → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n))
  have hψ : MeasurePreserving ψ volume volume :=
    (PiLp.volume_preserving_ofLp (Fin (n + 1))).trans
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n))
  have hψv : ∀ z, ψ z = (z (Fin.last n), fun i => z (Fin.castSucc i)) := fun z => by
    refine Prod.ext ?_ (funext fun i => ?_) <;>
      simp [ψ, MeasurableEquiv.piFinSuccAbove, Fin.init]
  have hS : {z : EuclideanSpace ℝ (Fin (n + 1)) |
      (fun i => z (Fin.castSucc i)) ∈ A ∧ 1 < z (Fin.last n)} = ψ ⁻¹' (Ioi 1 ×ˢ A) := by
    ext z
    simp [hψv, and_comm]
  rw [hS, withDensity_apply _ (ψ.measurable (measurableSet_Ioi.prod hA))]
  calc _ = ∫⁻ q in Ioi 1 ×ˢ A, ENNReal.ofReal (q.1 ^ (n + 1))⁻¹ := by
        rw [← hψ.setLIntegral_comp_preimage (measurableSet_Ioi.prod hA) (by fun_prop)]
        refine setLIntegral_congr_fun (ψ.measurable (measurableSet_Ioi.prod hA)) fun z _ => ?_
        rw [hψv]
    _ = ∫⁻ t in Ioi (1 : ℝ), ∫⁻ _ in A, ENNReal.ofReal (t ^ (n + 1))⁻¹ := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ (by fun_prop)]
    _ = (∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ (n + 1))⁻¹) * volume A := by
        simp only [setLIntegral_const]
        exact lintegral_mul_const _ (by fun_prop)
    _ = volume A / n := by
        have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
        have hlt : -((n : ℝ) + 1) < -1 := by linarith
        have hpow : ∀ t ∈ Ioi (1 : ℝ), (t ^ (n + 1))⁻¹ = t ^ (-((n : ℝ) + 1)) := fun t ht => by
          rw [Real.rpow_neg (zero_le_one.trans (le_of_lt ht)), ← Real.rpow_natCast]
          norm_num
        rw [setLIntegral_congr_fun measurableSet_Ioi fun t ht => by rw [hpow t ht],
          ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hlt one_pos)
            (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
              Real.rpow_nonneg (zero_le_one.trans (le_of_lt ht)) _),
          integral_Ioi_rpow_of_lt hlt one_pos, Real.one_rpow,
          show -1 / (-((n : ℝ) + 1) + 1) = (n : ℝ)⁻¹ by field_simp; ring_nf; field_simp,
          ENNReal.ofReal_inv_of_pos hn', ENNReal.ofReal_natCast, mul_comm, ← div_eq_mul_inv]

/-- The points over `A` above height `1` form an open set. -/
theorem isOpen_cusp {A : Set (Fin n → ℝ)} (hA : IsOpen A) :
    IsOpen (Space.coord ⁻¹' {z : EuclideanSpace ℝ (Fin (n + 1)) |
      (fun i => z (Fin.castSucc i)) ∈ A ∧ 1 < z (Fin.last n)}) := by
  refine Space.isOpenEmbedding_coord.continuous.isOpen_preimage _ ((hA.preimage ?_).inter
    (isOpen_lt continuous_const (EuclideanSpace.proj (Fin.last n)).continuous))
  exact continuous_pi fun i => (EuclideanSpace.proj (Fin.castSucc i)).continuous

/-- In dimension at least two a cusp over an open set of finite area has finite volume. -/
theorem hasFiniteTotalVolume_cusp (hn : 0 < n) {A : Set (Fin n → ℝ)} (hA : IsOpen A)
    (hfin : volume A < ⊤) : HasFiniteTotalVolume (Space.openStructure (isOpen_cusp hA)) := by
  refine hasFiniteTotalVolume_openStructure _
    (lt_of_le_of_lt (measure_mono (image_preimage_subset _ _)) ?_)
  rw [volume_cusp hn hA.measurableSet]
  exact ENNReal.div_lt_top hfin.ne (Nat.cast_ne_zero.2 hn.ne')

/-- A cusp over a nonempty set is not compact. -/
theorem not_compactSpace_cusp {A : Set (Fin n → ℝ)} (hne : A.Nonempty) :
    ¬ CompactSpace (Space.coord ⁻¹' {z : EuclideanSpace ℝ (Fin (n + 1)) |
      (fun i => z (Fin.castSucc i)) ∈ A ∧ 1 < z (Fin.last n)}) := by
  intro h
  set U := Space.coord ⁻¹' {z : EuclideanSpace ℝ (Fin (n + 1)) |
    (fun i => z (Fin.castSucc i)) ∈ A ∧ 1 < z (Fin.last n)}
  have hc : Continuous fun x : U => Space.coord (x : Space (n + 1)) (Fin.last n) :=
    (EuclideanSpace.proj (Fin.last n)).continuous.comp
      (Space.isOpenEmbedding_coord.continuous.comp continuous_subtype_val)
  obtain ⟨B, hB⟩ := (isCompact_range hc).bddAbove
  obtain ⟨a, ha⟩ := hne
  have ht : 0 < |B| + 2 := by positivity
  let p : Space (n + 1) := show HalfSpaceModel n from
    ⟨WithLp.toLp 2 (Fin.snoc a (|B| + 2)), by simpa using ht⟩
  have hp : p ∈ U := by
    constructor
    · simpa [p, Space.coord, Space.toHalfSpaceModel] using ha
    · simp [p, Space.coord, Space.toHalfSpaceModel]
      linarith [abs_nonneg B]
  have := hB ⟨⟨p, hp⟩, rfl⟩
  simp [p, Space.coord, Space.toHalfSpaceModel] at this
  linarith [le_abs_self B]

/-- A cusp is not complete: its points descending to height `1` converge to no point of it. -/
theorem not_completeSpace_cusp {A : Set (Fin n → ℝ)} (hA : IsOpen A) (hne : A.Nonempty) :
    ¬ CompleteSpace (Space.openStructure (isOpen_cusp hA)).Metrized := by
  intro hcomp
  obtain ⟨a, ha⟩ := hne
  let U := Space.coord ⁻¹' {z : EuclideanSpace ℝ (Fin (n + 1)) |
    (fun i => z (Fin.castSucc i)) ∈ A ∧ 1 < z (Fin.last n)}
  have hU : IsOpen U := isOpen_cusp hA
  let S := Space.openStructure hU
  let d : ℕ → ℝ := fun k => 1 / (k + 1)
  have hd : ∀ k, 0 < d k := fun k => by positivity
  let e : ℕ → HalfSpaceModel n := fun k =>
    ⟨WithLp.toLp 2 (Fin.snoc a (1 + d k)), by simp [add_pos one_pos (hd k)]⟩
  have he : ∀ k, (e k).height = 1 + d k := fun k => by simp [e, HalfSpaceModel.height]
  have hmem : ∀ k, (e k : Space (n + 1)) ∈ U := fun k => by
    refine ⟨?_, ?_⟩
    · simpa [e, Space.coord, Space.toHalfSpaceModel] using ha
    · change 1 < (e k).height
      linarith [he k, hd k]
  let u : ℕ → S.Metrized := fun k => (⟨e k, hmem k⟩ : U)
  have hlim : Tendsto (fun k => 1 + d k) atTop (𝓝 1) := by
    simpa [d] using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hcauchy : CauchySeq u := by
    have hc := hlim.cauchySeq
    rw [EMetric.cauchySeq_iff] at hc ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hc ε hε
    refine ⟨N, fun j hj k hk => lt_of_le_of_lt ?_ (hN j hj k hk)⟩
    have hseg : ∀ t, HalfSpaceModel.segment (e j) (e k) t ∈ U := fun t => by
      refine ⟨?_, ?_⟩
      · have hcs : (fun i => (HalfSpaceModel.segment (e j) (e k) t).1 (Fin.castSucc i)) = a := by
          funext i
          rw [HalfSpaceModel.segment_apply_coe]
          simp [e]
          ring
        change (fun i => (HalfSpaceModel.segment (e j) (e k) t).1 (Fin.castSucc i)) ∈ A
        rw [hcs]
        exact ha
      · exact lt_of_lt_of_le (lt_min (hmem j).2 (hmem k).2)
          (HalfSpaceModel.min_height_le_segment (e j) (e k) t)
    refine (HalfSpaceModel.pathEDist_openStructure_le hU (x := ⟨_, hmem j⟩) (y := ⟨_, hmem k⟩)
      hseg).trans ((HalfSpaceModel.eVariationOn_segment_le _ _).trans ?_)
    rw [edist_dist, Real.dist_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have hn : ‖(e j).1 - (e k).1‖ = |1 + d j - (1 + d k)| := by
      rw [show (e j).1 - (e k).1 =
          EuclideanSpace.single (Fin.last n) (1 + d j - (1 + d k)) from ?_,
        PiLp.norm_single, Real.norm_eq_abs]
      ext i
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [e]
    rw [hn, he, he]
    exact div_le_self (abs_nonneg _) (le_min (by linarith [hd j]) (by linarith [hd k]))
  obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete hcauchy
  let p : U := q
  have hH : Tendsto (fun k => (e k : Space (n + 1))) atTop (𝓝 p.1) :=
    tendsto_iff_edist_tendsto_0.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_iff_edist_tendsto_0.1 hq) (fun _ => zero_le) fun k =>
        edist_le_pathEDist_ofLocalHomeomorph (d := n + 1)
          hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph (⟨e k, hmem k⟩ : U) p)
  have hheight : Tendsto (fun k => 1 + d k) atTop (𝓝 (Space.coord p.1 (Fin.last n))) :=
    ((((EuclideanSpace.proj (Fin.last n)).continuous.comp
      Space.isOpenEmbedding_coord.continuous).tendsto p.1).comp hH).congr fun k => he k
  exact (p.2.2 : (1 : ℝ) < _).ne' (tendsto_nhds_unique hheight hlim)

/-- The cusp over the open unit square has volume one half. -/
theorem volume_cusp_square :
    (volume.withDensity fun z : EuclideanSpace ℝ (Fin 3) =>
      ENNReal.ofReal ((z (Fin.last 2)) ^ 3)⁻¹)
        {z | (fun i => z (Fin.castSucc i)) ∈ univ.pi (fun _ : Fin 2 => Ioo (0 : ℝ) 1) ∧
          1 < z (Fin.last 2)} = 1 / 2 := by
  rw [volume_cusp two_pos (MeasurableSet.univ_pi fun _ => measurableSet_Ioo), Real.volume_pi_Ioo]
  norm_num

end RefAgreement.Mostow

end
