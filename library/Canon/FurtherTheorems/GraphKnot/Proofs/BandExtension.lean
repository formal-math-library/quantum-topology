/-
Extension of an embedding of a band of the 3-sphere to a homeomorphism or a diffeomorphism.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Schoenflies.SphereBall
import Canon.Lemmas.Surface.DiscClassification
import Canon.Lemmas.Topology.SphereCone
import Canon.Models.InvarianceOfDomain.Final
import Canon.Topology.ThreeManifold.SmoothUniqueness.Proofs

/-!
# Extending a band of the 3-sphere

The band around the equator `x₀ = 0` of the 3-sphere is a product of a 2-sphere with an interval.
An embedding of it into the 3-sphere agrees near the equator with a homeomorphism of the 3-sphere:
central projection makes each of the two caps beyond the band a ball of space, and the generalized
Schoenflies theorem fills it.  If the embedding is smooth, the homeomorphism may be replaced by a
diffeomorphism.

## Main results

* `FurtherTheorems.GraphKnot.exists_homeomorph_of_band`;
* `FurtherTheorems.GraphKnot.exists_diffeomorph_of_opens`: a diffeomorphism of open sets, the first
  around the equator, agrees near the equator with one of the 3-sphere.
-/

noncomputable section

open Set Metric Topology Function
open scoped Manifold ContDiff

namespace FurtherTheorems.GraphKnot

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The 3-sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The squares of the coordinates of a point of the 3-sphere add up to one. -/
theorem sum_sq_sphere (x : S3) : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 + x.1 3 ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq x.1
  rw [mem_sphere_zero_iff_norm.1 x.2, Fin.sum_univ_four] at h
  simpa using h.symm

/-- Four numbers whose squares add up to one are the coordinates of a point of the 3-sphere. -/
theorem mem_sphere_of_sum_sq {v : EuclideanSpace ℝ (Fin 4)}
    (h : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 1) :
    v ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_four, h]

/-- The latitudes of an interval form a connected set. -/
theorem isPreconnected_latitudes {I : Set ℝ} (hI : OrdConnected I) :
    IsPreconnected {x : S3 | x.1 0 ∈ I} := by
  have hrank : 1 < Module.rank ℝ E3 := by
    rw [← Module.finrank_eq_rank]; exact_mod_cast by simp
  have hJ : IsPreconnected (I ∩ Icc (-1) 1) := (hI.inter ordConnected_Icc).isPreconnected
  have hprod := (isPreconnected_sphere hrank (0 : E3) 1).prod hJ
  let f : E3 × ℝ → EuclideanSpace ℝ (Fin 4) := fun p =>
    !₂[p.2, √(1 - p.2 ^ 2) * p.1 0, √(1 - p.2 ^ 2) * p.1 1, √(1 - p.2 ^ 2) * p.1 2]
  have hf : Continuous f := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i <;> simp <;> fun_prop)
  rw [← IsInducing.subtypeVal.isPreconnected_image]
  convert hprod.image f hf.continuousOn using 1
  ext x
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hs := sum_sq_sphere x
    have h1 : x.1 0 ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg (x.1 1), sq_nonneg (x.1 2), sq_nonneg (x.1 3)]
    have hI' : x.1 0 ∈ I ∩ Icc (-1) 1 := ⟨hx, abs_le.1 (by rwa [← sq_le_one_iff_abs_le_one])⟩
    have hr : √(1 - x.1 0 ^ 2) ^ 2 = 1 - x.1 0 ^ 2 := Real.sq_sqrt (by linarith)
    rcases eq_or_ne (√(1 - x.1 0 ^ 2)) 0 with h0 | h0
    · rw [h0] at hr
      have h2 : x.1 1 = 0 := by nlinarith [sq_nonneg (x.1 1), sq_nonneg (x.1 2), sq_nonneg (x.1 3)]
      have h3 : x.1 2 = 0 := by nlinarith [sq_nonneg (x.1 1), sq_nonneg (x.1 2), sq_nonneg (x.1 3)]
      have h4 : x.1 3 = 0 := by nlinarith [sq_nonneg (x.1 1), sq_nonneg (x.1 2), sq_nonneg (x.1 3)]
      refine ⟨(EuclideanSpace.single 0 1, x.1 0), ⟨by simp, hI'⟩, ?_⟩
      ext i
      fin_cases i <;> simp [f, h0, h2, h3, h4]
    · refine ⟨((√(1 - x.1 0 ^ 2))⁻¹ • !₂[x.1 1, x.1 2, x.1 3], x.1 0), ⟨?_, hI'⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        have h0' : 1 - x.1 0 ^ 2 ≠ 0 := by rw [← hr]; exact pow_ne_zero 2 h0
        simp only [PiLp.smul_apply, smul_eq_mul, norm_mul, mul_pow, norm_inv, inv_pow,
          Real.norm_eq_abs, sq_abs, hr, Matrix.cons_val]
        field_simp
        linear_combination hs
      · ext i
        fin_cases i <;> simp [f, h0]
  · rintro ⟨⟨u, s⟩, ⟨hu, hs⟩, rfl⟩
    have hu' : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
      have : ‖u‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.1 hu, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at this
      simpa using this
    have hr : √(1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by nlinarith [hs.2.1, hs.2.2])
    refine ⟨⟨f (u, s), mem_sphere_of_sum_sq ?_⟩, hs.1, rfl⟩
    simp only [f, Matrix.cons_val, mul_pow, hr]
    linear_combination (1 - s ^ 2) * hu'

/-- The point of the open half-sphere `x₀ > 0` over a point of space, by central projection. -/
def capPoint (p : E3) : S3 :=
  ⟨!₂[1 / √(1 + ‖p‖ ^ 2), p 0 / √(1 + ‖p‖ ^ 2), p 1 / √(1 + ‖p‖ ^ 2), p 2 / √(1 + ‖p‖ ^ 2)], by
    apply mem_sphere_of_sum_sq
    have h : √(1 + ‖p‖ ^ 2) ^ 2 = 1 + ‖p‖ ^ 2 := Real.sq_sqrt (by positivity)
    have h0 : √(1 + ‖p‖ ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    simp only [Matrix.cons_val]
    field_simp
    rw [h, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp
    ring⟩

/-- The central projection of a point of the 3-sphere. -/
def capCoord (x : S3) : E3 :=
  !₂[x.1 1 / x.1 0, x.1 2 / x.1 0, x.1 3 / x.1 0]

/-- Central projection back to the sphere is continuous. -/
theorem continuous_capPoint : Continuous capPoint := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  have h (p : E3) : √(1 + ‖p‖ ^ 2) ≠ 0 :=
    (Real.sqrt_pos.2 (by positivity)).ne'
  fin_cases i <;> simp <;> fun_prop (disch := exact h _)

/-- Central projection is continuous on the open half-sphere. -/
theorem continuousOn_capCoord : ContinuousOn capCoord {x | 0 < x.1 0} := by
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
  fin_cases i <;> simp <;>
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => ne_of_gt hx

/-- Central projection inverts the projection back to the sphere. -/
theorem capCoord_capPoint (p : E3) : capCoord (capPoint p) = p := by
  have h0 : √(1 + ‖p‖ ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  ext i
  fin_cases i <;> simp [capCoord, capPoint] <;> field_simp

/-- The projection back to the sphere inverts central projection on the half-sphere. -/
theorem capPoint_capCoord {x : S3} (hx : 0 < x.1 0) : capPoint (capCoord x) = x := by
  have h1 : √(1 + ‖capCoord x‖ ^ 2) = 1 / x.1 0 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three]
    simp only [capCoord, Real.norm_eq_abs, sq_abs]
    have := sum_sq_sphere x
    simp
    field_simp
    linear_combination this
  ext i
  fin_cases i <;> simp [capPoint, h1] <;> simp [capCoord] <;> field_simp

/-- Central projection turns the caps about the pole into balls. -/
theorem le_capPoint_iff {R : ℝ} (hR : 0 ≤ R) (p : E3) :
    1 / √(1 + R ^ 2) ≤ (capPoint p).1 0 ↔ ‖p‖ ≤ R := by
  show 1 / √(1 + R ^ 2) ≤ 1 / √(1 + ‖p‖ ^ 2) ↔ _
  rw [one_div_le_one_div (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 (by positivity)),
    Real.sqrt_le_sqrt_iff (by positivity), add_le_add_iff_left, sq_le_sq₀ (norm_nonneg p) hR]

/-- A round sphere in an open set of space has a bicollar in that set. -/
theorem exists_bicollar_subset {R : ℝ} (hR : 0 < R) {N : Set E3} (hN : IsOpen N)
    (hs : sphere 0 R ⊆ N) :
    ∃ c : sphere (0 : E3) 1 × ℝ → E3, IsOpenEmbedding c ∧ (∀ u, c (u, 0) = R • (u : E3)) ∧
      range c ⊆ N := by
  let D : sphere (0 : E3) 1 × ℝ → E3 := fun q => R • Real.exp q.2 • (q.1 : E3)
  have hD : IsOpenEmbedding D :=
    (Homeomorph.smulOfNeZero R hR.ne').isOpenEmbedding.comp Schoenflies.isOpenEmbedding_exp_smul
  have hD0 : ∀ u, D (u, 0) = R • (u : E3) := fun u => by simp [D]
  have : CompactSpace (sphere (0 : E3) 1) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  obtain ⟨V, W, -, hW, hV, h0, hVW⟩ := generalized_tube_lemma
    (isCompact_univ (X := sphere (0 : E3) 1)) (isCompact_singleton (x := (0 : ℝ)))
    (hN.preimage hD.continuous) (by
      rintro ⟨u, t⟩ ⟨-, rfl⟩
      exact hs (by
        rw [mem_sphere_zero_iff_norm, hD0, norm_smul, Real.norm_of_nonneg hR.le,
          mem_sphere_zero_iff_norm.1 u.2, mul_one]))
  obtain ⟨δ, hδ, hδW⟩ := Metric.isOpen_iff.1 hW 0 (h0 rfl)
  have hu : IsOpenEmbedding (OpenPartialHomeomorph.univBall (0 : ℝ) δ) :=
    (OpenPartialHomeomorph.univBall (0 : ℝ) δ).isOpenEmbedding
      (OpenPartialHomeomorph.univBall_source _ _)
  refine ⟨D ∘ Prod.map id (OpenPartialHomeomorph.univBall (0 : ℝ) δ),
    hD.comp (IsOpenEmbedding.id.prodMap hu), fun u => ?_, ?_⟩
  · simp [OpenPartialHomeomorph.univBall_apply_zero, hD0]
  · rintro _ ⟨⟨u, t⟩, rfl⟩
    refine hVW (mk_mem_prod (hV (mem_univ u)) (hδW ?_))
    rw [← OpenPartialHomeomorph.univBall_target (0 : ℝ) hδ]
    exact (OpenPartialHomeomorph.univBall (0 : ℝ) δ).map_source (by simp)

/-- **Filling a sphere.**  An embedding in the 3-sphere of a neighbourhood of a round sphere of
space agrees on that sphere with an embedding of the ball, off a given connected set. -/
theorem exists_filling {R : ℝ} (hR : 0 < R) {N : Set E3} (hN : IsOpen N) (hs : sphere 0 R ⊆ N)
    {G : E3 → S3} (hG : ContinuousOn G N) (hi : InjOn G N) {C : Set S3} (hC : IsPreconnected C)
    (hne : C.Nonempty) (hd : Disjoint (G '' sphere 0 R) C) :
    ∃ χ : E3 → S3, Continuous χ ∧ InjOn χ (closedBall 0 R) ∧ EqOn χ G (sphere 0 R) ∧
      Disjoint (range χ) C := by
  obtain ⟨c, hc, hc0, hcN⟩ := exists_bicollar_subset hR hN hs
  have hcN' : ∀ q, c q ∈ N := fun q => hcN (mem_range_self q)
  have hGc : IsOpenEmbedding (G ∘ c) := .of_continuous_injective_isOpenMap
    (hG.comp_continuous hc.continuous hcN')
    (fun q q' h => hc.injective (hi (hcN' q) (hcN' q') h)) fun V hV => by
      rw [image_comp]
      have hVN : c '' V ⊆ N := (image_subset_range _ _).trans hcN
      exact InvarianceOfDomain.isOpen_image_of_charted (E := E3) (F := E3) rfl
        (hc.isOpenMap V hV) (hG.mono hVN) (hi.mono hVN)
  have hR1 : ∀ u : sphere (0 : E3) 1, R • (u : E3) ∈ sphere (0 : E3) R := fun u => by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg hR.le,
      mem_sphere_zero_iff_norm.1 u.2, mul_one]
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  obtain ⟨f, hf, hfs, hfC⟩ := Schoenflies.exists_ball_sphere_disjoint (n := 3) (by norm_num) hGc hC
    hne (hd.mono_left (by
      rintro _ ⟨u, rfl⟩
      exact ⟨_, hR1 u, by simp [hc0]⟩))
  -- the boundary of the ball in the parametrisation given by `G`
  have : CompactSpace (sphere (0 : E3) 1) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  let i : sphere (0 : E3) 1 → closedBall (0 : E3) 1 := inclusion sphere_subset_closedBall
  have hfi : IsEmbedding (f ∘ i) := hf.comp (.inclusion _)
  have hg : IsEmbedding fun u : sphere (0 : E3) 1 => (G ∘ c) (u, 0) :=
    hGc.isEmbedding.comp (isEmbedding_prodMkLeft _)
  have hr : (range fun u : sphere (0 : E3) 1 => (G ∘ c) (u, 0)) = range (f ∘ i) := by
    rw [← hfs]
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q, mem_sphere_zero_iff_norm.2 hq⟩, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨i u, mem_sphere_zero_iff_norm.1 u.2, rfl⟩
  let h : sphere (0 : E3) 1 ≃ₜ sphere (0 : E3) 1 :=
    hg.toHomeomorph.trans ((Homeomorph.setCongr hr).trans hfi.toHomeomorph.symm)
  have hh : ∀ u, f (i (h u)) = G (R • (u : E3)) := fun u => by
    have h1 : hfi.toHomeomorph (h u) = Homeomorph.setCongr hr (hg.toHomeomorph u) :=
      hfi.toHomeomorph.apply_symm_apply _
    rw [← hc0]
    exact congrArg Subtype.val h1
  -- the retraction of space to the unit ball
  let r : E3 → closedBall (0 : E3) 1 := fun y => ⟨(max 1 ‖y‖)⁻¹ • y, by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity),
      inv_mul_le_one₀ (by positivity)]
    exact le_max_right _ _⟩
  have hr : Continuous r := .subtype_mk (((continuous_const.max continuous_norm).inv₀
    fun y => (lt_max_of_lt_left one_pos).ne').smul continuous_id) _
  have hr1 : ∀ y : E3, ‖y‖ ≤ 1 → (r y : E3) = y := fun y hy => by simp [r, hy]
  have hk : ∀ y ∈ closedBall (0 : E3) R, ‖R⁻¹ • y‖ ≤ 1 := fun y hy => by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_le_one₀ hR]
    exact mem_closedBall_zero_iff.1 hy
  refine ⟨fun y => f (Homeomorph.SphereCone.coneHomeomorph h (r (R⁻¹ • y))),
    hf.continuous.comp ((Homeomorph.continuous _).comp (hr.comp (continuous_const_smul _))),
    fun y hy y' hy' hyy => ?_, fun y hy => ?_, hfC.mono_left ?_⟩
  · have h1 := congrArg Subtype.val ((Homeomorph.injective _) (hf.injective hyy))
    rw [hr1 _ (hk y hy), hr1 _ (hk y' hy')] at h1
    exact smul_right_injective _ (inv_ne_zero hR.ne') h1
  · have hy1 : ‖R⁻¹ • y‖ = 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hR.le, mem_sphere_zero_iff_norm.1 hy,
        inv_mul_cancel₀ hR.ne']
    have h2 := hh ⟨R⁻¹ • y, mem_sphere_zero_iff_norm.2 hy1⟩
    rw [smul_inv_smul₀ hR.ne'] at h2
    rw [← h2]
    refine congrArg f (Subtype.ext ?_)
    rw [Homeomorph.SphereCone.coneHomeomorph_apply, hr1 _ hy1.le,
      Homeomorph.SphereCone.cone_of_norm_eq_one _ hy1]
  · rintro _ ⟨y, rfl⟩
    exact mem_range_self _

/-- **Filling a cap.**  A continuous injective map of the latitudes from `a` to `c` into the
3-sphere extends from the latitudes from `a` to `b < c` over the cap above them. -/
theorem exists_extension_cap {a b c : ℝ} (hb : 0 < b) (hb1 : b < 1) (hab : a < b) (hbc : b < c)
    {ψ : S3 → S3} (hψ : ContinuousOn ψ {x | a ≤ x.1 0 ∧ x.1 0 < c})
    (hi : InjOn ψ {x | a ≤ x.1 0 ∧ x.1 0 < c}) :
    ∃ H : S3 → S3, ContinuousOn H {x | a ≤ x.1 0} ∧ InjOn H {x | a ≤ x.1 0} ∧
      ∀ x, a ≤ x.1 0 → x.1 0 ≤ b → H x = ψ x := by
  obtain ⟨R, hR, hRb⟩ : ∃ R : ℝ, 0 < R ∧ 1 / √(1 + R ^ 2) = b := by
    have h1 : 0 < 1 / b ^ 2 - 1 := by
      rw [sub_pos, lt_div_iff₀ (by positivity)]
      nlinarith
    refine ⟨√(1 / b ^ 2 - 1), Real.sqrt_pos.2 h1, ?_⟩
    rw [Real.sq_sqrt h1.le, add_sub_cancel, Real.sqrt_div zero_le_one, Real.sqrt_one,
      Real.sqrt_sq hb.le, one_div_one_div]
  have hcap : ∀ p, b ≤ (capPoint p).1 0 ↔ ‖p‖ ≤ R := fun p => by rw [← hRb, le_capPoint_iff hR.le]
  have hx0 : Continuous fun x : S3 => x.1 0 := by fun_prop
  have hinj : Injective capPoint := LeftInverse.injective capCoord_capPoint
  have hsph : ∀ p ∈ sphere (0 : E3) R, (capPoint p).1 0 = b := fun p hp => by
    rw [← hRb]
    show 1 / √(1 + ‖p‖ ^ 2) = _
    rw [mem_sphere_zero_iff_norm.1 hp]
  obtain ⟨χ, hχc, hχi, hχψ, hχD⟩ := exists_filling hR
    (N := capPoint ⁻¹' {x | a < x.1 0 ∧ x.1 0 < c})
    (((isOpen_lt continuous_const hx0).inter (isOpen_lt hx0 continuous_const)).preimage
      continuous_capPoint)
    (fun p hp => ⟨(hsph p hp).symm ▸ hab, (hsph p hp).symm ▸ hbc⟩) (G := ψ ∘ capPoint)
    (hψ.comp continuous_capPoint.continuousOn fun p hp => ⟨hp.1.le, hp.2⟩)
    (fun p hp p' hp' h => hinj (hi ⟨hp.1.le, hp.2⟩ ⟨hp'.1.le, hp'.2⟩ h))
    (C := ψ '' {x | x.1 0 ∈ Ico a b})
    ((isPreconnected_latitudes ordConnected_Ico).image ψ (hψ.mono fun x hx =>
      ⟨hx.1, hx.2.trans hbc⟩)) (Nonempty.image ψ (by
        have h0 : max a (-1) ^ 2 ≤ 1 := by
          rw [sq_le_one_iff_abs_le_one, abs_le]
          exact ⟨le_max_right _ _, max_le (hab.le.trans hb1.le) (by norm_num)⟩
        exact ⟨⟨!₂[max a (-1), √(1 - max a (-1) ^ 2), 0, 0], mem_sphere_of_sum_sq (by
          simp [Real.sq_sqrt (sub_nonneg.2 h0)])⟩, le_max_left _ _, max_lt hab (by linarith)⟩))
    (by
      rw [disjoint_left]
      rintro _ ⟨p, hp, rfl⟩ ⟨y, hy, h⟩
      have := hi ⟨hy.1, hy.2.trans hbc⟩ ⟨(hsph p hp).symm ▸ hab.le, (hsph p hp).symm ▸ hbc⟩ h
      rw [this] at hy
      exact hy.2.ne (hsph p hp))
  have hK : ∀ x : S3, b ≤ x.1 0 → capCoord x ∈ closedBall 0 R := fun x hx => by
    rw [mem_closedBall_zero_iff, ← hcap, capPoint_capCoord (hb.trans_le hx)]
    exact hx
  have hfr : ∀ x : S3, x.1 0 = b → χ (capCoord x) = ψ x := fun x hx => by
    have hx' : capPoint (capCoord x) = x := capPoint_capCoord (hx ▸ hb)
    rw [hχψ (mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 (hK x hx.ge)) ?_)),
      comp_apply, hx']
    by_contra hlt
    obtain ⟨r, hr1, hr2⟩ := exists_between (not_le.1 hlt)
    have h1 := (le_capPoint_iff ((norm_nonneg _).trans hr1.le) (capCoord x)).2 hr1.le
    rw [hx', hx, ← hRb, one_div_le_one_div (Real.sqrt_pos.2 (by positivity))
      (Real.sqrt_pos.2 (by positivity)), Real.sqrt_le_sqrt_iff (by positivity),
      add_le_add_iff_left, sq_le_sq₀ hR.le ((norm_nonneg _).trans hr1.le)] at h1
    exact h1.not_gt hr2
  let H : S3 → S3 := fun x => if x.1 0 ≤ b then ψ x else χ (capCoord x)
  have hH : ∀ x : S3, b ≤ x.1 0 → H x = χ (capCoord x) := fun x hx => by
    simp only [H]
    split_ifs with h
    · exact (hfr x (h.antisymm hx)).symm
    · rfl
  refine ⟨H, ?_, ?_, fun x _ hx => if_pos hx⟩
  · have hcov : {x : S3 | a ≤ x.1 0} = {x | a ≤ x.1 0 ∧ x.1 0 ≤ b} ∪ {x | b ≤ x.1 0} := by
      ext x
      simp only [mem_union, mem_ofPred_eq]
      constructor
      · intro hx
        exact (le_total (x.1 0) b).imp (fun h => ⟨hx, h⟩) id
      · rintro (h | h)
        exacts [h.1, hab.le.trans h]
    rw [hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ ?_ ?_
    · exact (hψ.mono fun x hx => ⟨hx.1, hx.2.trans_lt hbc⟩).congr fun x hx => if_pos hx.2
    · exact (hχc.comp_continuousOn (continuousOn_capCoord.mono fun x hx => hb.trans_le hx)).congr hH
    · exact (isClosed_le continuous_const hx0).inter (isClosed_le hx0 continuous_const)
    · exact isClosed_le continuous_const hx0
  · have hcc : ∀ x y : S3, b ≤ x.1 0 → b ≤ y.1 0 → H x = H y → x = y := by
      intro x y hx hy h
      rw [hH x hx, hH y hy] at h
      rw [← capPoint_capCoord (hb.trans_le hx), hχi (hK x hx) (hK y hy) h,
        capPoint_capCoord (hb.trans_le hy)]
    have hmix : ∀ x y : S3, a ≤ x.1 0 → x.1 0 < b → b ≤ y.1 0 → H x ≠ H y := by
      intro x y hx hxb hy h
      rw [hH y hy, show H x = ψ x from if_pos hxb.le] at h
      exact hχD.notMem_of_mem_left ⟨_, h.symm⟩ (mem_image_of_mem ψ ⟨hx, hxb⟩)
    intro x hx y hy h
    rcases lt_or_ge (x.1 0) b with hxb | hxb
    · rcases lt_or_ge (y.1 0) b with hyb | hyb
      · rw [show H x = ψ x from if_pos hxb.le, show H y = ψ y from if_pos hyb.le] at h
        exact hi ⟨hx, hxb.trans hbc⟩ ⟨hy, hyb.trans hbc⟩ h
      · exact (hmix x y hx hxb hyb h).elim
    · rcases lt_or_ge (y.1 0) b with hyb | hyb
      · exact (hmix y x hy hyb hxb h.symm).elim
      · exact hcc x y hxb hyb h

/-- An injective continuous map of the 3-sphere into itself is surjective. -/
theorem surjective_of_injective_sphere {H : S3 → S3} (hc : Continuous H) (hi : Injective H) :
    Surjective H := by
  have : ConnectedSpace S3 := isConnected_iff_connectedSpace.1
    (isConnected_sphere (by rw [← Module.finrank_eq_rank]; exact_mod_cast by simp) 0 zero_le_one)
  exact range_eq_univ.1 (IsClopen.eq_univ ⟨(isCompact_range hc).isClosed,
    (InvarianceOfDomain.isOpenMap_of_charted (E := E3) (F := E3) rfl hc hi).isOpen_range⟩
    (range_nonempty H))

/-- **Filling both caps.**  An embedding of a neighbourhood of the equator `x₀ = 0` in the 3-sphere
agrees near the equator with a homeomorphism of the 3-sphere. -/
theorem exists_homeomorph_of_band {c : ℝ} (hc : 0 < c) {ψ : S3 → S3}
    (hψ : ContinuousOn ψ {x | |x.1 0| < c}) (hi : InjOn ψ {x | |x.1 0| < c}) :
    ∃ (G : S3 ≃ₜ S3) (δ : ℝ), 0 < δ ∧ ∀ x, |x.1 0| ≤ δ → G x = ψ x := by
  set b : ℝ := min c 1 / 4 with hb
  have hb0 : 0 < b := by positivity
  have hbc : 2 * b < c := by have := min_le_left c 1; linarith
  have hb1 : b < 1 := by have := min_le_right c 1; linarith
  have hsub : {x : S3 | -(2 * b) ≤ x.1 0 ∧ x.1 0 < 2 * b} ⊆ {x | |x.1 0| < c} :=
    fun x ⟨hx, hx'⟩ => by
      show |x.1 0| < c
      rw [abs_lt]
      constructor <;> linarith
  obtain ⟨H₁, hc₁, hi₁, h₁⟩ := exists_extension_cap hb0 hb1 (by linarith) (by linarith)
    (hψ.mono hsub) (hi.mono hsub)
  have hneg : ∀ x : S3, (-x).1 0 = -x.1 0 := fun x => rfl
  obtain ⟨H₂, hc₂, hi₂, h₂⟩ := exists_extension_cap (a := -2) (b := b) (c := 2 * b)
    (ψ := fun x => H₁ (-x)) hb0 hb1 (by linarith) (by linarith)
    (hc₁.comp continuous_neg.continuousOn fun x hx => by
      show -(2 * b) ≤ (-x).1 0
      rw [hneg]
      linarith [hx.2])
    (hi₁.comp neg_injective.injOn fun x hx => by
      show -(2 * b) ≤ (-x).1 0
      rw [hneg]
      linarith [hx.2])
  have hun : {x : S3 | -2 ≤ x.1 0} = univ := eq_univ_of_forall fun x => by
    have := sum_sq_sphere x
    show -2 ≤ x.1 0
    nlinarith [sq_nonneg (x.1 1), sq_nonneg (x.1 2), sq_nonneg (x.1 3)]
  rw [hun] at hc₂ hi₂
  have hcont : Continuous fun x => H₂ (-x) := (continuousOn_univ.1 hc₂).comp continuous_neg
  have hinj : Injective fun x => H₂ (-x) := (injOn_univ.1 hi₂).comp neg_injective
  refine ⟨hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _
    ⟨hinj, surjective_of_injective_sphere hcont hinj⟩), b, hb0, fun x hx => ?_⟩
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  show H₂ (-x) = ψ x
  rw [h₂ _ (by rw [hneg]; linarith) (by rw [hneg]; linarith), neg_neg, h₁ _ (by linarith) hx2]

/-- **Filling both caps smoothly.**  A smooth embedding of a neighbourhood of the equator `x₀ = 0`
in the 3-sphere agrees near the equator with a diffeomorphism of the 3-sphere. -/
theorem exists_diffeomorph_of_band {c : ℝ} (hc : 0 < c) {ψ : S3 → S3}
    (hψ : ∀ x : S3, |x.1 0| < c → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ x)
    (hi : InjOn ψ {x | |x.1 0| < c}) :
    ∃ (G : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3) (δ : ℝ), 0 < δ ∧ ∀ x, |x.1 0| ≤ δ → G x = ψ x := by
  have hx0 : Continuous fun x : S3 => |x.1 0| := by fun_prop
  obtain ⟨F, δ, hδ, hF⟩ := exists_homeomorph_of_band hc
    (fun x hx => (hψ x hx).contMDiffAt.continuousAt.continuousWithinAt) hi
  have hm : 0 < min δ c := lt_min hδ hc
  obtain ⟨G, hG⟩ := Manifold3.SmoothUniqueness.exists_diffeomorph_eqOn F
    (P := {x | |x.1 0| ≤ min δ c / 2}) (isClosed_le hx0 continuous_const) fun x hx => by
      have hx' : |x.1 0| < min δ c := lt_of_le_of_lt hx (half_lt_self hm)
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (hψ x (hx'.trans_le (min_le_right _ _))) ?_
      filter_upwards [(isOpen_lt hx0 continuous_const).mem_nhds hx'] with y hy
      exact (hF y (le_of_lt hy |>.trans (min_le_left _ _))).symm
  exact ⟨G, min δ c / 2, half_pos hm, fun x hx => (hG hx).trans
    (hF x (hx.trans ((half_le_self hm.le).trans (min_le_left _ _))))⟩

/-- **Extending a diffeomorphism of open sets.**  A diffeomorphism of two open subsets of the
3-sphere, the first around the equator `x₀ = 0`, agrees near the equator with a diffeomorphism of
the 3-sphere. -/
theorem exists_diffeomorph_of_opens {N U : TopologicalSpace.Opens S3}
    (Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ U) (hN : ∀ x : S3, x.1 0 = 0 → x ∈ N) :
    ∃ (G : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3) (δ : ℝ), 0 < δ ∧
      ∀ x, |x.1 0| ≤ δ → ∃ h : x ∈ N, G x = Φ ⟨x, h⟩ := by
  classical
  have hx0 : Continuous fun x : S3 => |x.1 0| := by fun_prop
  obtain ⟨c, hc, hcN⟩ : ∃ c > 0, ∀ x : S3, |x.1 0| < c → x ∈ N := by
    rcases (Nᶜ : Set S3).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun x _ => not_notMem.1 fun hx => h.subset hx⟩
    · obtain ⟨y, hy, hmin⟩ := N.isOpen.isClosed_compl.isCompact.exists_isMinOn h hx0.continuousOn
      exact ⟨|y.1 0|, abs_pos.2 fun h0 => hy (hN y h0), fun x hx =>
        not_notMem.1 fun hxN => (hmin hxN).not_gt hx⟩
  let ψ : S3 → S3 := fun x => if h : x ∈ N then Φ ⟨x, h⟩ else x
  have hψ : ∀ x : N, ψ x = Φ x := fun x => dif_pos x.2
  obtain ⟨G, δ, hδ, hG⟩ := exists_diffeomorph_of_band hc (ψ := ψ) (fun x hx => by
      refine Manifold.isLocalDiffeomorphAt_of_comp_right (w := (⟨x, hcN x hx⟩ : N))
        (Manifold.isLocalDiffeomorph_subtype_val N _) ?_
      rw [show ψ ∘ Subtype.val = Subtype.val ∘ Φ from funext hψ]
      exact (Φ.isLocalDiffeomorph _).comp (𝓡 3) S3 (Manifold.isLocalDiffeomorph_subtype_val U _))
    fun x hx y hy h => by
      rw [hψ ⟨x, hcN x hx⟩, hψ ⟨y, hcN y hy⟩] at h
      exact congrArg Subtype.val (Φ.injective (Subtype.ext h))
  refine ⟨G, min δ (c / 2), lt_min hδ (half_pos hc), fun x hx => ?_⟩
  have h : x ∈ N := hcN x (hx.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hc)))
  exact ⟨h, (hG x (hx.trans (min_le_left _ _))).trans (hψ ⟨x, h⟩)⟩

end FurtherTheorems.GraphKnot
