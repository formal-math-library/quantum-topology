/-
Charts along the new core of a band surgery.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.Span.CoreArcs
import Canon.DGGPR.Proofs.Local.ColumnMaps
import Canon.DGGPR.Proofs.Local.VariationExistence

/-!
# Charts along the core

A reparametrisation of the angle and a positive scale give a chart of space about the new core
in which the axis of the column runs forwards along the core, framed by its framing, and the
second coordinate is halved before the shear.

## Main definitions

* `DGGPR.Spanning.BandSurgery.stripMap`.

## Main results

* `DGGPR.Spanning.BandSurgery.image_stripMap_axisPoints`.
* `DGGPR.Spanning.BandSurgery.image_comp_figure`: a composite, half by half.
* `DGGPR.Spanning.BandSurgery.stripMap_ne_carriedPoint`.
-/

open scoped Manifold ContDiff Topology Real
open CategoryTheory MonoidalCategory RibbonGraphB Set Function BordismB Filter

noncomputable section

universe v u

namespace DGGPR.Spanning

/-- The height and the sheared position in half of the square. -/
def halfShear (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.2.2, planeShear (p.1, p.2.1 / 2))

theorem contDiff_halfShear : ContDiff ℝ ∞ halfShear := by
  unfold halfShear planeShear
  fun_prop

theorem halfShear_axis (t : ℝ) : halfShear (1 / 2, 1 / 2, t) = (t, 0, 0) := by
  norm_num [halfShear, planeShear]

theorem injective_halfShear : Function.Injective halfShear := fun p q h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (@injective_planeShear (p.1, p.2.1 / 2) (q.1, q.2.1 / 2) h2)
  exact Prod.ext e1 (Prod.ext ((div_left_inj' two_ne_zero).1 e2) h1)

theorem preservesAt_halfShear (p : ℝ × ℝ × ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation) halfShear p := by
  refine RibbonGraphB.preservesAt_space_of_det3_pos ?_
  let X : ℝ × ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let Y : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let Z : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  set s : ℝ := 4 * π * (p.1 + p.2.1 / 2 - 3 / 4)
  have hX : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.1) X p := X.hasFDerivAt
  have hY : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.1 * (2 : ℝ)⁻¹) ((2 : ℝ)⁻¹ • Y) p :=
    Y.hasFDerivAt.mul_const _
  have hZ : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.2) Z p := Z.hasFDerivAt
  have h : HasFDerivAt halfShear (Z.prod ((X + (2 : ℝ)⁻¹ • Y).prod
      ((4 * π)⁻¹ • (Real.cos s • (4 * π) • (X + (2 : ℝ)⁻¹ • Y)) - X))) p := by
    simp only [s, div_eq_mul_inv (p.2.1)]
    exact hZ.prodMk (((hX.add hY).sub_const (3 / 4)).prodMk
      ((((((hX.add hY).sub_const (3 / 4)).const_mul (4 * π)).sin).mul_const _).sub
        (hX.sub_const (1 / 2))))
  rw [h.fderiv]
  simp [RibbonGraphB.det3, X, Y, Z]
  ring_nf
  norm_num

/-- The angle of a height and the plane coordinates times a factor of the height. -/
def radialMap (φ ρ : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (φ p.1, ρ p.1 * p.2.1, ρ p.1 * p.2.2)

theorem contDiffAt_radialMap {φ ρ : ℝ → ℝ} {p : ℝ × ℝ × ℝ} (hφ : ContDiffAt ℝ ∞ φ p.1)
    (hρ : ContDiffAt ℝ ∞ ρ p.1) : ContDiffAt ℝ ∞ (radialMap φ ρ) p := by
  have h := hρ.comp p contDiffAt_fst
  exact (hφ.comp p contDiffAt_fst).prodMk
    ((h.mul (contDiffAt_fst.comp p contDiffAt_snd)).prodMk
      (h.mul (contDiffAt_snd.comp p contDiffAt_snd)))

theorem hasFDerivAt_radialMap {φ ρ : ℝ → ℝ} {p : ℝ × ℝ × ℝ} {d e : ℝ}
    (hφ : HasDerivAt φ d p.1) (hρ : HasDerivAt ρ e p.1) :
    ∃ L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ, HasFDerivAt (radialMap φ ρ) L p ∧
      ∀ v, L v =
        (d * v.1, ρ p.1 * v.2.1 + p.2.1 * (e * v.1), ρ p.1 * v.2.2 + p.2.2 * (e * v.1)) := by
  let X : ℝ × ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let Y : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let Z : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hp := hφ.comp_hasFDerivAt (f := fun q : ℝ × ℝ × ℝ => q.1) p X.hasFDerivAt
  have hr := hρ.comp_hasFDerivAt (f := fun q : ℝ × ℝ × ℝ => q.1) p X.hasFDerivAt
  exact ⟨_, hp.prodMk ((hr.mul Y.hasFDerivAt).prodMk (hr.mul Z.hasFDerivAt)),
    fun v => by simp [X, Y, Z]⟩

theorem preservesAt_radialMap {φ ρ : ℝ → ℝ} {p : ℝ × ℝ × ℝ} {d e : ℝ}
    (hφ : HasDerivAt φ d p.1) (hρ : HasDerivAt ρ e p.1) (hd : 0 < d) (hρ0 : ρ p.1 ≠ 0) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation)
      (radialMap φ ρ) p := by
  refine RibbonGraphB.preservesAt_space_of_det3_pos ?_
  obtain ⟨L, hL, hv⟩ := hasFDerivAt_radialMap hφ hρ
  rw [hL.fderiv, hv, hv, hv]
  simp [RibbonGraphB.det3]
  exact mul_pos hd (mul_self_pos.2 hρ0)

namespace BandSurgery

variable {C : Type u} {S : DecoratedSurface C} (B : BandSurgery S)

/-- The chart along the core with the angle `φ` and the scale `ρ`. -/
def stripMap (φ ρ : ℝ → ℝ) : ℝ × ℝ × ℝ → B.manifold.carrier :=
  B.coreMap ∘ radialMap φ ρ ∘ halfShear

theorem contMDiffOn_stripMap {φ ρ : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hφ : ContDiffOn ℝ ∞ φ I) (hρ : ContDiffOn ℝ ∞ ρ I) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (B.stripMap φ ρ) {p | p.2.2 ∈ I} :=
  B.contMDiff_coreMap.comp_contMDiffOn (ContDiffOn.contMDiffOn fun p hp =>
    ((contDiffAt_radialMap (p := halfShear p) (hφ.contDiffAt (hI.mem_nhds hp))
      (hρ.contDiffAt (hI.mem_nhds hp))).comp p contDiff_halfShear.contDiffAt).contDiffWithinAt)

theorem mdifferentiableAt_stripMap {φ ρ : ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hφ : DifferentiableAt ℝ φ p.2.2) (hρ : DifferentiableAt ℝ ρ p.2.2) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (B.stripMap φ ρ) p := by
  obtain ⟨L, hL, -⟩ := hasFDerivAt_radialMap (p := halfShear p) hφ.hasDerivAt hρ.hasDerivAt
  exact (B.contMDiff_coreMap.mdifferentiableAt (by simp)).comp p
    (hL.differentiableAt.comp p (contDiff_halfShear.differentiable (by simp) p)).mdifferentiableAt

theorem preservesAt_stripMap {φ ρ : ℝ → ℝ} {p : ℝ × ℝ × ℝ} {d : ℝ}
    (hφ : HasDerivAt φ d p.2.2) (hρ : DifferentiableAt ℝ ρ p.2.2) (hd : 0 < d)
    (hρ0 : ρ p.2.2 ≠ 0) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation).PreservesAt
      B.manifold.orientation (B.stripMap φ ρ) p := by
  obtain ⟨L, hL, -⟩ := hasFDerivAt_radialMap (p := halfShear p) hφ hρ.hasDerivAt
  have h1 := (contDiff_halfShear.differentiable (by simp) p).mdifferentiableAt
  exact (B.preservesAt_coreMap _).comp
    ((preservesAt_radialMap (p := halfShear p) hφ hρ.hasDerivAt hd hρ0).comp
      (preservesAt_halfShear p) hL.differentiableAt.mdifferentiableAt h1)
    (B.contMDiff_coreMap.mdifferentiableAt (by simp))
    (hL.differentiableAt.mdifferentiableAt.comp p h1)

/-- The chart is injective over heights whose angles lie within one turn. -/
theorem injOn_stripMap {φ ρ : ℝ → ℝ} {I : Set ℝ} (hφ : StrictMonoOn φ I)
    (hρ : ∀ t ∈ I, ρ t ≠ 0) (hI : ∀ s ∈ I, ∀ t ∈ I, φ s - φ t < 2 * π) :
    InjOn (B.stripMap φ ρ) {p | p.2.2 ∈ I} := fun p hp q hq h => by
  obtain ⟨hm, h2⟩ := B.coreMap_eq_iff.1 h
  have he : (φ p.2.2 : Real.Angle) = φ q.2.2 :=
    B.coreMap_axis_eq_iff.1 (B.coreMap_eq_iff.2 ⟨hm, rfl⟩)
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 he
  have h3 := hI _ hp _ hq
  have h4 := hI _ hq _ hp
  have hn0 : n = 0 := by
    have h5 : (n : ℝ) < 1 := by nlinarith [Real.two_pi_pos]
    have h6 : (-1 : ℝ) < n := by nlinarith [Real.two_pi_pos]
    norm_cast at h5 h6
    omega
  rw [hn0, Int.cast_zero, mul_zero] at hn
  have ht : p.2.2 = q.2.2 := hφ.injOn hp hq (sub_eq_zero.1 hn)
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h2
  refine injective_halfShear (Prod.ext ht (Prod.ext ?_ ?_))
  · exact mul_left_cancel₀ (hρ _ hq) (by simpa [radialMap, halfShear, ht] using e1)
  · exact mul_left_cancel₀ (hρ _ hq) (by simpa [radialMap, halfShear, ht] using e2)

theorem stripMap_axis (φ ρ : ℝ → ℝ) (t : ℝ) :
    B.stripMap φ ρ (1 / 2, 1 / 2, t) = B.coreMap (φ t, 0, 0) := by
  simp only [stripMap, Function.comp_apply, halfShear_axis, radialMap, mul_zero]

/-- Along the axis the velocity goes to that of the core and the first direction to its
framing. -/
theorem mfderiv_stripMap_axis {φ ρ : ℝ → ℝ} {t d : ℝ} (hφ : HasDerivAt φ d t)
    (hρ : DifferentiableAt ℝ ρ t) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (B.stripMap φ ρ) (1 / 2, 1 / 2, t)
      ((0 : ℝ), (0 : ℝ), (1 : ℝ)) : EuclideanSpace ℝ (Fin (2 + 1))) = d • B.coreTangent (φ t) ∧
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (B.stripMap φ ρ) (1 / 2, 1 / 2, t)
      ((1 : ℝ), (0 : ℝ), (0 : ℝ)) : EuclideanSpace ℝ (Fin (2 + 1))) =
        ρ t • B.coreNormal (φ t) := by
  set p : ℝ × ℝ × ℝ := (1 / 2, 1 / 2, t)
  obtain ⟨L, hL, hv⟩ := hasFDerivAt_radialMap (p := halfShear p) hφ hρ.hasDerivAt
  have hh : HasFDerivAt halfShear (fderiv ℝ halfShear p) p :=
    (contDiff_halfShear.differentiable (by simp) p).hasFDerivAt
  have hF := hL.comp p hh
  have hpt : (radialMap φ ρ ∘ halfShear) p = (φ t, 0, 0) := by
    simp only [Function.comp_apply, p, halfShear_axis, radialMap, mul_zero]
  have hline : ∀ v w : ℝ × ℝ × ℝ,
      HasDerivAt (fun s : ℝ => halfShear (p + s • v)) w 0 → fderiv ℝ halfShear p v = w :=
    fun v w h => (hh.hasLineDerivAt v).unique h
  have h3 : fderiv ℝ halfShear p (0, 0, 1) = (1, 0, 0) := hline _ _ <| by
    have : (fun s : ℝ => halfShear (p + s • ((0 : ℝ), (0 : ℝ), (1 : ℝ)))) =
        fun s => (t + s, 0, 0) := funext fun s => by
      rw [← halfShear_axis (t + s)]
      simp [p]
    rw [this]
    exact ((hasDerivAt_id 0).const_add t).prodMk (hasDerivAt_const _ _)
  have h1 : fderiv ℝ halfShear p (1, 0, 0) = (0, 1, 0) := hline _ _ <| by
    have : (fun s : ℝ => halfShear (p + s • ((1 : ℝ), (0 : ℝ), (0 : ℝ)))) =
        fun s => (t, s, Real.sin (4 * π * s) / (4 * π) - s) := funext fun s => by
      simp [p, halfShear, planeShear]
      ring_nf
      simp
    rw [this]
    refine (hasDerivAt_const _ _).prodMk ((hasDerivAt_id 0).prodMk ?_)
    have h := ((((hasDerivAt_id (0 : ℝ)).const_mul (4 * π)).sin).div_const (4 * π)).sub
      (hasDerivAt_id 0)
    simpa [Real.pi_ne_zero, Pi.sub_def] using h
  set M : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) B.coreMap (φ t, 0, 0) with hM
  have key : ∀ v, (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (B.stripMap φ ρ) p v :
      EuclideanSpace ℝ (Fin (2 + 1))) = M (L (fderiv ℝ halfShear p v)) := fun v => by
    rw [stripMap, mfderiv_comp p (B.contMDiff_coreMap.mdifferentiableAt (by simp))
      hF.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hF.fderiv, hM, ← hpt]
    rfl
  constructor
  · refine (key _).trans ?_
    rw [h3, hv]
    simp only [p, halfShear_axis, mul_one, mul_zero, zero_mul, add_zero]
    rw [show ((d, (0 : ℝ), (0 : ℝ)) : ℝ × ℝ × ℝ) = d • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) by simp,
      map_smul]
    rfl
  · refine (key _).trans ?_
    rw [h1, hv]
    simp only [p, halfShear_axis, mul_one, mul_zero, add_zero]
    rw [show (((0 : ℝ), ρ t, (0 : ℝ)) : ℝ × ℝ × ℝ) = ρ t • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) by simp,
      map_smul]
    rfl

/-- **The axis goes to an arc of the core.** -/
theorem image_stripMap_axisPoints {φ ρ : ℝ → ℝ} {T : Set ℝ} (c : C)
    (hφ : ∀ t ∈ T, ∃ d > (0 : ℝ), HasDerivAt φ d t) (hρ : ∀ t ∈ T, DifferentiableAt ℝ ρ t)
    (hρ0 : ∀ t ∈ T, 0 < ρ t) :
    pushPoint (B.stripMap φ ρ) '' axisPoints (c, true) T = B.coreArc c (φ '' T) := by
  have hpush : ∀ t ∈ T, ∃ d > (0 : ℝ), ∀ x y w : ℝ,
      pushPoint (B.stripMap φ ρ) (((1 / 2 : ℝ), (1 / 2 : ℝ), t), (0, 0, x), (y, 0, w), c) =
        ⟨B.coreMap (φ t, 0, 0), (x * d) • B.coreTangent (φ t),
          (y * ρ t) • B.coreNormal (φ t) + (w * d) • B.coreTangent (φ t), c⟩ := fun t ht => by
    obtain ⟨d, hd, hφt⟩ := hφ t ht
    obtain ⟨h1, h2⟩ := B.mfderiv_stripMap_axis hφt (hρ t ht)
    refine ⟨d, hd, fun x y w => ?_⟩
    set L : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (B.stripMap φ ρ) (1 / 2, 1 / 2, t)
    have h1' : L (0, 0, 1) = d • B.coreTangent (φ t) := h1
    have h2' : L (1, 0, 0) = ρ t • B.coreNormal (φ t) := h2
    refine figurePoint_ext (B.stripMap_axis φ ρ t) ?_ ?_ _
    · show L (0, 0, x) = _
      rw [show ((0 : ℝ), (0 : ℝ), x) = x • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) by simp, map_smul, h1',
        smul_smul]
    · show L (y, 0, w) = _
      rw [show (y, (0 : ℝ), w) = y • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
        w • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) by simp, map_add, map_smul, map_smul, h1', h2', smul_smul,
        smul_smul]
  ext z
  rw [B.mem_coreArc_iff]
  constructor
  · rintro ⟨_, ⟨t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩
    obtain ⟨d, hd, h⟩ := hpush t ht
    refine ⟨φ t, mem_image_of_mem _ ht, x * d, mul_pos hx hd, y * ρ t,
      mul_pos hy (hρ0 t ht), w * d, ?_⟩
    rw [show outward true = 1 from rfl, mul_one]
    exact h x y w
  · rintro ⟨_, ⟨t, ht, rfl⟩, a, ha, b, hb, w, rfl⟩
    obtain ⟨d, hd, h⟩ := hpush t ht
    refine ⟨_, ⟨t, ht, a / d, div_pos ha hd, b / ρ t, div_pos hb (hρ0 t ht), w / d, rfl⟩, ?_⟩
    rw [show outward true = 1 from rfl, mul_one, h, div_mul_cancel₀ _ hd.ne',
      div_mul_cancel₀ _ (hρ0 t ht).ne', div_mul_cancel₀ _ hd.ne']

/-- In half of the square and below twice the height of the band, the carried verticals are
missed. -/
theorem stripMap_ne_carriedPoint {φ ρ : ℝ → ℝ} {p : ℝ × ℝ × ℝ} (hρ : 0 < ρ p.2.2)
    (hcos : Real.cos (φ p.2.2) * ρ p.2.2 < 2) (hp : p.2.1 ≤ 1) {q : MarkedPoint C S.surface}
    (hq : q ∈ S.marks) (t : ℝ) : B.stripMap φ ρ p ≠ B.carriedPoint (t, q.pt) := by
  set g := planeShear (p.1, p.2.1 / 2) with hg
  set a := ρ p.2.2 * g.1 with ha
  set b := ρ p.2.2 * g.2 with hb
  set θ := φ p.2.2
  intro h
  change B.coreMap (θ, a, b) = _ at h
  by_cases h0 : a = 0 ∧ b = 0
  · rw [h0.1, h0.2] at h
    exact B.coreMap_axis_ne_carry θ (B.mark_mem_exterior hq _) h
  rw [not_and_or] at h0
  set w : ℂ := ⟨a, -(B.sense * b)⟩
  set r := ‖Complex.mk a b‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 fun e => by
    rcases h0 with h | h
    exacts [h (congrArg Complex.re e), h (congrArg Complex.im e)]
  rw [B.coreMap_eq_carry θ h0] at h
  have hext : cylinderSwap S.surface
      (B.band (w.arg / (2 * π), Real.cos θ * r), Canon.middleTime (Real.sin θ * r)) ∈
        B.exterior := by
    by_cases hc : Real.cos θ * r = 0
    · refine B.mem_exterior_of_ne fun e => ?_
      have hs : Real.sin θ * r = 0 := by
        simpa [Canon.coe_middleTime] using congrArg Subtype.val e
      nlinarith [Real.sin_sq_add_cos_sq θ, (mul_eq_zero.1 hs).resolve_right hr0.ne',
        (mul_eq_zero.1 hc).resolve_right hr0.ne']
    · exact B.mem_exterior fun u => B.band_ne_core hc u
  have e := congrArg Prod.fst ((cylinderSwap S.surface).injective (B.injOn_carry
    hext (B.mark_mem_exterior hq _) h))
  change B.band (w.arg / (2 * π), Real.cos θ * r) = q.pt at e
  by_cases hqm : q = B.mark
  swap
  · exact B.notMem_range q hq hqm ⟨_, e⟩
  subst hqm
  obtain ⟨e2, m, em⟩ := B.isAnnularBand.injective_mod _ _ (B.band_mark.trans e.symm)
  simp only at e2 em
  have harg : w.arg = 0 := by
    have hπ := Real.pi_pos
    rw [zero_add, div_eq_iff Real.two_pi_pos.ne'] at em
    have hm : |(m : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;> nlinarith [Complex.neg_pi_lt_arg w, Complex.arg_le_pi w]
    rw [em, Int.abs_lt_one_iff.1 (by exact_mod_cast hm : |m| < 1)]
    simp
  obtain ⟨hre, him⟩ := Complex.arg_eq_zero_iff.1 harg
  have hb0 : b = 0 := (mul_eq_zero.1 (neg_eq_zero.1 him)).resolve_left B.sense_ne_zero
  have hra : r = a := by
    rw [hr, hb0, show Complex.mk a 0 = (a : ℂ) from Complex.ext rfl rfl, Complex.norm_real]
    exact Real.norm_of_nonneg hre
  have hg2 : g.2 = 0 := (mul_eq_zero.1 hb0).resolve_left hρ.ne'
  have hg0 : 0 ≤ g.1 := nonneg_of_mul_nonneg_right (show 0 ≤ ρ p.2.2 * g.1 from hre) hρ
  have hle : g.1 ≤ 1 / 4 := by
    by_contra hlt
    set x := 4 * π * g.1 - π
    have hx : 0 < x := by simp only [x]; nlinarith [not_le.1 hlt, Real.pi_pos]
    have h1 : g.1 - Real.sin (4 * π * g.1) / (4 * π) ≤ 1 / 4 := by
      change Real.sin (4 * π * g.1) / (4 * π) - (p.1 - 1 / 2) = 0 at hg2
      change p.1 + p.2.1 / 2 - 3 / 4 - Real.sin (4 * π * g.1) / (4 * π) ≤ 1 / 4
      linarith
    have h2 : Real.sin (4 * π * g.1) < x := by
      rw [show 4 * π * g.1 = x + π by simp [x], Real.sin_add_pi]
      have := Real.abs_sin_lt_abs hx.ne'
      rw [abs_of_pos hx] at this
      linarith [(abs_lt.1 this).1]
    have h3 : g.1 - Real.sin (4 * π * g.1) / (4 * π) > 1 / 4 := by
      rw [gt_iff_lt, ← sub_pos]
      have : g.1 - Real.sin (4 * π * g.1) / (4 * π) - 1 / 4 =
          (x - Real.sin (4 * π * g.1)) / (4 * π) := by
        simp only [x]
        field_simp
        ring
      rw [this]
      exact div_pos (by linarith) (by positivity)
    linarith
  rw [hra, ha] at e2
  nlinarith

end BandSurgery

end DGGPR.Spanning

end
