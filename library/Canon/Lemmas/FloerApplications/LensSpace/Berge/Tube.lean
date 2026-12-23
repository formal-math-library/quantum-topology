/-
The simple knot of a lens space and its explicit tube.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Berge.Coordinates
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold3.OrientedSurgery
import Canon.Manifold3.OrientedSurgery
import Mathlib.LinearAlgebra.Determinant

/-!
# The tube of the simple knot

The coordinates of the tube, followed by the projection, have positive Jacobian along the core and
take the same value at two points of the core only if their angles agree modulo `2π`.  By
compactness this persists in a uniform disc bundle, which a shrinking of the disc turns into a
tube.

## Main definitions

* `FarFloer.LensBerge.Datum.chart`: the point of the sphere with the coordinates of the tube.
* `FarFloer.LensBerge.shrink`: the disc of radius `δ` as the image of the plane.

## Main results

* `FarFloer.LensBerge.Datum.exists_tube`: the simple knot with a positive tube in these
  coordinates.
-/

open Set Metric Real Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.LensBerge

/-! ### Shrinking the plane into a disc -/

/-- The plane shrunk onto the open disc of radius `δ`. -/
def shrink (δ : ℝ) (w : ℂ) : ℂ := (δ / √(1 + ‖w‖ ^ 2)) • w

/-- Shrinking is smooth. -/
theorem contDiff_shrink (δ : ℝ) : ContDiff ℝ ∞ (shrink δ) :=
  (contDiff_const.div ((contDiff_const.add (contDiff_norm_sq ℂ)).sqrt fun w => by positivity)
    fun w => by positivity).smul contDiff_id

/-- The modulus of a shrunk point. -/
theorem norm_shrink {δ : ℝ} (hδ : 0 ≤ δ) (w : ℂ) :
    ‖shrink δ w‖ = δ * (‖w‖ / √(1 + ‖w‖ ^ 2)) := by
  rw [shrink, norm_smul, Real.norm_of_nonneg (by positivity)]
  ring

/-- A shrunk point lies in the open disc. -/
theorem norm_shrink_lt {δ : ℝ} (hδ : 0 < δ) (w : ℂ) : ‖shrink δ w‖ < δ := by
  rw [norm_shrink hδ.le]
  refine mul_lt_of_lt_one_right hδ ((div_lt_one (by positivity)).2 ?_)
  rw [Real.lt_sqrt (norm_nonneg _)]
  linarith

/-- The origin stays. -/
@[simp] theorem shrink_zero (δ : ℝ) : shrink δ 0 = 0 := by simp [shrink]

/-- The inverse of shrinking, near any shrunk point. -/
theorem unshrink_shrink {δ : ℝ} (hδ : 0 < δ) (w : ℂ) :
    (√(δ ^ 2 - ‖shrink δ w‖ ^ 2))⁻¹ • shrink δ w = w := by
  have h : δ ^ 2 - ‖shrink δ w‖ ^ 2 = (δ / √(1 + ‖w‖ ^ 2)) ^ 2 := by
    rw [norm_shrink hδ.le, mul_pow, div_pow, div_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  rw [h, Real.sqrt_sq (by positivity), shrink, smul_smul, inv_mul_cancel₀ (by positivity),
    one_smul]

/-- Shrinking is injective. -/
theorem shrink_injective {δ : ℝ} (hδ : 0 < δ) : Function.Injective (shrink δ) := fun a b h => by
  rw [← unshrink_shrink hδ a, h, unshrink_shrink hδ b]

/-- The differential of shrinking is injective. -/
theorem fderiv_shrink_injective {δ : ℝ} (hδ : 0 < δ) (w : ℂ) :
    Function.Injective (fderiv ℝ (shrink δ) w) := by
  have hpos : 0 < δ ^ 2 - ‖shrink δ w‖ ^ 2 := by
    have := norm_shrink_lt hδ w
    nlinarith [norm_nonneg (shrink δ w)]
  have hG : DifferentiableAt ℝ (fun u : ℂ => (√(δ ^ 2 - ‖u‖ ^ 2))⁻¹ • u) (shrink δ w) := by
    have h1 : ContDiff ℝ ∞ fun u : ℂ => δ ^ 2 - ‖u‖ ^ 2 :=
      contDiff_const.sub (contDiff_norm_sq ℝ)
    exact (((h1.contDiffAt.sqrt hpos.ne').inv (Real.sqrt_pos.2 hpos).ne').smul
      contDiffAt_id).differentiableAt (by simp)
  have h := fderiv_comp w hG ((contDiff_shrink δ).differentiable (by simp) w)
  rw [show (fun u : ℂ => (√(δ ^ 2 - ‖u‖ ^ 2))⁻¹ • u) ∘ shrink δ = id from
    funext (unshrink_shrink hδ), fderiv_id] at h
  intro a b hab
  have ha := congrArg (fun L : ℂ →L[ℝ] ℂ => L a) h
  have hb := congrArg (fun L : ℂ →L[ℝ] ℂ => L b) h
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
  rw [ha, hb, hab]

/-- At the origin shrinking is the multiplication by `δ`. -/
theorem hasFDerivAt_shrink_zero (δ : ℝ) :
    HasFDerivAt (shrink δ) (δ • ContinuousLinearMap.id ℝ ℂ) 0 := by
  have hs : DifferentiableAt ℝ (fun w : ℂ => δ / √(1 + ‖w‖ ^ 2)) 0 :=
    ((contDiff_const.div ((contDiff_const.add (contDiff_norm_sq ℂ)).sqrt fun w => by positivity)
      fun w => by positivity : ContDiff ℝ ∞ fun w : ℂ => δ / √(1 + ‖w‖ ^ 2))).differentiable
      (by simp) 0
  have h := hs.hasFDerivAt.smul (hasFDerivAt_id (0 : ℂ))
  have h' : HasFDerivAt (shrink δ)
      ((δ / √(1 + ‖(0 : ℂ)‖ ^ 2)) • ContinuousLinearMap.id ℝ ℂ +
        (fderiv ℝ (fun w : ℂ => δ / √(1 + ‖w‖ ^ 2)) 0).smulRight (0 : ℂ)) 0 := h
  simpa using h'

/-! ### The chart -/

namespace Datum

variable (d : Datum)

/-- The point of the sphere with the coordinates of the tube. -/
def chart (x : ℝ × ℂ) : S3 := point (height x.1 x.2) (d.angleA x.1 x.2) (d.angleB x.1 x.2)

/-- The height of the tube stays inside `(-1, 1)` near the knot. -/
theorem height_mem (θ : ℝ) {w : ℂ} (hw : ‖w‖ < 1 / 2) : height θ w ∈ Ioo (-1) 1 := by
  have hre : |w.re| < 1 / 2 := (Complex.abs_re_le_norm w).trans_lt hw
  have hs : |sin θ| ≤ 1 := abs_sin_le_one θ
  rw [abs_lt] at hre
  have h0 : 0 < 1 / 2 + w.re := by linarith [hre.1]
  have h : |height θ w| < 1 := by
    rw [height, abs_mul, abs_of_pos h0]
    nlinarith [abs_nonneg (sin θ)]
  exact abs_lt.1 h

/-- The chart is smooth near the knot. -/
theorem contMDiffAt_chart {x : ℝ × ℂ} (hw : ‖x.2‖ < 1 / 2) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ d.chart x :=
  contMDiffAt_point contDiff_height.contDiffAt d.contDiff_angle.1.contDiffAt
    d.contDiff_angle.2.contDiffAt (height_mem x.1 hw)

/-- Along the knot the chart is positively oriented. -/
theorem preservesAt_chart_core (θ : ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
      (Manifold.sphereOrientation 3) d.chart (θ, 0) := by
  refine preservesAt_point_comp contDiff_height.contDiffAt d.contDiff_angle.1.contDiffAt
    d.contDiff_angle.2.contDiffAt (height_mem θ (by simp)) ?_
  obtain ⟨hv, hA, hB⟩ := d.hasDerivAt_core θ
  have dir : ∀ (F : ℝ × ℂ → ℝ), ContDiff ℝ ∞ F → ∀ (e : ℝ × ℂ) (D : ℝ),
      HasDerivAt (fun t : ℝ => F ((θ, 0) + t • e)) D 0 → fderiv ℝ F (θ, 0) e = D := by
    intro F hF e D hD
    have hl : HasDerivAt (fun t : ℝ => (θ, (0 : ℂ)) + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add (θ, (0 : ℂ))
    have hFd : HasFDerivAt F (fderiv ℝ F (θ, 0)) ((θ, (0 : ℂ)) + (0 : ℝ) • e) := by
      simpa using (hF.differentiable (by simp) (θ, 0)).hasFDerivAt
    exact (hFd.comp_hasDerivAt 0 hl).unique hD
  have dθ : ∀ (F : ℝ × ℂ → ℝ), ContDiff ℝ ∞ F → ∀ D, HasDerivAt (fun t => F (t, 0)) D θ →
      fderiv ℝ F (θ, 0) (1, 0) = D := by
    intro F hF D hD
    refine dir F hF _ D ?_
    have hD' : HasDerivAt (fun t => F (t, 0)) D (θ + (0 : ℝ)) := by simpa using hD
    simpa using hD'.comp_const_add θ 0
  have dlin : ∀ (F : ℝ × ℂ → ℝ), ContDiff ℝ ∞ F → ∀ (e : ℂ) (D : ℝ),
      (∀ t : ℝ, F (θ, t • e) = F (θ, 0) + t * D) → fderiv ℝ F (θ, 0) (0, e) = D := by
    intro F hF e D hD
    refine dir F hF _ D ?_
    have he : (fun t : ℝ => F ((θ, (0 : ℂ)) + t • ((0 : ℝ), e))) =
        fun t => F (θ, 0) + t * D := funext fun t => by simpa [smul_eq_mul] using hD t
    rw [he]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const D).const_add (F (θ, 0))
  rw [dθ _ contDiff_height _ hv, dθ _ d.contDiff_angle.1 _ hA, dθ _ d.contDiff_angle.2 _ hB,
    dlin _ contDiff_height 1 (sin θ) (fun t => by simp [height]; ring),
    dlin _ d.contDiff_angle.1 1 (-cos θ * normalA θ) (fun t => by simp [angleA]; ring),
    dlin _ d.contDiff_angle.2 1 (-cos θ * normalB θ) (fun t => by simp [angleB]; ring),
    dlin _ contDiff_height Complex.I 0 (fun t => by simp [height]),
    dlin _ d.contDiff_angle.1 Complex.I (normalB θ) (fun t => by simp [angleA]),
    dlin _ d.contDiff_angle.2 Complex.I (-normalA θ)
      (fun t => by simp [angleB]; ring)]
  refine lt_of_lt_of_eq (d.jacobian_pos θ) ?_
  simp [Matrix.det_fin_three]
  ring

variable {L : Type} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
  [IsManifold (𝓡 3) ∞ L] {oL : Manifold.Orientation (𝓡 3) L} (π' : Projection d.p d.q oL)

/-- After a period the chart gives the same point of the lens space. -/
theorem proj_chart_add_two_pi (θ : ℝ) {w : ℂ} (hw : ‖w‖ < 1 / 2) :
    π' (d.chart (θ + 2 * π, w)) = π' (d.chart (θ, w)) := by
  refine ((π'.eq_iff_exists d.p_pos (height_mem θ hw) (height_mem (θ + 2 * π) hw)).2
    ⟨(height_add_two_pi θ w).symm, d.i, d.e, ?_, ?_⟩).symm
  · exact (d.angle_add_two_pi θ w).1
  · change d.angleB (θ + 2 * π) w = _
    rw [(d.angle_add_two_pi θ w).2, riseB, d.a_eq]
    push_cast
    rfl

/-- After any number of periods the chart gives the same point of the lens space. -/
theorem proj_chart_add_int_mul (θ : ℝ) {w : ℂ} (hw : ‖w‖ < 1 / 2) (k : ℤ) :
    π' (d.chart (θ + k * (2 * π), w)) = π' (d.chart (θ, w)) :=
  Function.Periodic.int_mul (f := fun t => π' (d.chart (t, w)))
    (fun t => d.proj_chart_add_two_pi π' t hw) k θ

/-- The knot runs through each of its points once in a period. -/
theorem proj_chart_core_eq {θ θ' : ℝ} (h : π' (d.chart (θ, 0)) = π' (d.chart (θ', 0))) :
    ∃ k : ℤ, θ - θ' = k * (2 * π) := by
  have hπ := Real.pi_pos
  have hp : (0 : ℝ) < d.p := by exact_mod_cast d.p_pos
  -- reduce both angles to one period
  obtain ⟨m, φ, hφ, rfl⟩ : ∃ (m : ℤ) (φ : ℝ), φ ∈ Ico 0 (2 * π) ∧ θ = φ + m * (2 * π) :=
    ⟨_, _, toIcoMod_mem_Ico' two_pi_pos θ,
      ((zsmul_eq_mul (2 * π) _).symm ▸ toIcoMod_add_toIcoDiv_zsmul two_pi_pos 0 θ).symm⟩
  obtain ⟨m', φ', hφ', rfl⟩ : ∃ (m' : ℤ) (φ' : ℝ), φ' ∈ Ico 0 (2 * π) ∧
      θ' = φ' + m' * (2 * π) :=
    ⟨_, _, toIcoMod_mem_Ico' two_pi_pos θ',
      ((zsmul_eq_mul (2 * π) _).symm ▸ toIcoMod_add_toIcoDiv_zsmul two_pi_pos 0 θ').symm⟩
  rw [d.proj_chart_add_int_mul π' φ (by simp), d.proj_chart_add_int_mul π' φ' (by simp)] at h
  suffices φ = φ' from ⟨m - m', by rw [this]; push_cast; ring⟩
  obtain ⟨hv, M, c, hA, hB⟩ :=
    (π'.eq_iff_exists d.p_pos (height_mem φ (by simp)) (height_mem φ' (by simp))).1 h
  simp only [height, Complex.zero_re, add_zero] at hv
  have hs : sin φ = sin φ' := by linarith
  have small : ∀ (n : ℤ) (r : ℝ), r = 2 * π * n → |r| < 2 * π → r = 0 := by
    intro n r hr hlt
    rw [hr, abs_mul, abs_of_pos two_pi_pos, mul_lt_iff_lt_one_right two_pi_pos] at hlt
    have : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
    simp [hr, this]
  rcases le_or_gt φ π with hle | hgt <;> rcases le_or_gt φ' π with hle' | hgt'
  · -- both on the upper arc
    rw [d.angleA_core hφ'.1 hle', d.angleA_core hφ.1 hle, zero_add] at hA
    have hM : M = 0 := by
      have h2 : (2 * π * M) = 0 := by
        rw [eq_comm, div_eq_zero_iff] at hA
        exact hA.resolve_right hp.ne'
      exact_mod_cast (mul_eq_zero.1 h2).resolve_left two_pi_pos.ne'
    subst hM
    simp only [d.angleB_core, Int.cast_zero, mul_zero, zero_add] at hB
    have e : d.riseB * turn φ' - d.riseB * turn φ = 2 * π * c := by
      rw [hB]
      field_simp
      ring
    have hr : ∀ t ∈ Ico 0 (2 * π), t ≤ π → turn t ∈ Icc (0 : ℝ) 1 := fun t ht htπ => by
      rw [turn_eq_smoothTransition (by linarith [ht.1]) ht.2.le]
      exact ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
    have h0 := small c _ e (by
      rw [← mul_sub, abs_mul, abs_of_pos d.riseB_mem.1]
      have := hr φ hφ hle
      have := hr φ' hφ' hle'
      calc d.riseB * |turn φ' - turn φ| ≤ d.riseB * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ d.riseB_mem.1.le
            rw [abs_le]
            constructor <;> linarith [(hr φ hφ hle).1, (hr φ hφ hle).2, (hr φ' hφ' hle').1,
              (hr φ' hφ' hle').2]
        _ < 2 * π := by linarith [d.riseB_mem.2])
    rw [← mul_sub, mul_eq_zero] at h0
    exact strictMonoOn_turn.injOn ⟨hφ.1, hle⟩ ⟨hφ'.1, hle'⟩
      (sub_eq_zero.1 (h0.resolve_left d.riseB_mem.1.ne')).symm
  · exfalso
    have : sin φ' < 0 := by
      rw [show φ' = φ' - π + π by ring, sin_add_pi]
      linarith [sin_pos_of_pos_of_lt_pi (show 0 < φ' - π by linarith) (by linarith [hφ'.2])]
    linarith [sin_nonneg_of_nonneg_of_le_pi hφ.1 hle]
  · exfalso
    have : sin φ < 0 := by
      rw [show φ = φ - π + π by ring, sin_add_pi]
      linarith [sin_pos_of_pos_of_lt_pi (show 0 < φ - π by linarith) (by linarith [hφ.2])]
    linarith [sin_nonneg_of_nonneg_of_le_pi hφ'.1 hle']
  · -- both on the lower arc
    simp only [d.angleB_core, turn_eq_one hgt.le hφ.2.le, turn_eq_one hgt'.le hφ'.2.le] at hB
    have hdvd : (d.p : ℤ) ∣ d.q * M := by
      refine ⟨-c, ?_⟩
      have : (d.q : ℝ) * M + d.p * c = 0 := by
        field_simp at hB
        nlinarith
      have : d.q * M + d.p * c = 0 := by exact_mod_cast this
      linarith
    obtain ⟨b, rfl⟩ := d.isCoprime.dvd_of_dvd_mul_left hdvd
    have e : d.angleA φ' 0 - d.angleA φ 0 = 2 * π * b := by
      rw [hA]
      push_cast
      field_simp
      ring
    simp only [angleA, Complex.zero_re, Complex.zero_im, mul_zero, zero_mul, sub_zero,
      add_zero] at e
    have hr : ∀ t ∈ Ioo π (2 * π), turn (t - π) ∈ Icc (0 : ℝ) 1 := fun t ht => by
      rw [turn_eq_smoothTransition (by linarith [ht.1]) (by linarith [ht.2])]
      exact ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
    have h0 := small b _ e (by
      rw [← mul_sub, abs_mul, abs_of_pos d.riseA_mem.1]
      calc d.riseA * |turn (φ' - π) - turn (φ - π)| ≤ d.riseA * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ d.riseA_mem.1.le
            rw [abs_le]
            constructor <;> linarith [(hr φ ⟨hgt, hφ.2⟩).1, (hr φ ⟨hgt, hφ.2⟩).2,
              (hr φ' ⟨hgt', hφ'.2⟩).1, (hr φ' ⟨hgt', hφ'.2⟩).2]
        _ < 2 * π := by linarith [d.riseA_mem.2])
    rw [← mul_sub, mul_eq_zero] at h0
    have := strictMonoOn_turn.injOn (show φ - π ∈ Icc 0 π from ⟨by linarith, by linarith [hφ.2]⟩)
      (show φ' - π ∈ Icc 0 π from ⟨by linarith, by linarith [hφ'.2]⟩)
      (sub_eq_zero.1 (h0.resolve_left d.riseA_mem.1.ne')).symm
    linarith

/-- The chart, followed by the projection, is a local diffeomorphism along the knot. -/
theorem isLocalDiffeomorphAt_proj_chart (θ : ℝ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (fun x => π' (d.chart x)) (θ, 0) := by
  have hev : ∀ᶠ x : ℝ × ℂ in 𝓝 (θ, 0), ‖x.2‖ < 1 / 2 :=
    (continuous_snd.norm.tendsto (θ, (0 : ℂ))).eventually_lt_const (by simp)
  have h : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ d.chart (θ, 0) := by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ?_ ?_
    · filter_upwards [hev] with x hx using d.contMDiffAt_chart hx
    · obtain ⟨A, hA, -⟩ := d.preservesAt_chart_core θ
      have : (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) d.chart (θ, 0) :
          TangentSpace 𝓘(ℝ, ℝ × ℂ) (θ, (0 : ℂ)) → _) = A := funext fun v => (hA v).symm
      rw [this]
      exact A.bijective
  exact h.comp (𝓡 3) L (π'.isLocalDiffeomorph _)

variable [T2Space L]

/-- In a uniform disc bundle the chart, followed by the projection, is a local diffeomorphism and
takes the same value only at the same disc coordinate and angles differing by periods. -/
theorem exists_radius : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧
    (∀ θ w, ‖w‖ < δ → IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (fun x => π' (d.chart x))
      (θ, w)) ∧
    ∀ θ θ' w w', ‖w‖ < δ → ‖w'‖ < δ → π' (d.chart (θ, w)) = π' (d.chart (θ', w')) →
      w = w' ∧ ∃ k : ℤ, θ - θ' = k * (2 * π) := by
  let f : ℝ × ℂ → L := fun x => π' (d.chart x)
  have hf : ∀ θ, ContinuousAt f (θ, 0) := fun θ =>
    (d.isLocalDiffeomorphAt_proj_chart π' θ).contMDiffAt.continuousAt
  have hK : IsCompact (Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) (2 * π)) :=
    isCompact_Icc.prod isCompact_Icc
  let P : (ℝ × ℝ) → ℂ × ℂ → Prop := fun s u =>
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ f (s.1, u.1) ∧
      (f (s.1, u.1) = f (s.2, u.2) → u.1 = u.2 ∧ ∃ k : ℤ, s.1 - s.2 = k * (2 * π))
  have hloc : ∀ s ∈ Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) (2 * π),
      ∀ᶠ z : (ℝ × ℝ) × (ℂ × ℂ) in 𝓝 (s, (0, 0)), P z.1 z.2 := by
    intro s _
    have c1 : Continuous fun z : (ℝ × ℝ) × (ℂ × ℂ) => (z.1.1, z.2.1) := by fun_prop
    have c2 : Continuous fun z : (ℝ × ℝ) × (ℂ × ℂ) => (z.1.2, z.2.2) := by fun_prop
    obtain ⟨Φ, hΦ, hΦeq⟩ := d.isLocalDiffeomorphAt_proj_chart π' s.1
    have h1 : ∀ᶠ z : (ℝ × ℝ) × (ℂ × ℂ) in 𝓝 (s, (0, 0)), (z.1.1, z.2.1) ∈ Φ.source :=
      c1.continuousAt.preimage_mem_nhds (Φ.open_source.mem_nhds hΦ)
    have hdiff : ∀ᶠ z : (ℝ × ℝ) × (ℂ × ℂ) in 𝓝 (s, (0, 0)),
        IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ f (z.1.1, z.2.1) :=
      h1.mono fun z hz => ⟨Φ, hz, hΦeq⟩
    by_cases hk : ∃ k : ℤ, s.1 - s.2 = k * (2 * π)
    · obtain ⟨k, hk⟩ := hk
      have h2 : ∀ᶠ z : (ℝ × ℝ) × (ℂ × ℂ) in 𝓝 (s, (0, 0)),
          (z.1.2 + k * (2 * π), z.2.2) ∈ Φ.source := by
        refine ((by fun_prop : Continuous fun z : (ℝ × ℝ) × (ℂ × ℂ) =>
          (z.1.2 + k * (2 * π), z.2.2)).continuousAt).preimage_mem_nhds
          (Φ.open_source.mem_nhds ?_)
        rwa [show s.2 + k * (2 * π) = s.1 by linarith]
      have h3 : ∀ᶠ z : (ℝ × ℝ) × (ℂ × ℂ) in 𝓝 (s, (0, 0)), ‖z.2.2‖ < 1 / 2 :=
        ((by fun_prop : Continuous fun z : (ℝ × ℝ) × (ℂ × ℂ) => ‖z.2.2‖).tendsto
          (s, ((0 : ℂ), (0 : ℂ)))).eventually_lt_const (by simp)
      filter_upwards [hdiff, h1, h2, h3] with z hz hz1 hz2 hz3
      refine ⟨hz, fun he => ?_⟩
      have hper : f (z.1.2 + k * (2 * π), z.2.2) = f (z.1.2, z.2.2) :=
        d.proj_chart_add_int_mul π' _ hz3 k
      have hinj := Φ.toPartialEquiv.injOn hz1 hz2 (by
        rw [← hΦeq hz1, ← hΦeq hz2]
        exact he.trans hper.symm)
      rw [Prod.ext_iff] at hinj
      exact ⟨hinj.2, k, by linarith [hinj.1]⟩
    · have hne : f (s.1, 0) ≠ f (s.2, 0) := fun he => hk (d.proj_chart_core_eq π' he)
      have hc : ContinuousAt (fun z : (ℝ × ℝ) × (ℂ × ℂ) => (f (z.1.1, z.2.1), f (z.1.2, z.2.2)))
          (s, (0, 0)) :=
        ((hf s.1).comp_of_eq c1.continuousAt rfl).prodMk
          ((hf s.2).comp_of_eq c2.continuousAt rfl)
      filter_upwards [hdiff, hc.preimage_mem_nhds
        (isClosed_diagonal.isOpen_compl.mem_nhds (show (f (s.1, 0), f (s.2, 0)) ∈ (diagonal L)ᶜ
          from hne))] with z hz hz'
      exact ⟨hz, fun he => absurd he hz'⟩
  obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.1
    (hK.eventually_forall_of_forall_eventually (P := fun u s => P s u) (x₀ := ((0 : ℂ), (0 : ℂ)))
      fun s hs => ((continuous_swap.tendsto (((0 : ℂ), (0 : ℂ)), s)).eventually (hloc s hs)))
  refine ⟨min ε (1 / 4), lt_min hε (by norm_num), min_le_right _ _, ?_⟩
  have red : ∀ θ : ℝ, ∃ (m : ℤ) (φ : ℝ), φ ∈ Icc 0 (2 * π) ∧ θ = φ + m * (2 * π) := fun θ =>
    ⟨_, _, Ico_subset_Icc_self (toIcoMod_mem_Ico' two_pi_pos θ),
      ((zsmul_eq_mul (2 * π) _).symm ▸ toIcoMod_add_toIcoDiv_zsmul two_pi_pos 0 θ).symm⟩
  have hP : ∀ φ φ' w w', φ ∈ Icc 0 (2 * π) → φ' ∈ Icc 0 (2 * π) → ‖w‖ < min ε (1 / 4) →
      ‖w'‖ < min ε (1 / 4) → P (φ, φ') (w, w') := fun φ φ' w w' hφ hφ' hw hw' =>
    hεP (by
      rw [Prod.dist_eq, dist_zero_right, dist_zero_right, max_lt_iff]
      exact ⟨hw.trans_le (min_le_left _ _), hw'.trans_le (min_le_left _ _)⟩) (φ, φ') ⟨hφ, hφ'⟩
  have hhalf : ∀ {w : ℂ}, ‖w‖ < min ε (1 / 4) → ‖w‖ < 1 / 2 := fun hw =>
    hw.trans_le ((min_le_right _ _).trans (by norm_num))
  constructor
  · intro θ w hw
    obtain ⟨m, φ, hφ, rfl⟩ := red θ
    obtain ⟨Φ, hΦ, hΦeq⟩ := (hP φ φ w w hφ hφ hw hw).1
    -- translate by the periods
    let τ : (ℝ × ℂ) ≃ₘ⟮𝓘(ℝ, ℝ × ℂ), 𝓘(ℝ, ℝ × ℂ)⟯ (ℝ × ℂ) :=
      { toEquiv := Equiv.addRight ((-m * (2 * π) : ℝ), (0 : ℂ))
        contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
        contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff }
    have hτ : τ (φ + m * (2 * π), w) = (φ, w) := by
      change (φ + m * (2 * π), w) + ((-m * (2 * π) : ℝ), (0 : ℂ)) = (φ, w)
      simp
    have h := (τ.isLocalDiffeomorph (φ + m * (2 * π), w)).comp (𝓡 3) L
      (show IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ f (τ (φ + m * (2 * π), w)) by
        rw [hτ]; exact (hP φ φ w w hφ hφ hw hw).1)
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h ?_
    have : ∀ᶠ x : ℝ × ℂ in 𝓝 (φ + m * (2 * π), w), ‖x.2‖ < 1 / 2 :=
      (continuous_snd.norm.tendsto _).eventually_lt_const (hhalf hw)
    filter_upwards [this] with x hx
    change π' (d.chart (x.1 + -m * (2 * π), x.2 + 0)) = π' (d.chart x)
    rw [add_zero]
    have := d.proj_chart_add_int_mul π' x.1 hx (-m)
    push_cast at this
    exact this
  · intro θ θ' w w' hw hw' he
    obtain ⟨m, φ, hφ, rfl⟩ := red θ
    obtain ⟨m', φ', hφ', rfl⟩ := red θ'
    rw [d.proj_chart_add_int_mul π' φ (hhalf hw), d.proj_chart_add_int_mul π' φ' (hhalf hw')]
      at he
    obtain ⟨hww, k, hk⟩ := (hP φ φ' w w' hφ hφ' hw hw').2 he
    exact ⟨hww, k + m - m', by push_cast; linarith⟩

/-- **The simple knot and its tube.** -/
theorem exists_tube : ∃ (δ : ℝ) (K : Knot.Link (𝓡 3) L 1) (T : Knot.Tube K),
    0 < δ ∧ δ ≤ 1 / 4 ∧ T.PreservesOrientation oL ∧
      ∀ θ w, T 0 (θ, w) = π' (d.chart (θ, shrink δ w)) := by
  obtain ⟨δ, hδ, hδ', hdiff, hinj⟩ := d.exists_radius π'
  let g : ℝ × ℂ → ℝ × ℂ := Prod.map id (shrink δ)
  let F : ℝ × ℂ → L := fun x => π' (d.chart (g x))
  have hg : ContDiff ℝ ∞ g := contDiff_fst.prodMk ((contDiff_shrink δ).comp contDiff_snd)
  have hsmall : ∀ x : ℝ × ℂ, ‖(g x).2‖ < 1 / 2 := fun x =>
    (norm_shrink_lt hδ x.2).trans_le (hδ'.trans (by norm_num))
  have hF : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ F := fun x =>
    ContMDiffAt.comp (g := fun y => π' (d.chart y)) (f := g) x
      (hdiff _ _ (norm_shrink_lt hδ x.2)).contMDiffAt hg.contMDiff.contMDiffAt
  have hgd : ∀ x, Function.Injective (fderiv ℝ g x) := fun x => by
    have h : HasFDerivAt g ((ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ (shrink δ) x.2)) x :=
      HasFDerivAt.prodMap x (hasFDerivAt_id x.1)
        ((contDiff_shrink δ).differentiable (by simp) x.2).hasFDerivAt
    rw [h.fderiv]
    exact Function.Injective.prodMap (fun a b hab => hab) (fderiv_shrink_injective hδ x.2)
  have hFd : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) F x) := fun x => by
    have h := hdiff x.1 _ (norm_shrink_lt hδ x.2)
    rw [show F = (fun y => π' (d.chart y)) ∘ g from rfl,
      mfderiv_comp x (h.mdifferentiableAt (by simp))
        (hg.contMDiff.contMDiffAt.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    exact (h.bijective_mfderiv (by simp)).injective.comp (hgd x)
  have hper : ∀ (θ : ℝ) (w : ℂ), F (θ + 2 * π, w) = F (θ, w) := fun θ w =>
    d.proj_chart_add_two_pi π' θ (hsmall (θ, w))
  have hinj' : ∀ s t w w', F (s, w) = F (t, w') → w = w' ∧ ∃ k : ℤ, s - t = k * (2 * π) :=
    fun s t w w' h =>
      (hinj s t _ _ (norm_shrink_lt hδ w) (norm_shrink_lt hδ w') h).imp_left
        fun e => shrink_injective hδ e
  let K : Knot.Link (𝓡 3) L 1 :=
    { isManifold := inferInstance
      t2Space := inferInstance
      toFun := fun _ t => F (t, 0)
      contMDiff' := fun _ => Knot.Tube.contMDiff_comp_curve (by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]; exact hF)
        contDiff_id contDiff_const
      periodic' := fun _ t => hper t 0
      mfderiv_ne_zero' := fun _ t => Knot.Tube.mfderiv_comp_ne_zero (by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]; exact hF)
        (hasDerivAt_id t) (hasDerivAt_const t (0 : ℂ)) (Or.inl one_ne_zero) (by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]; exact hFd _)
      injective' := fun i j s t h => ⟨Subsingleton.elim i j, (hinj' s t 0 0 h).2⟩ }
  let T : Knot.Tube K :=
    { toFun := fun _ => F
      contMDiff' := fun _ => by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]; exact hF
      periodic' := fun _ => hper
      mfderiv_injective' := fun _ p => by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]; exact hFd p
      injective' := fun i j s t w w' h => ⟨Subsingleton.elim i j, hinj' s t w w' h⟩
      core' := fun _ _ => rfl }
  refine ⟨δ, K, T, hδ, hδ', fun i => ?_, fun θ w => rfl⟩
  refine T.preserves_of_preservesAt i (x₀ := ((0 : ℝ), (0 : ℂ))) ?_
  change (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
    Manifold3.stdOrientationRealComplex).PreservesAt oL ((fun y => π' (d.chart y)) ∘ g) (0, 0)
  have hg0 : g (0, 0) = (0, 0) := by simp [g]
  refine Manifold.Orientation.PreservesAt.comp ?_
    (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_)
    ((hdiff _ _ (norm_shrink_lt hδ (0 : ℂ))).mdifferentiableAt (by simp))
    (hg.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
  · rw [hg0]
    exact (π'.preserves _).comp (d.preservesAt_chart_core 0)
      ((π'.isLocalDiffeomorph _).mdifferentiableAt (by simp))
      ((d.contMDiffAt_chart (by simp)).mdifferentiableAt (by simp))
  · have h : HasFDerivAt g ((ContinuousLinearMap.id ℝ ℝ).prodMap
        (δ • ContinuousLinearMap.id ℝ ℂ)) (0, 0) :=
      HasFDerivAt.prodMap _ (hasFDerivAt_id (0 : ℝ)) (hasFDerivAt_shrink_zero δ)
    rw [h.fderiv]
    change 0 < LinearMap.det ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap
      (δ • (LinearMap.id : ℂ →ₗ[ℝ] ℂ)))
    rw [LinearMap.det_prodMap, LinearMap.det_id, LinearMap.det_smul, LinearMap.det_id,
      Complex.finrank_real_complex]
    positivity

end Datum

end FarFloer.LensBerge

end
