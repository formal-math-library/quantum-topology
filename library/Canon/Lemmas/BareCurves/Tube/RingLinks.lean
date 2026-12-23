/-
Lemmas only: explicit links with one component in the thickened annulus.
-/
import Canon.Lemmas.BareCurves.Tube.Squeeze
import Canon.Lemmas.BareCurves.Tube.Braids
import Canon.Lemmas.Braid.ExponentSum

/-!
# Rings and cores

A ring around the middle of the thickened annulus, and the core of the annulus.

## Main results

* `BareCurves.isSurfaceTangle_ringCurve`: the ring.
* `BareCurves.isEmbeddingFamily_turnOver`: the thickened annulus, turned over.
* `BareCurves.mk_push_turnOver`: the core run backwards, turned over, is the core.
-/

open Homfly hiding thickening
open Homfly.Annulus Set SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- An angle is determined by its cosine and its sine. -/
theorem eq_of_cos_eq_of_sin_eq {s s' : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (hs' : s' ∈ Ico (0 : ℝ) 1)
    (h : Real.cos (2 * Real.pi * s) = Real.cos (2 * Real.pi * s'))
    (h' : Real.sin (2 * Real.pi * s) = Real.sin (2 * Real.pi * s')) : s = s' := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj h h')
  have h1 : s - s' = k := by
    have h2 := Real.two_pi_pos.ne'
    exact mul_left_cancel₀ h2 (by linarith)
  have h2 : k = 0 := by
    have h3 : (-1 : ℝ) < k := by linarith [hs.1, hs'.2]
    have h4 : (k : ℝ) < 1 := by linarith [hs.2, hs'.1]
    have h5 : (-1 : ℤ) < k := by exact_mod_cast h3
    have h6 : k < 1 := by exact_mod_cast h4
    omega
  rw [h2, Int.cast_zero] at h1
  linarith

/-- A framed link with one component. -/
theorem isSurfaceTangle_single {F : Set ℂ} {c f : ℝ → R3} (hc : ContDiff ℝ ∞ c)
    (hf : ContDiff ℝ ∞ f) (hc1 : Function.Periodic c 1) (hf1 : Function.Periodic f 1)
    (h : ∀ s, deriv c s ≠ 0 ∧ ∀ a : ℝ, f s ≠ a • deriv c s)
    (hinj : ∀ s ∈ Ico (0 : ℝ) 1, ∀ s' ∈ Ico (0 : ℝ) 1, c s = c s' → s = s')
    (hF : ∀ s, c s ∈ Homfly.thickening F) :
    IsSurfaceTangle F ∅ ∅ ⟨0, 1, Fin.elim0, fun _ => (c, f)⟩ :=
  ⟨fun i => i.elim0, fun _ => ⟨hc, hf, hc1, hf1, h⟩, fun i => i.elim0,
    fun _ _ s hs s' hs' h => ⟨Subsingleton.elim _ _, hinj s hs s' hs' h⟩, fun i => i.elim0,
    fun i => i.elim0, fun _ => hF, by simp, by simp, fun i => i.elim0⟩

/-- The first coordinate of the points of a ring. -/
private def ringRadius (R φ : ℝ) : ℝ :=
  (3 + R * Real.sin φ / √(1 + (R * Real.sin φ) ^ 2)) / 2

private theorem ringCurve_eq (R : ℝ) :
    ringCurve R = fun φ => !₂[ringRadius R φ, 0, R * Real.cos φ] :=
  rfl

private theorem ringRadius_mem (R φ : ℝ) : ringRadius R φ ∈ Ioo (1 : ℝ) 2 := by
  have h0 : 0 < √(1 + (R * Real.sin φ) ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h1 : |R * Real.sin φ / √(1 + (R * Real.sin φ) ^ 2)| < 1 := by
    rw [abs_div, abs_of_pos h0, div_lt_one h0]
    exact Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith)
  rw [ringRadius]
  exact ⟨by linarith [(abs_lt.1 h1).1], by linarith [(abs_lt.1 h1).2]⟩

theorem contDiff_ringCurve (R : ℝ) : ContDiff ℝ ∞ (ringCurve R) := by
  have h : ContDiff ℝ ∞ (ringRadius R) := by
    have h1 : ContDiff ℝ ∞ fun φ => R * Real.sin φ := contDiff_const.mul Real.contDiff_sin
    exact (contDiff_const.add (contDiff_div_sqrt.comp h1)).div_const 2
  rw [ringCurve_eq, contDiff_euclidean]
  intro k
  fin_cases k
  · simpa using h
  · simpa using contDiff_const
  · simpa using contDiff_const.mul Real.contDiff_cos

private theorem deriv_ringCurve (R φ : ℝ) : ∃ k > 0, deriv (ringCurve R) φ =
    !₂[k * (R * Real.cos φ), 0, -(R * Real.sin φ)] := by
  have h0 : HasDerivAt (ringRadius R) (((1 + (R * Real.sin φ) ^ 2) *
      √(1 + (R * Real.sin φ) ^ 2))⁻¹ * (R * Real.cos φ) / 2) φ := by
    have h := (hasDerivAt_div_sqrt (R * Real.sin φ)).comp φ (h := fun φ => R * Real.sin φ)
      ((Real.hasDerivAt_sin φ).const_mul R)
    exact (h.const_add 3).div_const 2
  refine ⟨((1 + (R * Real.sin φ) ^ 2) * √(1 + (R * Real.sin φ) ^ 2))⁻¹ / 2, by positivity,
    HasDerivAt.deriv ?_⟩
  refine ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt).comp_hasDerivAt φ
    (hasDerivAt_pi.2 fun k => ?_)
  fin_cases k
  · exact h0.congr_deriv (by simp; ring)
  · exact hasDerivAt_const φ 0
  · exact ((Real.hasDerivAt_cos φ).const_mul R).congr_deriv (by simp)

/-- **A ring** around the middle of the thickened annulus. -/
theorem isSurfaceTangle_ringCurve {R a : ℝ} (hR : 0 < R) (ha : 0 < a) (b : ℝ) :
    IsSurfaceTangle region ∅ ∅ ⟨0, 1, Fin.elim0,
      fun _ => (fun s => ringCurve R (2 * Real.pi * s), fun _ => !₂[0, a, b])⟩ := by
  have hd (s : ℝ) : deriv (fun s => ringCurve R (2 * Real.pi * s)) s =
      (2 * Real.pi) • deriv (ringCurve R) (2 * Real.pi * s) := deriv_comp_mul_left _ _ _
  refine isSurfaceTangle_single ((contDiff_ringCurve R).comp (by fun_prop)) contDiff_const
    (fun s => ?_) (fun _ => rfl) (fun s => ⟨fun h => ?_, fun k h => ?_⟩) (fun s hs s' hs' h => ?_)
    fun s => ?_
  · simp only [ringCurve_eq, ringRadius, mul_add, mul_one, Real.sin_add_two_pi,
      Real.cos_add_two_pi]
  · obtain ⟨k, hk, h1⟩ := deriv_ringCurve R (2 * Real.pi * s)
    rw [hd, h1, smul_eq_zero_iff_right Real.two_pi_pos.ne'] at h
    have h2 := congrArg (fun v : R3 => v 0) h
    have h3 := congrArg (fun v : R3 => v 2) h
    simp [hk.ne', hR.ne'] at h2 h3
    have h4 := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
    rw [h2, h3] at h4
    norm_num at h4
  · obtain ⟨l, -, h1⟩ := deriv_ringCurve R (2 * Real.pi * s)
    have h2 := congrArg (fun v : R3 => v 1) h
    rw [hd, h1] at h2
    simp at h2
    exact ha.ne' h2
  · have h1 : ringRadius R (2 * Real.pi * s) = ringRadius R (2 * Real.pi * s') :=
      congrArg (fun v : R3 => v 0) h
    have h2 : R * Real.cos (2 * Real.pi * s) = R * Real.cos (2 * Real.pi * s') :=
      congrArg (fun v : R3 => v 2) h
    refine eq_of_cos_eq_of_sin_eq hs hs' (mul_left_cancel₀ hR.ne' h2) (mul_left_cancel₀ hR.ne'
      (injective_div_sqrt ?_))
    simp only [ringRadius] at h1
    linarith
  · have h := ringRadius_mem R (2 * Real.pi * s)
    rw [mem_thickening_region, norm_shadow]
    have h1 : √(ringCurve R (2 * Real.pi * s) 0 ^ 2 + ringCurve R (2 * Real.pi * s) 1 ^ 2) =
        ringRadius R (2 * Real.pi * s) := by
      rw [show ringCurve R (2 * Real.pi * s) 1 = 0 from rfl, zero_pow two_ne_zero, add_zero]
      exact Real.sqrt_sq (by linarith [h.1] : 0 ≤ ringRadius R (2 * Real.pi * s))
    rw [h1]
    exact h

/-- The thickened annulus, turned over. -/
def turnOver : R3 →L[ℝ] R3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => !₂[p 0, -p 1, -p 2]
      map_add' := fun p q => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun r p => by ext i; fin_cases i <;> simp }

theorem turnOver_apply (p : R3) : turnOver p = !₂[p 0, -p 1, -p 2] :=
  rfl

/-- **The thickened annulus, turned over**, is the thickened annulus. -/
theorem isEmbeddingFamily_turnOver :
    IsEmbeddingFamily (fun _ : Fin 1 => region) region fun _ => turnOver where
  contDiffOn _ := turnOver.contDiff.contDiffOn
  preservesAt _ p _ := by
    rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, turnOver.fderiv,
      Module.Basis.det_apply, Matrix.det_fin_three]
    simp [Module.Basis.toMatrix_apply, turnOver_apply]
  eq_imp _ _ p _ q _ h := by
    have h1 (p : R3) : turnOver (turnOver p) = p := by
      ext i
      fin_cases i <;> simp [turnOver_apply]
    exact ⟨Subsingleton.elim _ _, by rw [← h1 p, h, h1]⟩
  mapsTo _ p hp := by
    rw [mem_thickening_region, norm_shadow] at hp ⊢
    simpa [turnOver_apply] using hp

/-- The core of the annulus at the height `h`, run forwards for `σ = 1` and backwards for
`σ = -1`. -/
def coreCurve (σ h s : ℝ) : R3 :=
  !₂[3 / 2 * Real.cos (2 * Real.pi * s), σ * (3 / 2 * Real.sin (2 * Real.pi * s)), h]

/-- The framed points of a link with one component. -/
theorem points_single (a : Fin 0 → (ℝ → R3) × (ℝ → R3)) (c f : ℝ → R3) :
    FramedCurves.points ⟨0, 1, a, fun _ => (c, f)⟩ = framedPointsOn c f univ := by
  change (⋃ i : Fin 0, _) ∪ ⋃ _ : Fin 1, framedPointsOn c f univ = _
  rw [iUnion_of_empty, empty_union, iUnion_const]

/-- A vector field along the core that is nowhere tangent. -/
private def coreFrame (σ x y s : ℝ) : R3 :=
  !₂[x * Real.cos (2 * Real.pi * s), σ * (x * Real.sin (2 * Real.pi * s)), y]

private theorem coreFrame_zero (σ y s : ℝ) : coreFrame σ 0 y s = y • vertical := by
  ext k
  fin_cases k <;> simp [coreFrame, vertical]

private theorem deriv_core (σ h s : ℝ) : deriv (coreCurve σ h) s = (3 * Real.pi) •
    !₂[-Real.sin (2 * Real.pi * s), σ * Real.cos (2 * Real.pi * s), 0] := by
  have hl : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
  refine HasDerivAt.deriv (((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 =>
    ℝ).symm.hasFDerivAt).comp_hasDerivAt s (hasDerivAt_pi.2 fun k => ?_))
  fin_cases k
  · exact (hl.cos.const_mul _).congr_deriv (by simp; ring)
  · exact ((hl.sin.const_mul _).const_mul _).congr_deriv (by simp; ring)
  · exact (hasDerivAt_const s h).congr_deriv (by simp)

private theorem isSurfaceTangle_core {σ : ℝ} (hσ : σ ^ 2 = 1) (h : ℝ) {x y : ℝ}
    (hxy : x ≠ 0 ∨ y ≠ 0) :
    IsSurfaceTangle region ∅ ∅ ⟨0, 1, Fin.elim0, fun _ => (coreCurve σ h, coreFrame σ x y)⟩ := by
  have h0 (s : ℝ) := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
  have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσ
  refine isSurfaceTangle_single ?_ ?_ (fun s => ?_) (fun s => ?_)
    (fun s => ⟨fun h => ?_, fun k h => ?_⟩) (fun s hs s' hs' h => ?_) fun s => ?_
  · rw [contDiff_euclidean]
    intro k
    fin_cases k <;> simp [coreCurve] <;> fun_prop
  · rw [contDiff_euclidean]
    intro k
    fin_cases k <;> simp [coreFrame] <;> fun_prop
  · simp only [coreCurve, mul_add, mul_one, Real.sin_add_two_pi, Real.cos_add_two_pi]
  · simp only [coreFrame, mul_add, mul_one, Real.sin_add_two_pi, Real.cos_add_two_pi]
  · rw [deriv_core, smul_eq_zero_iff_right (by positivity)] at h
    have h1 := congrArg (fun v : R3 => v 0) h
    have h2 := congrArg (fun v : R3 => v 1) h
    simp [hσ0] at h1 h2
    have h3 := h0 s
    rw [h1, h2] at h3
    norm_num at h3
  · rw [deriv_core] at h
    have h1 := congrArg (fun v : R3 => v 0) h
    have h2 := congrArg (fun v : R3 => v 1) h
    have h3 := congrArg (fun v : R3 => v 2) h
    simp [coreFrame] at h1 h2 h3
    have h4 : x * Real.sin (2 * Real.pi * s) = k * (3 * Real.pi * Real.cos (2 * Real.pi * s)) :=
      mul_left_cancel₀ hσ0 (by linear_combination h2)
    refine hxy.elim (fun h => h ?_) fun h => h h3
    linear_combination -x * h0 s + Real.sin (2 * Real.pi * s) * h4 + Real.cos (2 * Real.pi * s) * h1
  · have h1 := congrArg (fun v : R3 => v 0) h
    have h2 := congrArg (fun v : R3 => v 1) h
    simp [coreCurve, hσ0] at h1 h2
    exact eq_of_cos_eq_of_sin_eq hs hs' h1 h2
  · rw [mem_thickening_region, norm_shadow]
    have h1 : coreCurve σ h s 0 ^ 2 + coreCurve σ h s 1 ^ 2 = (3 / 2) ^ 2 := by
      simp only [coreCurve, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination (9 / 4 : ℝ) * h0 s + 9 / 4 * Real.sin (2 * Real.pi * s) ^ 2 * hσ
    rw [h1, Real.sqrt_sq (by norm_num)]
    norm_num

/-- The core of the annulus at the height `h`, run backwards. -/
def coreBack (h : ℝ) : ClosedLink region :=
  ⟨⟨0, 1, Fin.elim0, fun _ => (coreCurve (-1) h, fun _ => vertical)⟩, by
    have h1 := isSurfaceTangle_core (σ := -1) (by norm_num) h (x := 0) (.inr one_ne_zero)
    rwa [show coreFrame (-1) 0 1 = fun _ => vertical from funext fun s => by
      rw [coreFrame_zero, one_smul]] at h1⟩

/-- **The core run backwards, turned over**, is the core. -/
theorem mk_push_turnOver {D : ClosedLink region} {h : ℝ} (hD : D.1.points = (coreBack h).1.points) :
    Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle region ∅ ∅))
      (isEmbeddingFamily_turnOver.push fun _ => D) = closureClass (1 : Braid.BraidGroup 1) := by
  have hT (u : ℝ) : IsSurfaceTangle region ∅ ∅ ⟨0, 1, Fin.elim0, fun _ => (coreCurve 1 (-h),
      coreFrame 1 (Real.sin (Real.pi * u)) (-Real.cos (Real.pi * u)))⟩ :=
    isSurfaceTangle_core (one_pow 2) (-h) (by
      by_contra! h1
      have h2 := Real.sin_sq_add_cos_sq (Real.pi * u)
      rw [h1.1, neg_eq_zero.1 h1.2] at h2
      norm_num at h2)
  have h1 : Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle region ∅ ∅))
      (isEmbeddingFamily_turnOver.push fun _ => D) = Quot.mk _ ⟨_, hT 1⟩ := by
    refine Quot.sound ⟨0, 1, fun _ => Fin.elim0, fun _ => Fin.elim0, fun _ _ => coreCurve 1 (-h),
      fun u _ => coreFrame 1 (Real.sin (Real.pi * u)) (-Real.cos (Real.pi * u)), fun i => i.elim0,
      fun _ => ⟨?_, ?_⟩, fun u _ => ?_, ?_, ?_⟩
    · rw [contDiff_euclidean]
      intro k
      fin_cases k <;> simp [coreCurve] <;> fun_prop
    · rw [contDiff_euclidean]
      intro k
      fin_cases k <;> simp [coreFrame] <;> fun_prop
    · convert hT u
    · rw [show (isEmbeddingFamily_turnOver.push fun _ => D).1.points = _ from
        (isEmbeddingFamily_turnOver.points_pushUnion fun _ => D.2).trans (iUnion_const _), hD,
        show (coreBack h).1.points = framedPointsOn (coreCurve (-1) h) (fun _ => vertical) univ from
          points_single _ _ _,
        ← isEmbeddingFamily_turnOver.framedPointsOn_comp 0 (γ := coreCurve (-1) h)
          (((coreBack h).2.2.1 (0 : Fin 1)).1.differentiable (by simp))
          fun s => (coreBack h).2.2.2.2.2.2.2.1 (0 : Fin 1) s]
      refine (points_single _ _ _).trans ?_
      congr 1
      · funext s
        ext k
        fin_cases k <;> simp [coreCurve, turnOver_apply]
      · funext s
        rw [turnOver.fderiv, mul_zero, Real.sin_zero, Real.cos_zero, coreFrame_zero]
        ext k
        fin_cases k <;> simp [vertical, turnOver_apply]
    · exact IsEmbeddingFamily.points_congr_arcs _ _
  rw [h1]
  have hv (s : ℝ) :
      coreFrame 1 (Real.sin (Real.pi * 1)) (-Real.cos (Real.pi * 1)) s = vertical := by
    rw [mul_one, Real.sin_pi, Real.cos_pi, coreFrame_zero, neg_neg, one_smul]
  have hs (s : ℝ) : shadow (coreCurve 1 (-h) s) =
      (3 / 2 : ℝ) * Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I) := by
    apply Complex.ext
    · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
      rfl
    · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      exact one_mul _
  have hd (s : ℝ) : deriv (fun s => shadow (coreCurve 1 (-h) s)) s / shadow (coreCurve 1 (-h) s) =
      2 * Real.pi * Complex.I := by
    have h1 : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
    have h2 := ((h1.ofReal_comp.mul_const Complex.I).cexp).const_mul ((3 / 2 : ℝ) : ℂ)
    simp only [hs]
    rw [h2.deriv, mul_div_mul_left _ _ (by norm_num),
      mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
    push_cast
    ring
  obtain ⟨β, hβ⟩ := exists_closureClass_eq (D := ⟨_, hT 1⟩) (fun _ => hv) (fun _ s => by
    change 0 < (deriv (fun s => shadow (coreCurve 1 (-h) s)) s / shadow (coreCurve 1 (-h) s)).im
    rw [hd]
    simpa using Real.pi_pos) (k := 1) (by
      change ∑ j : Fin 1, ∫ s in (0 : ℝ)..1, deriv (fun s => shadow (coreCurve 1 (-h) s)) s /
        shadow (coreCurve 1 (-h) s) = _
      simp [hd])
  have := Braid.BraidGroup.subsingleton_of_le_one (le_refl 1)
  rw [← hβ, Subsingleton.elim β 1]

end BareCurves
