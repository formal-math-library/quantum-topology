/-
Smooth families of maps of the plane: radial pushes and clamps.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Model.Slit
import Canon.Lemmas.Analysis.SmoothClamp
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Radial pushes and clamps of the plane

A plane family is a smooth family of injective maps of the plane with positive Jacobian.  A radial
push moves the points of an annulus about a centre along the rays, the squared distance by an
interpolation from the identity to a given increasing function; pushes in disjoint discs do not
disturb each other.  A clamp moves the two coordinates by increasing functions.

## Main results

* `FieldTheoryResults.Orbifold.IsPlaneFamily.comp`: composites of plane families.
* `FieldTheoryResults.Orbifold.IsPushProfile.isPlaneFamily_seqPush`: radial pushes.
* `FieldTheoryResults.Orbifold.isPlaneFamily_clampPlane`: clamps.
* `FieldTheoryResults.Orbifold.exists_lineSqueeze`: increasing bijections squeezing an interval.
-/

open Set Function Filter Topology
open scoped ContDiff ComplexConjugate

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- A **plane family**: jointly smooth, at each parameter injective with positive Jacobian. -/
structure IsPlaneFamily (F : ℝ → ℂ → ℂ) : Prop where
  /-- The family is smooth. -/
  contDiff : ContDiff ℝ ∞ (uncurry F)
  /-- Each map is injective. -/
  injective : ∀ τ, Injective (F τ)
  /-- Each Jacobian is positive. -/
  det_pos : ∀ τ z, 0 < (fderiv ℝ (F τ) z).det

/-- Each map of a plane family is smooth. -/
theorem IsPlaneFamily.contDiff_apply {F : ℝ → ℂ → ℂ} (hF : IsPlaneFamily F) (τ : ℝ) :
    ContDiff ℝ ∞ (F τ) :=
  hF.contDiff.comp (contDiff_const.prodMk contDiff_id)

/-- A composite of plane families is a plane family. -/
theorem IsPlaneFamily.comp {F G : ℝ → ℂ → ℂ} (hG : IsPlaneFamily G) (hF : IsPlaneFamily F) :
    IsPlaneFamily fun τ => G τ ∘ F τ where
  contDiff := hG.contDiff.comp (contDiff_fst.prodMk hF.contDiff)
  injective τ := (hG.injective τ).comp (hF.injective τ)
  det_pos τ z := by
    rw [fderiv_comp z ((hG.contDiff_apply τ).differentiable (by simp) _)
      ((hF.contDiff_apply τ).differentiable (by simp) _)]
    exact lt_of_lt_of_eq (mul_pos (hG.det_pos τ (F τ z)) (hF.det_pos τ z))
      (LinearMap.det_comp _ _).symm

/-- A plane family after a change of the parameter. -/
theorem IsPlaneFamily.reparam {F : ℝ → ℂ → ℂ} (hF : IsPlaneFamily F) {r : ℝ → ℝ}
    (hr : ContDiff ℝ ∞ r) : IsPlaneFamily fun τ => F (r τ) where
  contDiff := hF.contDiff.comp ((hr.comp contDiff_fst).prodMk contDiff_snd)
  injective τ := hF.injective (r τ)
  det_pos τ z := hF.det_pos (r τ) z

/-! ### Radial pushes -/

/-- A **push profile** on the interval `(a, b)`: increasing, the identity outside. -/
structure IsPushProfile (a b : ℝ) (h : ℝ → ℝ) : Prop where
  /-- The interval is right of zero. -/
  pos : 0 < a
  /-- The profile is smooth. -/
  contDiff : ContDiff ℝ ∞ h
  /-- The profile increases. -/
  deriv_pos : ∀ t, 0 < deriv h t
  /-- Left of the interval it is the identity. -/
  eq_of_le : ∀ t, t ≤ a → h t = t
  /-- Right of the interval it is the identity. -/
  eq_of_ge : ∀ t, b ≤ t → h t = t

/-- The squared distance after the push at the parameter `τ`. -/
def pushLevel (h : ℝ → ℝ) (τ t : ℝ) : ℝ :=
  (1 - Real.smoothTransition τ) * t + Real.smoothTransition τ * h t

/-- The factor of a radial push. -/
def radialPushFactor (h : ℝ → ℝ) (τ t : ℝ) : ℝ :=
  Real.sqrt (1 + Real.smoothTransition τ * ((h t - t) / t))

/-- The **radial push** about `c`. -/
def radialPush (c : ℂ) (h : ℝ → ℝ) (τ : ℝ) (z : ℂ) : ℂ :=
  c + radialPushFactor h τ (Complex.normSq (z - c)) • (z - c)

namespace IsPushProfile

variable {a b : ℝ} {h : ℝ → ℝ} (P : IsPushProfile a b h) (τ : ℝ)
include P

/-- The profile is strictly increasing. -/
theorem strictMono : StrictMono h := strictMono_of_deriv_pos P.deriv_pos

/-- Inside the positive numbers the profile stays there. -/
theorem apply_pos {t : ℝ} (ht : 0 < t) : 0 < h t := by
  rcases le_total t a with hta | hta
  · rwa [P.eq_of_le t hta]
  · exact lt_of_lt_of_le (by rw [P.eq_of_le a le_rfl]; exact P.pos) (P.strictMono.monotone hta)

/-- The level of the push increases. -/
theorem deriv_pushLevel_pos (t : ℝ) :
    HasDerivAt (pushLevel h τ)
      ((1 - Real.smoothTransition τ) + Real.smoothTransition τ * deriv h t) t ∧
      0 < (1 - Real.smoothTransition τ) + Real.smoothTransition τ * deriv h t := by
  refine ⟨?_, ?_⟩
  · have h2 := ((P.contDiff.differentiable (by simp) t).hasDerivAt).const_mul
      (Real.smoothTransition τ)
    exact (((hasDerivAt_id t).const_mul (1 - Real.smoothTransition τ)).fun_add h2).congr_deriv
      (by rw [mul_one])
  · rcases (Real.smoothTransition.nonneg τ).eq_or_lt with e | e
    · rw [← e]; norm_num
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 (Real.smoothTransition.le_one τ))
        (mul_pos e (P.deriv_pos t))

/-- The level of the push is strictly increasing. -/
theorem strictMono_pushLevel : StrictMono (pushLevel h τ) :=
  strictMono_of_deriv_pos fun t => by
    rw [(P.deriv_pushLevel_pos τ t).1.deriv]
    exact (P.deriv_pushLevel_pos τ t).2

/-- Outside the interval the level stands still. -/
theorem pushLevel_of_notMem {t : ℝ} (ht : t ≤ a ∨ b ≤ t) : pushLevel h τ t = t := by
  rcases ht with ht | ht
  · simp only [pushLevel, P.eq_of_le t ht]; ring
  · simp only [pushLevel, P.eq_of_ge t ht]; ring

/-- Every level is reached. -/
theorem surjective_pushLevel : Surjective (pushLevel h τ) := fun y => by
  by_cases hy : y ≤ a ∨ b ≤ y
  · exact ⟨y, P.pushLevel_of_notMem τ hy⟩
  push Not at hy
  have hc : Continuous (pushLevel h τ) := continuous_iff_continuousAt.2 fun t =>
    (P.deriv_pushLevel_pos τ t).1.continuousAt
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (show a ≤ b by linarith) hc.continuousOn
    (show y ∈ Icc (pushLevel h τ a) (pushLevel h τ b) by
      rw [P.pushLevel_of_notMem τ (Or.inl le_rfl), P.pushLevel_of_notMem τ (Or.inr le_rfl)]
      exact ⟨hy.1.le, hy.2.le⟩)
  exact ⟨t, ht⟩

/-- The factor under the root is positive. -/
theorem factor_arg_pos (t : ℝ) : 0 < 1 + Real.smoothTransition τ * ((h t - t) / t) := by
  rcases le_or_gt t 0 with ht | ht
  · simp [P.eq_of_le t (ht.trans P.pos.le)]
  have e : 1 + Real.smoothTransition τ * ((h t - t) / t) = pushLevel h τ t / t := by
    simp only [pushLevel]
    field_simp
    ring
  rw [e]
  refine div_pos ?_ ht
  have := P.apply_pos ht
  simp only [pushLevel]
  rcases (Real.smoothTransition.nonneg τ).eq_or_lt with e' | e'
  · rw [← e']; linarith
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one τ)) ht.le) (mul_pos e' this)

/-- The factor is positive. -/
theorem radialPushFactor_pos (t : ℝ) : 0 < radialPushFactor h τ t :=
  Real.sqrt_pos.2 (P.factor_arg_pos τ t)

/-- The level is the squared factor times the distance. -/
theorem mul_sq_radialPushFactor (t : ℝ) : t * radialPushFactor h τ t ^ 2 = pushLevel h τ t := by
  rw [radialPushFactor, Real.sq_sqrt (P.factor_arg_pos τ t).le]
  rcases eq_or_ne t 0 with rfl | ht
  · simp [pushLevel, P.eq_of_le 0 P.pos.le]
  · simp only [pushLevel]
    field_simp
    ring

/-- The factor is smooth. -/
theorem contDiff_radialPushFactor : ContDiff ℝ ∞ (uncurry (radialPushFactor h)) := by
  have hq : ContDiff ℝ ∞ fun t => (h t - t) / t := contDiff_iff_contDiffAt.2 fun t => by
    rcases eq_or_ne t 0 with rfl | ht
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds P.pos] with s hs
      simp [P.eq_of_le s (mem_Iio.1 hs).le]
    · exact ((P.contDiff.sub contDiff_id).contDiffAt).div contDiffAt_id ht
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  exact (contDiffAt_const.add ((Real.smoothTransition.contDiff.comp contDiff_fst).contDiffAt.mul
    (hq.comp contDiff_snd).contDiffAt)).sqrt (P.factor_arg_pos x.1 x.2).ne'

/-- The squared distance after a push. -/
theorem normSq_radialPush (c z : ℂ) :
    Complex.normSq (radialPush c h τ z - c) = pushLevel h τ (Complex.normSq (z - c)) := by
  rw [radialPush, add_sub_cancel_left, Complex.real_smul, Complex.normSq_mul,
    Complex.normSq_ofReal, ← P.mul_sq_radialPushFactor τ]
  ring

/-- Off the annulus a push moves nothing. -/
theorem radialPush_of_notMem {c z : ℂ}
    (hz : Complex.normSq (z - c) ≤ a ∨ b ≤ Complex.normSq (z - c)) : radialPush c h τ z = z := by
  have e : h (Complex.normSq (z - c)) = Complex.normSq (z - c) := by
    rcases hz with hz | hz
    exacts [P.eq_of_le _ hz, P.eq_of_ge _ hz]
  simp [radialPush, radialPushFactor, e]

/-- A push keeps the disc. -/
theorem radialPush_lt_iff (c z : ℂ) :
    Complex.normSq (radialPush c h τ z - c) < b ↔ Complex.normSq (z - c) < b := by
  rw [P.normSq_radialPush τ]
  conv_lhs => rw [← P.pushLevel_of_notMem τ (Or.inr (le_refl b))]
  exact (P.strictMono_pushLevel τ).lt_iff_lt

/-- A push is surjective. -/
theorem surjective_radialPush (c : ℂ) : Surjective (radialPush c h τ) := fun y => by
  obtain ⟨t, ht⟩ := P.surjective_pushLevel τ (Complex.normSq (y - c))
  have hf := P.radialPushFactor_pos τ t
  refine ⟨c + (radialPushFactor h τ t)⁻¹ • (y - c), ?_⟩
  have e : Complex.normSq (c + (radialPushFactor h τ t)⁻¹ • (y - c) - c) = t := by
    rw [add_sub_cancel_left, Complex.real_smul, Complex.normSq_mul, Complex.normSq_ofReal, ← ht,
      ← P.mul_sq_radialPushFactor τ t]
    field_simp
  rw [radialPush, e, add_sub_cancel_left, smul_inv_smul₀ hf.ne', add_sub_cancel]

omit τ in
/-- **Radial pushes form a plane family.** -/
theorem isPlaneFamily_radialPush (c : ℂ) : IsPlaneFamily (radialPush c h) := by
  have hn : ContDiff ℝ ∞ fun z : ℂ => Complex.normSq (z - c) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    exact ((Complex.reCLM.contDiff.sub contDiff_const).mul
      (Complex.reCLM.contDiff.sub contDiff_const)).add
      ((Complex.imCLM.contDiff.sub contDiff_const).mul
        (Complex.imCLM.contDiff.sub contDiff_const))
  refine ⟨contDiff_const.add ((P.contDiff_radialPushFactor.comp
    (contDiff_fst.prodMk (hn.comp contDiff_snd))).smul (contDiff_snd.sub contDiff_const)),
    fun τ z w e => ?_, fun τ z => ?_⟩
  · have hl := congrArg (fun v => Complex.normSq (v - c)) e
    simp only [P.normSq_radialPush τ] at hl
    rw [radialPush, radialPush, (P.strictMono_pushLevel τ).injective hl] at e
    exact sub_left_injective (smul_right_injective ℂ (P.radialPushFactor_pos τ _).ne'
      (add_left_cancel e))
  set t := Complex.normSq (z - c) with ht
  have hfd : HasDerivAt (radialPushFactor h τ) (deriv (radialPushFactor h τ) t) t :=
    ((P.contDiff_radialPushFactor.comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp) t).hasDerivAt
  set d := deriv (radialPushFactor h τ) t
  set f := radialPushFactor h τ t
  -- the derivative of the level is the Jacobian
  have hlev : f ^ 2 + 2 * t * f * d =
      (1 - Real.smoothTransition τ) + Real.smoothTransition τ * deriv h t := by
    have h1 : HasDerivAt (fun s => s * radialPushFactor h τ s ^ 2) (f ^ 2 + 2 * t * f * d) t :=
      ((hasDerivAt_id t).fun_mul (hfd.fun_pow 2)).congr_deriv (by simp [f]; ring)
    exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun s =>
      (P.mul_sq_radialPushFactor τ s).symm)).unique (P.deriv_pushLevel_pos τ t).1
  have hre := (Complex.reCLM.hasFDerivAt (x := z)).sub_const c.re
  have him := (Complex.imCLM.hasFDerivAt (x := z)).sub_const c.im
  have hsub := (hasFDerivAt_id (𝕜 := ℝ) z).sub_const c
  have hF : HasFDerivAt (radialPush c h τ)
      (f • ContinuousLinearMap.id ℝ ℂ +
        (d • ((2 * (z - c).re) • Complex.reCLM + (2 * (z - c).im) • Complex.imCLM)).smulRight
          (z - c)) z := by
    have hq : HasFDerivAt (fun w : ℂ => Complex.normSq (w - c))
        ((2 * (z - c).re) • Complex.reCLM + (2 * (z - c).im) • Complex.imCLM) z := by
      refine (((hre.pow 2).add (him.pow 2)).congr_fderiv ?_).congr_of_eventuallyEq
        (Eventually.of_forall fun w => by simp [Complex.normSq_apply]; ring)
      ext v
      simp
    exact ((hfd.comp_hasFDerivAt z hq).smul hsub).const_add c
  rw [hF.fderiv, DefectTQFT.SurgeryHQFT.OpenBook.Model.det_eq]
  have := (P.deriv_pushLevel_pos τ t).2
  rw [← hlev] at this
  simp [ht, Complex.normSq_apply] at this ⊢
  linarith

end IsPushProfile

/-- Pushes about the first `m` of a sequence of centres. -/
def seqPush (c : ℕ → ℂ) (h : ℝ → ℝ) (τ : ℝ) : ℕ → ℂ → ℂ
  | 0 => id
  | m + 1 => radialPush (c m) h τ ∘ seqPush c h τ m

namespace IsPushProfile

variable {a b : ℝ} {h : ℝ → ℝ} (P : IsPushProfile a b h) {c : ℕ → ℂ}
include P

/-- **Pushes about several centres form a plane family.** -/
theorem isPlaneFamily_seqPush : ∀ m, IsPlaneFamily fun τ => seqPush c h τ m
  | 0 => ⟨contDiff_snd, fun _ => injective_id, fun τ z => by
      show 0 < (fderiv ℝ id z).det
      simp [ContinuousLinearMap.det]⟩
  | m + 1 => (P.isPlaneFamily_radialPush (c m)).comp (isPlaneFamily_seqPush m)

/-- Pushes about several centres are surjective. -/
theorem surjective_seqPush (τ : ℝ) : ∀ m, Surjective (seqPush c h τ m)
  | 0 => surjective_id
  | m + 1 => (P.surjective_radialPush τ (c m)).comp (surjective_seqPush τ m)

/-- Off all discs the pushes move nothing. -/
theorem seqPush_of_far (τ : ℝ) {z : ℂ} :
    ∀ m, (∀ i < m, b ≤ Complex.normSq (z - c i)) → seqPush c h τ m z = z
  | 0, _ => rfl
  | m + 1, hz => by
    rw [seqPush, comp_apply, seqPush_of_far τ m fun i hi => hz i (by omega),
      P.radialPush_of_notMem τ (Or.inr (hz m (by omega)))]

/-- **In one of the disjoint discs only its push acts.** -/
theorem seqPush_of_mem (τ : ℝ) {m : ℕ}
    (hc : ∀ i < m, ∀ j < m, i ≠ j → 4 * b ≤ Complex.normSq (c i - c j)) {z : ℂ} {i : ℕ}
    (hi : i < m) (hz : Complex.normSq (z - c i) < b) :
    seqPush c h τ m z = radialPush (c i) h τ z := by
  have hfar : ∀ w, Complex.normSq (w - c i) < b → ∀ j < m, j ≠ i →
      b ≤ Complex.normSq (w - c j) := fun w hw j hj hne => by
    have h4 := hc i hi j hj (Ne.symm hne)
    have hn : ‖c i - c j‖ ≤ ‖w - c i‖ + ‖w - c j‖ := by
      rw [norm_sub_rev w (c i)]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    simp only [← Complex.sq_norm] at hw h4 ⊢
    by_contra hlt
    push Not at hlt
    nlinarith [norm_nonneg (c i - c j), norm_nonneg (w - c i), norm_nonneg (w - c j),
      sq_nonneg (‖w - c i‖ - ‖w - c j‖)]
  suffices ∀ k ≤ m, seqPush c h τ k z = if i < k then radialPush (c i) h τ z else z by
    simpa [hi] using this m le_rfl
  intro k
  induction k with
  | zero => intro; simp [seqPush]
  | succ k ih =>
    intro hk
    rw [seqPush, comp_apply, ih (by omega)]
    rcases lt_trichotomy i k with hik | rfl | hik
    · rw [if_pos hik, if_pos (by omega), P.radialPush_of_notMem τ
        (Or.inr (hfar _ ((P.radialPush_lt_iff τ _ _).2 hz) k (by omega) hik.ne'))]
    · rw [if_neg (lt_irrefl _), if_pos (Nat.lt_succ_self _)]
    · rw [if_neg (by omega), if_neg (by omega),
        P.radialPush_of_notMem τ (Or.inr (hfar z hz k (by omega) hik.ne))]

/-- Outside one of the disjoint discs the pushes keep outside. -/
theorem le_normSq_seqPush (τ : ℝ) {m : ℕ}
    (hc : ∀ i < m, ∀ j < m, i ≠ j → 4 * b ≤ Complex.normSq (c i - c j)) {z : ℂ} {i : ℕ}
    (hi : i < m) (hz : b ≤ Complex.normSq (z - c i)) :
    b ≤ Complex.normSq (seqPush c h τ m z - c i) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨w, hw⟩ := P.surjective_radialPush τ (c i) (seqPush c h τ m z)
  have hwb : Complex.normSq (w - c i) < b := (P.radialPush_lt_iff τ _ _).1 (hw ▸ hlt)
  rw [← P.seqPush_of_mem τ hc hi hwb] at hw
  exact hwb.not_ge ((P.isPlaneFamily_seqPush m).injective τ hw ▸ hz)

end IsPushProfile

/-! ### Clamps -/

/-- The **clamp** of the two coordinates by `k` and `l`, reached along straight lines. -/
def clampPlane (k l : ℝ → ℝ) (τ : ℝ) (z : ℂ) : ℂ :=
  (1 - Real.smoothTransition τ) • z + Real.smoothTransition τ • ⟨k z.re, l z.im⟩

/-- A clamped point is on the segment to the point of full clamping. -/
theorem clampPlane_mem_segment (k l : ℝ → ℝ) (τ : ℝ) (z : ℂ) :
    clampPlane k l τ z ∈ segment ℝ z ⟨k z.re, l z.im⟩ :=
  ⟨1 - Real.smoothTransition τ, Real.smoothTransition τ,
    sub_nonneg.2 (Real.smoothTransition.le_one τ), Real.smoothTransition.nonneg τ,
    sub_add_cancel _ _, rfl⟩

/-- **Clamps by increasing functions form a plane family.** -/
theorem isPlaneFamily_clampPlane {k l : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) (hkd : ∀ u, 0 < deriv k u)
    (hl : ContDiff ℝ ∞ l) (hld : ∀ u, 0 < deriv l u) : IsPlaneFamily (clampPlane k l) := by
  set T := Real.smoothTransition with hTdef
  have hform : ∀ τ z, clampPlane k l τ z =
      ((1 - T τ) * z.re + T τ * k z.re : ℝ) + ((1 - T τ) * z.im + T τ * l z.im : ℝ) * Complex.I :=
    fun τ z => by
      apply Complex.ext <;> simp [clampPlane, T]
  have hpos : ∀ (τ : ℝ) (d : ℝ), 0 < d → 0 < (1 - T τ) + T τ * d := fun τ d hd => by
    rcases (Real.smoothTransition.nonneg τ).eq_or_lt with e | e
    · rw [hTdef, ← e]; norm_num
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 (Real.smoothTransition.le_one τ)) (mul_pos e hd)
  have hT : ContDiff ℝ ∞ fun p : ℝ × ℂ => T p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hre : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  refine ⟨?_, fun τ z w e => ?_, fun τ z => ?_⟩
  · rw [show uncurry (clampPlane k l) = _ from funext fun p : ℝ × ℂ => hform p.1 p.2]
    exact (Complex.ofRealCLM.contDiff.comp (((contDiff_const.sub hT).mul hre).add
      (hT.mul (hk.comp hre)))).add ((Complex.ofRealCLM.contDiff.comp
        (((contDiff_const.sub hT).mul him).add (hT.mul (hl.comp him)))).mul contDiff_const)
  · have hm : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → (∀ u, 0 < deriv f u) →
        StrictMono fun u => (1 - T τ) * u + T τ * f u := fun f hf hfd =>
      strictMono_of_deriv_pos fun u => by
        have h : HasDerivAt (fun u => (1 - T τ) * u + T τ * f u)
            ((1 - T τ) * 1 + T τ * deriv f u) u :=
          ((hasDerivAt_id u).const_mul _).fun_add
            ((hf.differentiable (by simp) u).hasDerivAt.const_mul _)
        rw [h.deriv, mul_one]
        exact hpos τ _ (hfd u)
    have h1 := congrArg Complex.re e
    have h2 := congrArg Complex.im e
    simp only [hform, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at h1 h2
    exact Complex.ext ((hm k hk hkd).injective (by simpa using h1))
      ((hm l hl hld).injective (by simpa using h2))
  have hd : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → ∀ u, HasDerivAt (fun u => (1 - T τ) * u + T τ * f u)
      ((1 - T τ) + T τ * deriv f u) u := fun f hf u => by
    simpa using ((hasDerivAt_id u).const_mul (1 - T τ)).fun_add
      ((hf.differentiable (by simp) u).hasDerivAt.const_mul (T τ))
  have hF := (((Complex.ofRealCLM.hasFDerivAt.comp z
    ((hd k hk z.re).comp_hasFDerivAt z (Complex.reCLM.hasFDerivAt (x := z)))).fun_add
      ((Complex.ofRealCLM.hasFDerivAt.comp z ((hd l hl z.im).comp_hasFDerivAt z
        (Complex.imCLM.hasFDerivAt (x := z)))).mul_const Complex.I))).congr_of_eventuallyEq
          (f₁ := clampPlane k l τ) (Eventually.of_forall fun w => hform τ w)
  rw [hF.fderiv, DefectTQFT.SurgeryHQFT.OpenBook.Model.det_eq]
  simpa using mul_pos (hpos τ _ (hkd z.re)) (hpos τ _ (hld z.im))

/-- **Squeezing an interval**: an increasing bijection of the line, the identity on the middle
part of radius `a` about `c`, that carries the part of radius `ρ` into that of radius `b`. -/
theorem exists_lineSqueeze (c : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a < b) (ρ : ℝ) :
    ∃ k : ℝ → ℝ, ContDiff ℝ ∞ k ∧ (∀ u, 0 < deriv k u) ∧ (∀ u, |u - c| ≤ a → k u = u) ∧
      (∀ u, |u - c| ≤ ρ → |k u - c| < b) ∧ Surjective k := by
  obtain ⟨s, hs, hsd, hsid, hsb⟩ := SmoothReparam.exists_clamp ha hab
  have hsm : StrictMono s := strictMono_of_deriv_pos hsd
  set M := max |s ρ| |s (-ρ)| with hM
  have hMb : M < b := max_lt (hsb ρ) (hsb (-ρ))
  have hM0 : 0 ≤ M := le_max_of_le_left (abs_nonneg _)
  set δ := (b - M) / (2 * (|ρ| + b + 1)) with hδ
  have hδ0 : 0 < δ := div_pos (by linarith) (by linarith [abs_nonneg ρ])
  have hδ1 : δ < 1 := by
    rw [hδ, div_lt_one (by linarith [abs_nonneg ρ])]
    linarith [abs_nonneg ρ]
  have hd : ∀ u, HasDerivAt (fun u => c + (s (u - c) + δ * (u - c - s (u - c))))
      (deriv s (u - c) + δ * (1 - deriv s (u - c))) u := fun u => by
    have h1 : HasDerivAt (fun u => u - c) 1 u := (hasDerivAt_id u).sub_const c
    have h2 : HasDerivAt (fun u => s (u - c)) (deriv s (u - c)) u :=
      ((hs.differentiable (by simp) (u - c)).hasDerivAt.comp u h1).congr_deriv (mul_one _)
    simpa using (h2.fun_add ((h1.fun_sub h2).const_mul δ)).const_add c
  refine ⟨fun u => c + (s (u - c) + δ * (u - c - s (u - c))), by fun_prop, fun u => ?_,
    fun u hu => by simp [hsid (u - c) hu], fun u hu => ?_, fun y => ?_⟩
  · rw [(hd u).deriv]
    nlinarith [hsd (u - c)]
  · have h1 : |s (u - c)| ≤ M := by
      obtain ⟨hu1, hu2⟩ := abs_le.1 hu
      have h₃ := (neg_le_neg (le_max_right (|s ρ|) (|s (-ρ)|))).trans (neg_abs_le (s (-ρ)))
      exact abs_le.2 ⟨h₃.trans (hsm.monotone hu1),
        (hsm.monotone hu2).trans ((le_abs_self _).trans (le_max_left _ _))⟩
    have h2 : |u - c - s (u - c)| ≤ |ρ| + b := by
      refine (abs_sub _ _).trans ?_
      linarith [(hsb (u - c)).le, le_abs_self ρ]
    have h3 : δ * |u - c - s (u - c)| ≤ (b - M) / 2 := by
      refine (mul_le_mul_of_nonneg_left h2 hδ0.le).trans ?_
      rw [hδ, div_mul_eq_mul_div, div_le_div_iff₀ (by linarith [abs_nonneg ρ]) two_pos]
      nlinarith
    rw [add_sub_cancel_left]
    calc |s (u - c) + δ * (u - c - s (u - c))|
        ≤ |s (u - c)| + |δ * (u - c - s (u - c))| := abs_add_le _ _
      _ < b := by rw [abs_mul, abs_of_pos hδ0]; linarith
  · set U := (|y - c| + 2 * b) / δ with hU
    have hUδ : δ * U = |y - c| + 2 * b := by rw [hU]; field_simp
    have hU0 : 0 ≤ U := by rw [hU]; exact div_nonneg (by linarith [abs_nonneg (y - c)]) hδ0.le
    obtain ⟨h1, h2⟩ := abs_lt.1 (hsb U)
    obtain ⟨h3, h4⟩ := abs_lt.1 (hsb (-U))
    obtain ⟨h5, h6⟩ := abs_le.1 (le_refl |y - c|)
    obtain ⟨u, -, hu⟩ := intermediate_value_Icc (a := c - U) (b := c + U)
      (f := fun u => c + (s (u - c) + δ * (u - c - s (u - c)))) (by linarith)
      (continuous_iff_continuousAt.2 fun u => (hd u).continuousAt).continuousOn
      (show y ∈ Icc _ _ by
        simp only [sub_sub_cancel_left, add_sub_cancel_left]
        exact ⟨by nlinarith, by nlinarith⟩)
    exact ⟨u, hu⟩

/-- An increasing function that fixes two points keeps points outside them outside. -/
theorem le_abs_sub_of_fixed {h : ℝ → ℝ} (hm : StrictMono h) {i r u : ℝ}
    (h₁ : h (i - r) = i - r) (h₂ : h (i + r) = i + r) (hu : r ≤ |u - i|) : r ≤ |h u - i| := by
  rcases le_abs.1 hu with h' | h'
  · exact le_trans (by linarith [hm.monotone (show i + r ≤ u by linarith)]) (le_abs_self _)
  · exact le_trans (by linarith [hm.monotone (show u ≤ i - r by linarith)]) (neg_le_abs _)

end FieldTheoryResults.Orbifold

end
