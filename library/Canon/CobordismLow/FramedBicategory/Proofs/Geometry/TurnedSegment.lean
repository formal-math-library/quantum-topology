import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ExactMatch
import Canon.Lemmas.CobordismLow.AngleHomotopy
import Canon.Lemmas.CobordismLow.CurveRotation
import Canon.Lemmas.CobordismLow.Winding

/-!
# Angles along curves and turnings on segments

A path of arrays of positive determinant has a continuous angle, and two of them differ by a
constant whole number of turns. A function of the parameter of a curve which factors through the
curve is continuous on it. A curve through the middle of a horizontal segment runs along the
segment at unit speed in one of the two senses.

## Main definitions

* `CobordismLow.turnStep`, `CobordismLow.turnAt`: the angle of whole turns made on a segment.

## Main results

* `CobordismLow.exists_angle_path`, `CobordismLow.angle_sub_eq`: angles along paths.
* `CobordismLow.exists_descend`: functions of the parameter as functions on the curve.
* `CobordismLow.exists_sense_segment`: a curve along a segment.
-/

open Set Filter Topology Function Real
open scoped ContDiff

noncomputable section

namespace CobordismLow

/-- The part of a turn made at the distance `s` from the start of a segment of length `1 / 2`:
none up to the start, all from the distance `1 / 8` on. -/
def turnStep (s : ℝ) : ℝ := smoothTransition (8 * s)

/-- The step is smooth. -/
theorem contDiff_turnStep : ContDiff ℝ ∞ turnStep :=
  smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)

/-- Up to the start of the segment no part of a turn is made. -/
theorem turnStep_of_le {s : ℝ} (h : s ≤ 0) : turnStep s = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

/-- From the distance `1 / 8` on the turn is complete. -/
theorem turnStep_of_ge {s : ℝ} (h : 1 / 8 ≤ s) : turnStep s = 1 :=
  smoothTransition.one_of_one_le (by linarith)

/-- The angle of `n` turns made on the segment of times from `a` to `a + 1 / 2` over `y`, and zero
elsewhere. It jumps by whole turns only. -/
def turnAt (a : ℝ) (y : Ambient) (n : ℤ) (x : ℝ × Ambient) : ℝ :=
  open scoped Classical in
  if x.2 = y ∧ x.1 ∈ Ioo a (a + 1 / 2) then n * (2 * π) * turnStep (x.1 - a) else 0

/-- Off the segment the angle is zero. -/
theorem turnAt_of_notMem {a : ℝ} {y : Ambient} {n : ℤ} {x : ℝ × Ambient}
    (h : ¬(x.2 = y ∧ x.1 ∈ Ioo a (a + 1 / 2))) : turnAt a y n x = 0 :=
  if_neg h

/-- An array with an angle has a nonzero first row. -/
theorem IsAngle.rowNorm_pos {A : Fin 2 → Fin 2 → ℝ} {φ : ℝ} (h : IsAngle A φ) :
    0 < rowNorm A := by
  obtain ⟨r, hr, h0, h1⟩ := h
  refine sqrt_pos.2 ?_
  rw [h0, h1, mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]
  positivity

/-- Two angles of one array differ by whole turns. -/
theorem IsAngle.isWholeTurn_sub {A : Fin 2 → Fin 2 → ℝ} {φ φ' : ℝ} (h : IsAngle A φ)
    (h' : IsAngle A φ') : IsWholeTurn (φ - φ') := by
  have e : Circle.exp φ = Circle.exp φ' :=
    ((isAngle_iff_exp_eq h.rowNorm_pos).1 h).trans ((isAngle_iff_exp_eq h.rowNorm_pos).1 h').symm
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.1
    (show Circle.exp (φ - φ') = 1 by rw [Circle.exp_sub, e, div_self'])
  exact ⟨n, hn⟩

/-- Adding whole turns to an angle gives an angle. -/
theorem IsAngle.add_wholeTurn {A : Fin 2 → Fin 2 → ℝ} {φ θ : ℝ} (h : IsAngle A φ)
    (hθ : IsWholeTurn θ) : IsAngle A (φ + θ) := by
  obtain ⟨r, hr, h0, h1⟩ := h
  obtain ⟨n, rfl⟩ := hθ
  exact ⟨r, hr, by rw [h0, cos_add_int_mul_two_pi], by rw [h1, sin_add_int_mul_two_pi]⟩

/-- A continuous real function which is a whole turn everywhere on a preconnected set is constant
there. -/
theorem eq_of_isWholeTurn {s : Set ℝ} (hs : IsPreconnected s) {f : ℝ → ℝ}
    (hf : ContinuousOn f s) (h : ∀ t ∈ s, IsWholeTurn (f t)) {t t' : ℝ} (ht : t ∈ s)
    (ht' : t' ∈ s) : f t = f t' := by
  refine (Set.countable_range fun n : ℤ ↦ (n : ℝ) * (2 * π)).isTotallyDisconnected (f '' s) ?_
    (hs.image f hf) (mem_image_of_mem f ht) (mem_image_of_mem f ht')
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨n, hn⟩ := h u hu
  exact ⟨n, hn.symm⟩

/-- Two continuous angles of one path of arrays differ by a constant. -/
theorem angle_sub_eq {s : Set ℝ} (hs : IsPreconnected s) {A : ℝ → Fin 2 → Fin 2 → ℝ}
    {φ φ' : ℝ → ℝ} (hφ : ContinuousOn φ s) (hφ' : ContinuousOn φ' s)
    (h : ∀ t ∈ s, IsAngle (A t) (φ t)) (h' : ∀ t ∈ s, IsAngle (A t) (φ' t)) {t t' : ℝ}
    (ht : t ∈ s) (ht' : t' ∈ s) : φ t - φ' t = φ t' - φ' t' :=
  eq_of_isWholeTurn hs (hφ.sub hφ') (fun u hu ↦ (h u hu).isWholeTurn_sub (h' u hu)) ht ht'

/-- A continuous path of arrays of positive determinant has a continuous angle. -/
theorem exists_angle_path {A : ℝ → Fin 2 → Fin 2 → ℝ} (hA : Continuous A)
    (hdet : ∀ t, 0 < det2 (A t)) : ∃ φ : ℝ → ℝ, Continuous φ ∧ ∀ t, IsAngle (A t) (φ t) := by
  set γ : ℝ → ℂ := fun t ↦ (A t 0 0 : ℂ) + (A t 0 1 : ℂ) * Complex.I
  have hc : Continuous γ := by
    have h : ∀ i j, Continuous fun t ↦ A t i j := fun i j ↦
      (continuous_apply j).comp ((continuous_apply i).comp hA)
    exact (Complex.continuous_ofReal.comp (h 0 0)).add
      ((Complex.continuous_ofReal.comp (h 0 1)).mul continuous_const)
  have hne : ∀ t, γ t ≠ 0 := fun t h ↦ by
    obtain ⟨h00, h01⟩ : A t 0 0 = 0 ∧ A t 0 1 = 0 := by
      simpa [γ] using Complex.ext_iff.1 h
    exact (hdet t).ne' (by simp [det2, h00, h01])
  obtain ⟨L, hL, hLγ⟩ := exists_continuous_lift hc hne
  refine ⟨fun t ↦ (L t).im, Complex.continuous_im.comp hL,
    fun t ↦ ⟨Real.exp (L t).re, Real.exp_pos _, ?_, ?_⟩⟩
  · rw [← Complex.exp_re, hLγ]
    simp [γ]
  · rw [← Complex.exp_im, hLγ]
    simp [γ]

open Canon (BordismPoints MooreBordism timeSpaceEquiv)

variable {ε : Type*} [InvolutiveNeg ε] {X Y : BordismPoints ε} {M : MooreBordism X Y}
  {γ : ℝ → ℝ × Ambient}

/-- A continuous function of the parameter which factors through a curve is continuous on the
curve. -/
theorem exists_descend (hγ : M.IsCurve γ) {Φ : ℝ → ℝ} (hΦ : Continuous Φ)
    (h : ∀ s t, γ s = γ t → Φ s = Φ t) :
    ∃ ψ : ℝ × Ambient → ℝ, ContinuousOn ψ (range γ) ∧ ∀ t, ψ (γ t) = Φ t := by
  have hval : ∀ t, Φ (invFun γ (γ t)) = Φ t := fun t ↦ h _ _ (invFun_eq ⟨t, rfl⟩)
  refine ⟨fun x ↦ Φ (invFun γ x), ?_, hval⟩
  rintro _ ⟨t, rfl⟩
  obtain ⟨U, τ, hU, htU, hτ, hτt, hinv⟩ := Canon.IsUnitCurve.exists_local_inverse
    (M.toSubmanifold.isSubmanifold.image_equiv timeSpaceEquiv) hγ t one_pos
  have hcont : ContinuousAt (fun q ↦ Φ (τ (timeSpaceEquiv q))) (γ t) :=
    hΦ.continuousAt.comp ((hτ.continuousOn.continuousAt (hU.mem_nhds htU)).comp
      (f := fun q ↦ timeSpaceEquiv q) timeSpaceEquiv.continuous.continuousAt)
  refine hcont.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds ((hU.preimage timeSpaceEquiv.continuous).mem_nhds htU)] with q hq hqU
    obtain ⟨u, rfl⟩ := hq
    have e : γ (τ (timeSpaceEquiv (γ u))) = γ u :=
      timeSpaceEquiv.injective (hinv _ ⟨mem_image_of_mem _ (hγ.mem u), hqU⟩).2
    rw [hval]
    exact (h _ _ e).symm
  · rw [hval]
    exact congrArg Φ hτt.symm

/-- A curve through the middle of a horizontal segment runs along it. -/
theorem exists_sense_segment (hγ : M.IsCurve γ) {a : ℝ} {y : Ambient}
    (hseg : ∀ s ∈ Ioo a (a + 1 / 2), (s, y) ∈ M.toSubmanifold.carrier)
    (h0 : γ 0 = (a + 1 / 4, y)) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ t : ℝ, |t| < 1 / 4 → γ t = (a + 1 / 4 + σ * t, y) := by
  set S := timeSpaceEquiv '' M.toSubmanifold.carrier
  have hS : Canon.IsSubmanifold 1 S := M.toSubmanifold.isSubmanifold.image_equiv _
  set ρ : ℝ → ℝ → WithLp 2 (ℝ × Ambient) := fun σ t ↦ timeSpaceEquiv (a + 1 / 4 + σ * t, y)
  have hρd : ∀ σ t, HasDerivAt (ρ σ) (timeSpaceEquiv (σ, 0)) t := fun σ t ↦
    timeSpaceEquiv.hasFDerivAt.comp_hasDerivAt t
      ((show HasDerivAt (fun u : ℝ ↦ a + 1 / 4 + σ * u) σ t by
        simpa using ((hasDerivAt_id t).const_mul σ).const_add (a + 1 / 4)).prodMk
          (hasDerivAt_const t y))
  have hρ : ∀ σ : ℝ, |σ| = 1 → Canon.IsUnitCurve S (ρ σ) (Ioo (-(1 / 4)) (1 / 4)) := by
    intro σ hσ
    refine ⟨(timeSpaceEquiv.contDiff.comp (by fun_prop)).contDiffOn, fun t ht ↦
      mem_image_of_mem _ (hseg _ ?_), fun t _ ↦ by
        rw [(hρd σ t).deriv, Canon.norm_timeSpaceEquiv_horizontal, hσ]⟩
    rcases (abs_eq zero_le_one).1 hσ with rfl | rfl <;>
      constructor <;> linarith [ht.1, ht.2]
  obtain ⟨c, hc, -⟩ := hS.exists_unitSpeedChart (p := timeSpaceEquiv (γ 0))
    (mem_image_of_mem _ (hγ.mem 0))
  have he0 : ρ 1 0 = timeSpaceEquiv (γ 0) := by simp [ρ, h0]
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (((timeSpaceEquiv.continuous.comp hγ.contDiff.continuous).continuousAt.eventually
        (c.isOpen_source.mem_nhds hc)).and
      ((((hρd 1 0).continuousAt).eventually (c.isOpen_source.mem_nhds (he0 ▸ hc))).and
        (Ioo_mem_nhds (show -(1 / 4 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 / 4 by norm_num))))
  obtain ⟨s, hs, hds, -⟩ := Canon.IsUnitCurve.exists_coord_eq
    (Canon.IsUnitCurve.mono hγ (subset_univ (Metric.ball 0 η))) c Metric.isOpen_ball
    (convex_ball 0 η).isPreconnected (Metric.mem_ball_self hη) fun x hx ↦ (hball x hx).1
  obtain ⟨s', hs', hds', -⟩ := Canon.IsUnitCurve.exists_coord_eq
    ((hρ 1 abs_one).mono fun x hx ↦ (hball x hx).2.2) c Metric.isOpen_ball
    (convex_ball 0 η).isPreconnected (Metric.mem_ball_self hη) fun x hx ↦ (hball x hx).2.1
  rw [he0] at hds'
  obtain ⟨σ, hσ, hσr⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ (σ : ℝ) = s * s' := by
    rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl
    exacts [⟨1, Or.inl rfl, by norm_num⟩, ⟨-1, Or.inr rfl, by norm_num⟩,
      ⟨-1, Or.inr rfl, by norm_num⟩, ⟨1, Or.inl rfl, by norm_num⟩]
  have habs : |(σ : ℝ)| = 1 := by rcases hσ with rfl | rfl <;> simp
  refine ⟨σ, hσ, fun t ht ↦ timeSpaceEquiv.injective ?_⟩
  refine (Canon.IsUnitCurve.eqOn hS (Canon.IsUnitCurve.mono hγ (subset_univ _)) (hρ σ habs)
    isOpen_Ioo isPreconnected_Ioo (t := 0) (by norm_num) (by simp [ρ, h0]) ?_) (abs_lt.1 ht)
  rw [hds, (hρd σ 0).deriv, hσr]
  have h1 : timeSpaceEquiv ((1 : ℝ), (0 : Ambient)) =
      s' • deriv c.curve (c.coord ((timeSpaceEquiv ∘ γ) 0)) := by
    rw [← (hρd 1 0).deriv]
    exact hds'
  have hss : s' * s' = 1 := by rcases hs' with rfl | rfl <;> norm_num
  rw [show ((s * s', 0) : ℝ × Ambient) = (s * s') • ((1 : ℝ), (0 : Ambient)) by simp, map_smul,
    h1, smul_smul, mul_assoc, hss, mul_one]

end CobordismLow
