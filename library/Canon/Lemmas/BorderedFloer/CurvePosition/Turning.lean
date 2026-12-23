/-
The turning of immersed curves with embedded lifts to the hyperbolic plane.
-/
import Canon.Lemmas.BorderedFloer.CurvePosition.Developing
import Canon.Lemmas.BorderedFloer.CurveFloer.LuneAngle
import Canon.Lemmas.BorderedFloer.RegularHomotopy.Whitney

/-!
# The turning of curves with embedded lifts

The action of the free group on the Klein model carries chords to chords.  Hence the direction of
the chord from a point `x` to its image under `W`, seen in the plane through the projection,
changes by the same angle from every `x` to its image.  The chords of a curve without double
points that `W` shifts by one period interpolate between its velocity and this direction, so the
velocity of its projection turns by that angle over a period.  Two immersed closed curves with
such lifts for one `W` have one turning and, if freely homotopic, are regularly homotopic.

## Main results

* `BorderedFloer.CurvePosition.exists_turning_eq`: the turning is determined by `W`.
* `BorderedFloer.CurvePosition.hasTurning_eq_of_injective_lift`: two curves have one turning.
* `BorderedFloer.CurvePosition.isRegularlyHomotopic_of_injective_lift`: the regular homotopy.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace BorderedFloer.CurvePosition

open PuncturedTorus RegularHomotopy CurveFloer

/-- The disc is convex. -/
theorem convex_disc : Convex ℝ disc := by
  intro x hx y hy a b ha hb hab
  have hx' : x.1 ^ 2 + x.2 ^ 2 < 2 := hx
  have hy' : y.1 ^ 2 + y.2 ^ 2 < 2 := hy
  have hb' : b = 1 - a := by linarith
  subst hb'
  show (a • x.1 + (1 - a) • y.1) ^ 2 + (a • x.2 + (1 - a) • y.2) ^ 2 < 2
  simp only [smul_eq_mul]
  have key : (a * x.1 + (1 - a) * y.1) ^ 2 + (a * x.2 + (1 - a) * y.2) ^ 2 +
      a * (1 - a) * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) =
      a * (x.1 ^ 2 + x.2 ^ 2) + (1 - a) * (y.1 ^ 2 + y.2 ^ 2) := by ring
  have : 0 ≤ a * (1 - a) * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) := by positivity
  rcases ha.eq_or_lt with rfl | ha
  · linarith
  · nlinarith [mul_lt_mul_of_pos_left hx' ha, mul_le_mul_of_nonneg_left hy'.le hb]

/-- The derivative of the action carries a chord to a positive multiple of the image chord. -/
theorem exists_pos_fderiv_act_sub (g : FreeGroup (Fin 2)) {x y : ℝ × ℝ} (hx : x ∈ disc)
    (hy : y ∈ disc) :
    ∃ r : ℝ, 0 < r ∧ fderiv ℝ (act g) x (y - x) = r • (act g y - act g x) := by
  set A := boost g ((1, x) : Space) with hAdef
  set B := boost g ((1, y) : Space) with hBdef
  have hA : 0 < A.1 := (timelike_boost g (mem_disc_iff.1 hx)).1
  have hB : 0 < B.1 := (timelike_boost g (mem_disc_iff.1 hy)).1
  refine ⟨B.1 / A.1, div_pos hB hA, ?_⟩
  obtain ⟨-, L, hL, -⟩ := exists_hasFDerivAt_act g hx
  rw [hL.fderiv]
  have h1 : HasDerivAt (fun t : ℝ => act g (x + t • (y - x))) (L (y - x)) 0 := by
    have hl : HasDerivAt (fun t : ℝ => x + t • (y - x)) (y - x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
    exact hL.comp_hasDerivAt_of_eq 0 hl (by simp)
  have e : (fun t : ℝ => act g (x + t • (y - x))) =
      fun t => (A.1 + t * (B.1 - A.1))⁻¹ • (A.2 + t • (B.2 - A.2)) := funext fun t => by
    have : ((1, x + t • (y - x)) : Space) = (1, x) + t • (((1, y) : Space) - (1, x)) := by
      simp
    rw [act, pr, this, map_add, map_smul, map_sub, ← hAdef, ← hBdef]
    simp
  have h2 := (((((hasDerivAt_id (0 : ℝ)).mul_const (B.1 - A.1)).const_add A.1).inv
    (by simpa using hA.ne')).smul
    (((hasDerivAt_id (0 : ℝ)).smul_const (B.2 - A.2)).const_add A.2))
  rw [e] at h1
  rw [h1.unique h2]
  show _ = (B.1 / A.1) • (B.1⁻¹ • B.2 - A.1⁻¹ • A.2)
  simp only [id, zero_mul, add_zero, zero_smul, one_mul, one_smul, Pi.inv_apply]
  match_scalars <;> field_simp
  ring

/-- The projection is smooth on the disc. -/
theorem contDiffOn_proj : ContDiffOn ℝ ∞ proj disc :=
  fun _ hx => (exists_hasFDerivAt_proj hx).1.contDiffWithinAt

/-- The derivative of the projection is injective. -/
theorem fderiv_proj_ne_zero {x : ℝ × ℝ} (hx : x ∈ disc) {v : ℝ × ℝ} (hv : v ≠ 0) :
    fderiv ℝ proj x v ≠ 0 := by
  obtain ⟨-, L, hL, hpos⟩ := exists_hasFDerivAt_proj hx
  obtain ⟨E, hE⟩ := exists_equiv_of_cross_pos hpos.ne'
  rw [hL.fderiv, ← hE]
  exact fun h => hv (E.map_eq_zero_iff.1 h)

/-- The derivative of the projection is equivariant. -/
theorem fderiv_proj_act (g : FreeGroup (Fin 2)) {x : ℝ × ℝ} (hx : x ∈ disc) (v : ℝ × ℝ) :
    fderiv ℝ proj (act g x) (fderiv ℝ (act g) x v) = fderiv ℝ proj x v := by
  obtain ⟨-, A, hA, -⟩ := exists_hasFDerivAt_act g hx
  obtain ⟨-, P, hP, -⟩ := exists_hasFDerivAt_proj (act_mem_disc g hx)
  obtain ⟨-, Q, hQ, -⟩ := exists_hasFDerivAt_proj hx
  have e : proj ∘ act g =ᶠ[𝓝 x] fun z => proj z + latticePoint (ab g) := by
    filter_upwards [isOpen_disc.mem_nhds hx] with z hz using proj_act g hz
  rw [hA.fderiv, hP.fderiv, hQ.fderiv, ← ContinuousLinearMap.comp_apply,
    (hP.comp x hA).unique ((hQ.add_const _).congr_of_eventuallyEq e)]

/-- A lift of a smooth curve is smooth, and the derivative of the projection carries its velocity
to that of the curve. -/
theorem contDiff_lift {γ L : ℝ → ℝ × ℝ} {c : ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) (hc : Continuous L)
    (hd : ∀ t, L t ∈ disc) (h : ∀ t, proj (L t) = γ t + c) :
    ContDiff ℝ ∞ L ∧ ∀ t, fderiv ℝ proj (L t) (deriv L t) = deriv γ t := by
  have hs : ContDiff ℝ ∞ L := by
    refine contDiff_iff_contDiffAt.2 fun t => ?_
    obtain ⟨hp, D, hD, hpos⟩ := exists_hasFDerivAt_proj (hd t)
    obtain ⟨E, hE⟩ := exists_equiv_of_cross_pos hpos.ne'
    have hD' : HasFDerivAt proj (E : ℝ × ℝ →L[ℝ] ℝ × ℝ) (L t) := hE ▸ hD
    set P := hp.toOpenPartialHomeomorph proj hD' (by simp)
    have hsrc : L t ∈ P.source := hp.mem_toOpenPartialHomeomorph_source hD' (by simp)
    have hsymm : P.symm (proj (L t)) = L t := P.left_inv hsrc
    have hcd : ContDiffAt ℝ ∞ P.symm (proj (L t)) :=
      P.contDiffAt_symm (P.map_source hsrc) (by rw [hsymm]; exact hD') (by rw [hsymm]; exact hp)
    rw [h t] at hcd
    refine (hcd.comp t (hγ.contDiffAt.add contDiffAt_const)).congr_of_eventuallyEq ?_
    filter_upwards [hc.continuousAt.preimage_mem_nhds (P.open_source.mem_nhds hsrc)] with b hb
    rw [Function.comp_apply, ← h b]
    exact (P.left_inv hb).symm
  refine ⟨hs, fun t => ?_⟩
  obtain ⟨-, D, hD, -⟩ := exists_hasFDerivAt_proj (hd t)
  have h1 := hD.comp_hasDerivAt t ((hs.differentiable (by simp) t).hasDerivAt)
  rw [show proj ∘ L = fun s => γ s + c from funext h] at h1
  rw [hD.fderiv, ← h1.deriv, deriv_add_const]

/-- An angle in the sense of polar coordinates is one in the sense of rotations. -/
theorem exists_rotate_of_isAngle {θ : ℝ} {v : ℝ × ℝ} (h : IsAngle θ v) :
    ∃ a : ℝ, 0 < a ∧ v = rotate θ (a, 0) := by
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨a, ha, by simp [rotate]⟩

/-- Two continuous angles of one field along a real parameter differ by a constant. -/
theorem sub_eq_sub_of_isAngle {θ θ' : ℝ → ℝ} {v : ℝ → ℝ × ℝ} (hθ : Continuous θ)
    (hθ' : Continuous θ') (h : ∀ t, IsAngle (θ t) (v t)) (h' : ∀ t, IsAngle (θ' t) (v t))
    (s t : ℝ) : θ s - θ' s = θ t - θ' t :=
  angle_sub_eq hθ hθ' (fun u => by
    obtain ⟨a, ha, e⟩ := exists_rotate_of_isAngle (h u)
    obtain ⟨a', ha', e'⟩ := exists_rotate_of_isAngle (h' u)
    exact ⟨a, a', ha, ha', e.symm.trans e'⟩) s t

/-- The direction of the chord from a point to its image under `W`, seen in the plane. -/
def chordField (W : FreeGroup (Fin 2)) (x : ℝ × ℝ) : ℝ × ℝ :=
  fderiv ℝ proj x (act W x - x)

/-- The action carries the chord field to positive multiples of itself. -/
theorem exists_pos_chordField_act (W : FreeGroup (Fin 2)) {x : ℝ × ℝ} (hx : x ∈ disc) :
    ∃ r : ℝ, 0 < r ∧ chordField W (act W x) = r • chordField W x := by
  obtain ⟨r, hr, e⟩ := exists_pos_fderiv_act_sub W hx (act_mem_disc W hx)
  refine ⟨r⁻¹, inv_pos.2 hr, ?_⟩
  rw [chordField, chordField, eq_inv_smul_iff₀ hr.ne', ← map_smul, ← e, fderiv_proj_act W hx]

/-- The chord field of a nontrivial element has a continuous angle on the disc, which changes by
one amount from every point to its image. -/
theorem exists_angle_chordField {W : FreeGroup (Fin 2)} (hW : W ≠ 1) :
    ∃ θ : ℝ × ℝ → ℝ, ∃ κ : ℝ, ContinuousOn θ disc ∧
      (∀ x ∈ disc, IsAngle (θ x) (chordField W x)) ∧
      ∀ x ∈ disc, θ (act W x) - θ x = κ := by
  have hcont : ContinuousOn (act W) disc := fun x hx =>
    (exists_hasFDerivAt_act W hx).1.continuousAt.continuousWithinAt
  obtain ⟨θ, hθc, hθ⟩ := exists_angle convex_disc ⟨0, by simp [disc]⟩ (v := chordField W)
    (((contDiffOn_proj.continuousOn_fderiv_of_isOpen isOpen_disc (by simp))).clm_apply
      (hcont.sub continuousOn_id))
    (fun x hx => fderiv_proj_ne_zero hx fun e => hW (eq_one_of_act_eq hx (sub_eq_zero.1 e)))
  refine ⟨θ, θ (act W 0) - θ 0, hθc, hθ, fun x hx => ?_⟩
  have h0 : (0 : ℝ × ℝ) ∈ disc := by simp [disc]
  let q : ℝ → ℝ × ℝ := fun t => max 0 (min 1 t) • x
  have hq : ∀ t, q t ∈ disc := fun t => by
    have := convex_disc h0 hx (sub_nonneg.2 (max_le zero_le_one (min_le_left 1 t)))
      (le_max_left 0 (min 1 t)) (sub_add_cancel _ _)
    simpa [q] using this
  have hqc : Continuous q := by fun_prop
  have hq' : ∀ t, act W (q t) ∈ disc := fun t => act_mem_disc W (hq t)
  have := sub_eq_sub_of_isAngle (θ := fun t => θ (act W (q t))) (θ' := fun t => θ (q t))
    (v := fun t => chordField W (q t))
    (hθc.comp_continuous (hcont.comp_continuous hqc hq) hq') (hθc.comp_continuous hqc hq)
    (fun t => by
      obtain ⟨r, hr, e⟩ := exists_pos_chordField_act W (hq t)
      have := (hθ _ (hq' t)).smul (inv_pos.2 hr)
      rwa [e, smul_smul, inv_mul_cancel₀ hr.ne', one_smul] at this)
    (fun t => hθ _ (hq t)) 1 0
  simpa [q] using this

/-- The mean velocity of a curve over the interval that starts at the first number and has the
second as its length. -/
def meanVelocity (L : ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ∫ u in (0 : ℝ)..1, deriv L (p.1 + p.2 * u)

/-- The mean velocity is continuous. -/
theorem continuous_meanVelocity {L : ℝ → ℝ × ℝ} (hL : Continuous (deriv L)) :
    Continuous (meanVelocity L) := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
  fun_prop

/-- The mean velocity times the length is the chord. -/
theorem smul_meanVelocity {L : ℝ → ℝ × ℝ} (hL : ContDiff ℝ ∞ L) (s h : ℝ) :
    h • meanVelocity L (s, h) = L (s + h) - L s := by
  have hc : Continuous (deriv L) := (contDiff_infty_iff_deriv.1 hL).2.continuous
  rw [meanVelocity, intervalIntegral.smul_integral_comp_add_mul, mul_zero, add_zero, mul_one]
  exact intervalIntegral.integral_deriv_eq_sub
    (fun x _ => hL.differentiable (by simp) x) (hc.intervalIntegrable _ _)

/-- The mean velocity over an interval of length zero is the velocity. -/
theorem meanVelocity_zero (L : ℝ → ℝ × ℝ) (s : ℝ) : meanVelocity L (s, 0) = deriv L s := by
  simp [meanVelocity]

/-- The turning of an immersed closed curve with an injective lift that `W` shifts by one period
is determined by `W`. -/
theorem exists_turning_eq (W : FreeGroup (Fin 2)) :
    ∃ κ : ℝ, ∀ (γ L : ℝ → ℝ × ℝ) (c : ℤ × ℤ) (m : ℤ), IsImmersedCurve γ → HasTurning γ m →
      IsEquivariantCurve W L → (∀ t, proj (L t) = γ t + latticePoint c) → Function.Injective L →
        2 * Real.pi * m = κ := by
  rcases eq_or_ne W 1 with rfl | hW
  · refine ⟨0, fun γ L c m _ _ hL _ hinj => ?_⟩
    have := hL.2.2 0
    rw [act_one, zero_add] at this
    exact absurd (hinj this) one_ne_zero
  obtain ⟨θ, κ, hθc, hθ, hκ⟩ := exists_angle_chordField hW
  refine ⟨κ, fun γ L c m hγ hm hL hpr hinj => ?_⟩
  obtain ⟨hLc, hd, hshift⟩ := hL
  obtain ⟨⟨-, ⟨p, hp⟩, -⟩, hsm, hne⟩ := hγ
  obtain ⟨hLs, hvel⟩ := contDiff_lift hsm hLc hd hpr
  set F : ℝ × ℝ → ℝ × ℝ := fun q => fderiv ℝ proj (L q.1) (meanVelocity L q) with hFdef
  have hF : Continuous F :=
    ((contDiffOn_proj.continuousOn_fderiv_of_isOpen isOpen_disc (by simp)).comp_continuous
      (hLc.comp continuous_fst) fun q => hd q.1).clm_apply
      (continuous_meanVelocity (contDiff_infty_iff_deriv.1 hLs).2.continuous)
  have hF0 : ∀ s, F (s, 0) = deriv γ s := fun s => by
    simp only [hFdef, meanVelocity_zero, hvel]
  have hF1 : ∀ s, F (s, 1) = chordField W (L s) := fun s => by
    have := smul_meanVelocity hLs s 1
    rw [one_smul, hshift] at this
    simp only [hFdef, this, chordField]
  have hFne : ∀ q ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1, F q ≠ 0 := by
    rintro ⟨s, h⟩ -
    refine fderiv_proj_ne_zero (hd s) fun e => ?_
    have e' := smul_meanVelocity hLs s h
    rw [e, smul_zero, eq_comm, sub_eq_zero] at e'
    have h0 : h = 0 := by linarith [hinj e']
    subst h0
    rw [meanVelocity_zero] at e
    exact hne s (by rw [← hvel, e, map_zero])
  obtain ⟨α, hαc, hα⟩ := exists_angle
    ((convex_univ (𝕜 := ℝ) (E := ℝ)).prod (convex_Icc (0 : ℝ) 1))
    ⟨((0 : ℝ), (0 : ℝ)), mem_univ _, left_mem_Icc.2 zero_le_one⟩ hF.continuousOn hFne
  have hmem : ∀ s, ∀ h ∈ Icc (0 : ℝ) 1, (s, h) ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 :=
    fun s h hh => ⟨mem_univ s, hh⟩
  have hper : ∀ h ∈ Icc (0 : ℝ) 1, ∃ r : ℝ, 0 < r ∧ F (1, h) = r • F (0, h) := by
    intro h hh
    rcases hh.1.eq_or_lt with rfl | hpos
    · refine ⟨1, one_pos, ?_⟩
      rw [one_smul, hF0, hF0]
      simpa using deriv_add_one hp 0
    · have h1 : L 1 = act W (L 0) := by simpa using hshift 0
      have h2 : L (1 + h) = act W (L h) := by rw [add_comm]; exact hshift h
      obtain ⟨r, hr, e⟩ := exists_pos_fderiv_act_sub W (hd 0) (hd h)
      refine ⟨r⁻¹, inv_pos.2 hr, ?_⟩
      have m1 := smul_meanVelocity hLs 1 h
      have m0 := smul_meanVelocity hLs 0 h
      rw [zero_add] at m0
      rw [h2, h1] at m1
      rw [← m0, ← m1, map_smul, smul_comm r h] at e
      have e' := congrArg (fderiv ℝ proj (act W (L 0)))
        (smul_right_injective _ hpos.ne' e)
      rw [fderiv_proj_act W (hd 0), map_smul] at e'
      rw [eq_inv_smul_iff₀ hr.ne']
      simp only [hFdef, h1, ← e']
  have hpart : ∀ (s : ℝ), Continuous fun t => α (s, max 0 (min 1 t)) := fun s =>
    hαc.comp_continuous (by fun_prop) fun t =>
      hmem _ _ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have e01 : α (1, 1) - α (0, 1) = α (1, 0) - α (0, 0) := by
    have := sub_eq_sub_of_isAngle (hpart 1) (hpart 0) (v := fun t => F (0, max 0 (min 1 t)))
      (fun t => by
        have hh : max 0 (min 1 t) ∈ Icc (0 : ℝ) 1 :=
          ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
        obtain ⟨r, hr, e⟩ := hper _ hh
        have := (hα _ (hmem 1 _ hh)).smul (inv_pos.2 hr)
        rwa [e, smul_smul, inv_mul_cancel₀ hr.ne', one_smul] at this)
      (fun t => hα _ (hmem 0 _ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩)) 1 0
    simpa using this
  have e0 : α (1, 0) - α (0, 0) = 2 * Real.pi * m := by
    obtain ⟨φ, hφs, hφ, hφp⟩ := hm
    have hφ' : ∀ t, IsAngle (φ t) (F (t, 0)) := fun t => by
      obtain ⟨a, ha, e⟩ := hφ t
      exact ⟨a, ha, by rw [hF0, e]; simp [rotate]⟩
    have := sub_eq_sub_of_isAngle (θ := fun t => α (t, 0)) (v := fun t => F (t, 0))
      (hαc.comp_continuous (by fun_prop) fun t => hmem t 0 (left_mem_Icc.2 zero_le_one))
      hφs.continuous (fun t => hα _ (hmem t 0 (left_mem_Icc.2 zero_le_one))) hφ' 1 0
    have hφ1 : φ 1 = φ 0 + 2 * Real.pi * m := by simpa using hφp 0
    linarith
  have e1 : α (1, 1) - α (0, 1) = κ := by
    have := sub_eq_sub_of_isAngle (θ := fun t => α (t, 1)) (θ' := fun t => θ (L t))
      (v := fun t => F (t, 1))
      (hαc.comp_continuous (by fun_prop) fun t => hmem t 1 (right_mem_Icc.2 zero_le_one))
      (hθc.comp_continuous hLc hd) (fun t => hα _ (hmem t 1 (right_mem_Icc.2 zero_le_one)))
      (fun t => hF1 t ▸ hθ _ (hd t)) 1 0
    have h1 : θ (L 1) - θ (L 0) = κ := by
      rw [show L 1 = act W (L 0) by simpa using hshift 0]
      exact hκ _ (hd 0)
    linarith
  linarith

/-- Two immersed closed curves with injective lifts shifted by the same element turn alike. -/
theorem hasTurning_eq_of_injective_lift {W : FreeGroup (Fin 2)} {γ γ' L L' : ℝ → ℝ × ℝ}
    {c c' : ℤ × ℤ} {m m' : ℤ} (hγ : IsImmersedCurve γ) (hγ' : IsImmersedCurve γ')
    (hL : IsEquivariantCurve W L) (h : ∀ t, proj (L t) = γ t + latticePoint c)
    (hinj : Function.Injective L) (hL' : IsEquivariantCurve W L')
    (h' : ∀ t, proj (L' t) = γ' t + latticePoint c') (hinj' : Function.Injective L')
    (hm : HasTurning γ m) (hm' : HasTurning γ' m') : m = m' := by
  obtain ⟨κ, hκ⟩ := exists_turning_eq W
  have e := (hκ γ L c m hγ hm hL h hinj).trans (hκ γ' L' c' m' hγ' hm' hL' h' hinj').symm
  exact_mod_cast mul_left_cancel₀ (by positivity) e

/-- Freely homotopic immersed closed curves with injective lifts shifted by the same element are
regularly homotopic. -/
theorem isRegularlyHomotopic_of_injective_lift {W : FreeGroup (Fin 2)}
    {γ γ' L L' : ℝ → ℝ × ℝ} {c c' : ℤ × ℤ} (hγ : IsImmersedCurve γ) (hγ' : IsImmersedCurve γ')
    (hhom : IsFreelyHomotopic γ γ') (hL : IsEquivariantCurve W L)
    (h : ∀ t, proj (L t) = γ t + latticePoint c) (hinj : Function.Injective L)
    (hL' : IsEquivariantCurve W L') (h' : ∀ t, proj (L' t) = γ' t + latticePoint c')
    (hinj' : Function.Injective L') : IsRegularlyHomotopic γ γ' :=
  isRegularlyHomotopic_of_forall_hasTurning_eq hγ hγ' hhom fun _ _ =>
    hasTurning_eq_of_injective_lift hγ hγ' hL h hinj hL' h' hinj'

end BorderedFloer.CurvePosition
