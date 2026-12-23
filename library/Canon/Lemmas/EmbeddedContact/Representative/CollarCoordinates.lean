/-
Coordinates of a surface near a boundary circle.
-/
import Canon.Lemmas.Analysis.Artanh
import Canon.Lemmas.EmbeddedContact.Ends.HasDecay
import Canon.Lemmas.EmbeddedContact.Ends.TubeLift
import Canon.Lemmas.Manifold.LocalDiffeomorphChart

/-!
# Coordinates near a boundary circle

Near a boundary circle a surface has coordinates `(r, t)`, where `r` is the distance to the boundary
and `t` runs round the circle.  Two functions of them, of which the first is zero at the boundary
and grows inwards and the second runs round the circle, are coordinates near the boundary as well.
The inverse hyperbolic tangent makes a half-plane of these coordinates.

## Main results

* `EmbeddedContact.exists_collar_coordinates`: a periodic map of a strip that is a diffeomorphism on
  the axis is one near the axis.
* `EmbeddedContact.exists_collar_chart`: the coordinates in a half-plane.
-/

open Filter Function Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace EmbeddedContact

variable {Φ : ℝ × ℝ → ℝ × ℝ} {a b₀ δ : ℝ}

/-- **Coordinates near a boundary circle.**  A smooth map of a strip about the axis `r = 0` that
commutes with the translations, is a diffeomorphism on the axis and takes it to itself gives
coordinates near the axis. -/
theorem exists_collar_coordinates (ha : 0 < a) (hδ : 0 < δ)
    (hΦ : ∀ q : ℝ × ℝ, |q.1| < δ → ContDiffAt ℝ ∞ Φ q)
    (hp : ∀ r t, |r| < δ → Φ (r, t + 1) = Φ (r, t) + (0, a)) (h0 : ∀ t, Φ (0, t) = (0, b₀ + a * t))
    (hr : ∀ t, 0 < (fderiv ℝ Φ (0, t) (1, 0)).1) :
    ∃ r₁ > 0, r₁ ≤ δ ∧ InjOn Φ {q | |q.1| < r₁} ∧
      (∀ q : ℝ × ℝ, |q.1| < r₁ → 0 < (fderiv ℝ Φ q).det) ∧
      (∀ t, StrictMonoOn (fun r => (Φ (r, t)).1) (Ioo (-r₁) r₁)) ∧
      ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ θ, ∃ q : ℝ × ℝ, q.1 ∈ Ioo 0 r₁ ∧ Φ q = (x, θ) := by
  have hU : IsOpen {q : ℝ × ℝ | |q.1| < δ} := isOpen_lt continuous_fst.abs continuous_const
  have h0δ (t : ℝ) : |((0 : ℝ), t).1| < δ := by simpa
  -- the derivative is periodic
  have hper (q : ℝ × ℝ) (hq : |q.1| < δ) : fderiv ℝ Φ (q.1, q.2 + 1) = fderiv ℝ Φ q := by
    have h1 : (fun x : ℝ × ℝ => Φ (x + (0, 1))) =ᶠ[𝓝 q] fun x => Φ x + (0, a) := by
      filter_upwards [hU.mem_nhds hq] with x hx
      rw [← hp _ _ hx]
      exact congrArg Φ (Prod.ext (add_zero _) rfl)
    have h2 := h1.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp_add_right, fderiv_add_const] at h2
    rw [← h2]
    exact congrArg (fderiv ℝ Φ) (Prod.ext (add_zero _).symm rfl)
  have hd (t : ℝ) : ContinuousAt (fderiv ℝ Φ) (0, t) :=
    ((hΦ _ (h0δ t)).fderiv_right (m := ∞) (by simp)).continuousAt
  have hL (t : ℝ) : fderiv ℝ Φ (0, t) (0, 1) = (0, a) := by
    have h1 : HasDerivAt (fun s : ℝ => Φ (0, s)) (fderiv ℝ Φ (0, t) (0, 1)) t :=
      ((hΦ _ (h0δ t)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id t))
    have h2 : HasDerivAt (fun s : ℝ => Φ (0, s)) (0, a) t := by
      rw [show (fun s : ℝ => Φ (0, s)) = fun s => (0, b₀ + a * s) from funext h0]
      simpa using (hasDerivAt_const t (0 : ℝ)).prodMk (((hasDerivAt_id t).const_mul a).const_add b₀)
    exact h1.unique h2
  have hdet (t : ℝ) : 0 < (fderiv ℝ Φ (0, t)).det := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
      Matrix.det_fin_two]
    simpa [LinearMap.toMatrix_apply, hL] using mul_pos (hr t) ha
  -- charts near the points of the axis
  have hchart (t : ℝ) : ∃ e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      ⇑e = Φ ∧ (0, t) ∈ e.source := by
    let L := (fderiv ℝ Φ (0, t)).toContinuousLinearEquivOfDetNeZero (hdet t).ne'
    have h1 : HasFDerivAt Φ (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (0, t) := by
      rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
      exact ((hΦ _ (h0δ t)).differentiableAt (by simp)).hasFDerivAt
    exact ⟨(hΦ _ (h0δ t)).toOpenPartialHomeomorph Φ h1 (by simp),
      (hΦ _ (h0δ t)).toOpenPartialHomeomorph_coe h1 (by simp),
      (hΦ _ (h0δ t)).mem_toOpenPartialHomeomorph_source h1 (by simp)⟩
  have hshift {u : ℝ × ℝ} (hu : |u.1| < δ) (t : ℝ) :
      Φ ((0, t + 1) + u) = Φ ((0, t) + u) + (0, a) := by
    have h1 := hp u.1 (t + u.2) hu
    have h2 : ((0, t + 1) + u : ℝ × ℝ) = (u.1, t + u.2 + 1) :=
      Prod.ext (zero_add _) (add_right_comm _ _ _)
    have h3 : ((0, t) + u : ℝ × ℝ) = (u.1, t + u.2) := Prod.ext (zero_add _) rfl
    rw [h2, h1, h3]
  have hcont {A : Type} [TopologicalSpace A] [Zero A] {f : A → ℝ × ℝ} (hf : Continuous f)
      (hf0 : f 0 = 0) (t : ℝ) :
      Tendsto (fun x : A × ℝ => ((0 : ℝ), x.2) + f x.1) (𝓝 (0, t)) (𝓝 (0, t)) := by
    have h1 : Continuous fun x : A × ℝ => ((0 : ℝ), x.2) + f x.1 := by fun_prop
    simpa [hf0] using h1.tendsto (0, t)
  -- small balls about the points of the axis are mapped injectively
  obtain ⟨ε, hε, hinj⟩ := Metric.eventually_nhds_iff_ball.1 (Ends.eventually_forall_of_periodic
    (a₀ := (0 : (ℝ × ℝ) × ℝ × ℝ)) (P := fun t u => |u.1.1| < δ → |u.2.1| < δ →
      Φ ((0, t) + u.1) = Φ ((0, t) + u.2) → u.1 = u.2) (fun t => by
        obtain ⟨e, he, hte⟩ := hchart t
        have h1 := e.open_source.mem_nhds hte
        filter_upwards [hcont continuous_fst rfl t h1, hcont continuous_snd rfl t h1]
          with x hx hx' _ _ h2
        exact add_left_cancel (e.injOn hx hx' (he ▸ h2))) fun u t => by
      refine propext (forall_congr' fun h1 => forall_congr' fun h2 => ?_)
      rw [hshift h1, hshift h2, add_left_inj])
  -- bounds near the axis
  obtain ⟨ρ, hρ, hbd⟩ := Metric.eventually_nhds_iff_ball.1 (Ends.eventually_forall_of_periodic
    (a₀ := (0 : ℝ)) (P := fun t r => |r| < δ → 0 < (fderiv ℝ Φ (r, t)).det ∧
      0 < (fderiv ℝ Φ (r, t) (1, 0)).1 ∧ |(Φ (r, t)).2 - (b₀ + a * t)| < a * ε / 2) (fun t => by
        have h1 := (ContinuousLinearMap.continuous_det.continuousAt.comp (hd t)).eventually_const_lt
          (hdet t)
        have h2 := ((hd t).clm_apply
          (continuousAt_const (y := ((1 : ℝ), (0 : ℝ))))).fst.eventually_const_lt (hr t)
        have h3 : ContinuousAt (fun q : ℝ × ℝ => |(Φ q).2 - (b₀ + a * q.2)|) (0, t) :=
          ((hΦ _ (h0δ t)).continuousAt.snd.sub (by fun_prop)).abs
        have h4 := h3.eventually_lt continuousAt_const
          (show |(Φ (0, t)).2 - (b₀ + a * t)| < a * ε / 2 by rw [h0]; simp; positivity)
        filter_upwards [h1, h2, h4] with q h1 h2 h4 _ using ⟨h1, h2, h4⟩) fun r t => by
      refine propext (forall_congr' fun h1 => ?_)
      have h2 : (Φ (r, t) + (0, a)).2 - (b₀ + a * (t + 1)) = (Φ (r, t)).2 - (b₀ + a * t) := by
        rw [Prod.snd_add]
        ring
      rw [hper (r, t) h1, hp _ _ h1, h2])
  let r₁ := min (min ε ρ) δ
  have hr₁ : 0 < r₁ := by positivity
  have h1 {r : ℝ} (h : |r| < r₁) : |r| < ε ∧ |r| < δ ∧ ∀ t, 0 < (fderiv ℝ Φ (r, t)).det ∧
      0 < (fderiv ℝ Φ (r, t) (1, 0)).1 ∧ |(Φ (r, t)).2 - (b₀ + a * t)| < a * ε / 2 := by
    obtain ⟨⟨h2, h3⟩, h4⟩ := (lt_min_iff.1 h).imp_left lt_min_iff.1
    exact ⟨h2, h4, fun t => hbd r (mem_ball_zero_iff.2 h3) t h4⟩
  have hmono (t : ℝ) : StrictMonoOn (fun r => (Φ (r, t)).1) (Ioo (-r₁) r₁) := by
    have h2 (r : ℝ) (hr : r ∈ Ioo (-r₁) r₁) :
        HasDerivAt (fun r => (Φ (r, t)).1) (fderiv ℝ Φ (r, t) (1, 0)).1 r := by
      have h3 : HasDerivAt (fun r => Φ (r, t)) (fderiv ℝ Φ (r, t) (1, 0)) r :=
        HasFDerivAt.comp_hasDerivAt r
          ((hΦ (r, t) (h1 (abs_lt.2 hr)).2.1).differentiableAt (by simp)).hasFDerivAt
          ((hasDerivAt_id r).prodMk (hasDerivAt_const r t))
      exact (hasFDerivAt_fst (𝕜 := ℝ) (p := Φ (r, t))).comp_hasDerivAt r h3
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun r hr => (h2 r hr).continuousAt.continuousWithinAt) fun r hr => ?_
    rw [interior_Ioo] at hr
    rw [(h2 r hr).deriv]
    exact ((h1 (abs_lt.2 hr)).2.2 t).2.1
  -- the points near the axis
  have hsurj := Ends.eventually_forall_of_periodic (a₀ := (0 : ℝ × ℝ)) (P := fun t y =>
    ∃ u : ℝ × ℝ, ‖u‖ < r₁ ∧ Φ ((0, t) + u) = (0, b₀ + a * t) + y) (fun t => by
      obtain ⟨e, he, hte⟩ := hchart t
      have h2 : Φ '' Metric.ball (0, t) (r₁ / 2) ∈ 𝓝 (Φ (0, t)) := by
        rw [← he]
        exact e.image_mem_nhds hte (Metric.ball_mem_nhds _ (half_pos hr₁))
      have h3 : Tendsto (fun x : (ℝ × ℝ) × ℝ => (0, b₀ + a * x.2) + x.1) (𝓝 (0, t))
          (𝓝 (Φ (0, t))) := by
        have h4 : Continuous fun x : (ℝ × ℝ) × ℝ => ((0 : ℝ), b₀ + a * x.2) + x.1 := by fun_prop
        simpa [h0] using h4.tendsto (0, t)
      have h4 : Tendsto (fun x : (ℝ × ℝ) × ℝ => x.2) (𝓝 (0, t)) (𝓝 t) :=
        continuous_snd.tendsto (0, t)
      filter_upwards [h3 h2, h4 (Metric.ball_mem_nhds t (half_pos hr₁))] with x ⟨q, hq, hqx⟩ hx
      refine ⟨q - (0, x.2), ?_, by rwa [add_sub_cancel]⟩
      have h5 := dist_triangle q (0, t) (0, x.2)
      rw [← dist_eq_norm]
      have h6 : dist ((0 : ℝ), t) (0, x.2) < r₁ / 2 := by
        simpa [Prod.dist_eq, dist_comm] using hx
      linarith [Metric.mem_ball.1 hq]) fun y t => by
    refine propext (exists_congr fun u => and_congr_right fun hu => ?_)
    have h2 : (0, b₀ + a * (t + 1)) + y = (0, b₀ + a * t) + y + ((0 : ℝ), a) := by
      rw [add_right_comm]
      exact congrArg (· + y) (Prod.ext (by simp) (by simp; ring))
    rw [hshift (h1 ((norm_fst_le u).trans_lt hu)).2.1, h2, add_left_inj]
  refine ⟨r₁, hr₁, min_le_right _ _, fun q hq q' hq' h2 => ?_, fun q hq => ((h1 hq).2.2 _).1,
    hmono, ?_⟩
  · obtain ⟨h3, h3', h3''⟩ := h1 hq
    obtain ⟨h4, h4', h4''⟩ := h1 hq'
    have h5 : |a * (q'.2 - q.2)| < a * ε := by
      have h6 := abs_sub_abs_le_abs_sub ((Φ q).2 - (b₀ + a * q.2)) ((Φ q').2 - (b₀ + a * q'.2))
      have h7 : a * (q'.2 - q.2) =
          ((Φ q).2 - (b₀ + a * q.2)) - ((Φ q').2 - (b₀ + a * q'.2)) := by
        rw [h2]
        ring
      rw [h7]
      refine (abs_sub _ _).trans_lt ?_
      linarith [(h3'' q.2).2.2, (h4'' q'.2).2.2]
    rw [abs_mul, abs_of_pos ha, mul_lt_mul_iff_right₀ ha] at h5
    have h6 := hinj ((q.1, 0), (q'.1, q'.2 - q.2)) (by
      simp [Prod.norm_def, h3, h4, h5]) q.2 h3' h4' (by
        simpa using h2)
    have h7 := congrArg Prod.fst h6
    have h8 := congrArg Prod.snd h6
    exact Prod.ext h7 (sub_eq_zero.1 h8.symm).symm
  · have h2 : Continuous fun x : ℝ => (x, (0 : ℝ)) := by fun_prop
    filter_upwards [nhdsWithin_le_nhds ((h2.tendsto' 0 0 rfl).eventually hsurj),
      self_mem_nhdsWithin] with x hx hx0 θ
    obtain ⟨u, hu, h2⟩ := hx ((θ - b₀) / a)
    have h3 : Φ ((0, (θ - b₀) / a) + u) = (x, θ) := by
      rw [h2]
      refine Prod.ext (zero_add _) ?_
      simp [mul_div_cancel₀ _ ha.ne']
    have hu1 := abs_lt.1 ((norm_fst_le u).trans_lt hu)
    refine ⟨_, ⟨?_, ?_⟩, h3⟩
    · by_contra! h4
      have h5 := (hmono ((θ - b₀) / a + u.2)).monotoneOn (a := u.1) (b := 0) hu1
        ⟨neg_lt_zero.2 hr₁, hr₁⟩ (by simpa using h4)
      have h6 : Φ (u.1, (θ - b₀) / a + u.2) = (x, θ) := by
        rw [← h3]
        exact congrArg Φ (Prod.ext (zero_add _).symm rfl)
      simp only [h6, h0] at h5
      exact (not_le.2 hx0) h5
    · simpa using hu1.2

/-- The determinant of a product of two maps of the line. -/
private theorem det_prodMap (f g : ℝ →L[ℝ] ℝ) : (f.prodMap g).det = f 1 * g 1 :=
  (LinearMap.det_prodMap f.toLinearMap g.toLinearMap).trans
    (congrArg₂ (· * ·) (LinearMap.det_ring _) (LinearMap.det_ring _))

variable {m : ℕ} {T : ℝ}

/-- **The half-plane near a boundary circle.** -/
theorem exists_collar_chart (hm : 0 < m) (hT : 0 < T) (σ : ℤˣ) (hδ : 0 < δ)
    (hΦ : ∀ q : ℝ × ℝ, |q.1| < δ → ContDiffAt ℝ ∞ Φ q)
    (hp : ∀ r t, Φ (r, t + 1) = Φ (r, t) + (0, (m : ℝ)))
    (h0 : ∀ t, Φ (0, t) = (0, b₀ + m * t)) (hr : ∀ t, 0 < (fderiv ℝ Φ (0, t) (1, 0)).1) :
    ∃ (s Y : ℝ) (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)), e.source = {z | s < z.1} ∧
      (∀ y : ℝ × ℝ, Y < y.1 → y ∈ e.target) ∧ (∀ z : ℝ × ℝ, s < z.1 →
        Real.exp (-(2 * π * z.1)) < δ ∧
        (Φ (Real.exp (-(2 * π * z.1)), (σ : ℤ) * z.2)).1 ∈ Ioo 0 2 ∧
        e z = (Real.artanh (1 - (Φ (Real.exp (-(2 * π * z.1)), (σ : ℤ) * z.2)).1) / (m * T),
          (σ : ℤ) * (Φ (Real.exp (-(2 * π * z.1)), (σ : ℤ) * z.2)).2 / m) ∧
        ContDiffAt ℝ ∞ e z ∧ 0 < (fderiv ℝ e z).det) ∧
      ContDiffOn ℝ ∞ e.symm e.target ∧ (∀ x t, s < x → e (x, t + 1) = e (x, t) + (0, 1)) ∧
      Tendsto (fun z => (e z).1) (comap Prod.fst atTop) atTop ∧
      Tendsto (fun y => (e.symm y).1) (comap Prod.fst atTop) atTop := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hσ : ((σ : ℤ) : ℝ) * (σ : ℤ) = 1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  have hσ' (x : ℝ) : ((σ : ℤ) : ℝ) * ((σ : ℤ) * x) = x := by rw [← mul_assoc, hσ, one_mul]
  -- close to the axis
  have hsmall {ε : ℝ} (hε : 0 < ε) : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ t, |(Φ (r, t)).1| < ε := by
    refine Ends.eventually_forall_of_periodic (P := fun t r => |(Φ (r, t)).1| < ε) (fun t => ?_)
      fun r t => by simp [hp]
    refine (hΦ (0, t) (by simpa)).continuousAt.fst.abs.eventually_lt continuousAt_const ?_
    simpa [h0]
  obtain ⟨δ', hδ', hδ2⟩ := Metric.eventually_nhds_iff_ball.1 (hsmall two_pos)
  obtain ⟨r₁, hr₁, hr₁δ, hinj, hdet, hmono, -⟩ := exists_collar_coordinates hm0 (lt_min hδ hδ')
    (fun q hq => hΦ q (hq.trans_le (min_le_left _ _))) (fun r t _ => hp r t) h0 hr
  let s := -Real.log r₁ / (2 * π)
  let B (z : ℝ × ℝ) : ℝ × ℝ := (Real.exp (-(2 * π * z.1)), (σ : ℤ) * z.2)
  let A (y : ℝ × ℝ) : ℝ × ℝ := (Real.artanh (1 - y.1) / (m * T), (σ : ℤ) * y.2 / m)
  have hB {z : ℝ × ℝ} (hz : s < z.1) : (B z).1 ∈ Ioo 0 r₁ := by
    refine ⟨Real.exp_pos _, ?_⟩
    have h1 := (div_lt_iff₀ Real.two_pi_pos).1 hz
    refine (Real.lt_log_iff_exp_lt hr₁).1 ?_
    linarith
  have hξ {z : ℝ × ℝ} (hz : s < z.1) : (Φ (B z)).1 ∈ Ioo 0 2 := by
    have h1 := hB hz
    have h2 := hmono (B z).2 (a := 0) (b := (B z).1) ⟨neg_lt_zero.2 hr₁, hr₁⟩
      ⟨(neg_lt_zero.2 hr₁).trans h1.1, h1.2⟩ h1.1
    simp only [h0] at h2
    refine ⟨h2, (abs_lt.1 (hδ2 (B z).1 (mem_ball_zero_iff.2 ?_) _)).2⟩
    rw [Real.norm_of_nonneg h1.1.le]
    exact h1.2.trans_le (hr₁δ.trans (min_le_right _ _))
  have hBr {z : ℝ × ℝ} (hz : s < z.1) : |(B z).1| < r₁ := by
    rw [abs_of_pos (hB hz).1]
    exact (hB hz).2
  have hsm {z : ℝ × ℝ} (hz : s < z.1) :
      ContDiffAt ℝ ∞ (A ∘ Φ ∘ B) z ∧ 0 < (fderiv ℝ (A ∘ Φ ∘ B) z).det := by
    have h1 : 1 - (Φ (B z)).1 ∈ Ioo (-1) 1 := ⟨by linarith [(hξ hz).2], by linarith [(hξ hz).1]⟩
    have h2 : ContDiffAt ℝ ∞ Φ (B z) := hΦ _ ((hBr hz).trans_le (hr₁δ.trans (min_le_left _ _)))
    have h3 : ContDiffAt ℝ ∞ A (Φ (B z)) := by
      have h4 : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => Real.artanh (1 - y.1)) (Φ (B z)) :=
        ContDiffAt.comp (g := Real.artanh) (f := fun y : ℝ × ℝ => 1 - y.1) _
          (Real.contDiffAt_artanh h1) (by fun_prop)
      exact (h4.div_const _).prodMk (by fun_prop)
    have h4 : HasFDerivAt B _ z := HasFDerivAt.prodMap z
      ((((hasDerivAt_id z.1).const_mul (2 * π)).neg.exp).hasFDerivAt)
      ((hasDerivAt_id z.2).const_mul ((σ : ℤ) : ℝ)).hasFDerivAt
    have h5 : HasFDerivAt A _ (Φ (B z)) := HasFDerivAt.prodMap (Φ (B z))
      (((Real.hasDerivAt_artanh h1).comp (Φ (B z)).1
        ((hasDerivAt_id (Φ (B z)).1).const_sub 1)).div_const (m * T)).hasFDerivAt
      (((hasDerivAt_id (Φ (B z)).2).const_mul ((σ : ℤ) : ℝ)).div_const (m : ℝ)).hasFDerivAt
    have h6 := h5.comp z ((h2.differentiableAt (by simp)).hasFDerivAt.comp z h4)
    refine ⟨h3.comp z (h2.comp z (by fun_prop)), ?_⟩
    have h7 (K L : ℝ × ℝ →L[ℝ] ℝ × ℝ) : (K.comp L).det = K.det * L.det := LinearMap.det_comp _ _
    rw [h6.fderiv, h7, h7, det_prodMap, det_prodMap]
    have h8 := hdet (B z) (hBr hz)
    have h9 : 0 < 1 - (1 - (Φ (B z)).1) ^ 2 := by nlinarith [(hξ hz).1, (hξ hz).2]
    have h10 : 0 < Real.exp (-(2 * π * z.1)) := Real.exp_pos _
    have h11 : 0 < (1 - (1 - (Φ (B z)).1) ^ 2)⁻¹ / (m * T) / m *
        ((fderiv ℝ Φ (B z)).det * (Real.exp (-(2 * π * z.1)) * (2 * π))) := by positivity
    refine lt_of_lt_of_eq h11 (Eq.trans (b := _ * (((σ : ℤ) : ℝ) * (σ : ℤ))) (by
      rw [hσ, mul_one]) ?_)
    simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul, Pi.neg_apply, id]
    ring
  have hinj' : InjOn (A ∘ Φ ∘ B) {z | s < z.1} := by
    intro z hz z' hz' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [comp_apply, A] at h1 h2
    rw [div_left_inj' (by positivity)] at h1
    rw [div_left_inj' hm0.ne'] at h2
    have h3 := Real.artanh_injOn ⟨by linarith [(hξ hz).2], by linarith [(hξ hz).1]⟩
      ⟨by linarith [(hξ hz').2], by linarith [(hξ hz').1]⟩ h1
    have h4 : Φ (B z) = Φ (B z') := Prod.ext (sub_right_injective h3) (by
      rw [← hσ' (Φ (B z)).2, h2, hσ'])
    have h5 := hinj (hBr hz) (hBr hz') h4
    have h6 := congrArg Prod.fst h5
    have h7 := congrArg Prod.snd h5
    simp only [B] at h6 h7
    refine Prod.ext ?_ (by rw [← hσ' z.2, h7, hσ'])
    simpa [Real.pi_ne_zero] using Real.exp_injective h6
  have hpre (X : ℝ) : ∃ Y, ∀ y : ℝ × ℝ, Y < y.1 → ∃ z : ℝ × ℝ, s < z.1 ∧ X < z.1 ∧
      (A ∘ Φ ∘ B) z = y := by
    obtain ⟨r₂, hr₂, hr₂δ, -, -, -, hsurj⟩ := exists_collar_coordinates hm0
      (lt_min hr₁ (Real.exp_pos (-(2 * π * X)))) (fun q hq => hΦ q
        (hq.trans_le ((min_le_left _ _).trans (hr₁δ.trans (min_le_left _ _)))))
      (fun r t _ => hp r t) h0 hr
    obtain ⟨κ, hκ, h1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hsurj
    refine ⟨Real.artanh (1 - min κ 1) / (m * T), fun y hy => ?_⟩
    have h2 : Real.tanh (m * T * y.1) < 1 := Real.tanh_lt_one _
    have h3 : -1 < Real.tanh (m * T * y.1) := Real.neg_one_lt_tanh _
    have h4 : 0 < min κ 1 := lt_min hκ one_pos
    have h5 : 1 - min κ 1 < Real.tanh (m * T * y.1) := by
      rw [← Real.artanh_lt_artanh_iff ⟨by linarith [min_le_right κ 1], by linarith⟩ ⟨h3, h2⟩,
        Real.artanh_tanh]
      rwa [div_lt_iff₀' (by positivity)] at hy
    obtain ⟨q, hq, hq1⟩ := h1 (show 1 - Real.tanh (m * T * y.1) ∈ Ioo 0 κ from
      ⟨by linarith, by linarith [min_le_left κ 1]⟩) ((σ : ℤ) * (m * y.2))
    have h6 := hq.2.trans_le hr₂δ
    have h7 : B (-Real.log q.1 / (2 * π), (σ : ℤ) * q.2) = q := by
      refine Prod.ext ?_ (hσ' _)
      simp only [B]
      rw [mul_div_cancel₀ _ (by positivity), neg_neg, Real.exp_log hq.1]
    refine ⟨(-Real.log q.1 / (2 * π), (σ : ℤ) * q.2), ?_, ?_, ?_⟩
    · simp only [s]
      gcongr
      · exact hq.1
      · exact h6.trans_le (min_le_left _ _)
    · rw [lt_div_iff₀ Real.two_pi_pos]
      have h8 := (Real.log_lt_iff_lt_exp hq.1).2 (h6.trans_le (min_le_right _ _))
      linarith
    · rw [comp_apply, comp_apply, h7, hq1]
      refine Prod.ext ?_ ?_
      · simp only [A]
        rw [sub_sub_cancel, Real.artanh_tanh, mul_div_cancel_left₀ _ (by positivity)]
      · simp only [A]
        rw [hσ', mul_div_cancel_left₀ _ hm0.ne']
  have hU : IsOpen {z : ℝ × ℝ | s < z.1} := isOpen_lt continuous_const continuous_fst
  obtain ⟨e, hs, ht, he, -, hes⟩ := Manifold.exists_openPartialHomeomorph_of_injOn (n := ∞)
    (I := 𝓘(ℝ, ℝ × ℝ)) (J := 𝓘(ℝ, ℝ × ℝ)) hU hinj' fun z hz =>
      Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint
        (eventually_of_mem (hU.mem_nhds hz) fun z hz => (hsm hz).1.contMDiffAt) (by
          rw [mfderiv_eq_fderiv, ← ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _
            (hsm hz).2.ne']
          exact ContinuousLinearEquiv.bijective _)
  obtain ⟨Y, hY⟩ := hpre 0
  refine ⟨s, Y, e, hs, fun y hy => ?_, fun z hz => ⟨?_, hξ hz, congrFun he z, he ▸ hsm hz⟩,
    hes.contDiffOn, fun x t hx => ?_, ?_, ?_⟩
  · obtain ⟨z, hz, -, h⟩ := hY y hy
    exact ht ▸ ⟨z, hz, h⟩
  · exact (hB hz).2.trans_le (hr₁δ.trans (min_le_left _ _))
  · have h1 : Φ (B (x, t + 1)) = Φ (B (x, t)) + (0, (σ : ℤ) * (m : ℝ)) := by
      rcases Int.units_eq_one_or σ with rfl | rfl
      · simpa [B] using hp (Real.exp (-(2 * π * x))) t
      · have h2 := hp (Real.exp (-(2 * π * x))) (-(t + 1))
        have h3 : -(t + 1) + 1 = -t := by ring
        have h4 : B (x, t) = (Real.exp (-(2 * π * x)), -t) := by simp [B]
        have h5 : B (x, t + 1) = (Real.exp (-(2 * π * x)), -(t + 1)) := by simp [B]
        rw [h3] at h2
        rw [h4, h5, h2]
        simp [add_assoc]
    rw [he, comp_apply, comp_apply, comp_apply, comp_apply, h1]
    refine Prod.ext (by simp [A]) ?_
    simp only [A, Prod.snd_add]
    rw [mul_add, hσ', add_div, div_self hm0.ne']
  · have h1 : Tendsto (fun z => (Φ (B z)).1) (comap Prod.fst atTop) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, (Ends.eventually_lt_fst s).mono fun z hz => (hξ hz).1⟩
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      have h2 : Tendsto (fun z : ℝ × ℝ => (B z).1) (comap Prod.fst atTop) (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_comap.const_mul_atTop Real.two_pi_pos)
      filter_upwards [h2.eventually (hsmall hε)] with z hz
      simpa using hz (B z).2
    have h2 : Tendsto (fun x : ℝ => 1 - x) (𝓝[>] 0) (𝓝[<] 1) := tendsto_nhdsWithin_iff.2
      ⟨tendsto_nhdsWithin_of_tendsto_nhds ((by fun_prop : Continuous fun x : ℝ => 1 - x).tendsto'
        0 1 (sub_zero 1)), eventually_mem_nhdsWithin.mono fun x hx => by simpa using hx⟩
    rw [he]
    exact ((Real.tendsto_artanh_atTop.comp h2).comp h1).atTop_div_const (by positivity)
  · refine tendsto_atTop.2 fun X => ?_
    obtain ⟨Y', hY'⟩ := hpre X
    filter_upwards [Ends.eventually_lt_fst Y'] with y hy
    obtain ⟨z, hz, hX, rfl⟩ := hY' y hy
    rw [← he, e.left_inv (hs ▸ hz)]
    exact hX.le

end EmbeddedContact
