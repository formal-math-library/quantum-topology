/-
Standard boxes made round.
-/
import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Inner
import Canon.Lemmas.Homfly.Rectangle
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.PictureMap
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Standard boxes made round

A homeomorphism of the plane along the rays from the centre of a standard box makes the box round.
It is smooth at the marked points. So it shows that a diffeomorphism which preserves the box and its
marked points keeps the intervals between them.

## Main results

* `Checks.BoxTangle.exists_stretch`: homeomorphisms along the rays from the origin.
* `Checks.BoxTangle.IsTurn.exists_round`: the box is made round.
* `Checks.BoxTangle.IsTurn.mem_connectedComponentIn`: the intervals between the marked points.
-/

open Set Metric Filter Topology PlanarAlgebra FurtherNotions.PlanarIsotopy PlanarAlgebra.StarTensor
open scoped ContDiff

noncomputable section

namespace Checks.BoxTangle

section Stretch

variable {a n c d : ℝ}

/-- The two formulas of `exists_stretch` are inverse to each other on a ray. -/
theorem min_stretch (ha : 0 < a) (hn : 0 < n) (hc : 0 < c) {f : ℝ}
    (hf : f = max a (min n (d + c * n))) : min (f / a * n) (max f ((f - d) / c)) = n := by
  have h1 : a ≤ f := hf ▸ le_max_left _ _
  have h2 : n ≤ f / a * n := le_mul_of_one_le_left hn.le ((one_le_div ha).2 h1)
  rcases le_total (min n (d + c * n)) a with h | h
  · rw [max_eq_left h] at hf
    subst hf
    rw [div_self ha.ne', one_mul, min_eq_left]
    rcases min_le_iff.1 h with h3 | h3
    · exact h3.trans (le_max_left _ _)
    · exact le_max_of_le_right ((le_div_iff₀ hc).2 (by linarith))
  · rw [max_eq_right h] at hf
    have h3 : max f ((f - d) / c) = n := by
      rcases le_total n (d + c * n) with h4 | h4
      · rw [min_eq_left h4] at hf
        subst hf
        exact max_eq_left ((div_le_iff₀ hc).2 (by linarith))
      · rw [min_eq_right h4] at hf
        rw [show (f - d) / c = n by rw [hf]; field_simp; ring]
        exact max_eq_right (hf ▸ h4)
    rw [h3, min_eq_right h2]

/-- The two formulas of `exists_stretch` are inverse to each other on a ray. -/
theorem max_stretch (ha : 0 < a) (hn : 0 < n) (hc : 0 < c) {g : ℝ}
    (hg : g = min n (max a ((a - d) / c))) : max (g / n * a) (min g (d + c * g)) = a := by
  have h1 : g ≤ n := hg ▸ min_le_left _ _
  have h2 : g / n * a ≤ a := mul_le_of_le_one_left ha.le ((div_le_one hn).2 h1)
  rcases le_total n (max a ((a - d) / c)) with h | h
  · rw [min_eq_left h] at hg
    subst hg
    rw [div_self hn.ne', one_mul, max_eq_left]
    rcases le_max_iff.1 h with h3 | h3
    · exact (min_le_left _ _).trans h3
    · exact min_le_of_right_le (by linarith [(le_div_iff₀ hc).1 h3])
  · rw [min_eq_right h] at hg
    have h3 : min g (d + c * g) = a := by
      rcases le_total ((a - d) / c) a with h4 | h4
      · rw [max_eq_left h4] at hg
        subst hg
        exact min_eq_left (by linarith [(div_le_iff₀ hc).1 h4])
      · rw [max_eq_right h4] at hg
        rw [show d + c * g = a by rw [hg]; field_simp; ring]
        exact min_eq_right (hg ▸ h4)
    rw [h3, max_eq_right h2]

/-- A homeomorphism of the plane along the rays from the origin: it replaces the length of a vector
by another function of it, which is `N` up to a certain place and the length itself far away. -/
theorem exists_stretch {N : ℂ → ℝ} (hN : Continuous N)
    (hmul : ∀ t : ℝ, 0 ≤ t → ∀ u, N (t * u) = t * N u) (hpos : ∀ u ≠ 0, 0 < N u) (hc : 0 < c) :
    ∃ G : ℂ ≃ₜ ℂ, (∀ u, G u = (max ‖u‖ (min (N u) (d + c * N u)) / ‖u‖ : ℝ) * u) ∧
      ∀ w, G.symm w = (min (N w) (max ‖w‖ ((‖w‖ - d) / c)) / N w : ℝ) * w := by
  have h0 : N 0 = 0 := by simpa using hmul 0 le_rfl 0
  have hnn : ∀ u, 0 ≤ N u := fun u => by
    rcases eq_or_ne u 0 with rfl | hu
    exacts [h0.ge, (hpos u hu).le]
  have hG : Continuous fun u : ℂ => ((max ‖u‖ (min (N u) (d + c * N u)) / ‖u‖ : ℝ) : ℂ) * u := by
    refine continuous_iff_continuousAt.2 fun u => ?_
    rcases eq_or_ne u 0 with rfl | hu
    · rw [ContinuousAt, mul_zero]
      refine squeeze_zero_norm (a := fun u => ‖u‖ + N u) (fun u => ?_) ?_
      · rcases eq_or_ne u 0 with rfl | hu
        · simp [h0]
        have ha := norm_pos_iff.2 hu
        have hf : 0 < max ‖u‖ (min (N u) (d + c * N u)) := ha.trans_le (le_max_left _ _)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_pos hf ha).le,
          div_mul_cancel₀ _ ha.ne']
        exact max_le (by linarith [hnn u]) ((min_le_left _ _).trans (by linarith))
      · have h1 : Continuous fun u => ‖u‖ + N u := by fun_prop
        simpa [h0] using h1.tendsto (0 : ℂ)
    · have h1 : Continuous fun u => max ‖u‖ (min (N u) (d + c * N u)) := by fun_prop
      exact (Complex.continuous_ofReal.continuousAt.comp (h1.continuousAt.div
        continuous_norm.continuousAt (norm_pos_iff.2 hu).ne')).mul continuousAt_id
  have hG' : Continuous fun w : ℂ => ((min (N w) (max ‖w‖ ((‖w‖ - d) / c)) / N w : ℝ) : ℂ) * w := by
    refine continuous_iff_continuousAt.2 fun w => ?_
    rcases eq_or_ne w 0 with rfl | hw
    · rw [ContinuousAt, mul_zero]
      refine squeeze_zero_norm (a := fun w => ‖w‖) (fun w => ?_)
        (by simpa using continuous_norm.tendsto (0 : ℂ))
      rcases eq_or_ne w 0 with rfl | hw
      · simp
      have hg : 0 ≤ min (N w) (max ‖w‖ ((‖w‖ - d) / c)) :=
        le_min (hnn w) (le_max_of_le_left (norm_nonneg w))
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hg (hnn w))]
      exact mul_le_of_le_one_left (norm_nonneg w) ((div_le_one (hpos w hw)).2 (min_le_left _ _))
    · have h1 : Continuous fun w => min (N w) (max ‖w‖ ((‖w‖ - d) / c)) := by fun_prop
      exact (Complex.continuous_ofReal.continuousAt.comp (h1.continuousAt.div hN.continuousAt
        (hpos w hw).ne')).mul continuousAt_id
  refine ⟨⟨⟨_, _, fun u => ?_, fun w => ?_⟩, hG, hG'⟩, fun u => rfl, fun w => rfl⟩
  · rcases eq_or_ne u 0 with rfl | hu
    · simp
    have ha := norm_pos_iff.2 hu
    have hf : 0 < max ‖u‖ (min (N u) (d + c * N u)) := ha.trans_le (le_max_left _ _)
    rw [hmul _ (div_pos hf ha).le, norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (div_pos hf ha).le, div_mul_cancel₀ _ ha.ne', min_stretch ha (hpos u hu) hc rfl, ← mul_assoc,
      ← Complex.ofReal_mul]
    have h1 := (hpos u hu).ne'
    have h2 : N u / (max ‖u‖ (min (N u) (d + c * N u)) / ‖u‖ * N u) *
        (max ‖u‖ (min (N u) (d + c * N u)) / ‖u‖) = 1 := by
      field_simp
    rw [h2, Complex.ofReal_one, one_mul]
  · rcases eq_or_ne w 0 with rfl | hw
    · simp
    have ha := norm_pos_iff.2 hw
    have hn := hpos w hw
    have hg : 0 < min (N w) (max ‖w‖ ((‖w‖ - d) / c)) := lt_min hn (lt_max_of_lt_left ha)
    rw [hmul _ (div_pos hg hn).le, norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (div_pos hg hn).le, div_mul_cancel₀ _ hn.ne', max_stretch ha hn hc rfl, ← mul_assoc,
      ← Complex.ofReal_mul]
    have h1 := ha.ne'
    have h2 : ‖w‖ / (min (N w) (max ‖w‖ ((‖w‖ - d) / c)) / N w * ‖w‖) *
        (min (N w) (max ‖w‖ ((‖w‖ - d) / c)) / N w) = 1 := by
      field_simp
    rw [h2, Complex.ofReal_one, one_mul]

end Stretch

/-! ### Round boxes -/

/-- The size of a vector in which the standard `m`-box has the radius `r`. -/
def boxNorm (m : ℕ) (r : ℝ) (u : ℂ) : ℝ :=
  r * max (|u.re| / ((m + 1) / 2)) (|u.im| / (1 / 2))

section BoxNorm

variable {m : ℕ} {r : ℝ} {u z : ℂ}

/-- The function `boxNorm` is continuous. -/
theorem continuous_boxNorm (m : ℕ) (r : ℝ) : Continuous (boxNorm m r) := by
  unfold boxNorm
  fun_prop

/-- The function `boxNorm` is linear on rays. -/
theorem boxNorm_mul {t : ℝ} (ht : 0 ≤ t) (u : ℂ) : boxNorm m r (t * u) = t * boxNorm m r u := by
  simp only [boxNorm, Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_mul, abs_of_nonneg ht]
  rw [mul_div_assoc, mul_div_assoc, ← mul_max_of_nonneg _ _ ht]
  ring

/-- The standard box is the set of vectors from its centre of size at most `r`. -/
theorem mem_standardBox_iff (hr : 0 < r) :
    z ∈ standardBox m ↔ boxNorm m r (z - centre m) ≤ r := by
  have hm : (0 : ℝ) < (m + 1) / 2 := by positivity
  rw [boxNorm, mul_le_iff_le_one_right hr, max_le_iff, div_le_one hm, div_le_one (by norm_num),
    ← add_centre_mem_standardBox, sub_add_cancel]

/-- The size of a vector is at most `2 r` times its length. -/
theorem boxNorm_le (hr : 0 ≤ r) (u : ℂ) : boxNorm m r u ≤ 2 * r * ‖u‖ := by
  rw [boxNorm, mul_comm 2, mul_assoc]
  refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) hr
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [Complex.abs_re_le_norm u, norm_nonneg u, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  · rw [div_le_iff₀ (by norm_num)]
    linarith [Complex.abs_im_le_norm u]

/-- The size of a nonzero vector is positive. -/
theorem boxNorm_pos (hr : 0 < r) (hu : u ≠ 0) : 0 < boxNorm m r u := by
  refine mul_pos hr (lt_max_iff.2 ?_)
  by_contra! h
  refine hu (Complex.ext ?_ ?_)
  · have h1 := (div_le_iff₀ (by positivity)).1 h.1
    simpa using h1
  · have h1 := (div_le_iff₀ (by norm_num)).1 h.2
    simpa using h1

/-- The function `boxNorm` is differentiable in the directions of the upper and the lower edge. -/
theorem differentiableAt_boxNorm (r : ℝ) (hu : |u.re| / ((m + 1) / 2) < |u.im| / (1 / 2)) :
    DifferentiableAt ℝ (boxNorm m r) u := by
  have h0 : u.im ≠ 0 := fun h => by
    rw [h, abs_zero, zero_div] at hu
    exact hu.not_ge (by positivity)
  have h1 : DifferentiableAt ℝ (fun u : ℂ => |u.im|) u :=
    DifferentiableAt.abs Complex.imCLM.differentiableAt h0
  have h2 : DifferentiableAt ℝ (fun u : ℂ => r * (|u.im| / (1 / 2))) u := by fun_prop
  refine h2.congr_of_eventuallyEq ?_
  have h2 : Continuous fun u : ℂ => |u.re| / (((m : ℝ) + 1) / 2) := by fun_prop
  have h3 : Continuous fun u : ℂ => |u.im| / (1 / 2) := by fun_prop
  filter_upwards [h2.continuousAt.eventually_lt h3.continuousAt hu] with w hw
  rw [boxNorm, max_eq_right hw.le]

end BoxNorm

/-! ### Directions and derivatives -/

/-- The directions of the marked points have length one. -/
theorem norm_markDir (n j : ℕ) : ‖markDir n j‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- The points of the unit circle in the directions of the marked points. -/
theorem exists_eq_markDir {n : ℕ} {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1 ∩ cone n) :
    ∃ j < n, z = markDir n j := by
  obtain ⟨hz, rfl | ⟨j, hj, t, ht, rfl⟩⟩ := hz
  · simp at hz
  · rw [mem_sphere_zero_iff_norm, norm_mul, norm_markDir, mul_one, Complex.norm_real,
      Real.norm_of_nonneg ht] at hz
    exact ⟨j, hj, by rw [hz, Complex.ofReal_one, one_mul]⟩

/-- The conjugate of a diffeomorphism by a homeomorphism that is smooth at a fixed point. -/
theorem det_fderiv_conj_pos {P κ : ℂ ≃ₜ ℂ} {p : ℂ} (hP : DifferentiableAt ℝ P p)
    (hP' : DifferentiableAt ℝ P.symm (P p)) (hκ : IsOrientedDiffeo κ) (hp : κ p = p) :
    DifferentiableAt ℝ (P.symm.trans (κ.trans P)) (P p) ∧
      0 < LinearMap.det (fderiv ℝ (P.symm.trans (κ.trans P)) (P p) : ℂ →ₗ[ℝ] ℂ) := by
  have hA := hP.hasFDerivAt
  have hB := hP'.hasFDerivAt
  have hK := (hκ.1.differentiable (by simp) p).hasFDerivAt
  have h1 : HasFDerivAt (P.symm.trans (κ.trans P)) ((fderiv ℝ P p).comp ((fderiv ℝ κ p).comp
      (fderiv ℝ P.symm (P p)))) (P p) := by
    have h2 : HasFDerivAt (κ ∘ P.symm) ((fderiv ℝ κ p).comp (fderiv ℝ P.symm (P p))) (P p) :=
      HasFDerivAt.comp (P p) (by rwa [P.symm_apply_apply]) hB
    exact HasFDerivAt.comp (g := P) (f := κ ∘ P.symm) (P p)
      (by rwa [Function.comp_apply, P.symm_apply_apply, hp]) h2
  have h3 : (fderiv ℝ P p).comp (fderiv ℝ P.symm (P p)) = .id ℝ ℂ := by
    have h4 : HasFDerivAt (P ∘ P.symm) ((fderiv ℝ P p).comp (fderiv ℝ P.symm (P p))) (P p) :=
      HasFDerivAt.comp (P p) (by rwa [P.symm_apply_apply]) hB
    rw [P.self_comp_symm] at h4
    exact h4.unique (hasFDerivAt_id _)
  refine ⟨h1.differentiableAt, ?_⟩
  have h5 := congrArg (fun L : ℂ →L[ℝ] ℂ => LinearMap.det (L : ℂ →ₗ[ℝ] ℂ)) h3
  simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, ContinuousLinearMap.coe_id,
    LinearMap.det_id] at h5
  rw [h1.fderiv, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, mul_left_comm, h5, mul_one]
  exact hκ.2.2 p

/-! ### Round boxes seen by a turn -/

namespace IsTurn

variable {m : ℕ} {s : ℝ} {J : ℂ ≃ₜ ℂ}

/-- The standard box is smaller than the disc about its centre. -/
theorem norm_lt_boxNorm (hJ : IsTurn m s J) {u : ℂ} (hu : u ≠ 0) : ‖u‖ < boxNorm m s⁻¹ u := by
  have hs := hJ.pos
  have hn := boxNorm_pos (m := m) (inv_pos.2 hs) hu
  have h1 : centre m + ((s⁻¹ / boxNorm m s⁻¹ u : ℝ) : ℂ) * u ∈ standardBox m := by
    rw [mem_standardBox_iff (inv_pos.2 hs), add_sub_cancel_left,
      boxNorm_mul (div_pos (inv_pos.2 hs) hn).le, div_mul_cancel₀ _ hn.ne']
  have h2 := mem_ball_zero_iff.1 (hJ.subset (mem_image_of_mem J h1))
  rw [hJ.norm_eq, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (div_pos (inv_pos.2 hs) hn).le, ← mul_assoc, mul_div_assoc',
    mul_inv_cancel₀ hs.ne', div_mul_eq_mul_div, one_mul, div_lt_one hn] at h2
  exact h2

/-- The marked points lie in the directions of a picture. -/
theorem div_norm_mark (hJ : IsTurn m s J) (j : Fin (2 * m)) :
    J (standardBoxMark m j) / ‖J (standardBoxMark m j)‖ = markDir (2 * m) j := by
  have h1 : ‖J (standardBoxMark m j)‖ ≠ 0 := by
    rw [hJ.norm_eq]
    refine mul_ne_zero hJ.pos.ne' (norm_ne_zero_iff.2 fun h => ?_)
    have h2 := abs_im_mark j
    rw [h, Complex.zero_im, abs_zero] at h2
    norm_num at h2
  rw [div_eq_iff (Complex.ofReal_ne_zero.2 h1), mul_comm]
  exact hJ.mark j

/-- A homeomorphism along the rays from the centre makes the standard box round. It moves only
points close to the box, and it is smooth at the marked points. -/
theorem exists_round (hJ : IsTurn m s J) : ∃ G : ℂ ≃ₜ ℂ, (∀ z, 2 ≤ ‖J z‖ → G z = z) ∧
    (∀ z, z ∈ standardBox m ↔ ‖J (G z)‖ ≤ 1) ∧
    (∀ z ∈ frontier (standardBox m), J (G z) = J z / ‖J z‖) ∧
    (∀ z, ∃ t : ℝ, 1 ≤ t ∧ G z = centre m + t * (z - centre m)) ∧
    ∀ j, DifferentiableAt ℝ G (standardBoxMark m j) ∧
      DifferentiableAt ℝ G.symm (G (standardBoxMark m j)) := by
  have hs := hJ.pos
  set R := s⁻¹ with hR
  have hR0 : 0 < R := inv_pos.2 hs
  have hR1 : 1 / 2 < R := by
    have h1 := hJ.norm_lt_boxNorm one_ne_zero
    have h2 := boxNorm_le (m := m) hR0.le 1
    rw [norm_one] at h1 h2
    linarith
  set c := 1 / (4 * R) with hc
  have hc0 : 0 < c := by positivity
  have hcR : c * R = 1 / 4 := by rw [hc]; field_simp
  have hc1 : c < 1 := by
    rw [hc, div_lt_one (by positivity)]
    linarith
  obtain ⟨G, hG, hG'⟩ := exists_stretch (d := (1 - c ^ 2) * R) (continuous_boxNorm m R)
    (fun t ht u => boxNorm_mul ht u) (fun u hu => boxNorm_pos hR0 hu) hc0
  set d := (1 - c ^ 2) * R with hd
  have hd0 : 0 < d := mul_pos (by nlinarith) hR0
  have hdR : d ≤ R := by nlinarith [sq_nonneg c]
  have hN0 : boxNorm m R 0 = 0 := by simp [boxNorm]
  have hGn : ∀ u, ‖G u‖ = max ‖u‖ (min (boxNorm m R u) (d + c * boxNorm m R u)) := fun u => by
    rcases eq_or_ne u 0 with rfl | hu
    · rw [hG, mul_zero, norm_zero, hN0, mul_zero, add_zero, min_eq_left hd0.le, max_self]
    · have ha := norm_pos_iff.2 hu
      have hf := ha.trans_le (le_max_left ‖u‖ (min (boxNorm m R u) (d + c * boxNorm m R u)))
      rw [hG, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_pos hf ha).le,
        div_mul_cancel₀ _ ha.ne']
  have hmem : standardBox m = {z | boxNorm m R (z - centre m) ≤ R} :=
    ext fun z => mem_standardBox_iff hR0
  refine ⟨(Homeomorph.subRight (centre m)).trans (G.trans (Homeomorph.addLeft (centre m))),
    fun z hz => ?_, fun z => ?_, fun z hz => ?_, fun z => ?_, fun j => ?_⟩
  · change centre m + G (z - centre m) = z
    have h1 : 2 * R ≤ ‖z - centre m‖ := by
      rw [hJ.norm_eq] at hz
      rw [hR, ← div_eq_mul_inv, div_le_iff₀ hs]
      linarith
    have h2 := mul_le_mul_of_nonneg_left (boxNorm_le (m := m) hR0.le (z - centre m)) hc0.le
    have h3 : c * (2 * R * ‖z - centre m‖) = ‖z - centre m‖ / 2 := by
      linear_combination 2 * ‖z - centre m‖ * hcR
    rw [hG, max_eq_left ((min_le_right _ _).trans (by linarith)), div_self (by linarith),
      Complex.ofReal_one, one_mul, add_sub_cancel]
  · change _ ↔ ‖J (centre m + G (z - centre m))‖ ≤ 1
    rw [hJ.norm_eq, add_sub_cancel_left, hGn, mem_standardBox_iff hR0, mul_comm, ← le_div_iff₀ hs,
      one_div]
    constructor
    · intro h
      refine max_le ?_ ((min_le_left _ _).trans h)
      rcases eq_or_ne (z - centre m) 0 with h0 | h0
      · rw [h0, norm_zero]
        exact hR0.le
      · exact (hJ.norm_lt_boxNorm h0).le.trans h
    · intro h
      by_contra! h1
      rcases min_le_iff.1 ((le_max_right _ _).trans h) with h2 | h2
      · exact h2.not_gt h1
      · nlinarith [mul_pos hc0 (sub_pos.2 h1), mul_pos hR0 (mul_pos hc0 (sub_pos.2 hc1))]
  · change J (centre m + G (z - centre m)) = _
    rw [hmem] at hz
    have h1 : boxNorm m R (z - centre m) = R := frontier_le_subset_eq
      ((continuous_boxNorm m R).comp (continuous_id.sub continuous_const)) continuous_const hz
    have h2 : 1 / 2 ≤ ‖z - centre m‖ := by
      have h2 := boxNorm_le (m := m) hR0.le (z - centre m)
      rw [h1] at h2
      nlinarith
    have h3 : ‖z - centre m‖ < R := by
      rw [← h1]
      exact hJ.norm_lt_boxNorm (norm_pos_iff.1 (by linarith))
    have h4 : max ‖z - centre m‖ (min (boxNorm m R (z - centre m))
        (d + c * boxNorm m R (z - centre m))) = R := by
      rw [h1, min_eq_left (by nlinarith [mul_pos hc0 (sub_pos.2 hc1)]), max_eq_right h3.le]
    rw [hG, h4, hJ.ray _ (by linarith) _ ((one_le_div (by linarith)).2 h3.le), hJ.norm_eq, hR]
    push_cast
    field_simp
  · rcases eq_or_ne (z - centre m) 0 with h0 | h0
    · refine ⟨1, le_rfl, ?_⟩
      change centre m + G (z - centre m) = _
      rw [h0, hG, mul_zero, mul_zero]
    · exact ⟨_, (one_le_div (norm_pos_iff.2 h0)).2 (le_max_left _ _),
        congrArg (centre m + ·) (hG (z - centre m))⟩
  · set p := standardBoxMark m j - centre m with hp
    -- the marked point lies in the direction of an edge
    have hcone : |p.re| / ((m + 1) / 2) < |p.im| / (1 / 2) ∧ |p.im| = 1 / 2 := by
      rw [abs_im_mark j, div_self (by norm_num), div_lt_one (by positivity)]
      exact ⟨abs_re_mark j, rfl⟩
    have hp0 : p ≠ 0 := fun h => by
      have h1 := hcone.2
      rw [h, Complex.zero_im, abs_zero] at h1
      norm_num at h1
    have hpn : ‖p‖ ≠ 0 := norm_ne_zero_iff.2 hp0
    have hNp : boxNorm m R p = R := by
      rw [boxNorm, max_eq_right hcone.1.le, hcone.2, div_self (by norm_num), mul_one]
    have hlt : ‖p‖ < R := (hJ.norm_lt_boxNorm hp0).trans_eq hNp
    have hlt' : R < d + c * R := by nlinarith [mul_pos hR0 (mul_pos hc0 (sub_pos.2 hc1))]
    have hNc := continuous_boxNorm m R
    have hof {f g : ℂ → ℝ} {u : ℂ} (hf : DifferentiableAt ℝ f u) (hg : DifferentiableAt ℝ g u)
        (h0 : g u ≠ 0) : DifferentiableAt ℝ (fun u => ((f u / g u : ℝ) : ℂ) * u) u := by
      have h1 : DifferentiableAt ℝ (fun u => f u / g u) u := by fun_prop (disch := assumption)
      exact (Complex.ofRealCLM.differentiableAt.comp u h1).mul differentiableAt_id
    have hnorm {u : ℂ} (hu : u ≠ 0) : DifferentiableAt ℝ (fun u : ℂ => ‖u‖) u :=
      DifferentiableAt.norm ℝ differentiableAt_fun_id hu
    have hGp : G p = (R / ‖p‖ : ℝ) * p := by
      rw [hG, hNp, min_eq_left hlt'.le, max_eq_right hlt.le]
    have h1 : DifferentiableAt ℝ G p := by
      refine (hof (differentiableAt_boxNorm R hcone.1) (hnorm hp0) hpn).congr_of_eventuallyEq ?_
      have h2 : ∀ᶠ u in 𝓝 p, ‖u‖ < boxNorm m R u :=
        continuous_norm.continuousAt.eventually_lt hNc.continuousAt (by rwa [hNp])
      have h3 : ∀ᶠ u in 𝓝 p, boxNorm m R u < d + c * boxNorm m R u :=
        hNc.continuousAt.eventually_lt (by fun_prop) (by rwa [hNp])
      filter_upwards [h2, h3] with u hu hu'
      rw [hG, min_eq_left hu'.le, max_eq_right hu.le]
    have hl : 0 < R / ‖p‖ := by positivity
    have hq0 : G p ≠ 0 := by
      rw [hGp]
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 hl.ne') hp0
    have hqn : ‖G p‖ = R := by
      rw [hGn, hNp, min_eq_left hlt'.le, max_eq_right hlt.le]
    have hqN : R < boxNorm m R (G p) := hqn.symm.trans_lt (hJ.norm_lt_boxNorm hq0)
    have h2 : DifferentiableAt ℝ G.symm (G p) := by
      have h3 : |(G p).re| / ((m + 1) / 2) < |(G p).im| / (1 / 2) := by
        rw [hGp, Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_mul, abs_mul, abs_of_pos hl,
          mul_div_assoc, mul_div_assoc]
        exact mul_lt_mul_of_pos_left hcone.1 hl
      refine (hof (hnorm hq0) (differentiableAt_boxNorm R h3)
        (hR0.trans hqN).ne').congr_of_eventuallyEq ?_
      have h4 : ∀ᶠ w in 𝓝 (G p), ‖w‖ < boxNorm m R w :=
        continuous_norm.continuousAt.eventually_lt hNc.continuousAt (by rwa [hqn])
      have h5 : ∀ᶠ w in 𝓝 (G p), (‖w‖ - d) / c < ‖w‖ :=
        ContinuousAt.eventually_lt (by fun_prop) continuous_norm.continuousAt (by
          rw [hqn, div_lt_iff₀ hc0]
          linarith)
      filter_upwards [h4, h5] with w hw hw'
      rw [hG', max_eq_left hw'.le, min_eq_right hw.le]
    constructor
    · have h3 : DifferentiableAt ℝ (fun z => G (z - centre m)) (standardBoxMark m j) :=
        DifferentiableAt.comp (g := G) (f := fun z => z - centre m) _ h1
          (differentiableAt_id.sub_const (centre m))
      exact h3.const_add (centre m)
    · have h3 : DifferentiableAt ℝ (fun w => G.symm (-centre m + w)) (centre m + G p) :=
        DifferentiableAt.comp (g := G.symm) (f := fun w => -centre m + w) _
          (by rwa [neg_add_cancel_left]) (differentiableAt_id.const_add _)
      exact h3.add_const (centre m)

/-- **A diffeomorphism that preserves a standard box and its marked points keeps the intervals
between them.** -/
theorem mem_connectedComponentIn (hJ : IsTurn m s J) {κ : ℂ ≃ₜ ℂ} (hκ : IsOrientedDiffeo κ)
    (hQ : κ '' standardBox m = standardBox m)
    (hm : ∀ j, κ (standardBoxMark m j) = standardBoxMark m j) {w : ℂ}
    (hw : w ∈ frontier (standardBox m)) (hw' : w ∉ range (standardBoxMark m)) :
    J (κ w) / ‖J (κ w)‖ ∈ connectedComponentIn (sphere 0 1 \ cone (2 * m)) (J w / ‖J w‖) := by
  obtain ⟨G, -, hG, hfr, -, hsm⟩ := hJ.exists_round
  obtain ⟨P, hP⟩ : ∃ P, P = G.trans J := ⟨_, rfl⟩
  have hPb : P '' standardBox m = closedBall 0 1 := by
    ext q
    obtain ⟨z, rfl⟩ := P.surjective q
    rw [P.injective.mem_set_image, mem_closedBall_zero_iff, hG, hP]
    rfl
  have hPs : P '' frontier (standardBox m) = sphere 0 1 := by
    rw [P.image_frontier, hPb, frontier_closedBall _ one_ne_zero]
  have hκs : κ w ∈ frontier (standardBox m) := by
    rw [← hQ, ← κ.image_frontier]
    exact mem_image_of_mem κ hw
  have hfr' : ∀ z ∈ frontier (standardBox m), P z = J z / ‖J z‖ := hP ▸ hfr
  have hmark : ∀ j, P (standardBoxMark m j) = markDir (2 * m) j := fun j =>
    (hfr' _ (standardBoxMark_mem_frontier m j)).trans (hJ.div_norm_mark j)
  have hM : ∀ q ∈ sphere (0 : ℂ) 1 ∩ cone (2 * m), ∃ j, P (standardBoxMark m j) = q := by
    rintro q hq
    obtain ⟨j, hj, rfl⟩ := exists_eq_markDir hq
    exact ⟨⟨j, hj⟩, hmark _⟩
  have h1 := mem_connectedComponentIn_of_fixed (ψ := P.symm.trans (κ.trans P))
    (M := sphere (0 : ℂ) 1 ∩ cone (2 * m)) ?_ ?_ inter_subset_left ?_ (z := P w) ?_
  · rw [sdiff_self_inter] at h1
    rwa [Homeomorph.trans_apply, P.symm_apply_apply, Homeomorph.trans_apply, hfr' _ hw,
      hfr' _ hκs] at h1
  · change P ∘ κ ∘ P.symm '' closedBall 0 1 = closedBall 0 1
    rw [← hPb, image_comp, image_comp, ← image_comp P.symm, P.symm_comp_self, image_id, hQ]
  · rintro ⟨q, hq⟩
    obtain ⟨j, rfl⟩ := hM q hq
    refine ⟨_, hq, det_fderiv_conj_pos ?_ ?_ hκ (hm j)⟩
    · rw [hP]
      exact (diffeo_differentiableAt hJ.diffeo _).comp _ (hsm j).1
    · rw [hP]
      refine DifferentiableAt.comp (g := G.symm) (f := J.symm) _ ?_
        (diffeo_differentiableAt_symm hJ.diffeo _)
      rw [Homeomorph.trans_apply, J.symm_apply_apply]
      exact (hsm j).2
  · rintro q hq
    obtain ⟨j, rfl⟩ := hM q hq
    rw [Homeomorph.trans_apply, P.symm_apply_apply, Homeomorph.trans_apply, hm]
  · refine ⟨hPs.le (mem_image_of_mem P hw), fun h => ?_⟩
    obtain ⟨j, hj⟩ := hM _ h
    exact hw' ⟨j, P.injective hj⟩

end IsTurn

end Checks.BoxTangle
