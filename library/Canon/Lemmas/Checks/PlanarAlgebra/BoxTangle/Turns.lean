/-
Turns of the standard boxes.
-/
import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Basic
import Canon.Lemmas.Planar.SimilarNetwork
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Position

/-!
# Turns of the standard boxes

Half of the marked points of a standard box lie on its lower edge, while all marked points of a disc
of a picture are on its upper side. A diffeomorphism of the plane which turns the circles about the
centre of the box, by different angles at different points, carries one position to the other.

## Main results

* `Checks.BoxTangle.exists_slide`: a change of angles with given values.
* `Checks.BoxTangle.exists_isTurn`: the turn of a standard box.
-/

open Set Metric Filter Topology PlanarAlgebra FurtherNotions.PlanarIsotopy
open scoped ContDiff

noncomputable section

namespace Checks.BoxTangle

/-! ### Turns of the plane -/

section Turn

variable {n : ℕ} {α β : Fin n → ℝ}

/-- The points of the lower half of the vertical axis in polar coordinates. -/
theorem polar_neg_pi {t : ℝ} (ht : 0 < t) :
    polar ⟨-Real.pi, Real.log t⟩ = -(t * Complex.I) := by
  apply Complex.ext
  · rw [polar_re]; simp
  · rw [polar_im]; simp [Real.exp_log ht]

/-- A point with given polar coordinates is moved away from the origin. -/
theorem mul_polar {t : ℝ} (ht : 0 < t) (w : ℂ) : t * polar w = polar ⟨w.re, w.im + Real.log t⟩ := by
  rw [← smul_polar ht, Complex.real_smul]

/-- An increasing change of the angles with given values. -/
theorem exists_slide (hα : StrictMono α) (hβ : StrictMono β) (hαπ : ∀ j, |α j| < Real.pi)
    (hβπ : ∀ j, |β j| < Real.pi) :
    ∃ (r : ℝ) (f : ℝ → ℝ), 0 < r ∧ r < Real.pi ∧ IsSlide r (fun z => f z.re) ∧
      ∀ j, f (α j) = β j := by
  classical
  obtain ⟨r, hr0, hrπ, hr⟩ : ∃ r, 0 < r ∧ r < Real.pi ∧ ∀ j, |α j| < r ∧ |β j| < r := by
    have h : ∀ᶠ r in 𝓝[<] Real.pi, ∀ j, |α j| < r ∧ |β j| < r :=
      eventually_all.2 fun j => nhdsWithin_le_nhds
        ((lt_mem_nhds (hαπ j)).and (lt_mem_nhds (hβπ j)))
    obtain ⟨r, ⟨h1, h2⟩, h3⟩ :=
      ((h.and (nhdsWithin_le_nhds (lt_mem_nhds Real.pi_pos))).and self_mem_nhdsWithin).exists
    exact ⟨r, h2, h3, h1⟩
  have hαβ : ∀ j, Function.extend α β 0 (α j) = β j := hα.injective.extend_apply β 0
  obtain ⟨f, hf, hf', hfl, hfr, hfA⟩ := exists_increasing_germs (neg_lt_self hr0)
    (Finset.univ.image α) (fun a x => x + (Function.extend α β 0 a - a))
    (fun a ha => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ha
      exact abs_lt.1 (hr j).1)
    (fun a _ => contDiff_id.add contDiff_const) (fun a _ x => by simp)
    (fun a ha => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ha
      simpa [hαβ] using abs_lt.1 (hr j).2)
    (fun a ha b hb hab => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ha)
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
      simpa [hαβ] using hβ (hα.lt_iff_lt.1 hab))
  refine ⟨r, f, hr0, hrπ, ⟨hf.comp Complex.reCLM.contDiff, fun z => ?_, fun z hz => ?_⟩,
    fun j => ?_⟩
  · have h1 := hasDerivAt_mk_left ((hf.comp Complex.reCLM.contDiff).differentiable (by simp))
      z.re z.im
    exact (hf' z.re).trans_eq ((hf.differentiable (by simp) z.re).hasDerivAt.unique h1)
  · rcases le_abs.1 hz with h | h
    · exact hfr _ h
    · exact hfl _ (by linarith)
  · simpa [hαβ] using (hfA _ (Finset.mem_image_of_mem α (Finset.mem_univ j))).self_of_nhds

end Turn

/-! ### The rays through the marked points of a standard box -/

section Spokes

variable {k : ℕ}

/-- The angle of the ray from the centre of the standard `k`-box through its marked point `j`,
measured clockwise from the right. -/
def spokeAngle (k j : ℕ) : ℝ :=
  if j < k then Real.arctan (2 * j + 1 - k) - Real.pi / 2
  else Real.pi / 2 - Real.arctan (3 * k - 2 * j - 1)

/-- The marked points are numbered clockwise. -/
theorem strictMono_spokeAngle (k : ℕ) : StrictMono fun j : Fin (2 * k) => spokeAngle k j :=
  fun i j hij => by
  have hij' : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
  have hij'' : (i : ℕ) < j := hij
  simp only [spokeAngle]
  split_ifs with h1 h2 h2
  · have := Real.arctan_strictMono
      (show (2 * (i : ℕ) + 1 - k : ℝ) < 2 * (j : ℕ) + 1 - k by linarith)
    linarith
  · linarith [Real.arctan_lt_pi_div_two (2 * (i : ℕ) + 1 - k),
      Real.arctan_lt_pi_div_two (3 * k - 2 * (j : ℕ) - 1)]
  · omega
  · have := Real.arctan_strictMono
      (show (3 * k - 2 * (j : ℕ) - 1 : ℝ) < 3 * k - 2 * (i : ℕ) - 1 by linarith)
    linarith

/-- The angles of the rays lie strictly between `-π` and `π`. -/
theorem abs_spokeAngle_lt (k j : ℕ) : |spokeAngle k j| < Real.pi := by
  rw [spokeAngle, abs_lt]
  split_ifs
  · constructor <;> linarith [Real.arctan_lt_pi_div_two (2 * j + 1 - k),
      Real.neg_pi_div_two_lt_arctan (2 * j + 1 - k), Real.pi_pos]
  · constructor <;> linarith [Real.arctan_lt_pi_div_two (3 * k - 2 * j - 1),
      Real.neg_pi_div_two_lt_arctan (3 * k - 2 * j - 1), Real.pi_pos]

/-- The marked points of a standard box, seen from its centre. -/
theorem standardBoxMark_sub_centre (j : Fin (2 * k)) : standardBoxMark k j - centre k =
    if (j : ℕ) < k then ⟨(2 * (j : ℕ) + 1 - k) / 2, 1 / 2⟩
    else ⟨(3 * k - 2 * (j : ℕ) - 1) / 2, -(1 / 2)⟩ := by
  rw [standardBoxMark, centre]
  split_ifs with h
  · apply Complex.ext
    · simp only [Complex.sub_re]; ring
    · simp only [Complex.sub_im]; norm_num
  · apply Complex.ext
    · simp only [Complex.sub_re]
      rw [Nat.cast_sub j.2.le]
      push_cast
      ring
    · simp only [Complex.sub_im]; norm_num

/-- The marked points are at least half a unit away from the centre. -/
theorem half_le_norm_mark (j : Fin (2 * k)) : 1 / 2 ≤ ‖standardBoxMark k j - centre k‖ := by
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  rw [standardBoxMark_sub_centre]
  split_ifs <;> norm_num [abs_of_pos, abs_neg]

/-- The rays through the marked points in polar coordinates, turned by a right angle. -/
theorem polar_spokeAngle (j : Fin (2 * k)) {t : ℝ} (ht : 0 < t) :
    polar ⟨spokeAngle k j, Real.log (t * ‖standardBoxMark k j - centre k‖)⟩ =
      t * Complex.I * (standardBoxMark k j - centre k) := by
  have hj := half_le_norm_mark j
  have hexp : Real.exp (Real.log (t * ‖standardBoxMark k j - centre k‖)) =
      t * ‖standardBoxMark k j - centre k‖ := Real.exp_log (by positivity)
  have hn : ∀ x y : ℝ, y ^ 2 = 1 / 4 → ‖(⟨x / 2, y⟩ : ℂ)‖ = Real.sqrt (1 + x ^ 2) / 2 :=
    fun x y hy => by
      rw [Complex.norm_def, Complex.normSq_mk, ← pow_two y, hy,
        show x / 2 * (x / 2) + 1 / 4 = (1 + x ^ 2) / 2 ^ 2 by ring,
        Real.sqrt_div (by positivity), Real.sqrt_sq zero_le_two]
  have hs : ∀ x : ℝ, Real.sqrt (1 + x ^ 2) ≠ 0 := fun x => (Real.sqrt_pos.2 (by positivity)).ne'
  apply Complex.ext
  · rw [polar_re, hexp, standardBoxMark_sub_centre, spokeAngle]
    split_ifs with h
    · rw [hn _ _ (by norm_num), Real.sin_sub_pi_div_two, Real.cos_arctan]
      have := hs (2 * (j : ℕ) + 1 - k)
      simp
      field_simp
    · rw [hn _ _ (by norm_num), Real.sin_pi_div_two_sub, Real.cos_arctan]
      have := hs (3 * k - 2 * (j : ℕ) - 1)
      simp
      field_simp
  · rw [polar_im, hexp, standardBoxMark_sub_centre, spokeAngle]
    split_ifs with h
    · rw [hn _ _ (by norm_num), Real.cos_sub_pi_div_two, Real.sin_arctan]
      have := hs (2 * (j : ℕ) + 1 - k)
      simp
      field_simp
    · rw [hn _ _ (by norm_num), Real.cos_pi_div_two_sub, Real.sin_arctan]
      have := hs (3 * k - 2 * (j : ℕ) - 1)
      simp
      field_simp

end Spokes

/-! ### The turn of a standard box -/

/-- The ray to a marked point of a disc of a picture in polar coordinates. -/
theorem polar_markAngle (n j : ℕ) (u : ℝ) :
    polar ⟨Real.pi / 2 - markAngle n j, u⟩ = (Real.exp u : ℝ) * markDir n j := by
  apply Complex.ext
  · rw [polar_re, Complex.re_ofReal_mul, markDir, Complex.exp_ofReal_mul_I_re,
      Real.sin_pi_div_two_sub]
    rfl
  · rw [polar_im, Complex.im_ofReal_mul, markDir, Complex.exp_ofReal_mul_I_im,
      Real.cos_pi_div_two_sub]
    rfl

/-- **The turn of a standard box.** A map `P` which outside a small disc changes the angles by the
function `f` gives a turn. -/
theorem exists_isTurn (m : ℕ) {r : ℝ} {f : ℝ → ℝ} (hrπ : r < Real.pi)
    (hF : IsSlide r fun z => f z.re)
    (hf : ∀ j : Fin (2 * m), f (spokeAngle m j) = Real.pi / 2 - markAngle (2 * m) j)
    {s : ℝ} (hsm : s = 1 / (m + 2)) {P : ℂ ≃ₜ ℂ} (hP : IsOrientedDiffeo P) (hPn : ∀ z, ‖P z‖ = ‖z‖)
    (hPf : ∀ w : ℂ, w.re ∈ Ico (-Real.pi) Real.pi → Real.log (s / 4) ≤ w.im →
      P (polar w) = polar ⟨f w.re, w.im⟩) :
    ∃ J, IsTurn m s J ∧ ∀ z, J z = P (s * Complex.I * (z - centre m)) := by
  have hs : 0 < s := by rw [hsm]; positivity
  have ha : (s : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hs.ne') Complex.I_ne_zero
  set A : ℂ ≃ₜ ℂ := (Homeomorph.refl ℂ).trans (similarity _ (-(s * Complex.I * centre m)) ha)
  have hAz : ∀ z, A z = s * Complex.I * (z - centre m) := fun z =>
    (similarity_apply z).trans (by ring)
  have hJn : ∀ z, ‖A.trans P z‖ = s * ‖z - centre m‖ := fun z => by
    rw [A.trans_apply, hPn, hAz, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hs.le]
  refine ⟨A.trans P, ⟨isOrientedDiffeo_iff.2 ((isOrientedDiffeo_iff.1
    (isOrientedDiffeo_iff.2 .refl).trans_similarity).trans (isOrientedDiffeo_iff.1 hP)), hs, hJn,
    fun z hz t ht => ?_, fun t ht => ?_, fun j => ?_, ?_⟩, fun z => congrArg P (hAz z)⟩
  · have h1 : s / 4 ≤ ‖A z‖ := by rw [← hPn, ← A.trans_apply, hJn]; nlinarith
    have h2 := Real.log_le_log (by positivity) h1
    have h3 := angleLog_re_mem (A z)
    rw [← angleLog_im] at h2
    change P (A _) = t * P (A z)
    rw [show A (centre m + t * (z - centre m)) = t * A z by rw [hAz, hAz]; ring,
      ← polar_angleLog (norm_pos_iff.1 ((div_pos hs four_pos).trans_le h1)),
      mul_polar (one_pos.trans_le ht), hPf _ h3 h2, mul_polar (one_pos.trans_le ht)]
    exact hPf ⟨(angleLog (A z)).re, _⟩ h3
      (h2.trans (le_add_of_nonneg_right (Real.log_nonneg ht)))
  · have h1 : f (-Real.pi) = -Real.pi :=
      hF.eq_re ⟨-Real.pi, 0⟩ (by simpa [abs_of_pos Real.pi_pos] using hrπ.le)
    change P (A _) = _
    rw [show A (centre m - t) = -((s * t : ℝ) * Complex.I) by rw [hAz]; push_cast; ring,
      ← polar_neg_pi (by positivity), hPf _ ⟨le_rfl, by simp [Real.pi_pos]⟩
        (Real.log_le_log (by positivity) (by nlinarith)), h1, polar_neg_pi (by positivity)]
    push_cast
    ring
  · have hj := half_le_norm_mark j
    have h3 := abs_lt.1 (abs_spokeAngle_lt m j)
    rw [hJn]
    change P (A _) = _
    rw [hAz, ← polar_spokeAngle j hs, hPf _ ⟨h3.1.le, h3.2⟩ (Real.log_le_log (by positivity)
      (by nlinarith)), hf, polar_markAngle, Real.exp_log (by positivity)]
  · rintro _ ⟨z, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
    rw [mem_ball_zero_iff, hJn]
    have h5 : ‖z - centre m‖ ≤ ((m : ℝ) + 1) / 2 + 1 / 2 := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ ?_) <;>
        rw [centre, abs_le] <;> simp only [Complex.sub_re, Complex.sub_im] <;> constructor <;>
          linarith
    have h6 : s * (m + 2) = 1 := by rw [hsm]; field_simp
    nlinarith

end Checks.BoxTangle
