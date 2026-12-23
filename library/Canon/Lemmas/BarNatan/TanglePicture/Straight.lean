/-
Tangle diagrams that are straight near their crossings.
-/
import Canon.Lemmas.BarNatan.ArcPicture.Diameter
import Canon.Lemmas.BarNatan.TanglePicture.Image
import Canon.Lemmas.BarNatan.TanglePicture.StraightCross
import Canon.Lemmas.TopologicalFour.Tower.Squeeze

/-!
# Straight crossings

After an isotopy the strands of a tangle diagram are diameters of a small round disc about each
crossing.

## Main results

* `BarNatan.TanglePicture.exists_straight`
-/

open Set Metric Topology Filter
open scoped Real

namespace BarNatan.TanglePicture

variable {k : ℕ}

/-- **Straight crossings.** A homeomorphism that moves points of the open disc only makes two
diameters of the strands in a small round disc about each crossing, and the over strand becomes the
diameter through the points `0` and `2`. -/
theorem exists_straight (D : TanglePicture k) :
    ∃ (F : ℂ ≃ₜ ℂ) (n : ℕ) (H : HoledDisc (Fin n)) (ε : ℝ), (∀ z ∉ ball 0 1, F z = z) ∧ 0 < ε ∧
      H.start none = 1 ∧ range H.centre = F '' D.crossings ∧
      ∀ i w, ‖w‖ ≤ 1 + ε → (H.coord i w ∈ F '' D.curve ↔ w.re = w.im ∨ w.re = -w.im) ∧
        (H.coord i w ∈ F '' D.overpasses ↔ w.re = w.im) := by
  obtain ⟨n, c, hinj, hc⟩ := D.finite_crossings.fin_param
  have hcD (i) : c i ∈ D.crossings := hc ▸ mem_range_self i
  have hR : ∀ᶠ R : ℝ in 𝓝[>] 0, (∀ i, closedBall (c i) R ⊆ ball 0 1) ∧
      ∀ i j, i ≠ j → R + R < dist (c i) (c j) := by
    refine (eventually_all.2 fun i => ?_).and
      (eventually_all.2 fun i => eventually_all.2 fun j => ?_)
    · exact (eventually_closedBall_subset
        (isOpen_ball.mem_nhds (D.crossings_subset (hcD i)))).filter_mono nhdsWithin_le_nhds
    · rcases eq_or_ne i j with rfl | h
      · exact .of_forall fun _ h => absurd rfl h
      · filter_upwards [Ioo_mem_nhdsGT (half_pos (dist_pos.2 (hinj.ne h)))] with R hR _
        linarith [hR.2]
  obtain ⟨R, ⟨hR1, hRd⟩, hR : 0 < R⟩ := (hR.and self_mem_nhdsWithin).exists
  have hdisj : Pairwise (Function.onFun Disjoint fun i => ball (c i) R) := fun i j h =>
    ball_disjoint_ball (hRd i j h).le
  choose e hce hec he using fun i => D.exists_axes (c i) (hcD i)
  choose K hK hKc hKe using fun i => exists_homeomorph_cross (hce i) (hec i) (he i) hR
  obtain ⟨F, hFK, hF⟩ := TopologicalFour.exists_homeomorph_of_disjoint_supports hdisj K hK
  have hF1 (z : ℂ) (hz : z ∉ ball 0 1) : F z = z := hF z fun h => hz <| by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact hR1 i (ball_subset_closedBall hi)
  have hFi (i) {z : ℂ} (hz : z ∈ ball (c i) R) : F.symm z = (K i).symm z := by
    have : (K i).symm z ∈ ball (c i) R := by
      by_contra h
      exact h (by rw [← hK i _ h, (K i).apply_symm_apply]; exact hz)
    rw [F.symm_apply_eq, hFK i this, (K i).apply_symm_apply]
  obtain ⟨ρ, ⟨hρR, hρ'⟩, hρ⟩ : ∃ ρ : ℝ, (ρ < R ∧ ∀ i w, ‖w‖ ≤ ρ →
      ((K i).symm (c i + w) ∈ D.curve ↔ w.im = 0 ∨ w.re = 0) ∧
        ((K i).symm (c i + w) ∈ D.overpasses ↔ w.im = 0)) ∧ 0 < ρ := by
    obtain ⟨ρ, hρ, h⟩ := nhds_basis_closedBall.eventually_iff.1 (eventually_all.2 hKe)
    refine ⟨min ρ (R / 2), ⟨(min_le_right _ _).trans_lt (half_lt_self hR), fun i w hw => ?_⟩,
      lt_min hρ (half_pos hR)⟩
    exact h (mem_closedBall_zero_iff.2 (hw.trans (min_le_left _ _))) i
  let H : HoledDisc (Fin n) :=
    { centre := c
      radius _ := ρ / 2
      radius_pos _ := half_pos hρ
      closedBall_subset i := (closedBall_subset_closedBall (by linarith)).trans (hR1 i)
      pairwise_disjoint i j h := closedBall_disjoint_closedBall (by linarith [hRd i j h])
      start o := o.elim 1 fun _ => Circle.exp (-(π / 4)) }
  refine ⟨F, n, H, 1, hF1, one_pos, rfl, ?_, fun i w hw => ?_⟩
  · change range c = F '' D.crossings
    rw [← hc, ← range_comp]
    exact congrArg range (funext fun i => ((hFK i (mem_ball_self hR)).trans (hKc i)).symm)
  · set u : ℂ := ρ / 2 * Circle.exp (-(π / 4)) * w with hu
    have h1 : H.coord i w = c i + u := by
      simp [HoledDisc.coord, H, hu]
    have h2 : ‖u‖ ≤ ρ := by
      rw [hu, norm_mul, norm_mul, Circle.norm_coe, mul_one, norm_div, Complex.norm_real,
        Complex.norm_ofNat, Real.norm_of_nonneg hρ.le]
      nlinarith
    have h0 : 0 < ρ / 2 * (√2 / 2) := by positivity
    have hexp : (Circle.exp (-(π / 4)) : ℂ) = ⟨√2 / 2, -(√2 / 2)⟩ := by
      rw [Circle.coe_exp]
      exact Complex.ext (by rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_pi_div_four])
        (by rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_pi_div_four])
    have h3 : u.im = 0 ↔ w.re = w.im := by
      have : u.im = ρ / 2 * (√2 / 2) * (w.im - w.re) := by
        rw [hu, hexp]
        simp
        ring
      rw [this, mul_eq_zero, or_iff_right h0.ne', sub_eq_zero, eq_comm]
    have h4 : u.re = 0 ↔ w.re = -w.im := by
      have : u.re = ρ / 2 * (√2 / 2) * (w.re + w.im) := by
        rw [hu, hexp]
        simp
        ring
      rw [this, mul_eq_zero, or_iff_right h0.ne', add_eq_zero_iff_eq_neg]
    rw [h1, ← h3, ← h4, ← (hρ' i u h2).1, ← (hρ' i u h2).2,
      ← hFi i (by simpa using h2.trans_lt hρR)]
    simp only [F.image_eq_preimage_symm, mem_preimage, true_and]

end BarNatan.TanglePicture
