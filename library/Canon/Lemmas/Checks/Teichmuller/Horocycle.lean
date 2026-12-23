import Canon.Teichmuller.Decorated
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# The length of a horocycle

In the decorated Teichmüller space a horocycle is recorded by a positive number `h`.  It is the
hyperbolic length of the horocycle: one period of its lift to the half-plane, the horizontal line
of height `1 / h` in a coordinate at the cusp, is a curve of length `h`.

## Main statements

* `Checks.Horocycle.eVariationOn_period`: the length of one period of the lifted horocycle.
* `Checks.Horocycle.existsUnique_length`: every horocycle centred at the cusp has one length.
* `Checks.Horocycle.exists_closed_curve`: the horocycle of a point of the decorated space is a
  closed curve of the recorded length on the surface.
-/

open UpperHalfPlane Filter Topology Set Teichmuller
open scoped MatrixGroups

noncomputable section

namespace Checks.Horocycle

/-- The point of the half-plane with real part `t` on the horizontal line of height `1 / h`. -/
def point {h : ℝ} (hh : 0 < h) (t : ℝ) : ℍ :=
  ⟨⟨t, 1 / h⟩, one_div_pos.2 hh⟩

variable {h : ℝ} (hh : 0 < h)

/-- The distance of two points of a horizontal line. -/
theorem dist_point (s t : ℝ) :
    dist (point hh s) (point hh t) = 2 * Real.arsinh (h * |s - t| / 2) := by
  have e : dist ((point hh s : ℍ) : ℂ) (point hh t) = |s - t| :=
    (Complex.dist_of_im_eq (z := ⟨s, 1 / h⟩) (w := ⟨t, 1 / h⟩) rfl).trans (Real.dist_eq s t)
  have e' : √((point hh s).im * (point hh t).im) = 1 / h :=
    Real.sqrt_mul_self (one_div_pos.2 hh).le
  rw [UpperHalfPlane.dist_eq, e, e']
  congr 2
  field_simp

/-- The length of a polygon with `n` equal sides inscribed in a period tends to `h`. -/
theorem tendsto_mul_arsinh (h : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) * (2 * Real.arsinh (h * (1 / n) / 2))) atTop (𝓝 h) := by
  have hd : HasDerivAt (fun x : ℝ => 2 * Real.arsinh (h * x / 2)) h 0 := by
    have h1 : HasDerivAt (fun x : ℝ => h * x / 2) (h / 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul h).div_const 2
    simpa [mul_div_cancel₀] using (h1.arsinh).const_mul 2
  refine ((hasDerivAt_iff_tendsto_slope_zero.1 hd).comp
    (tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ),
      (eventually_gt_atTop 0).mono fun n hn => by simpa using hn.ne'⟩)).congr'
    ((eventually_gt_atTop 0).mono fun n hn => ?_)
  simp

/-- **The length of a horocycle.**  One period of the lift of the horocycle of length `h`, the
curve `t ↦ g • (t + i / h)` for `t` between `0` and `1`, has the hyperbolic length `h`. -/
theorem eVariationOn_period (g : SL(2, ℝ)) :
    eVariationOn (fun t => g • point hh t) (Icc 0 1) = ENNReal.ofReal h := by
  apply le_antisymm
  · have hL : LipschitzWith h.toNNReal fun t => g • point hh t := by
      refine LipschitzWith.of_dist_le_mul fun s t => ?_
      rw [dist_smul, dist_point, Real.dist_eq, Real.coe_toNNReal h hh.le]
      have := Real.self_le_sinh_iff.2 (Real.arsinh_nonneg_iff.2
        (show 0 ≤ h * |s - t| / 2 by positivity))
      rw [Real.sinh_arsinh] at this
      linarith
    refine ((hL.lipschitzOnWith (s := univ)).comp_eVariationOn_le (g := fun t : ℝ => t)
      (s := Icc (0 : ℝ) 1) (mapsTo_univ _ _)).trans ?_
    have := (monotone_id (α := ℝ)).monotoneOn (Icc 0 1) |>.eVariationOn_eq
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    rw [inter_self] at this
    exact (congrArg _ this).trans_le (by simp [ENNReal.ofReal])
  · refine le_of_tendsto (ENNReal.tendsto_ofReal (tendsto_mul_arsinh h)) ?_
    refine (eventually_gt_atTop 0).mono fun n hn => ?_
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    refine le_trans (le_of_eq ?_) (eVariationOn.sum_le_of_monotoneOn_Icc
      (f := fun t => g • point hh t) (s := Icc (0 : ℝ) 1) (m := 0) (n := n)
      (u := fun i => (i : ℝ) / n)
      (fun i _ j _ hij => div_le_div_of_nonneg_right (Nat.cast_le.2 hij) hn'.le) fun i hi => ?_)
    · have (i : ℕ) : edist (g • point hh ((i + 1 : ℕ) / n)) (g • point hh (i / n)) =
          ENNReal.ofReal (2 * Real.arsinh (h * (1 / n) / 2)) := by
        rw [edist_dist, dist_smul, dist_point, ← sub_div, Nat.cast_succ, add_sub_cancel_left,
          abs_of_pos (one_div_pos.2 hn')]
      simp_rw [this]
      rw [Finset.sum_const, Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul,
        ENNReal.ofReal_mul n.cast_nonneg, ENNReal.ofReal_natCast]
    · exact ⟨by positivity, (div_le_one hn').2 (by exact_mod_cast hi.2)⟩

/-- The lift of the horocycle of length `h` is swept by its periods. -/
theorem range_smul_point (g : SL(2, ℝ)) :
    range (fun t => g • point hh t) = liftedHorocycle g h := by
  rw [liftedHorocycle, ← image_univ, ← image_image (fun z : ℍ => g • z) (point hh)]
  congr 1
  ext z
  exact ⟨by rintro ⟨t, -, rfl⟩; rfl,
    fun hz => ⟨z.re, mem_univ _, UpperHalfPlane.ext (Complex.ext rfl hz.symm)⟩⟩

/-- **Every horocycle centred at the cusp has exactly one length.**  The horocycles centred at the
image of infinity under `g` are the images of the horizontal lines. -/
theorem existsUnique_length (g : SL(2, ℝ)) {c : ℝ} (hc : 0 < c) :
    ∃! h : ℝ, 0 < h ∧ (fun z : ℍ => g • z) '' {z | z.im = c} = liftedHorocycle g h := by
  refine ⟨1 / c, ⟨one_div_pos.2 hc, by rw [liftedHorocycle, one_div_one_div]⟩,
    fun h ⟨_, h'⟩ => ?_⟩
  have := (image_injective.2 (MulAction.injective g) h').le
    (show (⟨⟨0, c⟩, hc⟩ : ℍ).im = c from rfl)
  exact (one_div_one_div h).symm.trans (congrArg _ this.symm)

/-- **The horocycle of a point of the decorated space** at the puncture `q` is a closed curve on
the surface: in a coordinate `g` at the cusp the curve `c` sweeps its lift, is back at the same
point of the surface after time `1`, and has the recorded length in that time. -/
theorem exists_closed_curve {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]
    {ι : S → Sbar} (x : DecoratedSpace ι) {p : ℍ → S} {q : Puncture ι} {g : SL(2, ℝ)}
    (hg : IsCuspCoordinate ι p q g) :
    ∃ c : ℝ → ℍ, range c = liftedHorocycle g (x.horocycleLength q) ∧
      (∀ t, p (c (t + 1)) = p (c t)) ∧
        eVariationOn c (Icc 0 1) = ENNReal.ofReal (x.horocycleLength q) := by
  refine ⟨_, range_smul_point (x.horocycleLength q).2 g, fun t => ?_, eVariationOn_period _ g⟩
  rw [← hg.2.1 (point _ t)]
  congr 2
  exact UpperHalfPlane.ext (Complex.ext (by simp [point, add_comm]) (by simp [point]))

end Checks.Horocycle
