/-
The screens of the turned legs of small crossings.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.CrossingShape

/-!
# The screens of small crossings

For a small radius of the turning all points of the legs of a crossing are where the screen is
smooth, at times of its range; the two legs at the strand are straight at their ends and there
beyond the levels of the runs; and the coupon is small and affine on the screen.

## Main results

* `FurtherProofs.Orbifold.layerScreen_of_coupon`: the screen on the ball of the coupon.
* `FurtherProofs.Orbifold.eventually_screenLegs`: the screen on the legs.
-/

open Set Filter Function Topology RibbonGraphB DefectTQFT FieldTheoryResults.Orbifold
open DefectTQFT.DualModel (leg)
open TangleB (spaceEquiv)
open scoped ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

variable {g : ℕ}

/-- The sign of a tetrahedron makes its coupon the right way up. -/
theorem outward_layerPositive (x : RegionIndex g) (c : Bool) :
    outward (layerPositive x c) = -(outward c * outward x.isLeft) := by
  rcases x with _ | _ <;> cases c <;> simp [layerPositive, outward]

/-- **The screen on the ball of the coupon.** -/
theorem layerScreen_of_coupon {above i : Bool} {K r lam : ℝ} {R : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (h : IsCrossingTwist above i K r lam R) {p : ℝ × ℝ × ℝ} (hp : ‖spaceEquiv p‖ ≤ 17 / 40) :
    layerScreen above (R p) = (lam * (p.1 - p.2.1), lam * (outward i * (p.1 + p.2.1)),
      lam * (outward i * p.2.2) + outward i * K * (lam * (outward i * (p.1 + p.2.1)))) := by
  have h' := h.coupon p hp
  simp only [poleChart_apply, couponChart_apply, poleScreen, Prod.smul_mk, smul_eq_mul,
    Prod.mk.injEq] at h'
  obtain ⟨h₁, h₂, h₃⟩ := h'
  rw [layerScreen_apply]
  refine Prod.ext h₁ (Prod.ext h₂ ?_)
  simp only
  rw [h₂] at h₃
  linarith

/-- **The screen on the legs of a small crossing.** -/
theorem eventually_screenLegs (g : ℕ) {K e : ℝ} (hK : 1 ≤ K) (he : 0 < e) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (x : RegionIndex g) {lam : ℝ} {R : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ},
      IsUprightTwist (regionAbove x) x.isLeft K r lam R →
      lam ≤ e ∧
      (∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
        |(layerScreen (regionAbove x) (R (leg j t))).2.1| <
            1 + outward (regionAbove x) * (layerScreen (regionAbove x) (R (leg j t))).1 ∧
          (layerScreen (regionAbove x) (R (leg j t))).2.2 ∈ Icc (-(1 / 4) : ℝ) (1 / 12) ∧
          (j = freshLeg x → (layerScreen (regionAbove x) (R (leg j t))).2.2 ≤ 1 / 100)) ∧
      (∀ j, j = oldLeg x ∨ j = freshLeg x → ∀ t ∈ Icc (19 / 20 : ℝ) 1,
        (screenPoint x id (layerScreen (regionAbove x) (R (leg j t)))).2.1 = rayPlace (.inl x) ∧
          (j = oldLeg x → 1 / 24 < (layerScreen (regionAbove x) (R (leg j t))).2.2) ∧
          (j = freshLeg x → (layerScreen (regionAbove x) (R (leg j t))).2.2 < -(1 / 24))) ∧
      ∀ p, ‖spaceEquiv p‖ ≤ 17 / 40 → ‖layerScreen (regionAbove x) (R p)‖ < 1 / 100 := by
  have hlim : ∀ a b : ℝ, 0 < b → ∀ᶠ u in 𝓝[>] (0 : ℝ), a * u < b := fun a b hb =>
    ((continuous_const.mul continuous_id).continuousAt.eventually
      (eventually_lt_nhds (by simpa using hb))).filter_mono nhdsWithin_le_nhds
  obtain ⟨C₀, hC₀, hchart⟩ := exists_bound_poleChart K
  obtain ⟨C, -, htw⟩ := exists_twistRadius hK
  filter_upwards [hlim (3 * C₀) e he, hlim (2 * C) (1 / 100) (by norm_num),
    hlim (2 * (6 * C₀ ^ 2)) (1 / 100) (by norm_num), self_mem_nhdsWithin]
    with r hre hrC hrC₀ (hr : 0 < r) x lam R hR
  have hchart' := hchart (regionAbove x) x.isLeft
  refine ⟨(lam_le hR.toIsCrossingTwist hK (fun q => (hchart' q).2) hC₀.le).trans hre.le,
    fun j t ht => ?_, fun j hj t ht => ?_, fun p hp => ?_⟩
  · rcases (htw hR.toIsCrossingTwist hr).2 j t ht with h | ⟨d, hd, -, -, -, -, -, e₁, -⟩
    · have hn : ‖layerScreen (regionAbove x) (R (leg j t))‖ < 1 / 100 :=
        ((norm_layerScreen_le _ _).trans (by linarith)).trans_lt hrC
      set z := layerScreen (regionAbove x) (R (leg j t))
      have h₁ : |z.1| < 1 / 100 := (norm_fst_le z).trans_lt hn
      have h₂ : |z.2.1| < 1 / 100 := ((norm_fst_le z.2).trans (norm_snd_le z)).trans_lt hn
      have h₃ : |z.2.2| < 1 / 100 := ((norm_snd_le z.2).trans (norm_snd_le z)).trans_lt hn
      obtain ⟨a₁, b₁⟩ := abs_lt.1 h₁
      obtain ⟨a₃, b₃⟩ := abs_lt.1 h₃
      refine ⟨?_, ⟨by linarith, by linarith⟩, fun _ => b₃.le⟩
      cases regionAbove x <;> simp only [outward, Bool.false_eq_true, if_false, if_true] <;>
        linarith
    · obtain ⟨hden, hP, hW⟩ := layerScreen_smul_rayDir (regionAbove x) j ⟨hd.1.le, hd.2⟩
      rw [← e₁] at hden hP hW
      refine ⟨by linarith, hW, fun hj => ?_⟩
      subst hj
      have h := poleScreen_eq_layerScreen x K (rayDir (freshLeg x))
      rw [poleScreen_rayDir_fresh, Prod.mk.injEq] at h
      rw [e₁, map_smul]
      simp only [Prod.smul_snd, smul_eq_mul]
      nlinarith [hd.1, h.1, h.2, h.2.trans (by rw [← h.1, mul_zero, sub_zero])]
  · have hd : 1 / 4 ≤ legDistance t := by simp only [legDistance]; linarith [ht.1]
    have hray : leg j t = legDistance t • rayDir j := leg_eq_ray j (by linarith [ht.1]) hd
    have hfix : R (leg j t) = legDistance t • rayDir j := by
      rw [hR.fixed (leg j t) ?_, hray]
      rw [hray, map_smul, norm_smul, norm_rayDir, Real.norm_of_nonneg (by linarith)]
      have h2 : (7 / 5 : ℝ) ≤ Real.sqrt 2 := (Real.le_sqrt' (by norm_num)).2 (by norm_num)
      refine le_trans (by norm_num) (mul_le_mul (show (1 / 20 + 17 / 60 * (19 / 20) : ℝ) ≤
        legDistance t by simp only [legDistance]; linarith [ht.1]) h2 (by norm_num) (by linarith))
    have hd' : legDistance t ∈ Icc (0 : ℝ) (1 / 3) := by
      simp only [legDistance, mem_Icc]
      constructor <;> linarith [ht.1, ht.2]
    refine ⟨by rw [hfix, map_smul]; exact ((crossingRay_side x hd').1 j hj).1, fun e => ?_,
      fun e => ?_⟩ <;> subst e <;> rw [hfix, map_smul] <;>
        simp only [Prod.smul_snd, smul_eq_mul]
    · have h := poleScreen_eq_layerScreen x K (rayDir (oldLeg x))
      rw [poleScreen_rayDir_old, Prod.mk.injEq] at h
      rw [← h.1, mul_zero, sub_zero] at h
      rw [← h.2]
      simp only [legDistance]
      linarith [ht.1]
    · have h := poleScreen_eq_layerScreen x K (rayDir (freshLeg x))
      rw [poleScreen_rayDir_fresh, Prod.mk.injEq] at h
      rw [← h.1, mul_zero, sub_zero] at h
      rw [← h.2]
      simp only [legDistance]
      linarith [ht.1]
  · exact ((norm_layerScreen_le _ _).trans (mul_le_mul_of_nonneg_left
      (norm_le_of_coupon hR.toIsCrossingTwist hK hchart' hC₀.le hp) (by norm_num))).trans_lt
        (by linarith)

end FurtherProofs.Orbifold

end
