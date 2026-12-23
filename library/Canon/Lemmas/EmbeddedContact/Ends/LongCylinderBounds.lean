/-
Bounds for long holomorphic cylinders near a closed orbit.
-/
import Canon.Lemmas.EmbeddedContact.Ends.GradientBound
import Canon.Lemmas.EmbeddedContact.Ends.Interpolation

/-!
# Bounds for long holomorphic cylinders

A holomorphic cylinder close to the cylinder over a closed orbit has bounds on all derivatives away
from its ends, which depend on the distance from the ends alone.

## Main definitions

* `EmbeddedContact.Ends.IsLongCylinder K ε R u`: `u` is a holomorphic cylinder of heights between
  `-R` and `R`, close to the cylinder over the orbit.

## Main results

* `EmbeddedContact.Ends.exists_norm_iteratedFDeriv_long_le`: **the bounds on a cylinder**.
* `EmbeddedContact.Ends.exists_norm_fderiv_angle_sub_le`: the derivative in the angle is close to
  that of the cylinder over the orbit.
-/

open Set Metric FloerAnalysis Topology
open scoped ContDiff

noncomputable section

namespace EmbeddedContact.Ends

/-- The map `u` of the cylinder of heights between `-R` and `R`, read on its universal cover, is
holomorphic and closer than `ε` to the cylinder over the orbit. -/
structure IsLongCylinder (K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) (ε R : ℝ)
    (u : ℝ × ℝ → ℝ × ℝ × ℂ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ u {z | |z.1| < R}
  holomorphic (z : ℝ × ℝ) : |z.1| < R → fderiv ℝ u z (1, 0) + K (u z).2 (fderiv ℝ u z (0, 1)) = 0
  map_add_one (s t : ℝ) : |s| < R → u (s, t + 1) = u (s, t) + (0, 1, 0)
  abs_sub_le (z : ℝ × ℝ) : |z.1| < R → |(u z).2.1 - z.2| ≤ ε ∧ ‖(u z).2.2‖ ≤ ε

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ}

theorem IsLongCylinder.mono {ε ε' R : ℝ} {u : ℝ × ℝ → ℝ × ℝ × ℂ} (h : IsLongCylinder K ε R u)
    (hε : ε ≤ ε') : IsLongCylinder K ε' R u where
  contDiffOn := h.contDiffOn
  holomorphic := h.holomorphic
  map_add_one := h.map_add_one
  abs_sub_le z hz := (h.abs_sub_le z hz).imp (·.trans hε) (·.trans hε)

variable (hK : IsTubeStructure K)
include hK

/-- **The derivatives at the centre of a disc** of holomorphic maps with bounded gradient. -/
theorem exists_norm_iteratedFDeriv_ball_le {r : ℝ} (hr : 0 < r) (L : ℝ) (n : ℕ) :
    ∃ C, ∀ (z₀ : ℝ × ℝ) (u : ℝ × ℝ → ℝ × ℝ × ℂ), ContDiffOn ℝ ∞ u (ball z₀ r) →
      (∀ z ∈ ball z₀ r, fderiv ℝ u z (1, 0) + K (u z).2 (fderiv ℝ u z (0, 1)) = 0) →
      (∀ z ∈ ball z₀ r, ‖fderiv ℝ u z‖ ≤ L) → ‖(u z₀).2.2‖ ≤ 1 →
      ‖iteratedFDeriv ℝ (n + 1) u z₀‖ ≤ C := by
  have hL (L : ℝ) (hL0 : 0 ≤ L) : HasUniformDerivBounds ⊤ (fun v : {v : ℝ × ℝ → ℝ × ℝ × ℂ //
      ContDiffOn ℝ ∞ v (ball 0 r) ∧
      (∀ z ∈ ball (0 : ℝ × ℝ) r, fderiv ℝ v z (1, 0) + K (v z).2 (fderiv ℝ v z (0, 1)) = 0) ∧
      (∀ z ∈ ball (0 : ℝ × ℝ) r, ‖fderiv ℝ v z‖ ≤ L) ∧ MapsTo v (ball 0 r) (ball 0 (L * r + 2))} =>
        v.1) (closedBall 0 (r / 2)) :=
    hasUniformDerivBounds_interior (A := fun _ x => K x.2.2) (B := fun _ _ => 0) isOpen_ball
      (convex_ball 0 _) isBounded_ball (half_pos hr) (half_lt_self hr)
      (.of_contDiffOn_isCompact (t := univ) (K := closedBall 0 r ×ˢ closedBall 0 (L * r + 2))
        (hK.contDiff.comp (contDiff_snd.comp contDiff_snd)).contDiffOn uniqueDiffOn_univ
        ((isCompact_closedBall 0 r).prod (isCompact_closedBall 0 _)) (subset_univ _)
        (prod_mono ball_subset_closedBall ball_subset_closedBall)
        (isOpen_ball.prod isOpen_ball).uniqueDiffOn)
      (.of_const (C := 0) fun _ => by simp) (fun _ _ _ => hK.apply_apply _) (fun v => v.2.1)
      (fun v => v.2.2.2.2) (fun v => v.2.2.2.1) fun v => v.2.2.1
  obtain ⟨C, hC⟩ := (hL |L| (abs_nonneg L)).2 (n + 1) le_top
  refine ⟨C, fun z₀ u hu he hd hw => ?_⟩
  let c : ℝ × ℝ × ℂ := ((u z₀).1, ⌊(u z₀).2.1⌋, 0)
  have hz₀ := mem_ball_self (x := z₀) hr
  have hball {z : ℝ × ℝ} (hz : z ∈ ball (0 : ℝ × ℝ) r) : z₀ + z ∈ ball z₀ r := by
    simpa [mem_ball, dist_eq_norm] using hz
  have h1 : fderiv ℝ (fun z => u (z₀ + z) - c) = fun z => fderiv ℝ u (z₀ + z) := funext fun z => by
    rw [fderiv_sub_const, fderiv_comp_add_left]
  have h2 (z : ℝ × ℝ × ℂ) : K (z - c).2 = K z.2 := by
    rw [← hK.sub_int ⌊(u z₀).2.1⌋ z.2.1]
    exact congrArg K (Prod.ext rfl (sub_zero _))
  have h3 : ‖u z₀ - c‖ ≤ 1 := by
    simp only [c, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero, sub_zero]
    exact max_le zero_le_one (max_le ((Real.norm_of_nonneg (Int.fract_nonneg _)).trans_le
      (Int.fract_lt_one _).le) hw)
  have hv : ContDiffOn ℝ ∞ (fun z => u (z₀ + z) - c) (ball 0 r) :=
    (hu.comp (contDiff_const.add contDiff_id).contDiffOn fun z hz => hball hz).sub contDiffOn_const
  have h4 : MapsTo (fun z => u (z₀ + z) - c) (ball 0 r) (ball 0 (|L| * r + 2)) := fun z hz => by
    have h4 := (convex_ball z₀ r).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun z hz => (hu.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp))
      (fun z hz => (hd z hz).trans (le_abs_self L)) hz₀ (hball hz)
    rw [add_sub_cancel_left] at h4
    rw [mem_ball_zero_iff] at hz ⊢
    have h5 := norm_add_le (u (z₀ + z) - u z₀) (u z₀ - c)
    rw [sub_add_sub_cancel] at h5
    linarith [mul_le_mul_of_nonneg_left hz.le (abs_nonneg L)]
  have h5 := hC ⟨fun z => u (z₀ + z) - c, hv, fun z hz => by
      simpa only [h1, h2] using he _ (hball hz), fun z hz => by
      simpa only [h1] using (hd _ (hball hz)).trans (le_abs_self L), h4⟩ 0
    (mem_closedBall_self (half_pos hr).le)
  have h6 : ContDiffAt ℝ (n + 1 : ℕ) (fun z => u (z₀ + z) - c) 0 :=
    (hv.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr))).of_le (WithTop.coe_le_coe.2 le_top)
  rwa [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_convex (convex_closedBall _ _)
    ⟨0, ball_subset_interior_closedBall (mem_ball_self (half_pos hr))⟩) h6
      (mem_closedBall_self (half_pos hr).le), ← norm_iteratedFDeriv_fderiv, h1,
        iteratedFDeriv_comp_add_left, add_zero, norm_iteratedFDeriv_fderiv] at h5

/-- **The bounds on a cylinder**: the derivatives away from the ends. -/
theorem exists_norm_iteratedFDeriv_long_le : ∃ ε > 0, ∀ (n : ℕ) (c : ℝ), 0 < c →
    ∃ C, ∀ (R : ℝ) (u : ℝ × ℝ → ℝ × ℝ × ℂ), IsLongCylinder K ε R u →
      ∀ z, c ≤ R - |z.1| → ‖iteratedFDeriv ℝ (n + 1) u z‖ ≤ C := by
  obtain ⟨ε, hε, C₀, h⟩ := exists_norm_fderiv_le hK
  refine ⟨min (ε / 4) 1, by positivity, fun n c hc => ?_⟩
  set r := min (c / 2) (min (ε / 2) 1) with hr
  have hr0 : 0 < r := by positivity
  obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_ball_le hK hr0 (C₀ / r) n
  refine ⟨C, fun R u hu z hz => ?_⟩
  have h1 {y x : ℝ × ℝ} (hx : x ∈ ball y r) : |x.1| < |y.1| + c / 2 ∧ |x.2 - y.2| ≤ ε / 2 := by
    rw [mem_ball_iff_norm, Prod.norm_def, max_lt_iff] at hx
    have h1 := abs_sub_abs_le_abs_sub x.1 y.1
    have h2 : |x.1 - y.1| < r := hx.1
    have h3 : |x.2 - y.2| < r := hx.2
    have h4 : r ≤ c / 2 := min_le_left _ _
    have h5 : r ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
    constructor <;> linarith
  have hε4 : min (ε / 4) 1 ≤ ε / 4 := min_le_left _ _
  have hd (y : ℝ × ℝ) (hy : y ∈ ball z r) : ‖fderiv ℝ u y‖ ≤ C₀ / r := by
    have h2 (x : ℝ × ℝ) (hx : x ∈ ball y r) : |x.1| < R := by linarith [(h1 hx).1, (h1 hy).1]
    refine h r y u hr0 ((min_le_right _ _).trans (min_le_right _ _)) (hu.contDiffOn.mono h2)
      (fun x hx => hu.holomorphic x (h2 x hx)) fun x hx => ?_
    have h3 := hu.abs_sub_le x (h2 x hx)
    have h4 := hu.abs_sub_le y (h2 y (mem_ball_self hr0))
    refine ⟨?_, by linarith⟩
    rw [show (u x).2.1 - (u y).2.1 = (u x).2.1 - x.2 + (x.2 - y.2) - ((u y).2.1 - y.2) by ring]
    linarith [abs_sub ((u x).2.1 - x.2 + (x.2 - y.2)) ((u y).2.1 - y.2),
      abs_add_le ((u x).2.1 - x.2) (x.2 - y.2), (h1 hx).2]
  have h2 (x : ℝ × ℝ) (hx : x ∈ ball z r) : |x.1| < R := by linarith [(h1 hx).1]
  exact hC z u (hu.contDiffOn.mono h2) (fun x hx => hu.holomorphic x (h2 x hx)) hd
    ((hu.abs_sub_le z (h2 z (mem_ball_self hr0))).2.trans (min_le_right _ _))

/-- **The derivative in the angle** is close to that of the cylinder over the orbit. -/
theorem exists_norm_fderiv_angle_sub_le {η c : ℝ} (hη : 0 < η) (hc : 0 < c) :
    ∃ ε > 0, ∀ (R : ℝ) (u : ℝ × ℝ → ℝ × ℝ × ℂ), IsLongCylinder K ε R u →
      ∀ z, c ≤ R - |z.1| → ‖fderiv ℝ u z (0, 1) - (0, 1, 0)‖ ≤ η := by
  obtain ⟨ε₀, hε₀, hB⟩ := exists_norm_iteratedFDeriv_long_le hK
  obtain ⟨B₀, hB₀⟩ := hB 0 (c / 2) (half_pos hc)
  obtain ⟨B₁, hB₁⟩ := hB 1 (c / 2) (half_pos hc)
  obtain ⟨ε₁, hε₁, hKε⟩ := hK.exists_norm_sub_le (η := η / (2 * (|B₀| + 1))) (by positivity)
  set h := min (c / 2) (η / (4 * (|B₁| + 1))) with hh
  have hh0 : 0 < h := by positivity
  refine ⟨min ε₀ (min ε₁ (η * h / 8)), by positivity, fun R u hu z hz => ?_⟩
  have hu0 := hu.mono (min_le_left _ _)
  have hball (y : ℝ × ℝ) (hy : y ∈ closedBall z h) : c / 2 ≤ R - |y.1| := by
    rw [mem_closedBall_iff_norm, Prod.norm_def, max_le_iff] at hy
    have h1 : |y.1 - z.1| ≤ h := hy.1
    linarith [abs_sub_abs_le_abs_sub y.1 z.1, min_le_left (c / 2) (η / (4 * (|B₁| + 1)))]
  have hopen : IsOpen {y : ℝ × ℝ | |y.1| < R} := isOpen_lt (by fun_prop) continuous_const
  have hu1 (y : ℝ × ℝ) (hy : |y.1| < R) : ContDiffAt ℝ ∞ u y :=
    hu.contDiffOn.contDiffAt (hopen.mem_nhds hy)
  let L := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ)
  let M := (ContinuousLinearMap.inl ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hd (y : ℝ × ℝ) (hy : |y.1| < R) :
      HasFDerivAt (fun y => (u y).2 - M y) (L.comp (fderiv ℝ u y) - M) y :=
    (L.hasFDerivAt.comp y ((hu1 y hy).differentiableAt (by simp)).hasFDerivAt).sub M.hasFDerivAt
  have h1 : ‖L.comp (fderiv ℝ u z) - M‖ ≤ η / 2 := by
    rw [← (hd z (by linarith)).fderiv]
    refine (norm_fderiv_le_of_second (A := η * h / 8) (B := |B₁|) hh0 (fun y hy => ?_)
      (fun y hy => ?_) fun y hy => ?_).trans ?_
    · have := hball y hy
      exact ((hu1 y (by linarith)).snd.sub M.contDiff.contDiffAt).of_le
        (WithTop.coe_le_coe.2 le_top)
    · have h1 := hu.abs_sub_le y (by linarith [hball y hy])
      have h2 : min ε₀ (min ε₁ (η * h / 8)) ≤ η * h / 8 :=
        (min_le_right _ _).trans (min_le_right _ _)
      refine max_le (h1.1.trans h2) ?_
      rw [show ((u y).2 - M y).2 = (u y).2.2 from sub_zero _]
      exact h1.2.trans h2
    · have h1 : fderiv ℝ (fun y => (u y).2 - M y) =ᶠ[𝓝 y] fun y => L.comp (fderiv ℝ u y) - M := by
        filter_upwards [hopen.mem_nhds (show |y.1| < R by linarith [hball y hy])] with y hy
          using (hd y hy).fderiv
      have h2 : DifferentiableAt ℝ (fderiv ℝ u) y :=
        ((hu1 y (by linarith [hball y hy])).fderiv_right (m := 1)
          (WithTop.coe_le_coe.2 le_top)).differentiableAt one_ne_zero
      have h3 := hB₁ R u hu0 y (hball y hy)
      rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h3
      rw [h1.fderiv_eq, fderiv_sub_const]
      have h4 := ((ContinuousLinearMap.compL ℝ (ℝ × ℝ) _ _ L).hasFDerivAt.comp y
        h2.hasFDerivAt).fderiv
      have h5 : ‖ContinuousLinearMap.compL ℝ (ℝ × ℝ) _ _ L‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => (L.opNorm_comp_le v).trans
          (mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_snd_le ..) (norm_nonneg v))
      refine (congrArg norm h4).trans_le ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
      exact (mul_le_of_le_one_left (norm_nonneg _) h5).trans (h3.trans (le_abs_self B₁))
    · have h1 : |B₁| * h ≤ η / 4 := by
        refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg B₁)).trans ?_
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [abs_nonneg B₁]
      have h2 : 2 * (η * h / 8) / h = η / 4 := by
        field_simp
        norm_num
      linarith
  set d := fderiv ℝ u z with hdef
  have h2 : d (0, 1) = K (u z).2 (d (1, 0)) := by
    rw [eq_neg_of_add_eq_zero_left (hu.holomorphic z (by linarith)), map_neg, hK.apply_apply,
      neg_neg]
  have h3 (v : ℝ × ℝ) (hv : ‖v‖ ≤ 1) : ‖(d v).2 - (v.2, 0)‖ ≤ η / 2 :=
    (L.comp d - M).le_of_opNorm_le_of_le h1 hv |>.trans_eq (mul_one _)
  have h4 := hB₀ R u hu0 z (by linarith)
  rw [norm_iteratedFDeriv_one] at h4
  have h5 := hKε (u z).2 ((hu.abs_sub_le z (by linarith)).2.trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  refine max_le ?_ ((h3 (0, 1) (by simp)).trans (by linarith))
  have h6 : (d (0, 1) - (0, 1, 0)).1 =
      ((K (u z).2 - K ((u z).2.1, 0)) (d (1, 0))).1 - (d (1, 0)).2.1 := by
    rw [sub_apply, Prod.fst_sub, Prod.fst_sub, hK.apply_fst, h2, sub_zero,
      sub_neg_eq_add, add_sub_cancel_right]
  have h7 : |(d (1, 0)).2.1| ≤ η / 2 := by
    have := (norm_fst_le _).trans (h3 (1, 0) (by simp))
    simpa using this
  have h8 : ‖(K (u z).2 - K ((u z).2.1, 0)) (d (1, 0))‖ ≤ η / 2 := by
    refine (ContinuousLinearMap.le_of_opNorm_le_of_le _ h5
      ((d.le_of_opNorm_le_of_le h4 (x := (1, 0)) (by simp)).trans_eq (mul_one _))).trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [le_abs_self B₀]
  rw [h6]
  exact (norm_sub_le _ _).trans ((add_le_add ((norm_fst_le _).trans h8) h7).trans_eq (add_halves η))

end EmbeddedContact.Ends
