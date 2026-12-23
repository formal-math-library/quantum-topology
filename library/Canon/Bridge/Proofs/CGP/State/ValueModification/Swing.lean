/-
An isotopy of space in the cube that swings the axis onto a given curve.
-/
import Canon.Bridge.Proofs.CGP.State.ValueModification.Model
import Canon.Bridge.Proofs.CGP.State.Realises
import Canon.Lemmas.Analysis.CompactFamilyIsotopy
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Swinging the axis of the cube

The model map carries the straight strand `x = 1` of the box to a curve over the axis of the cube
in the plane of the drawing, which leaves the axis only between the two faces. An isotopy of
space supported in the cube carries the axis onto it, moving a neighbourhood of the axis by
translations in that plane.

## Main definitions

* `CGP.ModelBox.swing`: the distance of the image of the straight strand from the axis.

## Main results

* `CGP.ModelBox.exists_swingIsotopy`: the isotopy.
-/

open Set Filter CompactFamily
open scoped ContDiff Topology
open RibbonGraphB (det3)

noncomputable section

namespace CGP.ModelBox

/-- The distance of the image of the straight strand from the axis at the height `t`. -/
def swing (t : ℝ) : ℝ :=
  horizontal 1 (2 * t) - 1 / 2

/-- The swing is smooth. -/
theorem contDiff_swing : ContDiff ℝ ∞ swing :=
  (contDiff_horizontal.comp (f := fun t : ℝ => (((1 : ℝ), 2 * t) : ℝ × ℝ))
    (contDiff_const.prodMk (contDiff_const.mul contDiff_id))).sub contDiff_const

/-- The straight strand does not swing outside the cube. -/
theorem swing_eq_zero {t : ℝ} (ht : t ≤ 0 ∨ 1 ≤ t) : swing t = 0 := by
  have hc : centre (2 * t) = 1 := by
    rcases ht with h | h
    · rw [centre, spread, Canon.SlicedTangle.swellStep_of_nonpos (u := 3 * (2 * t)) (by linarith),
        Canon.SlicedTangle.swellStep_of_nonpos (u := 3 * (2 * t) - 2) (by linarith),
        Canon.SlicedTangle.swellStep_of_nonpos (u := 3 * (2 * t) - 3) (by linarith),
        Canon.SlicedTangle.swellStep_of_nonpos (u := 3 * (2 * t) - 5) (by linarith)]
      ring
    · rw [centre, spread, Canon.SlicedTangle.swellStep_of_one_le (u := 3 * (2 * t)) (by linarith),
        Canon.SlicedTangle.swellStep_of_one_le (u := 3 * (2 * t) - 2) (by linarith),
        Canon.SlicedTangle.swellStep_of_one_le (u := 3 * (2 * t) - 3) (by linarith),
        Canon.SlicedTangle.swellStep_of_one_le (u := 3 * (2 * t) - 5) (by linarith)]
      ring
  have hs : sheared 1 (2 * t) = 1 / 2 := by
    simp [sheared, hc, stretch_zero]
  rw [swing, horizontal_eq_sheared (by rw [hs]; constructor <;> norm_num), hs, sub_self]

/-- The swing keeps off the faces of the cube. -/
theorem exists_swing_bound : ∃ m : ℝ, 0 ≤ m ∧ m < 1 / 2 ∧ ∀ t, |swing t| ≤ m := by
  obtain ⟨t₀, ht₀, hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
    (nonempty_Icc.2 zero_le_one) contDiff_swing.continuous.abs.continuousOn
  refine ⟨|swing t₀|, abs_nonneg _, ?_, fun t => ?_⟩
  · have h0 := strictMono_horizontal (2 * t₀) (zero_lt_one' ℝ)
    have h1 := strictMono_horizontal (2 * t₀) (show (1 : ℝ) < 3 by norm_num)
    simp only [horizontal_zero, horizontal_three] at h0 h1
    rw [swing, abs_lt]
    constructor <;> linarith
  · by_cases ht : t ∈ Icc (0 : ℝ) 1
    · exact hmax ht
    · rw [swing_eq_zero ((not_and_or.1 ht).imp (fun h => (not_le.1 h).le) fun h => (not_le.1 h).le),
        abs_zero]
      exact abs_nonneg _

/-- The cube. -/
private abbrev box : Set (ℝ × ℝ × ℝ) :=
  Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)

/-- One step of the isotopy is an isotopy. -/
private theorem exists_stepIsotopy {b c : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c)
    (hb0 : ∀ u, u ∉ Icc (0 : ℝ) 1 → b u = 0) (hc0 : ∀ u, u ∉ Icc (0 : ℝ) 1 → c u = 0)
    (hsmall : ∀ u v w, |b u * c w * deriv b v| < 1) :
    ∃ θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, IsIsotopy box θ ∧
      ∀ p, θ 1 p = (p.1, p.2.1 + b p.1 * c p.2.2 * b p.2.1, p.2.2) := by
  let Φ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun s p =>
    (p.1, p.2.1 + s * (b p.1 * c p.2.2 * b p.2.1), p.2.2)
  have hΦ : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℝ × ℝ) => Φ q.1 q.2 := by
    simp only [Φ]
    fun_prop
  have hfix : ∀ s p, p ∉ box → Φ s p = p := by
    intro s p hp
    have h : b p.1 * c p.2.2 * b p.2.1 = 0 := by
      by_contra hne
      simp only [mul_eq_zero, not_or] at hne
      exact hp ⟨not_not.1 fun h => hne.1.1 (hb0 _ h), not_not.1 fun h => hne.2 (hb0 _ h),
        not_not.1 fun h => hne.1.2 (hc0 _ h)⟩
    simp [Φ, h]
  have hline : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u v w,
      0 < 1 + s * (b u * c w * deriv b v) := fun s hs u v w => by
    have h1 := (abs_lt.1 (hsmall u v w)).1
    generalize b u * c w * deriv b v = X at h1 ⊢
    rcases le_total 0 X with h | h
    · nlinarith [mul_nonneg hs.1 h]
    · nlinarith [mul_le_mul_of_nonpos_right hs.2 h]
  have key : ∀ s ∈ Icc (0 : ℝ) 1, Function.Bijective (Φ s) ∧ ∀ p, 0 < (fderiv ℝ (Φ s) p).det := by
    intro s hs
    have hmono : ∀ u w, StrictMono fun v => v + s * (b u * c w * b v) := fun u w =>
      strictMono_of_deriv_pos fun v => by
        have hd : HasDerivAt (fun v => v + s * (b u * c w * b v))
            (1 + s * (b u * c w * deriv b v)) v :=
          (hasDerivAt_id v).add ((((hb.differentiable (by simp) v).hasDerivAt).const_mul _).const_mul s)
        rw [hd.deriv]
        exact hline s hs u v w
    refine ⟨⟨fun p q h => ?_, fun p => ?_⟩, fun p => ?_⟩
    · obtain ⟨u, v, w⟩ := p
      obtain ⟨u', v', w'⟩ := q
      simp only [Φ, Prod.mk.injEq] at h
      obtain ⟨rfl, h2, rfl⟩ := h
      rw [(hmono u w).injective h2]
    · obtain ⟨u, y, w⟩ := p
      have hv : ∀ v, v ∉ Icc (0 : ℝ) 1 → v + s * (b u * c w * b v) = v := fun v hv => by
        simp [hb0 v hv]
      obtain ⟨v, -, h⟩ := intermediate_value_Icc (α := ℝ) (δ := ℝ)
        (f := fun v => v + s * (b u * c w * b v))
        (show min y (-1) ≤ max y 2 by
          linarith [min_le_right y (-1), le_max_right y (2 : ℝ)])
        (continuous_id.add (continuous_const.mul (continuous_const.mul
          hb.continuous))).continuousOn (show y ∈ Icc _ _ by
          rw [hv _ fun h => by linarith [h.1, min_le_right y (-1)],
            hv _ fun h => by linarith [h.2, le_max_right y (2 : ℝ)]]
          exact ⟨min_le_left _ _, le_max_left _ _⟩)
      exact ⟨(u, v, w), by simp [Φ, ← h]⟩
    · have hd : DifferentiableAt ℝ (Φ s) p :=
        ((hΦ.comp (contDiff_prodMk_right s)).differentiable (by simp)) p
      have h1 : HasDerivAt (fun t => Φ s (t, p.2)) (fderiv ℝ (Φ s) p (1, 0, 0)) p.1 :=
        HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => ((t, p.2) : ℝ × ℝ × ℝ)) p.1 hd.hasFDerivAt
          ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
      have h2 : HasDerivAt (fun t => Φ s (p.1, t, p.2.2)) (fderiv ℝ (Φ s) p (0, 1, 0)) p.2.1 :=
        HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => ((p.1, t, p.2.2) : ℝ × ℝ × ℝ)) p.2.1
          hd.hasFDerivAt ((hasDerivAt_const p.2.1 p.1).prodMk
            ((hasDerivAt_id p.2.1).prodMk (hasDerivAt_const p.2.1 p.2.2)))
      have h3 : HasDerivAt (fun t => Φ s (p.1, p.2.1, t)) (fderiv ℝ (Φ s) p (0, 0, 1)) p.2.2 :=
        HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => ((p.1, p.2.1, t) : ℝ × ℝ × ℝ)) p.2.2
          hd.hasFDerivAt ((hasDerivAt_const p.2.2 p.1).prodMk
            ((hasDerivAt_const p.2.2 p.2.1).prodMk (hasDerivAt_id p.2.2)))
      have hb' : ∀ v, HasDerivAt b (deriv b v) v := fun v =>
        (hb.differentiable (by simp) v).hasDerivAt
      have hc' : ∀ v, HasDerivAt c (deriv c v) v := fun v =>
        (hc.differentiable (by simp) v).hasDerivAt
      have e1 := h1.unique ((hasDerivAt_id p.1).prodMk
        ((((((hb' p.1).mul_const (c p.2.2)).mul_const (b p.2.1)).const_mul s).const_add
          p.2.1).prodMk (hasDerivAt_const p.1 p.2.2)))
      have e2 := h2.unique ((hasDerivAt_const p.2.1 p.1).prodMk
        (((hasDerivAt_id p.2.1).add
          (((hb' p.2.1).const_mul (b p.1 * c p.2.2)).const_mul s)).prodMk
            (hasDerivAt_const p.2.1 p.2.2)))
      have e3 := h3.unique ((hasDerivAt_const p.2.2 p.1).prodMk
        ((((((hc' p.2.2).const_mul (b p.1)).mul_const (b p.2.1)).const_mul s).const_add
          p.2.1).prodMk (hasDerivAt_id p.2.2)))
      show 0 < LinearMap.det (fderiv ℝ (Φ s) p).toLinearMap
      rw [det_eq_det3]
      show 0 < det3 (fderiv ℝ (Φ s) p (1, 0, 0)) (fderiv ℝ (Φ s) p (0, 1, 0))
        (fderiv ℝ (Φ s) p (0, 0, 1))
      rw [e1, e2, e3]
      simp only [det3]
      ring_nf
      linarith [hline s hs p.1 p.2.1 p.2.2]
  obtain ⟨hiso, hend⟩ := exists_isIsotopy hΦ (fun p => by simp [Φ])
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) hfix key
  exact ⟨_, hiso, fun p => (hend p).trans (by simp [Φ])⟩

/-- **The axis swung onto the image of the straight strand.** Near the axis the isotopy ends in
translations of the plane of the drawing. -/
theorem exists_swingIsotopy :
    ∃ θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ,
      IsIsotopy (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) θ ∧ ∃ η > (0 : ℝ), ∀ t u, |u| ≤ η →
      θ 1 (1 / 2, 1 / 2 + u, t) = (1 / 2, 1 / 2 + swing t + u, t) := by
  obtain ⟨m, hm, hm2, hd⟩ := exists_swing_bound
  let η : ℝ := (1 / 2 - m) / 3
  have hη : 0 < η := by simp only [η]; linarith
  let B : ContDiffBump (1 / 2 : ℝ) := ⟨m + η, m + 2 * η, by linarith, by linarith⟩
  have hin : ∀ v, |v - 1 / 2| ≤ m + η → B v = 1 := fun v hv =>
    B.one_of_mem_closedBall (by rwa [Metric.mem_closedBall, Real.dist_eq])
  have hout : ∀ v, v ∉ Icc (0 : ℝ) 1 → B v = 0 := fun v hv => by
    refine B.zero_of_le_dist ?_
    rw [Real.dist_eq]
    show m + 2 * η ≤ |v - 1 / 2|
    rcases not_and_or.1 hv with h | h
    · linarith [neg_abs_le (v - 1 / 2), not_le.1 h, le_abs_self (v - 1 / 2),
        (show m + 2 * η ≤ 1 / 2 by simp only [η]; linarith)]
    · linarith [le_abs_self (v - 1 / 2), not_le.1 h,
        (show m + 2 * η ≤ 1 / 2 by simp only [η]; linarith)]
  have hB : ContDiff ℝ ∞ B := B.contDiff
  obtain ⟨L, hL⟩ := (hB.continuous_deriv (by simp)).bounded_above_of_compact_support
    B.hasCompactSupport.deriv
  obtain ⟨n, hn⟩ := exists_nat_gt (max L 1)
  have hn0 : (0 : ℝ) < n := one_pos.trans ((le_max_right L 1).trans_lt hn)
  obtain ⟨θ, hθ, hθ1⟩ := exists_stepIsotopy hB (contDiff_swing.div_const (n : ℝ)) hout
    (fun u hu => by
      simp [swing_eq_zero ((not_and_or.1 hu).imp (fun h => (not_le.1 h).le) fun h =>
        (not_le.1 h).le)])
    fun u v w => by
      have h1 : |B u| ≤ 1 := abs_le.2 ⟨by linarith [B.nonneg (x := u)], B.le_one⟩
      have h2 : |swing w| ≤ 1 := (hd w).trans (by linarith)
      have h3 : |deriv B v| ≤ L := hL v
      rw [abs_mul, abs_mul, abs_div, abs_of_pos hn0]
      calc |B u| * (|swing w| / n) * |deriv B v| ≤ 1 * (1 / n) * L := by gcongr
        _ < 1 := by
          rw [one_mul, one_div, inv_mul_lt_iff₀ hn0, mul_one]
          exact (le_max_left L 1).trans_lt hn
  have hiter : ∀ j : ℕ, j ≤ n → ∃ ϑ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, IsIsotopy box ϑ ∧
      ∀ t u, |u| ≤ η → ϑ 1 (1 / 2, 1 / 2 + u, t) =
        (1 / 2, 1 / 2 + (j : ℝ) * (swing t / n) + u, t) := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨fun _ p => p,
        ⟨contDiff_snd, fun _ => rfl, isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc),
          fun _ _ _ => rfl, fun _ => Function.bijective_id, fun _ p => by
            rw [fderiv_fun_id]; simp [ContinuousLinearMap.det]⟩, fun t u _ => by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨ϑ, hϑ, hv⟩ := ih (by omega)
      refine ⟨_, union_self box ▸ hθ.comp hϑ, fun t u hu => ?_⟩
      show θ 1 (ϑ 1 (1 / 2, 1 / 2 + u, t)) = _
      rw [hv t u hu, hθ1]
      have hjn : (j : ℝ) / n ≤ 1 := by
        rw [div_le_one hn0]
        exact_mod_cast (by omega : j ≤ n)
      have h1 : |(j : ℝ) * (swing t / n)| ≤ m := by
        rw [show (j : ℝ) * (swing t / n) = (j / n : ℝ) * swing t by ring, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ j / n)]
        exact (mul_le_of_le_one_left (abs_nonneg _) hjn).trans (hd t)
      rw [hin (1 / 2) (by rw [sub_self, abs_zero]; linarith),
        hin (1 / 2 + (j : ℝ) * (swing t / n) + u) (by
          rw [show 1 / 2 + (j : ℝ) * (swing t / n) + u - 1 / 2 = j * (swing t / n) + u by ring]
          exact (abs_add_le _ _).trans (add_le_add h1 hu))]
      push_cast
      ring_nf
  obtain ⟨ϑ, hϑ, hv⟩ := hiter n le_rfl
  exact ⟨ϑ, hϑ, η, hη, fun t u hu => by rw [hv t u hu, mul_div_cancel₀ _ hn0.ne']⟩

end CGP.ModelBox

end
