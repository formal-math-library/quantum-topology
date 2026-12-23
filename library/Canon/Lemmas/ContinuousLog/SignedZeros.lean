/-
Counting zeros with signs by continuous logarithms on circles.
-/
import Canon.Lemmas.ContinuousLog.Annulus
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Zeros of a plane map, counted with signs

Let `f` be a continuous map of a disc or of a round annulus to the plane whose zeros are finitely
many interior points at each of which it has an invertible real differential.  The sum of the
signs of the determinants of these differentials is the change of the winding number of `f` from
the inner circle to the outer one; winding numbers are read by continuous logarithms, so that
`f` winds `d` times on a circle about the origin when `p ↦ f p * p ^ (-d)` has one there.

## Main definitions

* `ContinuousLog.planeDet L`: the determinant of a real-linear endomorphism of the plane.
* `ContinuousLog.orientationSign L`: its sign, as an integer.

## Main results

* `ContinuousLog.hasLogOn_mul_zpow_neg_sum`: on a disc.
* `ContinuousLog.exists_winding_annulus`: on an annulus.
-/

open Set Complex Metric Filter Topology
open scoped ComplexConjugate

namespace ContinuousLog

/-- The determinant of a real-linear endomorphism of the plane. -/
noncomputable def planeDet (L : ℂ →L[ℝ] ℂ) : ℝ := (L 1).re * (L I).im - (L 1).im * (L I).re

/-- The sign of the determinant of a real-linear endomorphism of the plane. -/
noncomputable def orientationSign (L : ℂ →L[ℝ] ℂ) : ℤ := SignType.sign (planeDet L)

/-- The complex-linear coefficient of a real-linear endomorphism of the plane. -/
noncomputable def linearPart (L : ℂ →L[ℝ] ℂ) : ℂ := (L 1 - I * L I) / 2

/-- The conjugate-linear coefficient of a real-linear endomorphism of the plane. -/
noncomputable def antiPart (L : ℂ →L[ℝ] ℂ) : ℂ := (L 1 + I * L I) / 2

theorem apply_eq (L : ℂ →L[ℝ] ℂ) (w : ℂ) :
    L w = linearPart L * w + antiPart L * conj w := by
  conv_lhs => rw [show w = w.re • (1 : ℂ) + w.im • I by apply Complex.ext <;> simp]
  rw [map_add, map_smul, map_smul]
  apply Complex.ext <;> simp [linearPart, antiPart] <;> ring

theorem planeDet_eq (L : ℂ →L[ℝ] ℂ) :
    planeDet L = ‖linearPart L‖ ^ 2 - ‖antiPart L‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  simp [planeDet, linearPart, antiPart]
  ring

/-- A map with non-zero determinant vanishes only at zero. -/
theorem apply_ne_zero {L : ℂ →L[ℝ] ℂ} (hL : planeDet L ≠ 0) {w : ℂ} (hw : w ≠ 0) : L w ≠ 0 := by
  intro h
  rw [apply_eq, add_eq_zero_iff_eq_neg] at h
  have h1 := congrArg (fun z : ℂ => ‖z‖ ^ 2) h
  simp only [norm_mul, norm_neg, Complex.norm_conj, mul_pow] at h1
  exact hL ((planeDet_eq L).trans (sub_eq_zero.2
    (mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hw)) h1)))

/-- Near a zero with invertible differential a map is asymptotic to its differential. -/
theorem tendsto_div_differential {f : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} {z : ℂ} (hz : f z = 0)
    (hd : HasFDerivAt f L z) (hL : planeDet L ≠ 0) :
    Tendsto (fun p => f p / L (p - z)) (𝓝[≠] z) (𝓝 1) := by
  obtain ⟨k, -, hk⟩ : ∃ k > (0 : NNReal), AntilipschitzWith k L :=
    L.toLinearMap.exists_antilipschitzWith <| LinearMap.ker_eq_bot'.2 fun w hw =>
      by_contra fun h => apply_ne_zero hL h hw
  have hlo : (fun p => f p - L (p - z)) =o[𝓝[≠] z] fun p => L (p - z) := by
    have h : (fun p => f p - L (p - z)) =o[𝓝[≠] z] fun p => p - z := by
      simpa [hz] using hd.isLittleO.mono nhdsWithin_le_nhds
    refine h.trans_isBigO (Asymptotics.IsBigO.of_bound k (Eventually.of_forall fun p => ?_))
    exact hk.le_mul_norm (map_zero L) (p - z)
  have h1 : Tendsto (fun p => (f p - L (p - z)) / L (p - z) + 1) (𝓝[≠] z) (𝓝 1) := by
    simpa using hlo.tendsto_div_nhds_zero.add_const (1 : ℂ)
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p (hp : p ≠ z)
  rw [sub_div, div_self (apply_ne_zero hL (sub_ne_zero.2 hp))]
  ring

/-- A factor `1 + u` with `‖u‖ < 1` has a continuous logarithm. -/
theorem hasLogOn_one_add {X : Type*} [TopologicalSpace X] {u : X → ℂ} {s : Set X}
    (hu : ContinuousOn u s) (h : ∀ x ∈ s, ‖u x‖ < 1) : HasLogOn (fun x => 1 + u x) s := by
  have hm : ∀ x ∈ s, 1 + u x ∈ slitPlane := fun x hx =>
    Or.inl <| by
      have := (abs_lt.1 ((Complex.abs_re_le_norm (u x)).trans_lt (h x hx))).1
      simp
      linarith
  exact ⟨fun x => Complex.log (1 + u x),
    (continuousOn_const.add hu).clog hm, fun x hx => (exp_log (slitPlane_ne_zero (hm x hx))).symm⟩

/-- On a circle round `z` the map `p ↦ L (p - z)` winds as often as the sign of `L`. -/
theorem hasLogOn_differential_sphere {L : ℂ →L[ℝ] ℂ} (hL : planeDet L ≠ 0) {z : ℂ} {R : ℝ}
    (hz : ‖z‖ < R) :
    HasLogOn (fun p => L (p - z) * p ^ (-orientationSign L)) (sphere 0 R) := by
  have hR : 0 < R := (norm_nonneg z).trans_lt hz
  have hp0 : ∀ p ∈ sphere (0 : ℂ) R, p ≠ 0 := fun p hp => by
    rintro rfl
    simp at hp
    linarith
  have hq : ∀ p ∈ sphere (0 : ℂ) R, p - z ≠ 0 := fun p hp h => by
    rw [sub_eq_zero.1 h, mem_sphere_zero_iff_norm] at hp
    linarith
  have hshift : HasLogOn (fun p => 1 + -(z / p)) (sphere (0 : ℂ) R) :=
    hasLogOn_one_add ((continuousOn_const.div continuousOn_id hp0).neg) fun p hp => by
      rw [norm_neg, norm_div, mem_sphere_zero_iff_norm.1 hp, div_lt_one hR]
      exact hz
  have hconj : HasLogOn (fun p => (R : ℂ) ^ 2 * (1 + -(conj z / conj p))) (sphere (0 : ℂ) R) :=
    (hasLogOn_const (pow_ne_zero 2 (ofReal_ne_zero.2 hR.ne')) _).mul <|
      hasLogOn_one_add ((continuousOn_const.div Complex.continuous_conj.continuousOn
        fun p hp => (map_ne_zero _).2 (hp0 p hp)).neg) fun p hp => by
        rw [norm_neg, norm_div, Complex.norm_conj, Complex.norm_conj,
          mem_sphere_zero_iff_norm.1 hp, div_lt_one hR]
        exact hz
  have hconjSq : ∀ p ∈ sphere (0 : ℂ) R, conj p * p = (R : ℂ) ^ 2 := fun p hp => by
    rw [Complex.conj_mul', mem_sphere_zero_iff_norm.1 hp]
  rcases lt_or_gt_of_ne hL with hneg | hpos
  · have hab : ‖linearPart L‖ < ‖antiPart L‖ := by
      rw [planeDet_eq] at hneg
      nlinarith [norm_nonneg (linearPart L), norm_nonneg (antiPart L)]
    have hb : antiPart L ≠ 0 := fun h => by
      rw [h, norm_zero] at hab
      exact absurd hab (norm_nonneg _).not_gt
    have hu : HasLogOn (fun p => 1 + linearPart L / antiPart L * ((p - z) / conj (p - z)))
        (sphere (0 : ℂ) R) :=
      hasLogOn_one_add (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).div
        (Complex.continuous_conj.comp (continuous_id.sub continuous_const)).continuousOn
          fun p hp => (map_ne_zero _).2 (hq p hp))) fun p hp => by
        rw [norm_mul, norm_div, norm_div, Complex.norm_conj,
          div_self (norm_ne_zero_iff.2 (hq p hp)), mul_one, div_lt_one (norm_pos_iff.2 hb)]
        exact hab
    refine (((hasLogOn_const hb _).mul hu).mul hconj).congr fun p hp => ?_
    have hc : conj p ≠ 0 := (map_ne_zero _).2 (hp0 p hp)
    have hcq : conj (p - z) ≠ 0 := (map_ne_zero _).2 (hq p hp)
    rw [orientationSign, sign_neg hneg, apply_eq, ← hconjSq p hp]
    simp only [SignType.coe_neg_one, neg_neg, zpow_one, map_sub] at hcq ⊢
    field_simp
    ring
  · have hab : ‖antiPart L‖ < ‖linearPart L‖ := by
      rw [planeDet_eq] at hpos
      nlinarith [norm_nonneg (linearPart L), norm_nonneg (antiPart L)]
    have ha : linearPart L ≠ 0 := fun h => by
      rw [h, norm_zero] at hab
      exact absurd hab (norm_nonneg _).not_gt
    have hu : HasLogOn (fun p => 1 + antiPart L / linearPart L * (conj (p - z) / (p - z)))
        (sphere (0 : ℂ) R) :=
      hasLogOn_one_add (continuousOn_const.mul ((Complex.continuous_conj.comp
        (continuous_id.sub continuous_const)).continuousOn.div
          (continuousOn_id.sub continuousOn_const) hq)) fun p hp => by
        rw [norm_mul, norm_div, norm_div, Complex.norm_conj,
          div_self (norm_ne_zero_iff.2 (hq p hp)), mul_one, div_lt_one (norm_pos_iff.2 ha)]
        exact hab
    refine (((hasLogOn_const ha _).mul hu).mul hshift).congr fun p hp => ?_
    have hp' := hp0 p hp
    have hq' := hq p hp
    rw [orientationSign, sign_pos hpos, apply_eq]
    simp only [SignType.coe_one, zpow_neg, zpow_one]
    field_simp
    ring

/-- Dividing by the differentials leaves a continuous function without zeros. -/
theorem exists_eq_prod_mul {S : Set ℂ} {f : ℂ → ℂ} (hf : ContinuousOn f S) (Z : Finset ℂ)
    (hz : ∀ p ∈ S, f p = 0 → p ∈ Z) (L : ℂ → ℂ →L[ℝ] ℂ)
    (hZ : ∀ z ∈ Z, f z = 0 ∧ HasFDerivAt f (L z) z ∧ planeDet (L z) ≠ 0) :
    ∃ g : ℂ → ℂ, ContinuousOn g S ∧ (∀ p ∈ S, g p ≠ 0) ∧
      ∀ p ∈ S, f p = (∏ z ∈ Z, L z (p - z)) * g p := by
  classical
  let g : ℂ → ℂ := fun p => if p ∈ Z then (∏ z ∈ Z.erase p, L z (p - z))⁻¹
    else f p / ∏ z ∈ Z, L z (p - z)
  have hne : ∀ (T : Finset ℂ) p, T ⊆ Z → p ∉ T → ∏ z ∈ T, L z (p - z) ≠ 0 := fun T p hT hp =>
    Finset.prod_ne_zero_iff.2 fun z hz' =>
      apply_ne_zero (hZ z (hT hz')).2.2 (sub_ne_zero.2 fun h => hp (h ▸ hz'))
  refine ⟨g, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · by_cases hpZ : p ∈ Z
    · have hev : ∀ᶠ q in 𝓝[≠] p, q ∉ Z := by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          ((Z.erase p).finite_toSet.isClosed.isOpen_compl.mem_nhds
            (show p ∉ ((Z.erase p : Finset ℂ) : Set ℂ) by simp))] with q (hq : q ≠ p) hq' hqZ
        exact hq' (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hq, hqZ⟩))
      have h1 : Tendsto (fun q => f q / L p (q - p) * (∏ z ∈ Z.erase p, L z (q - z))⁻¹)
          (𝓝[≠] p) (𝓝 (g p)) := by
        simp only [g, if_pos hpZ]
        have hc : ContinuousAt (fun q => (∏ z ∈ Z.erase p, L z (q - z))⁻¹) p :=
          ContinuousAt.inv₀ (by fun_prop) (hne _ p (Finset.erase_subset _ _) (by simp))
        simpa using (tendsto_div_differential (hZ p hpZ).1 (hZ p hpZ).2.1 (hZ p hpZ).2.2).mul
          (hc.tendsto.mono_left nhdsWithin_le_nhds)
      refine (continuousWithinAt_compl_self.1 ?_).continuousWithinAt
      refine h1.congr' (hev.mono fun q hq => ?_)
      simp only [g, if_neg hq, ← Finset.mul_prod_erase Z _ hpZ]
      rw [div_mul_eq_div_div, div_eq_mul_inv (f q / _)]
    · have hev : ∀ᶠ q in 𝓝[S] p, q ∉ Z :=
        mem_nhdsWithin_of_mem_nhds (Z.finite_toSet.isClosed.isOpen_compl.mem_nhds hpZ)
      refine (ContinuousWithinAt.div (g := fun q => ∏ z ∈ Z, L z (q - z)) (hf p hp)
        (Continuous.continuousWithinAt (by fun_prop)) (hne Z p subset_rfl hpZ)).congr_of_eventuallyEq (hev.mono fun q hq => ?_) ?_
      · simp only [g, if_neg hq]; rfl
      · simp only [g, if_neg hpZ]; rfl
  · by_cases hpZ : p ∈ Z
    · simpa [g, hpZ] using hne _ p (Finset.erase_subset _ _) (by simp)
    · simp only [g, if_neg hpZ]
      exact div_ne_zero (fun h => hpZ (hz p hp h)) (hne Z p subset_rfl hpZ)
  · by_cases hpZ : p ∈ Z
    · rw [(hZ p hpZ).1, Finset.prod_eq_zero hpZ (by simp), zero_mul]
    · simp only [g, if_neg hpZ]
      exact (mul_div_cancel₀ _ (hne Z p subset_rfl hpZ)).symm

/-- The product of the differentials winds `∑ signs` times on a circle round all their zeros. -/
theorem hasLogOn_prod_differential_sphere (Z : Finset ℂ) (L : ℂ → ℂ →L[ℝ] ℂ) {R : ℝ} (hR : 0 < R)
    (hZ : ∀ z ∈ Z, ‖z‖ < R ∧ planeDet (L z) ≠ 0) :
    HasLogOn (fun p => (∏ z ∈ Z, L z (p - z)) * p ^ (-∑ z ∈ Z, orientationSign (L z)))
      (sphere 0 R) := by
  refine (hasLogOn_prod Z fun z hz =>
    hasLogOn_differential_sphere (hZ z hz).2 (hZ z hz).1).congr fun p hp => ?_
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hp
    linarith
  rw [Finset.prod_mul_distrib, ← Finset.sum_neg_distrib]
  congr 1
  classical
  induction Z using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ hp0,
      ih fun z hz => hZ z (Finset.mem_insert_of_mem hz)]

/-- **On a disc** the winding number on the boundary is the signed number of zeros. -/
theorem hasLogOn_mul_zpow_neg_sum {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (hf : ContinuousOn f (closedBall 0 R)) (Z : Finset ℂ) (hZR : ∀ z ∈ Z, ‖z‖ < R)
    (hz : ∀ p ∈ closedBall 0 R, f p = 0 → p ∈ Z) (L : ℂ → ℂ →L[ℝ] ℂ)
    (hZ : ∀ z ∈ Z, f z = 0 ∧ HasFDerivAt f (L z) z ∧ planeDet (L z) ≠ 0) :
    HasLogOn (fun p => f p * p ^ (-∑ z ∈ Z, orientationSign (L z))) (sphere 0 R) := by
  obtain ⟨g, hg, hg0, hfg⟩ := exists_eq_prod_mul hf Z hz L hZ
  refine (((hasLogOn_of_isCompact_convex (isCompact_closedBall 0 R) (convex_closedBall 0 R) hg
    hg0).mono sphere_subset_closedBall).mul
      (hasLogOn_prod_differential_sphere Z L hR fun z hz' => ⟨hZR z hz', (hZ z hz').2.2⟩)).congr
        fun p hp => ?_
  rw [hfg p (sphere_subset_closedBall hp)]
  ring

/-- **On an annulus** the winding numbers on the two circles differ by the signed number of
zeros. -/
theorem exists_winding_annulus {r R : ℝ} (hr : 0 < r) (hrR : r < R) {f : ℂ → ℂ}
    (hf : ContinuousOn f (closedBall 0 R \ ball 0 r)) (Z : Finset ℂ)
    (hZR : ∀ z ∈ Z, r < ‖z‖ ∧ ‖z‖ < R)
    (hz : ∀ p ∈ closedBall (0 : ℂ) R \ ball 0 r, f p = 0 → p ∈ Z) (L : ℂ → ℂ →L[ℝ] ℂ)
    (hZ : ∀ z ∈ Z, f z = 0 ∧ HasFDerivAt f (L z) z ∧ planeDet (L z) ≠ 0) :
    ∃ k : ℤ, HasLogOn (fun p => f p * p ^ (-k)) (sphere 0 r) ∧
      HasLogOn (fun p => f p * p ^ (-(k + ∑ z ∈ Z, orientationSign (L z)))) (sphere 0 R) := by
  obtain ⟨g, hg, hg0, hfg⟩ := exists_eq_prod_mul hf Z hz L hZ
  obtain ⟨k, hk⟩ := exists_zpow_hasLogOn_annulus (isCompact_closedBall (0 : ℂ) R)
    (convex_closedBall 0 R) hr (closedBall_subset_closedBall hrR.le) hg hg0
  have hsR : sphere (0 : ℂ) R ⊆ closedBall 0 R \ ball 0 r := fun p hp =>
    ⟨sphere_subset_closedBall hp, fun h => by
      rw [mem_ball, mem_sphere.1 hp] at h
      linarith⟩
  have hsr : sphere (0 : ℂ) r ⊆ closedBall 0 R \ ball 0 r := fun p hp =>
    ⟨closedBall_subset_closedBall hrR.le (sphere_subset_closedBall hp),
      fun h => (mem_ball.1 h).ne (mem_sphere.1 hp)⟩
  refine ⟨k, ?_, ?_⟩
  · have hin : HasLogOn (fun p => ∏ z ∈ Z, L z (p - z)) (closedBall (0 : ℂ) r) :=
      hasLogOn_of_isCompact_convex (isCompact_closedBall 0 r) (convex_closedBall 0 r)
        (Continuous.continuousOn (by fun_prop)) fun p hp =>
          Finset.prod_ne_zero_iff.2 fun z hz' => apply_ne_zero (hZ z hz').2.2 <|
            sub_ne_zero.2 fun h => (hZR z hz').1.not_ge (by simpa [h] using hp)
    refine ((hk.mono hsr).mul (hin.mono sphere_subset_closedBall)).congr fun p hp => ?_
    rw [hfg p (hsr hp), sub_zero]
    ring
  · refine ((hk.mono hsR).mul (hasLogOn_prod_differential_sphere Z L (hr.trans hrR)
      fun z hz' => ⟨(hZR z hz').2, (hZ z hz').2.2⟩)).congr fun p hp => ?_
    have hp0 : p ≠ 0 := by
      rintro rfl
      simp at hp
      linarith
    rw [hfg p (hsR hp), sub_zero, neg_add, zpow_add₀ hp0]
    ring

/-- The winding number on a circle is determined. -/
theorem winding_unique {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ} {k l : ℤ}
    (hk : HasLogOn (fun p => f p * p ^ (-k)) (sphere 0 R))
    (hl : HasLogOn (fun p => f p * p ^ (-l)) (sphere 0 R)) : k = l := by
  refine sub_eq_zero.1 (eq_zero_of_hasLogOn_zpow_sphere (c := 0) hR
    ((hl.div hk).congr fun p hp => ?_))
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hp
    linarith
  have hf0 : f p ≠ 0 := left_ne_zero_of_mul (hk.ne_zero hp)
  rw [sub_zero, mul_div_mul_left _ _ hf0, ← zpow_sub₀ hp0]
  congr 1
  ring

end ContinuousLog
