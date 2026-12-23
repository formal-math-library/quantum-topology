/-
Shearing the strips of a cobordism near the side wall.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.Rotation
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.WallLocal
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Shearing the strips of a cobordism near the side wall

Near the side wall of the solid cylinder a cobordism consists of strips: the angle is a function of
the radius and of the level.  These functions may be changed by a smooth map of the cylinder onto
itself that rotates the circles about the axis.

## Main definitions

* `ComparisonTheorems.WehrliEmbedded.HasStrips`: the sets that consist of strips near the side wall.
* `ComparisonTheorems.WehrliEmbedded.rotate a`: the map that rotates each point by the angle `a`.

## Main results

* `ComparisonTheorems.WehrliEmbedded.exists_angle`: the angles that change given strips.
* `ComparisonTheorems.WehrliEmbedded.bijective_fderiv_rotate`: the differential of the map.
-/

open Set Metric Filter Topology BarNatan.CylinderCobordism
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.WehrliEmbedded

/-- In the part of the solid cylinder of the radii from `1 - δ` on, the set `C` consists of the
strips `r p exp(i f(r, t))`, one for each point `p` of `B`. -/
def HasStrips (B : Set ℂ) (δ : ℝ) (f : ℂ → ℝ × ℝ → ℝ) (C : Set (ℂ × ℝ)) : Prop :=
  ∀ r ∈ Icc (1 - δ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : ℂ, ‖w‖ = 1 →
    (((r : ℂ) * w, t) ∈ C ↔ ∃ p ∈ B, w = p * Complex.exp (f p (r, t) * Complex.I))

/-- The map of the solid cylinder that rotates the point `q` about the axis by the angle `a q`. -/
def rotate (a : ℂ × ℝ → ℝ) (q : ℂ × ℝ) : ℂ × ℝ :=
  (q.1 * Complex.exp (a q * Complex.I), q.2)

/-- The angle `a` changes slowly on the circles about the axis. -/
def IsSlow (a : ℂ × ℝ → ℝ) : Prop :=
  ∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ sphere (0 : ℂ) r, ∀ w ∈ sphere (0 : ℂ) r,
    r * |a (z, t) - a (w, t)| ≤ ‖z - w‖ / 2

variable {a : ℂ × ℝ → ℝ}

/-- A rotation keeps the radius. -/
theorem norm_rotate (a : ℂ × ℝ → ℝ) (q : ℂ × ℝ) : ‖(rotate a q).1‖ = ‖q.1‖ := by
  rw [rotate, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Points without an angle are fixed. -/
theorem rotate_eq_self {q : ℂ × ℝ} (h : a q = 0) : rotate a q = q := by
  rw [rotate, h, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]

/-- Rotations by smooth angles are smooth. -/
theorem contDiff_rotate (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (rotate a) :=
  (contDiff_fst.mul ((Complex.ofRealCLM.contDiff.comp ha).mul contDiff_const).cexp).prodMk
    contDiff_snd

/-- Rotations by slowly changing angles are bijections of the cylinder. -/
theorem bijOn_rotate (h : IsSlow a) : BijOn (rotate a) solidCylinder solidCylinder :=
  bijOn_solidCylinder_of_lipschitz (φ := fun _ t => t) (fun _ _ => bijOn_id _) h

/-- **The differential of a rotation by slowly changing angles is bijective.** -/
theorem bijective_fderiv_rotate (ha : ContDiff ℝ ∞ a) (h : IsSlow a) {q : ℂ × ℝ}
    (hq : q ∈ solidCylinder) : Function.Bijective (fderiv ℝ (rotate a) q) := by
  have hda : HasFDerivAt a (fderiv ℝ a q) q := (ha.differentiable (by simp) q).hasFDerivAt
  -- the derivative of the angle along the circle
  have h1 : |fderiv ℝ a q (q.1 * Complex.I, 0)| ≤ 1 / 2 := by
    rcases (norm_nonneg q.1).eq_or_lt with h0 | h0
    · rw [norm_eq_zero.1 h0.symm, zero_mul, Prod.mk_zero_zero, map_zero, abs_zero]
      norm_num
    have hq0 : polar q.1 ((1, q.2), 0) = q := by simp [polar]
    have h2 : HasDerivAt (fun s : ℝ => a (polar q.1 ((1, q.2), s)))
        (fderiv ℝ a q (q.1 * Complex.I, 0)) 0 := by
      have h3 : HasFDerivAt a (fderiv ℝ a q) (polar q.1 ((1, q.2), 0)) := by rwa [hq0]
      exact h3.comp_hasDerivAt (0 : ℝ) (hasDerivAt_polar q.1 q.2)
    refine h2.le_of_lip' (by norm_num) (.of_forall fun s => ?_)
    rw [hq0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs]
    have h3 := h ‖q.1‖ ⟨norm_nonneg _, mem_closedBall_zero_iff.1 hq.1⟩ q.2 hq.2
      (polar q.1 ((1, q.2), s)).1 (mem_sphere_zero_iff_norm.2 (by
        simp [polar, Complex.norm_exp_ofReal_mul_I])) q.1 (mem_sphere_zero_iff_norm.2 rfl)
    have h4 := norm_mul_exp_sub_le q.1 s 0
    rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, sub_zero] at h4
    have h5 : (polar q.1 ((1, q.2), s)).1 = q.1 * Complex.exp (s * Complex.I) := by simp [polar]
    rw [h5] at h3
    have h6 : ‖q.1‖ * |a (q.1 * Complex.exp (s * Complex.I), q.2) - a q| ≤
        ‖q.1‖ * (1 / 2 * |s|) := h3.trans (by linarith)
    have h7 : polar q.1 ((1, q.2), s) = (q.1 * Complex.exp (s * Complex.I), q.2) :=
      Prod.ext h5 rfl
    rw [h7]
    exact le_of_mul_le_mul_left h6 h0
  have h3 : ∀ v, fderiv ℝ (rotate a) q v = ((v.1 + q.1 * ((fderiv ℝ a q v : ℝ) * Complex.I)) *
      Complex.exp (a q * Complex.I), v.2) := fun v => by
    have e0 : q + (0 : ℝ) • v = q := by rw [zero_smul, add_zero]
    have c1 : HasDerivAt (fun s : ℝ => q + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
    have c2 : HasDerivAt (fun s : ℝ => a (q + s • v)) (fderiv ℝ a q v) 0 := by
      have : HasFDerivAt a (fderiv ℝ a q) (q + (0 : ℝ) • v) := by rwa [e0]
      exact this.comp_hasDerivAt (0 : ℝ) c1
    have c3 : HasDerivAt (fun s : ℝ => rotate a (q + s • v)) (fderiv ℝ (rotate a) q v) 0 := by
      have : HasFDerivAt (rotate a) (fderiv ℝ (rotate a) q) (q + (0 : ℝ) • v) := by
        rw [e0]
        exact ((contDiff_rotate ha).differentiable (by simp) q).hasFDerivAt
      exact this.comp_hasDerivAt (0 : ℝ) c1
    have c4 : HasDerivAt (fun s : ℝ => Complex.exp (a (q + s • v) * Complex.I))
        (Complex.exp (a q * Complex.I) * ((fderiv ℝ a q v : ℝ) * Complex.I)) 0 := by
      have := (c2.ofReal_comp.mul_const Complex.I).cexp
      rwa [e0] at this
    have c5 : HasDerivAt (fun s : ℝ => (q + s • v).1) v.1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v.1).const_add q.1
    have c6 : HasDerivAt (fun s : ℝ => (q + s • v).2) v.2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v.2).const_add q.2
    have c7 := (c5.fun_mul c4).prodMk c6
    rw [e0] at c7
    rw [c3.unique c7]
    congr 1
    ring
  have hinj : Function.Injective (fderiv ℝ (rotate a) q) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [h3, Prod.mk_eq_zero] at hv
    obtain ⟨hv1, hv2⟩ := hv
    have hv1 := (mul_eq_zero.1 hv1).resolve_right (Complex.exp_ne_zero _)
    set s : ℝ := fderiv ℝ a q v with hs
    have h4 : v = (-s) • (q.1 * Complex.I, (0 : ℝ)) := by
      refine Prod.ext ?_ (by simp [hv2])
      rw [Prod.smul_fst, Complex.real_smul]
      push_cast
      linear_combination hv1
    have h5 : s = -s * fderiv ℝ a q (q.1 * Complex.I, 0) := by
      conv_lhs => rw [hs, h4, map_smul, smul_eq_mul]
    have h6 : |s| ≤ |s| * (1 / 2) := by
      conv_lhs => rw [h5, abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg s)
    have h7 : s = 0 := abs_eq_zero.1 (by linarith [abs_nonneg s])
    rw [h4, h7, neg_zero, zero_smul]
  exact ⟨hinj, (LinearMap.injective_iff_surjective
    (f := (fderiv ℝ (rotate a) q : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ))).1 hinj⟩

/-- There is a smooth positive function on the plane that depends only on the distance from the
origin, is equal to it from the distance `c` on, and is at most `2 c` before. -/
theorem exists_contDiff_norm {c : ℝ} (hc : 0 < c) :
    ∃ ρ : ℂ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ z, 0 < ρ z) ∧ (∀ z w, ‖z‖ = ‖w‖ → ρ z = ρ w) ∧
      (∀ z, c ≤ ‖z‖ → ρ z = ‖z‖) ∧ ∀ z, ‖z‖ ≤ c → ρ z ≤ 2 * c := by
  have h0 : ∀ z : ℂ, 0 < ‖z‖ ^ 2 + c ^ 2 * (1 - Real.smoothTransition (‖z‖ ^ 2 / c ^ 2)) :=
    fun z => by
      have h1 := sub_nonneg.2 (Real.smoothTransition.le_one (‖z‖ ^ 2 / c ^ 2))
      rcases (norm_nonneg z).eq_or_lt with h | h
      · rw [← h]
        simpa using pow_pos hc 2
      · have := pow_pos h 2
        positivity
  have hs : ContDiff ℝ ∞ fun z : ℂ => ‖z‖ ^ 2 := contDiff_norm_sq ℝ
  refine ⟨fun z => √(‖z‖ ^ 2 + c ^ 2 * (1 - Real.smoothTransition (‖z‖ ^ 2 / c ^ 2))), ?_,
    fun z => Real.sqrt_pos.2 (h0 z), fun z w h => by simp only [h], fun z hz => ?_, fun z hz => ?_⟩
  · exact (hs.add (contDiff_const.mul (contDiff_const.sub
      (Real.smoothTransition.contDiff.comp (hs.div_const _))))).sqrt fun z => (h0 z).ne'
  · have h1 : 1 ≤ ‖z‖ ^ 2 / c ^ 2 :=
      (one_le_div (by positivity)).2 (pow_le_pow_left₀ hc.le hz 2)
    simp only [Real.smoothTransition.one_of_one_le h1, sub_self, mul_zero, add_zero,
      Real.sqrt_sq (norm_nonneg _)]
  · refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h1 := pow_le_pow_left₀ (norm_nonneg z) hz 2
    have h2 := Real.smoothTransition.nonneg (‖z‖ ^ 2 / c ^ 2)
    nlinarith [pow_pos hc 2, mul_nonneg (pow_pos hc 2).le h2]

/-- **The angles that change given strips.**  Let smooth functions `g p` of the radius and of the
level be given, for the points `p` of `B`, with small values and with the value `0` away from the
side wall.  There is a smooth angle that changes slowly on the circles about the axis and has, near
`p`, the value `g p` at the radius and the level of a point. -/
theorem exists_angle {B : Set ℂ} (hB : B.Finite) (hB1 : ∀ p ∈ B, ‖p‖ = 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (δ : ℝ) (g : ℂ → ℝ × ℝ → ℝ), δ < 1 → (∀ p ∈ B, ContDiff ℝ ∞ (g p)) →
      (∀ p ∈ B, ∀ r t, r ≤ 1 - δ → g p (r, t) = 0) →
      (∀ p ∈ B, ∀ r ∈ Icc (1 - δ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |g p (r, t)| ≤ ε) →
      ∃ a : ℂ × ℝ → ℝ, ContDiff ℝ ∞ a ∧ IsSlow a ∧
        (∀ z s t, (∀ p ∈ B, g p (‖z‖, s) = g p (‖z‖, t)) → a (z, s) = a (z, t)) ∧
        (∀ q, (∀ p ∈ B, g p (‖q.1‖, q.2) = 0) → a q = 0) ∧
        ∀ p ∈ B, ∀ r ∈ Icc (1 - δ) 1, ∀ t u : ℝ, |u| ≤ ε →
          a (r * (p * Complex.exp (u * Complex.I)), t) = g p (r, t) := by
  set N : ℕ := hB.toFinset.card with hN
  have small : ∀ {a : ℝ}, 0 < a → ∀ᶠ x in 𝓝[>] (0 : ℝ), x < a := fun ha =>
    nhdsWithin_le_nhds (Iio_mem_nhds ha)
  obtain ⟨η, hηB, hη⟩ : ∃ η : ℝ, (∀ a ∈ B ×ˢ B, a.1 ≠ a.2 → η < ‖a.1 - a.2‖ / 3) ∧ 0 < η := by
    refine ((((hB.prod hB).eventually_all).2 fun a _ => ?_).and
      (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
    by_cases h : a.1 = a.2
    · exact Eventually.of_forall fun _ h' => absurd h h'
    · exact (small (by have := norm_pos_iff.2 (sub_ne_zero.2 h); positivity)).mono fun _ h' _ => h'
  let φ : ContDiffBump (0 : ℂ) := ⟨η, 2 * η, hη, by linarith⟩
  obtain ⟨L, hL⟩ := (φ.contDiff (n := 1)).lipschitzWith_of_hasCompactSupport φ.hasCompactSupport
    one_ne_zero
  have hN0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have hL0 : (0 : ℝ) ≤ L := L.coe_nonneg
  set ε : ℝ := min η (1 / (2 * ((N + 1) * (L + 1)))) with hε
  have hε0 : 0 < ε := lt_min hη (by positivity)
  refine ⟨ε, hε0, fun δ g hδ hg hg0 hgε => ?_⟩
  obtain ⟨ρ, hρ, hρ0, hρi, hρn, hρc⟩ := exists_contDiff_norm (half_pos (sub_pos.2 hδ))
  rw [mul_div_cancel₀ _ two_ne_zero] at hρc
  have hgρ : ∀ p ∈ B, ∀ z t, g p (ρ z, t) = g p (‖z‖, t) := fun p hp z t => by
    rcases le_total ((1 - δ) / 2) ‖z‖ with h | h
    · rw [hρn z h]
    · rw [hg0 p hp _ t (hρc z h), hg0 p hp _ t (by linarith)]
  let a : ℂ × ℝ → ℝ := fun q => ∑ p ∈ hB.toFinset, φ ((ρ q.1)⁻¹ • q.1 - p) * g p (ρ q.1, q.2)
  have ha : ∀ q, a q = ∑ p ∈ hB.toFinset, φ ((ρ q.1)⁻¹ • q.1 - p) * g p (‖q.1‖, q.2) := fun q =>
    Finset.sum_congr rfl fun p hp => by rw [hgρ p (hB.mem_toFinset.1 hp)]
  refine ⟨a, ContDiff.sum fun p hp => ?_, fun r hr t ht z hz w hw => ?_, fun z s t h => ?_,
    fun q h => ?_, fun p hp r hr t u hu => ?_⟩
  · have h1 := hρ.comp (contDiff_fst (𝕜 := ℝ) (E := ℂ) (F := ℝ))
    exact (φ.contDiff.comp (((h1.inv fun q => (hρ0 q.1).ne').smul contDiff_fst).sub
      contDiff_const)).mul ((hg p (hB.mem_toFinset.1 hp)).comp (h1.prodMk contDiff_snd))
  · rw [mem_sphere_zero_iff_norm] at hz hw
    rw [ha, ha]
    dsimp only
    rw [hz, hw]
    rcases le_or_gt r (1 - δ) with h | h
    · have h1 : ∀ x : ℂ, ∑ p ∈ hB.toFinset, φ ((ρ x)⁻¹ • x - p) * g p (r, t) = 0 := fun x =>
        Finset.sum_eq_zero fun p hp => by rw [hg0 p (hB.mem_toFinset.1 hp) r t h, mul_zero]
      rw [h1, h1, sub_self, abs_zero, mul_zero]
      positivity
    have hr0 : 0 < r := by linarith
    rw [hρn z (by rw [hz]; linarith), hρn w (by rw [hw]; linarith), hz, hw,
      ← Finset.sum_sub_distrib]
    have h1 : |∑ p ∈ hB.toFinset, (φ (r⁻¹ • z - p) * g p (r, t) - φ (r⁻¹ • w - p) * g p (r, t))| ≤
        ∑ p ∈ hB.toFinset, L * (r⁻¹ * ‖z - w‖) * ε := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
      rw [← sub_mul, abs_mul]
      refine mul_le_mul ?_ (hgε p (hB.mem_toFinset.1 hp) r ⟨h.le, hr.2⟩ t ht) (abs_nonneg _)
        (by positivity)
      have h2 := hL.dist_le_mul (r⁻¹ • z - p) (r⁻¹ • w - p)
      rwa [Real.dist_eq, dist_eq_norm, sub_sub_sub_cancel_right, ← smul_sub, norm_smul, norm_inv,
        Real.norm_of_nonneg hr0.le] at h2
    rw [Finset.sum_const, nsmul_eq_mul, ← hN] at h1
    refine (mul_le_mul_of_nonneg_left h1 hr0.le).trans ?_
    have h2 : r * (N * (L * (r⁻¹ * ‖z - w‖) * ε)) = ‖z - w‖ * (N * L * ε) := by
      field_simp
    have h3 : N * L * ε ≤ 1 / 2 := by
      have h4 : ε ≤ 1 / (2 * ((N + 1) * (L + 1))) := min_le_right _ _
      have h5 : N * L * ε ≤ N * L * (1 / (2 * ((N + 1) * (L + 1)))) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      refine h5.trans ?_
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg hN0 hL0]
    rw [h2]
    nlinarith [norm_nonneg (z - w)]
  · rw [ha, ha]
    exact Finset.sum_congr rfl fun p hp => by rw [h p (hB.mem_toFinset.1 hp)]
  · rw [ha]
    exact Finset.sum_eq_zero fun p hp => by rw [h p (hB.mem_toFinset.1 hp), mul_zero]
  · have hr0 : 0 < r := by linarith [hr.1]
    set w : ℂ := p * Complex.exp (u * Complex.I) with hw
    have hw1 : ‖w‖ = 1 := by rw [hw, norm_mul, hB1 p hp, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hrw : ‖(r : ℂ) * w‖ = r := by
      rw [norm_mul, hw1, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    have hwp : ‖w - p‖ ≤ η := by
      have h1 := norm_mul_exp_sub_le p u 0
      rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, sub_zero, hB1 p hp,
        one_mul] at h1
      exact h1.trans (hu.trans (min_le_left _ _))
    have h1 : (ρ ((r : ℂ) * w))⁻¹ • ((r : ℂ) * w) = w := by
      rw [hρn _ (by rw [hrw]; linarith [hr.1]), hrw, Complex.real_smul, ← mul_assoc,
        ← Complex.ofReal_mul, inv_mul_cancel₀ hr0.ne', Complex.ofReal_one, one_mul]
    rw [ha]
    dsimp only
    rw [h1, hrw, Finset.sum_eq_single p, φ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hwp),
      one_mul]
    · intro q hq hqp
      have h2 := hηB (p, q) ⟨hp, hB.mem_toFinset.1 hq⟩ (Ne.symm hqp)
      have h3 : ‖p - q‖ ≤ ‖w - p‖ + ‖w - q‖ := by
        rw [norm_sub_rev w p]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      rw [φ.zero_of_le_dist, zero_mul]
      rw [dist_zero_right]
      show 2 * η ≤ ‖w - q‖
      dsimp only at h2
      linarith
    · exact fun h2 => absurd (hB.mem_toFinset.2 hp) h2

end ComparisonTheorems.WehrliEmbedded
