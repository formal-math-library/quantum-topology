/-
Shrinking the two solid tori of an edge of the standard model of a graph clasper towards a point
of the band, inside the regular neighbourhood.
-/
import Canon.Lemmas.Clasper.StdTube
import Canon.Lemmas.Clasper.SurgeryTube

/-!
# Shrinking the clasp inside its regular neighbourhood

The regular neighbourhood `diskLeafDomain ∪ stdFlip false '' diskLeafDomain` of the standard
one-edge clasper is star-shaped about the point `(0, 13/5)` of the band, the fixed point of the
half turn `stdFlip false`.  The family `Clasper.claspShrink` shrinks the two solid tori
`stdTube`, `stdFlip false ∘ stdTube` by homotheties about this point, and radially in the disc
coordinate; all its members are embedded tubes inside the neighbourhood.
-/

open Set Function
open scoped ContDiff

noncomputable section

namespace Clasper

/-- The family of tubes `(t, w) ↦ c₀ + (1 - u (1 - lam)) (κ_b (t, (1 - u (1 - 20 η)) w) - c₀)`,
where `c₀ = (0, 13/5)`, `κ_false = stdTube` and `κ_true = stdFlip false ∘ stdTube`: at `u = 0`
the two solid tori of the edge, at `u = 1` their images under the homothety of ratio `lam` about
`c₀`, with the disc coordinate scaled by `20 η`. -/
def claspShrink (lam η u : ℝ) (b : Bool) (x : ℝ × ℂ) : ℝ × ℂ :=
  ((0 : ℝ), (13 / 5 : ℂ)) + (1 - u * (1 - lam)) •
    ((if b then stdFlip false (stdTube (x.1, ((1 - u * (1 - 20 * η) : ℝ) : ℂ) * x.2))
      else stdTube (x.1, ((1 - u * (1 - 20 * η) : ℝ) : ℂ) * x.2)) - ((0 : ℝ), (13 / 5 : ℂ)))

/-! ### The half turn and the scaling factors -/

/-- The half turn `stdFlip false` about the vertical axis through the midpoint of the band, in
coordinates. -/
private theorem stdFlip_false_eq (p : ℝ × ℂ) : stdFlip false p = (p.1, 26 / 5 - p.2) := by
  simp [stdFlip]

/-- The half turn `stdFlip false` is an involution. -/
private theorem stdFlip_false_involutive : Involutive (stdFlip false) := fun p => by
  simp [stdFlip]

/-- The half turn `stdFlip false` is smooth. -/
private theorem contDiff_stdFlip_false : ContDiff ℝ ∞ (stdFlip false) := by
  have h : stdFlip false = fun p : ℝ × ℂ => (p.1, (26 / 5 : ℂ) - p.2) := funext stdFlip_false_eq
  rw [h]
  exact contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)

/-- The factor `1 - u (1 - c)`, which runs from `1` to `c` as `u` runs from `0` to `1`, is
positive and at most `1` when `0 < c ≤ 1`. -/
private theorem shrinkFactor_mem {c u : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    0 < 1 - u * (1 - c) ∧ 1 - u * (1 - c) ≤ 1 := by
  obtain ⟨hu0, hu1⟩ := hu
  have h1 : u * (1 - c) ≤ 1 * (1 - c) := mul_le_mul_of_nonneg_right hu1 (by linarith)
  have h2 : 0 ≤ u * (1 - c) := mul_nonneg hu0 (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- Scaling the disc coordinate by a factor between `0` and `1` does not increase its norm. -/
private theorem norm_ofReal_mul_le {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (x : ℂ) :
    ‖(c : ℂ) * x‖ ≤ ‖x‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  exact mul_le_of_le_one_left (norm_nonneg x) hc1

/-- A linear endomorphism of `ℝ × ℂ` with non-zero determinant is injective. -/
private theorem injective_of_det_ne_zero (A : ℝ × ℂ →L[ℝ] ℝ × ℂ) (hA : A.det ≠ 0) :
    Injective A := by
  have h1 := (LinearMap.equivOfDetNeZero (A : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) hA).injective
  have h2 : ⇑(LinearMap.equivOfDetNeZero (A : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) hA) = A := by
    funext w
    exact congrArg (fun L : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ => L w) (LinearEquiv.coe_ofIsUnitDet _)
  rwa [h2] at h1

/-! ### Smoothness and periodicity -/

/-- The family is smooth in the parameter `u` and the point `(t, w)` together. -/
theorem contDiff_claspShrink (lam η : ℝ) (b : Bool) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => claspShrink lam η p.1 b p.2 := by
  have hS : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ =>
      (p.2.1, ((1 - p.1 * (1 - 20 * η) : ℝ) : ℂ) * p.2.2) := by
    refine (contDiff_fst.comp contDiff_snd).prodMk
      (ContDiff.mul ?_ (contDiff_snd.comp contDiff_snd))
    exact Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (contDiff_fst.mul contDiff_const))
  have hT : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ =>
      stdTube (p.2.1, ((1 - p.1 * (1 - 20 * η) : ℝ) : ℂ) * p.2.2) := contDiff_stdTube.comp hS
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => (1 - p.1 * (1 - lam) : ℝ) :=
    contDiff_const.sub (contDiff_fst.mul contDiff_const)
  unfold claspShrink
  cases b
  · simp only [Bool.false_eq_true, if_false]
    exact contDiff_const.add (hc.smul (hT.sub contDiff_const))
  · simp only [if_true]
    exact contDiff_const.add (hc.smul ((contDiff_stdFlip_false.comp hT).sub contDiff_const))

/-- The members of the family have period `2π` in the angle coordinate. -/
theorem claspShrink_add_two_pi (lam η u : ℝ) (b : Bool) (t : ℝ) (w : ℂ) :
    claspShrink lam η u b (t + 2 * Real.pi, w) = claspShrink lam η u b (t, w) := by
  simp only [claspShrink, stdTube_add_two_pi]

/-! ### Embedding -/

/-- The members of the family are embedded and disjoint on the discs of radius `2`. -/
theorem claspShrink_eq_imp {lam η u : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1) (hη : 0 < η)
    (hη1 : 20 * η ≤ 1) (hu : u ∈ Icc (0 : ℝ) 1) {b b' : Bool} {s t : ℝ} {x y : ℂ}
    (hx : ‖x‖ < 2) (hy : ‖y‖ < 2)
    (h : claspShrink lam η u b (s, x) = claspShrink lam η u b' (t, y)) :
    b = b' ∧ x = y ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  obtain ⟨hl0, -⟩ := shrinkFactor_mem hlam hlam1 hu
  obtain ⟨hσ0, hσ1⟩ := shrinkFactor_mem (c := 20 * η) (by positivity) hη1 hu
  have hσ : ((1 - u * (1 - 20 * η) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hσ0.ne'
  have hx' : ‖((1 - u * (1 - 20 * η) : ℝ) : ℂ) * x‖ ≤ 2 :=
    (norm_ofReal_mul_le hσ0 hσ1 x).trans hx.le
  have hy' : ‖((1 - u * (1 - 20 * η) : ℝ) : ℂ) * y‖ ≤ 2 :=
    (norm_ofReal_mul_le hσ0 hσ1 y).trans hy.le
  have key : ∀ {s t : ℝ} {x y : ℂ}, ‖((1 - u * (1 - 20 * η) : ℝ) : ℂ) * x‖ ≤ 2 →
      ‖((1 - u * (1 - 20 * η) : ℝ) : ℂ) * y‖ ≤ 2 →
      stdTube (s, ((1 - u * (1 - 20 * η) : ℝ) : ℂ) * x) =
        stdTube (t, ((1 - u * (1 - 20 * η) : ℝ) : ℂ) * y) →
      x = y ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    intro s t x y hx' hy' hst
    have hre : -40 < (((1 - u * (1 - 20 * η) : ℝ) : ℂ) * x).re := by
      have := abs_le.1 ((Complex.abs_re_le_norm _).trans hx')
      linarith [this.1]
    have hre' : -40 < (((1 - u * (1 - 20 * η) : ℝ) : ℂ) * y).re := by
      have := abs_le.1 ((Complex.abs_re_le_norm _).trans hy')
      linarith [this.1]
    obtain ⟨hxy, m, hm⟩ := exists_int_of_stdTube_eq hre hre' hst
    refine ⟨mul_left_cancel₀ hσ hxy, -m, ?_⟩
    rw [hm]
    push_cast
    ring
  unfold claspShrink at h
  have h2 := sub_left_injective (smul_right_injective (ℝ × ℂ) hl0.ne' (add_left_cancel h))
  cases b <;> cases b'
  · simp only [Bool.false_eq_true, if_false] at h2
    exact ⟨rfl, key hx' hy' h2⟩
  · simp only [Bool.false_eq_true, if_false, if_true] at h2
    exact absurd h2 (stdTube_ne_stdFlip_stdTube false s t hx' hy')
  · simp only [Bool.false_eq_true, if_false, if_true] at h2
    exact absurd h2.symm (stdTube_ne_stdFlip_stdTube false t s hy' hx')
  · simp only [if_true] at h2
    exact ⟨rfl, key hx' hy' (stdFlip_false_involutive.injective h2)⟩

/-- The members of the family have injective differential on the discs of radius `2`. -/
theorem injective_fderiv_claspShrink {lam η u : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (hη : 0 < η) (hη1 : 20 * η ≤ 1) (hu : u ∈ Icc (0 : ℝ) 1) (b : Bool) (t : ℝ) {x : ℂ}
    (hx : ‖x‖ < 2) : Injective (fderiv ℝ (claspShrink lam η u b) (t, x)) := by
  obtain ⟨hl0, -⟩ := shrinkFactor_mem hlam hlam1 hu
  obtain ⟨hσ0, hσ1⟩ := shrinkFactor_mem (c := 20 * η) (by positivity) hη1 hu
  have hσ : ((1 - u * (1 - 20 * η) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hσ0.ne'
  have hx' : ‖((1 - u * (1 - 20 * η) : ℝ) : ℂ) * x‖ ≤ 2 :=
    (norm_ofReal_mul_le hσ0 hσ1 x).trans hx.le
  have hre : -40 < (((1 - u * (1 - 20 * η) : ℝ) : ℂ) * x).re := by
    have := abs_le.1 ((Complex.abs_re_le_norm _).trans hx')
    linarith [this.1]
  -- the scaling of the disc coordinate
  have hS : HasFDerivAt (fun p : ℝ × ℂ => (p.1, ((1 - u * (1 - 20 * η) : ℝ) : ℂ) * p.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        (((1 - u * (1 - 20 * η) : ℝ) : ℂ) • ContinuousLinearMap.snd ℝ ℝ ℂ)) (t, x) :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_mul _)
  have hSinj : Injective ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      (((1 - u * (1 - 20 * η) : ℝ) : ℂ) • ContinuousLinearMap.snd ℝ ℝ ℂ)) := by
    intro v w hvw
    have h1 := congrArg Prod.fst hvw
    have h2 := congrArg Prod.snd hvw
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      FunLike.coe_smul, ContinuousLinearMap.coe_snd', Pi.smul_apply,
      smul_eq_mul] at h1 h2
    exact Prod.ext h1 (mul_left_cancel₀ hσ h2)
  -- the standard solid torus
  have hT : HasFDerivAt stdTube
      (fderiv ℝ stdTube (t, ((1 - u * (1 - 20 * η) : ℝ) : ℂ) * x))
      (t, ((1 - u * (1 - 20 * η) : ℝ) : ℂ) * x) :=
    (contDiff_stdTube.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hTinj : Injective (fderiv ℝ stdTube (t, ((1 - u * (1 - 20 * η) : ℝ) : ℂ) * x)) := by
    refine injective_of_det_ne_zero _ ?_
    rw [det_fderiv_stdTube]
    have : 0 < 2 + (((1 - u * (1 - 20 * η) : ℝ) : ℂ) * x).re / 20 := by linarith
    positivity
  have hTS := hT.comp (t, x) hS
  -- the half turn
  have hF : ∀ q : ℝ × ℂ, HasFDerivAt (stdFlip false)
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod (-ContinuousLinearMap.snd ℝ ℝ ℂ)) q := by
    intro q
    have h : stdFlip false = fun p : ℝ × ℂ => (p.1, (26 / 5 : ℂ) - p.2) := funext stdFlip_false_eq
    rw [h]
    exact hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_sub _)
  have hFinj : Injective ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      (-ContinuousLinearMap.snd ℝ ℝ ℂ)) := by
    intro v w hvw
    have h1 := congrArg Prod.fst hvw
    have h2 := congrArg Prod.snd hvw
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      neg_apply, ContinuousLinearMap.coe_snd'] at h1 h2
    exact Prod.ext h1 (neg_injective h2)
  cases b
  · have hfun : claspShrink lam η u false = fun p : ℝ × ℂ => ((0 : ℝ), (13 / 5 : ℂ)) +
        (1 - u * (1 - lam)) • ((stdTube ∘ fun p : ℝ × ℂ =>
          (p.1, ((1 - u * (1 - 20 * η) : ℝ) : ℂ) * p.2)) p - ((0 : ℝ), (13 / 5 : ℂ))) := by
      funext p
      simp [claspShrink]
    have hD : HasFDerivAt (fun p : ℝ × ℂ => ((0 : ℝ), (13 / 5 : ℂ)) +
        (1 - u * (1 - lam)) • ((stdTube ∘ fun p : ℝ × ℂ =>
          (p.1, ((1 - u * (1 - 20 * η) : ℝ) : ℂ) * p.2)) p - ((0 : ℝ), (13 / 5 : ℂ)))) _ (t, x) :=
      ((hTS.sub_const ((0 : ℝ), (13 / 5 : ℂ))).const_smul (1 - u * (1 - lam))).const_add
        ((0 : ℝ), (13 / 5 : ℂ))
    rw [hfun, hD.fderiv]
    intro v w hvw
    simp only [smul_apply, ContinuousLinearMap.comp_apply] at hvw
    exact hSinj (hTinj (smul_right_injective (ℝ × ℂ) hl0.ne' hvw))
  · have hfun : claspShrink lam η u true = fun p : ℝ × ℂ => ((0 : ℝ), (13 / 5 : ℂ)) +
        (1 - u * (1 - lam)) • ((stdFlip false ∘ stdTube ∘ fun p : ℝ × ℂ =>
          (p.1, ((1 - u * (1 - 20 * η) : ℝ) : ℂ) * p.2)) p - ((0 : ℝ), (13 / 5 : ℂ))) := by
      funext p
      simp [claspShrink]
    have hFTS := (hF _).comp (t, x) hTS
    have hD : HasFDerivAt (fun p : ℝ × ℂ => ((0 : ℝ), (13 / 5 : ℂ)) +
        (1 - u * (1 - lam)) • ((stdFlip false ∘ stdTube ∘ fun p : ℝ × ℂ =>
          (p.1, ((1 - u * (1 - 20 * η) : ℝ) : ℂ) * p.2)) p - ((0 : ℝ), (13 / 5 : ℂ)))) _ (t, x) :=
      ((hFTS.sub_const ((0 : ℝ), (13 / 5 : ℂ))).const_smul (1 - u * (1 - lam))).const_add
        ((0 : ℝ), (13 / 5 : ℂ))
    rw [hfun, hD.fderiv]
    intro v w hvw
    simp only [smul_apply, ContinuousLinearMap.comp_apply] at hvw
    exact hSinj (hTinj (hFinj (smul_right_injective (ℝ × ℂ) hl0.ne' hvw)))

/-! ### Position in the regular neighbourhood -/

/-- The chart domain of a disk-leaf is star-shaped about the point `(0, 13/5)` of the band: it
is the union of a thickened disc and of a box, both convex and both containing this point. -/
private theorem shrink_mem_diskLeafDomain {p : ℝ × ℂ} (hp : p ∈ diskLeafDomain) {c : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) :
    ((0 : ℝ), (13 / 5 : ℂ)) + c • (p - ((0 : ℝ), (13 / 5 : ℂ))) ∈ diskLeafDomain := by
  obtain ⟨h, ζ⟩ := p
  have h135 : (13 / 5 : ℂ) = ((13 / 5 : ℝ) : ℂ) := by
    push_cast
    rfl
  have hfst : (((0 : ℝ), (13 / 5 : ℂ)) + c • ((h, ζ) - ((0 : ℝ), (13 / 5 : ℂ)))).1 = c * h := by
    simp
  have hsnd : (((0 : ℝ), (13 / 5 : ℂ)) + c • ((h, ζ) - ((0 : ℝ), (13 / 5 : ℂ)))).2 =
      (1 - c) • (13 / 5 : ℂ) + c • ζ := by
    simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, Complex.real_smul]
    push_cast
    ring
  have habs : |c * h| ≤ |h| := by
    rw [abs_mul, abs_of_pos hc]
    exact mul_le_of_le_one_left (abs_nonneg h) hc1
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
  · left
    refine ⟨?_, ?_⟩
    · rw [hfst]
      exact lt_of_le_of_lt habs h1
    · rw [hsnd]
      have hn1 : ‖(1 - c) • (13 / 5 : ℂ)‖ = (1 - c) * (13 / 5) := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith), h135, Complex.norm_real,
          Real.norm_of_nonneg (by norm_num)]
      have hn2 : ‖c • ζ‖ = c * ‖ζ‖ := by
        rw [norm_smul, Real.norm_of_nonneg hc.le]
      have h3 : c * ‖ζ‖ < c * 3 := mul_lt_mul_of_pos_left h2 hc
      calc ‖(1 - c) • (13 / 5 : ℂ) + c • ζ‖ ≤ ‖(1 - c) • (13 / 5 : ℂ)‖ + ‖c • ζ‖ := norm_add_le _ _
        _ = (1 - c) * (13 / 5) + c * ‖ζ‖ := by rw [hn1, hn2]
        _ < 3 := by nlinarith
  · right
    have hre : (((0 : ℝ), (13 / 5 : ℂ)) + c • ((h, ζ) - ((0 : ℝ), (13 / 5 : ℂ)))).2.re =
        (1 - c) * (13 / 5) + c * ζ.re := by
      rw [hsnd, h135]
      simp
    have him : (((0 : ℝ), (13 / 5 : ℂ)) + c • ((h, ζ) - ((0 : ℝ), (13 / 5 : ℂ)))).2.im =
        c * ζ.im := by
      rw [hsnd, h135]
      simp
    have h2' : 0 < c * ζ.re := mul_pos hc h2
    have h3' : c * ζ.re < c * (7 / 2) := mul_lt_mul_of_pos_left h3 hc
    have habs' : |c * ζ.im| ≤ |ζ.im| := by
      rw [abs_mul, abs_of_pos hc]
      exact mul_le_of_le_one_left (abs_nonneg _) hc1
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hfst]
      exact lt_of_le_of_lt habs h1
    · rw [hre]
      nlinarith
    · rw [hre]
      nlinarith
    · rw [him]
      exact lt_of_le_of_lt habs' h4

/-- The half turn `stdFlip false` commutes with the homotheties about its fixed point
`(0, 13/5)`. -/
private theorem stdFlip_false_shrink (c : ℝ) (p : ℝ × ℂ) :
    stdFlip false (((0 : ℝ), (13 / 5 : ℂ)) + c • (p - ((0 : ℝ), (13 / 5 : ℂ)))) =
      ((0 : ℝ), (13 / 5 : ℂ)) + c • (stdFlip false p - ((0 : ℝ), (13 / 5 : ℂ))) := by
  rw [stdFlip_false_eq, stdFlip_false_eq]
  refine Prod.ext ?_ ?_
  · simp
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, Complex.real_smul]
    ring

/-- The closed tubes of radius `1` of the family stay inside the regular neighbourhood. -/
theorem claspShrink_mem {lam η u : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1) (hη : 0 < η)
    (hη1 : 20 * η ≤ 1) (hu : u ∈ Icc (0 : ℝ) 1) (b : Bool) (t : ℝ) {x : ℂ} (hx : ‖x‖ ≤ 1) :
    claspShrink lam η u b (t, x) ∈ diskLeafDomain ∪ stdFlip false '' diskLeafDomain := by
  obtain ⟨hl0, hl1⟩ := shrinkFactor_mem hlam hlam1 hu
  obtain ⟨hσ0, hσ1⟩ := shrinkFactor_mem (c := 20 * η) (by positivity) hη1 hu
  have hx' : ‖((1 - u * (1 - 20 * η) : ℝ) : ℂ) * x‖ ≤ 2 :=
    (norm_ofReal_mul_le hσ0 hσ1 x).trans (hx.trans (by norm_num))
  have hq : stdTube (t, ((1 - u * (1 - 20 * η) : ℝ) : ℂ) * x) ∈ diskLeafDomain :=
    (stdTube_mem_leafDomain_of_norm_le_two t hx').1.1
  have hmem := shrink_mem_diskLeafDomain hq hl0 hl1
  cases b
  · left
    simpa [claspShrink] using hmem
  · right
    refine ⟨_, hmem, ?_⟩
    rw [stdFlip_false_shrink]
    simp [claspShrink]

/-- The regular neighbourhood is open. -/
theorem isOpen_diskLeafDomain_union :
    IsOpen (diskLeafDomain ∪ stdFlip false '' diskLeafDomain) := by
  rw [stdFlip_false_involutive.image_eq_preimage_symm]
  exact isOpen_diskLeafDomain.union
    (isOpen_diskLeafDomain.preimage contDiff_stdFlip_false.continuous)

/-- The regular neighbourhood contains the unit ball about the point `(0, 13/5)` of the band. -/
theorem mem_diskLeafDomain_union_of_norm_lt {p : ℝ × ℂ}
    (hp : ‖p - ((0 : ℝ), (13 / 5 : ℂ))‖ < 1) :
    p ∈ diskLeafDomain ∪ stdFlip false '' diskLeafDomain := by
  obtain ⟨h, ζ⟩ := p
  have h135 : (13 / 5 : ℂ) = ((13 / 5 : ℝ) : ℂ) := by
    push_cast
    rfl
  have h265 : (26 / 5 : ℂ) = ((26 / 5 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [Prod.norm_def, max_lt_iff] at hp
  obtain ⟨hh, hζ⟩ := hp
  have hh' : |h| < 1 := by simpa [Real.norm_eq_abs] using hh
  have hζ' : ‖ζ - 13 / 5‖ < 1 := by simpa using hζ
  rw [h135] at hζ'
  have hre : |ζ.re - 13 / 5| < 1 := by
    refine lt_of_le_of_lt ?_ hζ'
    have := Complex.abs_re_le_norm (ζ - ((13 / 5 : ℝ) : ℂ))
    rwa [Complex.sub_re, Complex.ofReal_re] at this
  have him : |ζ.im| < 1 := by
    refine lt_of_le_of_lt ?_ hζ'
    have := Complex.abs_im_le_norm (ζ - ((13 / 5 : ℝ) : ℂ))
    rwa [Complex.sub_im, Complex.ofReal_im, sub_zero] at this
  rw [abs_lt] at hre him
  by_cases hcase : ζ.re < 7 / 2
  · left
    right
    exact ⟨hh', by linarith, hcase, by rw [abs_lt]; constructor <;> linarith⟩
  · right
    refine ⟨stdFlip false (h, ζ), Or.inr ?_, stdFlip_false_involutive _⟩
    rw [stdFlip_false_eq]
    have hre' : ((26 / 5 : ℂ) - ζ).re = 26 / 5 - ζ.re := by
      rw [h265, Complex.sub_re, Complex.ofReal_re]
    have him' : ((26 / 5 : ℂ) - ζ).im = -ζ.im := by
      rw [h265, Complex.sub_im, Complex.ofReal_im, zero_sub]
    refine ⟨hh', ?_, ?_, ?_⟩
    · show 0 < ((26 / 5 : ℂ) - ζ).re
      rw [hre']
      linarith
    · show ((26 / 5 : ℂ) - ζ).re < 7 / 2
      rw [hre']
      linarith
    · show |((26 / 5 : ℂ) - ζ).im| < 11 / 5
      rw [him', abs_lt]
      constructor <;> linarith

end Clasper
