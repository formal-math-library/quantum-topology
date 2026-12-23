/-
The chart of the round ball around the arc with a coupon.
-/
import Canon.Lemmas.CGP.UnitBall.Tube

/-!
# A tube around the diameter of the ball

The cup-shaped tube of the cube, run with a shifted parameter, so that the middle of the diameter
is drawn on the rising branch of the cup, and a tube of the ball that is straight near the middle
and radial near the ends; the chart that carries the first onto the second.

## Main definitions

* `DefectTQFT.ArcBall.shift`: the change of parameter, fixing `±1`.
* `DefectTQFT.ArcBall.cupTube`, `DefectTQFT.ArcBall.lineTube`: the two tubes.
* `DefectTQFT.ArcBall.transfer`: the chart.
-/

open CGP.UnitBall RibbonGraphB Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace DefectTQFT.ArcBall

/-- The change of parameter `u ↦ u - 2 (1 - u²) / 5` of the segment `[-1, 1]`. -/
def shift (u : ℝ) : ℝ :=
  u - 2 / 5 * (1 - u ^ 2)

theorem hasDerivAt_shift (u : ℝ) : HasDerivAt shift (1 + 4 / 5 * u) u := by
  refine ((hasDerivAt_id u).sub ((((hasDerivAt_id u).pow 2).const_sub 1).const_mul
    (2 / 5 : ℝ))).congr_deriv ?_
  simp
  ring

theorem contDiff_shift : ContDiff ℝ ∞ shift := by
  unfold shift
  fun_prop

theorem abs_shift_lt {u : ℝ} (h : |u| < 1) : |shift u| < 1 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  rw [abs_lt]
  constructor <;> unfold shift <;> nlinarith [mul_pos (sub_pos.2 h2) (neg_lt_iff_pos_add.1 h1)]

theorem shift_injOn : InjOn shift (Icc (-1) 1) := by
  intro u hu u' hu' h
  have e : (u - u') * (1 + 2 / 5 * (u + u')) = 0 := by
    unfold shift at h
    linarith
  rcases mul_eq_zero.1 e with h0 | h0
  · exact sub_eq_zero.1 h0
  · linarith [hu.1, hu'.1]

theorem exists_shift_eq {t : ℝ} (h : |t| < 1) : ∃ u, |u| < 1 ∧ shift u = t := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  obtain ⟨u, hu, he⟩ := intermediate_value_Ioo (by norm_num : (-1 : ℝ) ≤ 1)
    contDiff_shift.continuous.continuousOn
    (show t ∈ Ioo (shift (-1)) (shift 1) by norm_num [shift]; exact ⟨h1, h2⟩)
  exact ⟨u, abs_lt.2 hu, he⟩

/-- The tube of the cube with shifted parameter. -/
def cupTube (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  cubeTube (shift p.1, p.2)

theorem contDiff_cupTube : ContDiff ℝ ∞ cupTube :=
  contDiff_cubeTube.comp ((contDiff_shift.comp contDiff_fst).prodMk contDiff_snd)

theorem mem_tubeDomain_shift {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeDomain) :
    (shift p.1, p.2) ∈ tubeDomain :=
  ⟨abs_shift_lt hp.1, hp.2⟩

theorem fderiv_cupTube (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ cupTube p v =
      fderiv ℝ cubeTube (shift p.1, p.2) ((1 + 4 / 5 * p.1) * v.1, v.2) := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => shift q.1)
      ((1 + 4 / 5 * p.1) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) p :=
    (hasDerivAt_shift p.1).comp_hasFDerivAt p hasFDerivAt_fst
  have h2 := h1.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  have hc := ((contDiff_cubeTube.differentiable (by simp)) (shift p.1, p.2)).hasFDerivAt.comp p h2
  rw [(show HasFDerivAt cupTube _ p from hc).fderiv]
  simp

theorem fderiv_cupTube_one (p : ℝ × ℝ × ℝ) :
    fderiv ℝ cupTube p (1, 0, 0) =
      (1 + 4 / 5 * p.1) • fderiv ℝ cubeTube (shift p.1, p.2) (1, 0, 0) := by
  rw [fderiv_cupTube, ← map_smul]
  congr 1
  simp

theorem fderiv_cupTube_two (p : ℝ × ℝ × ℝ) : fderiv ℝ cupTube p (0, 1, 0) = (0, 1, 0) := by
  rw [fderiv_cupTube]
  simpa using CGP.UnitBall.fderiv_cubeTube_two (shift p.1, p.2)

theorem fderiv_cupTube_three (p : ℝ × ℝ × ℝ) :
    fderiv ℝ cupTube p (0, 0, 1) = fderiv ℝ cubeTube (shift p.1, p.2) (0, 0, 1) := by
  rw [fderiv_cupTube]
  simp

theorem det3_fderiv_cupTube_pos {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeDomain) :
    0 < det3 (fderiv ℝ cupTube p (1, 0, 0)) (fderiv ℝ cupTube p (0, 1, 0))
      (fderiv ℝ cupTube p (0, 0, 1)) := by
  have h := det3_fderiv_cubeTube_pos (mem_tubeDomain_shift hp)
  have hN : 0 < 1 + 4 / 5 * p.1 := by linarith [(abs_lt.1 hp.1).1]
  rw [fderiv_cupTube_one, fderiv_cupTube_two, fderiv_cupTube_three]
  rw [CGP.UnitBall.fderiv_cubeTube_two] at h
  have e : det3 ((1 + 4 / 5 * p.1) • fderiv ℝ cubeTube (shift p.1, p.2) (1, 0, 0)) (0, 1, 0)
      (fderiv ℝ cubeTube (shift p.1, p.2) (0, 0, 1)) =
      (1 + 4 / 5 * p.1) * det3 (fderiv ℝ cubeTube (shift p.1, p.2) (1, 0, 0)) (0, 1, 0)
        (fderiv ℝ cubeTube (shift p.1, p.2) (0, 0, 1)) := by
    simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [e]
  exact mul_pos hN h

theorem injOn_cupTube : InjOn cupTube tubeDomain := by
  intro p hp q hq h
  have h' := injOn_cubeTube (mem_tubeDomain_shift hp) (mem_tubeDomain_shift hq) h
  obtain ⟨a1, a2⟩ := abs_lt.1 hp.1
  obtain ⟨b1, b2⟩ := abs_lt.1 hq.1
  exact Prod.ext (shift_injOn ⟨a1.le, a2.le⟩ ⟨b1.le, b2.le⟩ (congrArg Prod.fst h'))
    (congrArg Prod.snd h' :)

theorem image_cupTube : cupTube '' tubeDomain = tubeNhd := by
  refine Subset.antisymm (image_subset_iff.2 fun p hp => ⟨_, mem_tubeDomain_shift hp, rfl⟩) ?_
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨u, hu, he⟩ := exists_shift_eq hp.1
  exact ⟨(u, p.2), ⟨hu, hp.2⟩, by simp [cupTube, he]⟩

/-- The tube of the ball: straight near the middle, radial near the ends. -/
def lineTube (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (3 : ℝ) • ballTube (p.1 / 3, p.2)

theorem mem_tubeDomain_third {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeDomain) :
    (p.1 / 3, p.2) ∈ tubeDomain := by
  refine ⟨?_, hp.2⟩
  show |p.1 / 3| < 1
  rw [abs_div, abs_of_pos (three_pos : (0 : ℝ) < 3)]
  linarith [hp.1]

theorem lineTube_axis (u : ℝ) : lineTube (u, 0, 0) = (u, 0, 0) := by
  rw [lineTube, ballTube_axis]
  simp
  ring

/-- In the middle the tube of the ball is straight. -/
theorem lineTube_of_abs_le {p : ℝ × ℝ × ℝ} (h : |p.1| ≤ 3 / 8) :
    lineTube p = (p.1 * Real.sqrt (1 - p.2.1 ^ 2 - p.2.2 ^ 2), 3 / 8 * p.2.1, 3 / 8 * p.2.2) := by
  have hB : ballScale (p.1 / 3) = 1 / 8 := by
    refine ballScale_of_abs_le ?_
    rw [abs_div, abs_of_pos (three_pos : (0 : ℝ) < 3)]
    linarith
  simp only [lineTube, ballTube, hB, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

/-- Near the ends the tube of the ball is radial. -/
theorem lineTube_of_le_abs {p : ℝ × ℝ × ℝ} {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (h : 3 / 4 ≤ ε * p.1) :
    lineTube p =
      (ε * p.1) • (ε * Real.sqrt (1 - p.2.1 ^ 2 - p.2.2 ^ 2), p.2.1, p.2.2) := by
  rcases hε with rfl | rfl
  · rw [lineTube, ballTube_of_ge (by show 1 / 4 ≤ p.1 / 3; linarith), smul_smul]
    simp
    ring_nf
    simp
  · rw [lineTube, ballTube_of_le (by show p.1 / 3 ≤ -1 / 4; linarith), smul_smul]
    simp
    ring_nf
    simp

theorem contDiffOn_lineTube : ContDiffOn ℝ ∞ lineTube tubeDomain :=
  (contDiffOn_const (c := (3 : ℝ))).smul (contDiffOn_ballTube.comp
    (((contDiff_fst.div_const 3).prodMk contDiff_snd).contDiffOn)
    fun _ hp => mem_tubeDomain_third hp)

theorem fderiv_lineTube {p : ℝ × ℝ × ℝ} (hp : 0 < 1 - p.2.1 ^ 2 - p.2.2 ^ 2) (v : ℝ × ℝ × ℝ) :
    fderiv ℝ lineTube p v = (3 : ℝ) • fderiv ℝ ballTube (p.1 / 3, p.2) (v.1 / 3, v.2) := by
  have h2 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul (3⁻¹ : ℝ)).prodMk
    (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  have hb : HasFDerivAt ballTube (fderiv ℝ ballTube (p.1 / 3, p.2)) (3⁻¹ * p.1, p.2) := by
    rw [show ((3⁻¹ * p.1, p.2) : ℝ × ℝ × ℝ) = (p.1 / 3, p.2) by rw [div_eq_inv_mul]]
    exact (differentiableAt_ballTube (p := (p.1 / 3, p.2)) hp).hasFDerivAt
  have e : lineTube = fun q => (3 : ℝ) • ballTube (3⁻¹ * q.1, q.2) := by
    funext q
    rw [lineTube, div_eq_inv_mul]
  have hc := (hb.comp p h2).const_smul (3 : ℝ)
  rw [e, (show HasFDerivAt (fun q => (3 : ℝ) • ballTube (3⁻¹ * q.1, q.2)) _ p from hc).fderiv]
  simp [div_eq_inv_mul]

theorem fderiv_lineTube_axis (u : ℝ) :
    fderiv ℝ lineTube (u, 0, 0) (1, 0, 0) = (1, 0, 0) ∧
      fderiv ℝ lineTube (u, 0, 0) (0, 1, 0) = (0, 3 * ballScale (u / 3), 0) := by
  rw [fderiv_lineTube (by norm_num), fderiv_lineTube (by norm_num)]
  constructor
  · have h : (((1 : ℝ) / 3, 0, 0) : ℝ × ℝ × ℝ) = (1 / 3 : ℝ) • (1, 0, 0) := by simp
    show (3 : ℝ) • fderiv ℝ ballTube (u / 3, 0, 0) (1 / 3, 0, 0) = _
    rw [h, map_smul, fderiv_ballTube_axis_one]
    simp
  · show (3 : ℝ) • fderiv ℝ ballTube (u / 3, 0, 0) ((0 : ℝ) / 3, 1, 0) = _
    rw [zero_div, fderiv_ballTube_axis_two]
    simp

theorem det3_fderiv_lineTube_pos {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeDomain) :
    0 < det3 (fderiv ℝ lineTube p (1, 0, 0)) (fderiv ℝ lineTube p (0, 1, 0))
      (fderiv ℝ lineTube p (0, 0, 1)) := by
  have hw := one_sub_sq_sub_sq_pos_of_mem_tubeDomain hp
  have h := det3_fderiv_ballTube_pos (mem_tubeDomain_third hp)
  rw [fderiv_lineTube hw, fderiv_lineTube hw, fderiv_lineTube hw]
  have e1 : (((1 : ℝ) / 3, 0, 0) : ℝ × ℝ × ℝ) = (1 / 3 : ℝ) • (1, 0, 0) := by simp
  simp only [zero_div]
  rw [show (((1 : ℝ) / 3, ((0, 0) : ℝ × ℝ)) : ℝ × ℝ × ℝ) = (1 / 3 : ℝ) • (1, 0, 0) from e1,
    map_smul]
  set a := fderiv ℝ ballTube (p.1 / 3, p.2) (1, 0, 0)
  set b := fderiv ℝ ballTube (p.1 / 3, p.2) (0, 1, 0)
  set c := fderiv ℝ ballTube (p.1 / 3, p.2) (0, 0, 1)
  have e : det3 ((3 : ℝ) • (1 / 3 : ℝ) • a) ((3 : ℝ) • b) ((3 : ℝ) • c) = 9 * det3 a b c := by
    simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [e]
  linarith

theorem injOn_lineTube : InjOn lineTube tubeDomain := by
  intro p hp q hq h
  have h' := injOn_ballTube (mem_tubeDomain_third hp) (mem_tubeDomain_third hq)
    (smul_right_injective _ (three_ne_zero : (3 : ℝ) ≠ 0) h)
  have h1 : p.1 / 3 = q.1 / 3 := congrArg Prod.fst h'
  exact Prod.ext (by linarith) (congrArg Prod.snd h' :)

/-- The tube of the ball lies in the open ball. -/
theorem lineTube_mem_ball {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeDomain) :
    (lineTube p).1 ^ 2 + (lineTube p).2.1 ^ 2 + (lineTube p).2.2 ^ 2 < 1 := by
  have hw := one_sub_sq_sub_sq_pos_of_mem_tubeDomain hp
  have ht : p.1 ^ 2 < 1 := by
    have h := abs_lt.1 hp.1
    nlinarith
  have key : (lineTube p).1 ^ 2 + (lineTube p).2.1 ^ 2 + (lineTube p).2.2 ^ 2 =
      p.1 ^ 2 * (1 - p.2.1 ^ 2 - p.2.2 ^ 2) +
        9 * ballScale (p.1 / 3) ^ 2 * (p.2.1 ^ 2 + p.2.2 ^ 2) := by
    simp only [lineTube, ballTube, Prod.smul_mk, smul_eq_mul]
    rw [mul_pow, mul_pow (p.1 / 3), Real.sq_sqrt hw.le]
    ring
  rw [key]
  rcases le_total (1 / 4) |p.1 / 3| with h | h
  · rw [ballScale_of_le_abs h, sq_abs]
    nlinarith
  · have hB : ballScale (p.1 / 3) ^ 2 ≤ 1 / 16 := by
      nlinarith [ballScale_le_of_abs_le h, ballScale_pos (p.1 / 3)]
    have hρ : 0 ≤ p.2.1 ^ 2 + p.2.2 ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hB hρ, mul_nonneg (sq_nonneg p.1) hρ,
      hp.2, sq_nonneg p.1, abs_le.1 h, sq_abs (p.1 / 3)]

/-- The chart: the tube of the cube onto the tube of the ball. -/
def transfer (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  lineTube (Function.invFunOn cupTube tubeDomain q)

theorem transfer_cupTube {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeDomain) :
    transfer (cupTube p) = lineTube p := by
  rw [transfer, injOn_cupTube.leftInvOn_invFunOn hp]

theorem transfer_mem_ball {q : ℝ × ℝ × ℝ} (hq : q ∈ tubeNhd) :
    (transfer q).1 ^ 2 + (transfer q).2.1 ^ 2 + (transfer q).2.2 ^ 2 < 1 := by
  rw [← image_cupTube] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  rw [transfer_cupTube hp]
  exact lineTube_mem_ball hp

theorem injOn_transfer : InjOn transfer tubeNhd := by
  rw [← image_cupTube]
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h
  rw [transfer_cupTube hp, transfer_cupTube hq] at h
  rw [injOn_lineTube hp hq h]

/-- The inverse of the tube of the cube is smooth. -/
theorem contDiffAt_invFunOn_cupTube {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeDomain) :
    ContDiffAt ℝ ∞ (Function.invFunOn cupTube tubeDomain) (cupTube p) := by
  let e : (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ cupTube p : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ)
      (injective_of_det3_pos _ (det3_fderiv_cupTube_pos hp))).toContinuousLinearEquiv
  have hs : HasStrictFDerivAt cupTube (e : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) p := by
    rw [show (e : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) = fderiv ℝ cupTube p from
      ContinuousLinearMap.ext fun _ => rfl]
    exact contDiff_cupTube.contDiffAt.hasStrictFDerivAt (by simp)
  have hg : ContDiffAt ℝ ∞ (hs.localInverse cupTube e p) (cupTube p) :=
    contDiff_cupTube.contDiffAt.to_localInverse hs.hasFDerivAt (by simp)
  have hpt : hs.localInverse cupTube e p (cupTube p) = p := hs.localInverse_apply_image
  have hmem : ∀ᶠ q in 𝓝 (cupTube p), hs.localInverse cupTube e p q ∈ tubeDomain :=
    hs.localInverse_continuousAt (by rw [hpt]; exact isOpen_tubeDomain.mem_nhds hp)
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [hmem, hs.eventually_right_inverse] with q hq hq'
  conv_lhs => rw [← hq']
  exact injOn_cupTube.leftInvOn_invFunOn hq

theorem contDiffAt_transfer {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeDomain) :
    ContDiffAt ℝ ∞ transfer (cupTube p) := by
  have hl : ContDiffAt ℝ ∞ lineTube (Function.invFunOn cupTube tubeDomain (cupTube p)) := by
    rw [injOn_cupTube.leftInvOn_invFunOn hp]
    exact contDiffOn_lineTube.contDiffAt (isOpen_tubeDomain.mem_nhds hp)
  exact hl.comp (cupTube p) (contDiffAt_invFunOn_cupTube hp)

theorem contDiffOn_transfer : ContDiffOn ℝ ∞ transfer tubeNhd := by
  rw [← image_cupTube]
  rintro _ ⟨p, hp, rfl⟩
  exact (contDiffAt_transfer hp).contDiffWithinAt

theorem fderiv_transfer_comp {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeDomain) (v : ℝ × ℝ × ℝ) :
    fderiv ℝ transfer (cupTube p) (fderiv ℝ cupTube p v) = fderiv ℝ lineTube p v := by
  have hcomp : fderiv ℝ (transfer ∘ cupTube) p =
      (fderiv ℝ transfer (cupTube p)).comp (fderiv ℝ cupTube p) :=
    fderiv_comp p ((contDiffAt_transfer hp).differentiableAt (by simp))
      (contDiff_cupTube.contDiffAt.differentiableAt (by simp))
  have heq : transfer ∘ cupTube =ᶠ[𝓝 p] lineTube := by
    filter_upwards [isOpen_tubeDomain.mem_nhds hp] with p' hp'
    exact transfer_cupTube hp'
  rw [← heq.fderiv_eq, hcomp]
  rfl

theorem preservesAt_transfer {q : ℝ × ℝ × ℝ} (hq : q ∈ tubeNhd) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) transfer q := by
  rw [← image_cupTube] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3) finrank_space finrank_space
    (Module.Basis.ofEquivFun spaceCoord) (Module.Basis.ofEquivFun spaceCoord) rfl rfl ?_
  have hfun : (fun i => mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) transfer (cupTube p)
      ((Module.Basis.ofEquivFun spaceCoord) i)) =
      fun i => fderiv ℝ transfer (cupTube p) ((Module.Basis.ofEquivFun spaceCoord) i) := by
    funext i
    rw [mfderiv_eq_fderiv]
    rfl
  have hd : 0 < det3 (fderiv ℝ transfer (cupTube p) (1, 0, 0))
      (fderiv ℝ transfer (cupTube p) (0, 1, 0)) (fderiv ℝ transfer (cupTube p) (0, 0, 1)) := by
    have h := det3_map (fderiv ℝ transfer (cupTube p)) (fderiv ℝ cupTube p (1, 0, 0))
      (fderiv ℝ cupTube p (0, 1, 0)) (fderiv ℝ cupTube p (0, 0, 1))
    rw [fderiv_transfer_comp hp, fderiv_transfer_comp hp, fderiv_transfer_comp hp] at h
    have hl := det3_fderiv_lineTube_pos hp
    rw [h] at hl
    exact (mul_pos_iff_of_pos_right (det3_fderiv_cupTube_pos hp)).1 hl
  have h := det_spaceCoord_eq_det3 fun i =>
    fderiv ℝ transfer (cupTube p) ((Module.Basis.ofEquivFun spaceCoord) i)
  rw [ofEquivFun_spaceCoord_apply.1, ofEquivFun_spaceCoord_apply.2.1,
    ofEquivFun_spaceCoord_apply.2.2] at h
  refine lt_of_lt_of_eq hd ?_
  exact h.symm.trans (congrArg (Module.Basis.ofEquivFun spaceCoord).det hfun.symm)

end DefectTQFT.ArcBall

end
