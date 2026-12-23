/-
A double cover of the cylinder over the axis of the solid tube that is branched at one point of it.
-/
import Canon.Lemmas.EmbeddedContact.StandardTube

/-!
# A branched double cover of a cylinder

The map `w ↦ 1 + w²` from the sphere to itself, followed by the cylinder over the axis of the solid
tube, is holomorphic off its three punctures `i`, `-i` and infinity.  Its differential vanishes at
the branch point `0`, and no other point has the same image as `0`.

## Main definitions

* `EmbeddedContact.StandardTube.branchedMap`: the map.

## Main results

* `EmbeddedContact.StandardTube.hasMFDerivAt_branchedMap_fst`, `hasMFDerivAt_branchedMap_snd`: the
  differential.
* `EmbeddedContact.StandardTube.tendsto_end_root`, `tendsto_end_infty`: the ends.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold3 Canon.Models.RiemannSphereOnePoint

noncomputable section

namespace EmbeddedContact.StandardTube

open RadialForm (Space3)

/-- The double cover `w ↦ 1 + w²` of the cylinder; its value at infinity plays no part. -/
def branchedMap (x : OnePoint ℂ) : ℝ × SolidTube :=
  x.elim (0, SaddleTube.axis 0) fun w => cylinderMap 1 ((1 + w ^ 2 : ℂ) : OnePoint ℂ)

/-- Opposite points have the same image. -/
theorem branchedMap_neg (w : ℂ) :
    branchedMap ((-w : ℂ) : OnePoint ℂ) = branchedMap (w : OnePoint ℂ) := by
  show cylinderMap 1 ((1 + (-w) ^ 2 : ℂ) : OnePoint ℂ) = _
  rw [neg_sq]
  rfl

/-- The differential of `w ↦ 1 + w²` at `w`. -/
def squareLinear (w : ℂ) : ℂ →L[ℝ] ℂ := ((2 * w) • (1 : ℂ →L[ℂ] ℂ)).restrictScalars ℝ

theorem squareLinear_apply (w h : ℂ) : squareLinear w h = 2 * w * h := by simp [squareLinear]

theorem hasFDerivAt_square (w : ℂ) :
    HasFDerivAt (fun z : ℂ => 1 + z ^ 2) (squareLinear w) w := by
  have h : HasDerivAt (fun z : ℂ => 1 + z ^ 2) (2 * w) w := by
    simpa using (hasDerivAt_pow 2 w).const_add 1
  exact (h.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext_ring (by simp))).restrictScalars ℝ

attribute [local instance] sphereChartedSpace

/-- The height of the double cover has the differential of the composition. -/
theorem hasMFDerivAt_branchedMap_fst {w : ℂ} (hw : 1 + w ^ 2 ≠ 0) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun x => (branchedMap x).1) (w : OnePoint ℂ)
      ((heightLinear 1 (1 + w ^ 2)).comp (squareLinear w)) :=
  hasMFDerivAt_of_coe <| (HasFDerivAt.comp (g := fun z => (branch 1 (1 + w ^ 2) z).1) w
    (hasFDerivAt_branch_fst 1 hw) (hasFDerivAt_square w)).hasMFDerivAt.congr_of_eventuallyEq
      (((hasFDerivAt_square w).continuousAt.eventually (eventually_map_coe 1 hw)).mono
        fun _ h => congrArg Prod.fst h)

/-- The point of the double cover has the differential of the composition. -/
theorem hasMFDerivAt_branchedMap_snd {w : ℂ} (hw : 1 + w ^ 2 ≠ 0) :
    HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡 3) (fun x => (branchedMap x).2) (w : OnePoint ℂ)
      ((projLinear 1 (1 + w ^ 2)).comp (squareLinear w)) := by
  have hp := ((SolidTube.contMDiff_proj 1).mdifferentiable one_ne_zero
    (branch 1 (1 + w ^ 2) (1 + w ^ 2)).2).hasMFDerivAt
  rw [SolidTube.mfderiv_proj] at hp
  exact hasMFDerivAt_of_coe <| (hp.comp (f := fun z : ℂ => (branch 1 (1 + w ^ 2) (1 + z ^ 2)).2) w
    ((hasFDerivAt_branch_snd 1 hw).comp w
      (hasFDerivAt_square w)).hasMFDerivAt).congr_of_eventuallyEq
      (((hasFDerivAt_square w).continuousAt.eventually (eventually_map_coe 1 hw)).mono
        fun _ h => (congrArg Prod.snd h).trans rfl)

/-- The double cover is smooth off its punctures. -/
theorem contMDiffAt_branchedMap {w : ℂ} (hw : 1 + w ^ 2 ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ branchedMap (w : OnePoint ℂ) := by
  have hs : ContDiffAt ℝ ∞ (fun z : ℂ => 1 + z ^ 2) w := by fun_prop
  have hb : ContDiffAt ℝ ∞ (fun z : ℂ => branch 1 (1 + w ^ 2) (1 + z ^ 2)) w :=
    ContDiffAt.comp (g := branch 1 (1 + w ^ 2)) w (contDiffAt_branch 1 hw) hs
  exact contMDiffAt_of_coe <| (hb.fst.contMDiffAt.prodMk
    ((SolidTube.contMDiff_proj ∞ _).comp w hb.snd.contMDiffAt)).congr_of_eventuallyEq
      (hs.continuousAt.eventually (eventually_map_coe 1 hw))

/-- Polar points are multiplied by multiplying the radii and adding the angles. -/
theorem polar_mul_polar (r r' t t' : ℝ) : polar r t * polar r' t' = polar (r * r') (t + t') := by
  simp only [polar, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul]
  ring

/-- Polar points tend to zero with their radius, whatever their angle is. -/
theorem tendsto_polar (s : ℝ → ℝ) :
    Tendsto (fun q : ℝ × ℝ => polar q.1 (s q.2)) (𝓝[>] (0 : ℝ) ×ˢ ⊤) (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_fst.mono_right nhdsWithin_le_nhds)
  filter_upwards [tendsto_fst.eventually (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))] with q hq
  exact (norm_polar hq _).le

/-- The cylinder at the product of a polar point and a number. -/
theorem cylinderMap_polar_mul {r : ℝ} (hr : 0 < r) (t : ℝ) {b : ℂ} (hb : b ≠ 0) :
    cylinderMap 1 ((polar r t * b : ℂ) : OnePoint ℂ) =
      ((2 * Real.pi)⁻¹ * (Real.log r + Real.log ‖b‖),
        SaddleTube.axis (t + (2 * Real.pi)⁻¹ * b.arg)) := by
  have h : polar r t * b = polar (r * ‖b‖) (t + (2 * Real.pi)⁻¹ * b.arg) := by
    nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I b]
    have e : ((2 * Real.pi * (t + (2 * Real.pi)⁻¹ * b.arg) : ℝ) : ℂ) * Complex.I =
        ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I + b.arg * Complex.I := by
      rw [mul_add, mul_inv_cancel_left₀ (by positivity)]
      push_cast
      ring
    rw [polar, polar, e, Complex.exp_add]
    push_cast
    ring
  rw [h, map_polar 1 (mul_pos hr (norm_pos_iff.2 hb)), Real.log_mul hr.ne' (norm_ne_zero_iff.2 hb)]
  simp

/-- The cylinder covered once takes the value at `1` nowhere else. -/
theorem eq_one_of_cylinderMap_eq {w : ℂ} (hw : w ≠ 0)
    (h : cylinderMap 1 (w : OnePoint ℂ) = cylinderMap 1 ((1 : ℂ) : OnePoint ℂ)) : w = 1 := by
  have e1 : (1 : ℕ) / (2 * Real.pi) * Real.log ‖w‖ = (1 : ℕ) / (2 * Real.pi) * Real.log ‖(1 : ℂ)‖ :=
    congrArg Prod.fst h
  have e2 : (((1 : ℕ) / (2 * Real.pi) * w.arg : ℝ) : UnitAddCircle) =
      (((1 : ℕ) / (2 * Real.pi) * (1 : ℂ).arg : ℝ) : UnitAddCircle) :=
    congrArg (fun q : ℝ × SolidTube => q.2.2) h
  have hn : ‖w‖ = 1 := Real.eq_one_of_pos_of_log_eq_zero (norm_pos_iff.2 hw)
    (by simpa [Real.pi_ne_zero] using e1)
  have ha : Complex.exp (w.arg * Complex.I) = 1 := by
    have h2 := congrArg (fun z : UnitAddCircle => (AddCircle.toCircle z : ℂ)) e2
    simp only [AddCircle.toCircle_apply_mk] at h2
    rw [← Circle.coe_exp]
    convert h2 using 3 <;> simp [← mul_assoc, Real.pi_ne_zero]
  rw [← Complex.norm_mul_exp_arg_mul_I w, hn, ha]
  simp

/-- Two points of the axis at nearly the same angle are near to each other, uniformly. -/
theorem eventually_axis_mem {W : Set (SolidTube × SolidTube)} (hW : W ∈ 𝓝ˢ (diagonal SolidTube))
    (c : ℝ) : ∀ᶠ e in 𝓝 c, ∀ s : ℝ, (SaddleTube.axis (s + e), SaddleTube.axis (c + s)) ∈ W := by
  have h : ∀ᶠ e in 𝓝 c, ∀ s ∈ Icc (0 : ℝ) 1,
      (SaddleTube.axis (s + e), SaddleTube.axis (c + s)) ∈ W := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
    have hc : Continuous fun z : ℝ × ℝ =>
        (SaddleTube.axis (z.2 + z.1), SaddleTube.axis (c + z.2)) := by
      unfold SaddleTube.axis
      fun_prop
    exact hc.continuousAt.eventually_mem (mem_nhdsSet_iff_forall.1 hW _ (by
      show SaddleTube.axis (s + c) = SaddleTube.axis (c + s)
      rw [add_comm]))
  refine h.mono fun e he s => ?_
  have h1 := he (Int.fract s) ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  have e1 := SaddleTube.axis_periodic.sub_int_mul_eq ⌊s⌋ (x := s + e)
  have e2 := SaddleTube.axis_periodic.sub_int_mul_eq ⌊s⌋ (x := c + s)
  rw [show s + e - (⌊s⌋ : ℝ) * 1 = Int.fract s + e by rw [Int.fract]; ring] at e1
  rw [show c + s - (⌊s⌋ : ℝ) * 1 = c + Int.fract s by rw [Int.fract]; ring] at e2
  rwa [e1, e2] at h1

/-- A map that is, in polar coordinates at a puncture, the cylinder over the axis covered `m` times
and multiplied by a function without zeros has an end there at the axis covered `m` times. -/
theorem tendsto_end {m : ℕ} (hm : 0 < m) (σ : ℤˣ) {b : ℝ × ℝ → ℂ} {b₀ : ℂ}
    (h₀ : b₀ ∈ Complex.slitPlane) (hb : Tendsto b (𝓝[>] (0 : ℝ) ×ˢ ⊤) (𝓝 b₀))
    {f : ℝ × ℝ → ℝ × SolidTube} (hf : ∀ r t, 0 < r → f (r, t) =
      cylinderMap 1 ((polar (r ^ (-(σ : ℤ) * m)) (m * t) * b (r, t) : ℂ) : OnePoint ℂ)) :
    Tendsto (fun q => ((σ : ℤ) : ℝ) * (f q).1) (𝓝[>] (0 : ℝ) ×ˢ ⊤) atTop ∧
      ∀ W ∈ 𝓝ˢ (diagonal SolidTube), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t : ℝ,
        ((f (r, t)).2, SaddleTube.axis ((2 * Real.pi)⁻¹ * b₀.arg + m * 1 * t)) ∈ W := by
  have hev : ∀ᶠ q : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ ⊤, f q =
      ((2 * Real.pi)⁻¹ * (-(((σ : ℤ) : ℝ) * m * Real.log q.1) + Real.log ‖b q‖),
        SaddleTube.axis (m * q.2 + (2 * Real.pi)⁻¹ * (b q).arg)) := by
    filter_upwards [tendsto_fst.eventually (self_mem_nhdsWithin (s := Ioi (0 : ℝ))),
      hb.eventually_ne (Complex.slitPlane_ne_zero h₀)] with q hq hq'
    rw [show q = (q.1, q.2) from rfl, hf q.1 q.2 hq,
      cylinderMap_polar_mul (zpow_pos hq _) _ hq', Real.log_zpow]
    simp
  refine ⟨?_, fun W hW => ?_⟩
  · have hl : Tendsto (fun q => ((σ : ℤ) : ℝ) * ((2 * Real.pi)⁻¹ * Real.log ‖b q‖))
        (𝓝[>] (0 : ℝ) ×ˢ ⊤) (𝓝 (((σ : ℤ) : ℝ) * ((2 * Real.pi)⁻¹ * Real.log ‖b₀‖))) :=
      ((hb.norm.log (norm_ne_zero_iff.2 (Complex.slitPlane_ne_zero h₀))).const_mul _).const_mul _
    refine ((tendsto_height hm).atTop_add hl).congr' (hev.mono fun q hq => ?_)
    have hσ : ((σ : ℤ) : ℝ) * ((σ : ℤ) : ℝ) = 1 := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
    beta_reduce
    rw [hq]
    field_simp
    linear_combination (m * Real.log q.1) * hσ
  · have ha : Tendsto (fun q => (2 * Real.pi)⁻¹ * (b q).arg) (𝓝[>] (0 : ℝ) ×ˢ ⊤)
        (𝓝 ((2 * Real.pi)⁻¹ * b₀.arg)) :=
      ((Complex.continuousAt_arg h₀).tendsto.comp hb).const_mul _
    filter_upwards [mem_prod_top.1 ((ha.eventually (eventually_axis_mem hW _)).and hev)] with r hr t
    have h := (hr t).1 (m * t)
    rwa [(hr t).2, mul_one]

/-- At a zero `p` of `1 + w²` the double cover has a negative end, covered once. -/
theorem tendsto_end_root {p : ℂ} (hp : 1 + p ^ 2 = 0) (h₀ : 2 * p ∈ Complex.slitPlane)
    {f : ℝ × ℝ → ℝ × SolidTube}
    (hf : ∀ r t, f (r, t) = branchedMap ((p + polar r t : ℂ) : OnePoint ℂ)) :
    Tendsto (fun q => (((-1 : ℤˣ) : ℤ) : ℝ) * (f q).1) (𝓝[>] (0 : ℝ) ×ˢ ⊤) atTop ∧
      ∀ W ∈ 𝓝ˢ (diagonal SolidTube), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t : ℝ,
        ((f (r, t)).2,
          SaddleTube.axis ((2 * Real.pi)⁻¹ * (2 * p).arg + (1 : ℕ) * 1 * t)) ∈ W := by
  have hb : Tendsto (fun q : ℝ × ℝ => 2 * p + polar q.1 q.2) (𝓝[>] (0 : ℝ) ×ˢ ⊤) (𝓝 (2 * p)) := by
    simpa using (tendsto_polar id).const_add (2 * p)
  refine tendsto_end one_pos (-1) h₀ hb fun r t _ => (hf r t).trans ?_
  show cylinderMap 1 ((1 + (p + polar r t) ^ 2 : ℂ) : OnePoint ℂ) = _
  congr 2
  simp
  linear_combination hp

/-- At infinity the double cover has a positive end, covered twice. -/
theorem tendsto_end_infty {f : ℝ × ℝ → ℝ × SolidTube}
    (hf : ∀ r t, 0 < r → f (r, t) = branchedMap (polar r⁻¹ t : OnePoint ℂ)) :
    Tendsto (fun q => (((1 : ℤˣ) : ℤ) : ℝ) * (f q).1) (𝓝[>] (0 : ℝ) ×ˢ ⊤) atTop ∧
      ∀ W ∈ 𝓝ˢ (diagonal SolidTube), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t : ℝ,
        ((f (r, t)).2,
          SaddleTube.axis ((2 * Real.pi)⁻¹ * (1 : ℂ).arg + (2 : ℕ) * 1 * t)) ∈ W := by
  have hb : Tendsto (fun q : ℝ × ℝ => 1 + polar q.1 (-q.2) ^ 2) (𝓝[>] (0 : ℝ) ×ˢ ⊤) (𝓝 1) := by
    simpa using ((tendsto_polar Neg.neg).pow 2).const_add 1
  refine tendsto_end two_pos 1 Complex.one_mem_slitPlane hb fun r t hr => (hf r t hr).trans ?_
  show cylinderMap 1 ((1 + polar r⁻¹ t ^ 2 : ℂ) : OnePoint ℂ) = _
  congr 2
  have h1 : polar r⁻¹ t * polar r (-t) = 1 := by
    rw [polar_mul_polar]
    simp [polar, hr.ne']
  have h2 : polar (r ^ (-((1 : ℤˣ) : ℤ) * (2 : ℕ))) ((2 : ℕ) * t) = polar r⁻¹ t ^ 2 := by
    rw [pow_two, polar_mul_polar, ← pow_two, inv_pow, ← two_mul]
    simp [zpow_neg]
  rw [h2]
  linear_combination (-1 - polar r⁻¹ t * polar r (-t)) * h1

end EmbeddedContact.StandardTube

end
