/-
An insertion near one of its zeros.
-/
import Canon.Lemmas.Analysis.EndomorphismInverse
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Insertion.Ends
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Insertion.NormalFunction
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Insertion.SimpleZero

/-!
# An insertion near a zero

Near a zero `p` an insertion `M` carries a smooth field `w` of vectors, in the kernel at `p`, to
a fixed vector off the range, times a function `α`.  The equation of the insertion gives
`∂̄ α = λ α`, so `α` is the normal zero at `p` times a function that does not vanish at `p`.

## Main results

* `FloerAnalysis.Orientation.exists_contDiff_germ`: a smooth germ has a smooth extension.
* `FloerAnalysis.Orientation.IsInsertion.exists_zeroLine`: the field of vectors.
-/

open Set Filter Topology HeegaardFloer
open scoped ContDiff

noncomputable section

namespace FloerAnalysis.Orientation

/-- A map that is smooth near a point agrees near it with a smooth map. -/
theorem exists_contDiff_germ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {p : ℝ × ℝ} (hf : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ f y) :
    ∃ g : ℝ × ℝ → F, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 p] f := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hf
  let χ : ContDiffBump p := ⟨r / 3, r / 2, by positivity, by linarith⟩
  refine ⟨fun y => χ y • f y, contDiff_iff_contDiffAt.2 fun y => ?_,
    χ.eventuallyEq_one.mono fun y hy => by simp [hy]⟩
  by_cases hy : y ∈ Metric.ball p r
  · exact χ.contDiffAt.smul (hball y hy)
  · have hy' : y ∉ tsupport χ := by
      rw [χ.tsupport_eq]
      exact fun h => hy (Metric.closedBall_subset_ball (half_lt_self hr) h)
    refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy'] with z hz
    simp [hz]

variable {d n : ℕ}

/-- A vector times a complex number, in real terms. -/
theorem smul_eq_re_im (c : ℂ) (w : Fin d → ℂ) :
    c • w = c.re • w + c.im • (Complex.I • w) := by
  funext k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  conv_lhs => rw [← Complex.re_add_im c]
  ring

/-- The part linear over `ℂ` of a real linear map at a complex multiple. -/
theorem half_sub_smul_I (X : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (c : ℂ) (w : Fin d → ℂ) :
    (1 / 2 : ℂ) • (X (c • w) - Complex.I • X (Complex.I • c • w)) =
      c • (1 / 2 : ℂ) • (X w - Complex.I • X (Complex.I • w)) := by
  rw [smul_smul Complex.I c w, smul_eq_re_im c w, smul_eq_re_im (Complex.I * c) w]
  simp only [map_add, map_smul]
  funext k
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  generalize X w k = A
  generalize X (Complex.I • w) k = B
  conv_rhs => rw [← Complex.re_add_im c]
  push_cast
  linear_combination ((c.im : ℂ) * B / 2) * Complex.I_mul_I

namespace IsInsertion

variable {a b : Fin d → ℝ} {S S' M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {p : Fin n → ℝ × ℝ} {v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ}

/-- The zeros lie in the strip, which is a neighbourhood of each. -/
theorem mem_strip (h : IsInsertion a b S S' M p v) (k : Fin n) :
    p k ∈ strip ∧ strip ∈ 𝓝 (p k) :=
  ⟨⟨Ioo_subset_Icc_self (h.interior k).1, mem_univ _⟩,
    mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds (h.interior k))
      fun _ hx => ⟨Ioo_subset_Icc_self hx.1, hx.2⟩⟩

/-- The coordinate on a cokernel is linear over `ℂ`. -/
theorem apply_smul (h : IsInsertion a b S S' M p v) (k : Fin n) (c : ℂ) (w : Fin d → ℂ) :
    v k (c • w) = c * v k w := by
  rw [smul_eq_re_im, map_add, map_smul, map_smul, h.apply_smul_I, Complex.real_smul,
    Complex.real_smul]
  conv_rhs => rw [← Complex.re_add_im c]
  ring

/-- A vector in the kernel at a zero that can be joined to the first basis vector by a segment
which avoids zero, with the nonzero derivative. -/
theorem exists_kernelVector [NeZero d] (h : IsInsertion a b S S' M p v) (k : Fin n) :
    ∃ w : Fin d → ℂ, M (p k) w = 0 ∧
      v k (fderivWithin ℝ M strip (p k) (1, 0) w) ≠ 0 ∧
      ∀ s : ℝ, (1 - s) • (Pi.single 0 1 : Fin d → ℂ) + s • w ≠ 0 := by
  obtain ⟨u, hu, hu', -⟩ := h.simpleZero k
  set c : ℂ := if u 0 = 0 then 1 else (u 0)⁻¹ with hc
  have hc0 : c ≠ 0 := by
    rw [hc]
    split
    · exact one_ne_zero
    · next hne => exact inv_ne_zero hne
  have hu0 : u ≠ 0 := fun e => hu' (by rw [e, map_zero, map_zero])
  have hk := (h.mem_strip k).1
  refine ⟨c • u, ?_, ?_, fun s e => ?_⟩
  · rw [map_complex_smul (h.commute hk), hu, smul_zero]
  · rw [map_complex_smul (commute_fderivWithin (h.contDiffOn.differentiableOn (by simp))
      (fun _ hq => h.commute hq) hk _), h.apply_smul]
    exact mul_ne_zero hc0 hu'
  · have e0 := congrFun e 0
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Pi.zero_apply, smul_eq_mul,
      Complex.real_smul, mul_one] at e0
    rcases eq_or_ne (u 0) 0 with h0 | h0
    · rw [h0, mul_zero, mul_zero, add_zero, Complex.ofReal_eq_zero, sub_eq_zero] at e0
      rw [← e0, sub_self, zero_smul, one_smul, zero_add, smul_eq_zero] at e
      exact e.elim hc0 hu0
    · rw [hc, if_neg h0, inv_mul_cancel₀ h0] at e0
      simp at e0

/-- The pointwise equation on a vector that `M` carries to a multiple of a fixed one. -/
theorem dbar_smul_eq (h : IsInsertion a b S S' M p v) {q : ℝ × ℝ} (hq : strip ∈ 𝓝 q)
    {w : ℝ × ℝ → Fin d → ℂ} (hw : DifferentiableAt ℝ w q) {α : ℝ × ℝ → ℂ}
    (hα : DifferentiableAt ℝ α q) {f : Fin d → ℂ}
    (he : (fun x => M x (w x)) =ᶠ[𝓝 q] fun x => α x • f) :
    dbar α q • f + α q • (1 / 2 : ℂ) • (S' q f - Complex.I • S' q (Complex.I • f)) =
      M q ((fderiv ℝ w q (1, 0) + Complex.I • fderiv ℝ w q (0, 1)) +
        (1 / 2 : ℂ) • (S q (w q) - Complex.I • S q (Complex.I • w q))) := by
  have hqs : q ∈ strip := mem_of_mem_nhds hq
  have hM : DifferentiableAt ℝ M q := (h.contDiffOn.contDiffAt hq).differentiableAt (by simp)
  have hI := fun x => commute_mulI_iff.1 (h.commute hqs) x
  have hd : ∀ z : ℝ × ℝ, fderiv ℝ M q z (w q) + M q (fderiv ℝ w q z) = fderiv ℝ α q z • f :=
    fun z => by
    have e := DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) z
    rw [fderiv_clm_apply hM hw, fderiv_smul_const hα] at e
    rw [add_comm]
    exact e
  have e1 := DFunLike.congr_fun (h.intertwines.eq q hqs) (w q)
  have e2 := DFunLike.congr_fun (h.intertwines.eq q hqs) (Complex.I • w q)
  have hMI : ∀ z : ℝ × ℝ, fderiv ℝ M q z (Complex.I • w q) =
      Complex.I • fderiv ℝ M q z (w q) := fun z => by
    rw [← fderivWithin_of_mem_nhds hq]
    exact commute_mulI_iff.1 (commute_fderivWithin (h.contDiffOn.differentiableOn (by simp))
      (fun _ hx => h.commute hx) hqs z) (w q)
  change dbarField M q (w q) + S' q (M q (w q)) = M q (S q (w q)) at e1
  change dbarField M q (Complex.I • w q) + S' q (M q (Complex.I • w q)) =
    M q (S q (Complex.I • w q)) at e2
  have hb : ∀ x, dbarField M q x = fderiv ℝ M q (1, 0) x + Complex.I • fderiv ℝ M q (0, 1) x :=
    fun x => by
    rw [dbarField, fderivWithin_of_mem_nhds hq]
    rfl
  have he0 : M q (w q) = α q • f := he.self_of_nhds
  rw [hb, he0] at e1
  rw [hb, hI, he0, hMI, hMI] at e2
  have hh : M q ((1 / 2 : ℂ) • (S q (w q) - Complex.I • S q (Complex.I • w q))) =
      (1 / 2 : ℂ) • (M q (S q (w q)) - Complex.I • M q (S q (Complex.I • w q))) := by
    rw [map_complex_smul (h.commute hqs), map_sub, hI]
  rw [map_add, map_add, hI, hh, ← e1, ← e2, ← half_sub_smul_I (S' q) (α q) f, dbar, add_smul,
    mul_smul, ← hd, ← hd]
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (1 / 2 : ℂ) * (fderiv ℝ M q (1, 0) (w q) i +
    Complex.I * fderiv ℝ M q (0, 1) (w q) i) * Complex.I_mul_I

/-- **An insertion near a zero.** -/
theorem exists_zeroLine [NeZero d] (h : IsInsertion a b S S' M p v) (k : Fin n) :
    ∃ (f : Fin d → ℂ) (w : ℝ × ℝ → Fin d → ℂ) (r : ℝ × ℝ → ℂ), ContDiff ℝ ∞ w ∧ ContDiff ℝ ∞ r ∧
      v k f = 1 ∧ r (p k) ≠ 0 ∧
      (∀ s : ℝ, (1 - s) • (Pi.single 0 1 : Fin d → ℂ) + s • w (p k) ≠ 0) ∧
      ∀ᶠ q in 𝓝 (p k), M q (w q) = (zeroFunction (p k) q * r q) • f := by
  obtain ⟨w₀, hw₀, hw₀', hseg⟩ := h.exists_kernelVector k
  obtain ⟨f, hf⟩ := h.surjective k 1
  obtain ⟨hps, hnhds⟩ := h.mem_strip k
  obtain ⟨j, hj⟩ : ∃ j, w₀ j ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hw₀' (by rw [funext hno]; exact (congrArg _ (map_zero _)).trans (map_zero _))
  -- a projection to the kernel, and an invertible field
  let l : (Fin d → ℂ) →L[ℂ] ℂ := (w₀ j)⁻¹ • ContinuousLinearMap.proj (R := ℂ) j
  have hl : l w₀ = 1 := inv_mul_cancel₀ hj
  let P : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := (l.smulRight f).restrictScalars ℝ
  let A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q => M q + P
  have hA : ∀ q y, A q y = M q y + l y • f := fun _ _ => rfl
  have hAI : ∀ q ∈ strip, Commute (A q) (Gauge.mulI d) := fun q hq =>
    commute_mulI_iff.2 fun y => by
      rw [hA, hA, h.map_smul_I q hq, map_smul, smul_add, smul_assoc]
  have hAp : IsUnit (A (p k)) := by
    refine ContinuousLinearMap.isUnit_iff_bijective.2 ?_
    have hsurj : Function.Surjective (A (p k)) := fun u => by
      obtain ⟨x, hx⟩ := (h.eq_zero_iff k (u - v k u • f)).1 (by
        rw [map_sub, h.apply_smul, hf, mul_one, sub_self])
      refine ⟨x + (v k u - l x) • w₀, ?_⟩
      rw [hA, map_add, map_complex_smul (h.commute hps), hw₀, smul_zero, add_zero, map_add,
        map_smul, hl, smul_eq_mul, mul_one, add_sub_cancel, hx, sub_add_cancel]
    exact ⟨LinearMap.injective_iff_surjective.2 hsurj, hsurj⟩
  have hAw : A (p k) w₀ = f := by rw [hA, hw₀, hl, one_smul, zero_add]
  have hsmooth : ∀ᶠ q in 𝓝 (p k), strip ∈ 𝓝 q ∧ IsUnit (A q) := by
    refine (eventually_mem_nhds_iff.2 hnhds).and ?_
    exact ((h.contDiffOn.contDiffAt hnhds).continuousAt.add continuousAt_const).eventually
      (Units.isOpen.mem_nhds hAp)
  have hAinv : ∀ q, strip ∈ 𝓝 q → IsUnit (A q) →
      ContDiffAt ℝ ∞ (fun x => Ring.inverse (A x) f) q := fun q hq hu => by
    obtain ⟨u, hu⟩ := hu
    exact ((hu ▸ u.contDiffAt_ringInverse).comp q
      ((h.contDiffOn.contDiffAt hq).add contDiffAt_const)).clm_apply contDiffAt_const
  obtain ⟨w, hwc, hwe⟩ := exists_contDiff_germ (f := fun x => Ring.inverse (A x) f)
    (hsmooth.mono fun q hq => hAinv q hq.1 hq.2)
  have hwp : w (p k) = w₀ := by
    rw [hwe.self_of_nhds]
    show Ring.inverse (A (p k)) f = w₀
    conv_lhs => rw [← hAw]
    exact DFunLike.congr_fun (Ring.inverse_mul_cancel _ hAp) w₀
  let α : ℝ × ℝ → ℂ := fun q => 1 - l (w q)
  have hαc : ContDiff ℝ ∞ α :=
    contDiff_const.sub ((l.restrictScalars ℝ).contDiff.comp hwc)
  have hMw : (fun q => M q (w q)) =ᶠ[𝓝 (p k)] fun q => α q • f := by
    filter_upwards [hwe, hsmooth] with q e hq
    have e' : A q (w q) = f := by
      rw [e]
      exact DFunLike.congr_fun (Ring.mul_inverse_cancel _ hq.2) f
    rw [hA] at e'
    rw [sub_smul, one_smul, eq_sub_iff_add_eq]
    exact e'
  have hα0 : α (p k) = 0 := by simp [α, hwp, hl]
  -- the rate of `α`
  let u : ℝ × ℝ → Fin d → ℂ := fun q =>
    (1 / 2 : ℂ) • (S' q f - Complex.I • S' q (Complex.I • f))
  let y : ℝ × ℝ → Fin d → ℂ := fun q => (fderiv ℝ w q (1, 0) + Complex.I • fderiv ℝ w q (0, 1)) +
    (1 / 2 : ℂ) • (S q (w q) - Complex.I • S q (Complex.I • w q))
  have hne : ∀ᶠ q in 𝓝 (p k), 1 - α q ≠ 0 :=
    (continuous_const.sub hαc.continuous).continuousAt.eventually_ne (by simp [hα0])
  obtain ⟨lam, hlamc, hlame⟩ := exists_contDiff_germ
    (f := fun q => (l (y q) - l (Ring.inverse (A q) (u q))) / (1 - α q)) (p := p k) (by
      filter_upwards [hsmooth, hne] with q hq hq'
      have hS := h.potential.contDiffOn.contDiffAt hq.1
      have hS' := h.potential'.contDiffOn.contDiffAt hq.1
      have hy : ContDiffAt ℝ ∞ y q :=
        (((hwc.fderiv_right le_rfl).clm_apply contDiff_const).add
          (((hwc.fderiv_right le_rfl).clm_apply contDiff_const).const_smul Complex.I)
            ).contDiffAt.add
        (((hS.clm_apply hwc.contDiffAt).sub
          ((hS.clm_apply (hwc.const_smul Complex.I).contDiffAt).const_smul Complex.I)).const_smul _)
      have hu : ContDiffAt ℝ ∞ u q :=
        ((hS'.clm_apply contDiffAt_const).sub
          ((hS'.clm_apply contDiffAt_const).const_smul Complex.I)).const_smul _
      obtain ⟨e, he⟩ := hq.2
      have hi : ContDiffAt ℝ ∞ (fun x => Ring.inverse (A x)) q :=
        (he ▸ e.contDiffAt_ringInverse).comp q
          ((h.contDiffOn.contDiffAt hq.1).add contDiffAt_const)
      have hden : ContDiffAt ℝ ∞ (fun x => 1 - α x) q := (contDiff_const.sub hαc).contDiffAt
      simp only [div_eq_mul_inv]
      exact (((l.restrictScalars ℝ).contDiff.contDiffAt.comp q hy).sub
        ((l.restrictScalars ℝ).contDiff.contDiffAt.comp q (hi.clm_apply hu))).mul (hden.inv hq'))
  have heq : dbar α =ᶠ[𝓝 (p k)] fun q => lam q * α q := by
    filter_upwards [hlame, hne, hsmooth, hMw.eventuallyEq_nhds, hwe] with q el hq' hq eM ew
    have e : dbar α q • f + α q • u q = M q (y q) :=
      h.dbar_smul_eq hq.1 (hwc.differentiable (by simp) q) (hαc.differentiable (by simp) q) eM
    set B := Ring.inverse (A q)
    have hB : ∀ x, B (A q x) = x := DFunLike.congr_fun (Ring.inverse_mul_cancel _ hq.2)
    have hBI : ∀ (c : ℂ) x, B (c • x) = c • B x :=
      map_complex_smul (commute_inverse (hAI q (mem_of_mem_nhds hq.1)) hq.2)
    have hy : y q = (dbar α q + l (y q)) • w q + α q • B (u q) := by
      conv_lhs => rw [← hB (y q), hA, ← e]
      simp only [map_add, hBI, ← ew]
      module
    have hly := congrArg l hy
    simp only [map_add, map_smul, smul_eq_mul, show l (w q) = 1 - α q by simp [α]] at hly
    rw [el, div_mul_eq_mul_div, eq_div_iff hq']
    linear_combination -hly
  obtain ⟨g, hgc, hαg, hgp⟩ := exists_eq_planeCoord_mul hαc hlamc hα0 heq
  have hgne : g (p k) ≠ 0 := by
    have e := DFunLike.congr_fun (hMw.fderiv_eq (𝕜 := ℝ)) (1, 0)
    rw [fderiv_clm_apply ((h.contDiffOn.contDiffAt hnhds).differentiableAt (by simp))
      (hwc.differentiable (by simp) _), fderiv_smul_const (hαc.differentiable (by simp) _)] at e
    have e' := congrArg (v k) e
    change v k (M (p k) (fderiv ℝ w (p k) (1, 0)) + fderiv ℝ M (p k) (1, 0) (w (p k))) =
      v k (fderiv ℝ α (p k) (1, 0) • f) at e'
    rw [map_add, (h.eq_zero_iff k _).2 ⟨_, rfl⟩, zero_add, hwp, ← fderivWithin_of_mem_nhds hnhds,
      h.apply_smul, hf, mul_one] at e'
    rw [hgp, ← e']
    exact hw₀'
  -- against the normal zero
  have hp : (p k).1 ∈ Ioo (0 : ℝ) 1 := (h.interior k).1
  have hφ := contDiff_zeroFunction hp
  have hrate : ContDiff ℝ ∞ (zeroRate (p k)) := contDiffOn_univ.1
    (ContDiffOn.comp (g := fun a : (ℝ × ℝ) × ℝ × ℝ => zeroRate a.1 a.2)
      (f := fun q : ℝ × ℝ => (p k, q)) contDiffOn_zeroRate
      (contDiff_const.prodMk contDiff_id).contDiffOn fun _ _ => hp)
  obtain ⟨g', hg'c, hφg, hg'p⟩ := exists_eq_planeCoord_mul hφ hrate
    ((zeroFunction_eq_zero_iff hp ⟨hp.1.le, hp.2.le⟩).2 rfl)
    (Eventually.of_forall (dbar_zeroFunction hp))
  have hg'ne : g' (p k) ≠ 0 := hg'p ▸ (fderiv_zeroFunction_self hp).1
  have hg'ev : ∀ᶠ q in 𝓝 (p k), g' q ≠ 0 := hg'c.continuous.continuousAt.eventually_ne hg'ne
  obtain ⟨r, hrc, hre⟩ := exists_contDiff_germ (f := fun q => g q / g' q)
    (hg'ev.mono fun q hq => by
      simp only [div_eq_mul_inv]
      exact hgc.contDiffAt.mul (hg'c.contDiffAt.inv hq))
  refine ⟨f, w, r, hwc, hrc, hf, ?_, hwp ▸ hseg, ?_⟩
  · rw [hre.self_of_nhds]
    exact div_ne_zero hgne hg'ne
  · filter_upwards [hMw, hg'ev, hre] with q e hq er
    rw [e, er, hαg, hφg]
    congr 1
    field_simp

end IsInsertion

end FloerAnalysis.Orientation
