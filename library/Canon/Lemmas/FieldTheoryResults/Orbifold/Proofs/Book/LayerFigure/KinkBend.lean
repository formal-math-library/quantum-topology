/-
A kink removed by one bend with a controlled velocity.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.Kink
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Order.Monotone.Union
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Bending at a kink

One bend `z ↦ z + χ z * ρ (ℓ z) • V` of the negative side removes the kink of slope `V` near the
origin.  The profile `ρ` is the identity near zero, has a small support and its slope stays between
`-ε` and `1`, since it falls off in the logarithm of the distance.  So along a line through the
origin across the hyperplane the velocity stays in a narrow cone about that of the line and that
of its kinked image.

## Main results

* `FieldTheoryResults.Orbifold.exists_bendProfile`: the profile.
* `FieldTheoryResults.Orbifold.exists_kinkBend`: the bend.
-/

open Set Filter Function Topology
open Port (IsRegularAt)
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- A function with support in `[-r, r]`, the identity near zero, with slope in `[-ε, 1]`. -/
theorem exists_bendProfile {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ ρ : ℝ → ℝ, Continuous ρ ∧ (∀ᶠ s in 𝓝 0, ρ s = s) ∧ (∀ s, r ≤ |s| → ρ s = 0) ∧
      (∀ s, |ρ s| ≤ r) ∧ (∀ s < 0, s ≤ ρ s ∧ ρ s ≤ 0) ∧
      ∀ s ≠ 0, ContDiffAt ℝ ∞ ρ s ∧ ∃ d ∈ Icc (-ε) 1, HasDerivAt ρ d s := by
  have hS : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((hS.continuous_deriv (by simp)).continuousOn)
  set M' := max M 0 + 1
  have hM'0 : 0 < M' := by positivity
  have hd : ∀ u, deriv Real.smoothTransition u ≤ M' := fun u => by
    by_cases hu : u ∈ Icc (0 : ℝ) 1
    · linarith [(le_abs_self _).trans (hM u hu), le_max_left M 0]
    · suffices deriv Real.smoothTransition u = 0 by linarith
      rw [mem_Icc, not_and_or, not_le, not_le] at hu
      rcases hu with hu | hu
      · rw [(show Real.smoothTransition =ᶠ[𝓝 u] fun _ => 0 from (eventually_lt_nhds hu).mono
          fun v hv => Real.smoothTransition.zero_of_nonpos hv.le).deriv_eq, deriv_const]
      · rw [(show Real.smoothTransition =ᶠ[𝓝 u] fun _ => 1 from (eventually_gt_nhds hu).mono
          fun v hv => Real.smoothTransition.one_of_one_le hv.le).deriv_eq, deriv_const]
  set κ := ε / M'
  have hκ : 0 < κ := div_pos hε hM'0
  set θ : ℝ → ℝ := fun s => Real.smoothTransition (κ * (Real.log r - Real.log s)) with hθ
  have hθ01 : ∀ s, 0 ≤ θ s ∧ θ s ≤ 1 := fun s =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hzero : ∀ s, r ≤ |s| → θ s = 0 := fun s hs => by
    refine Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hκ.le ?_)
    rw [← Real.log_abs s, sub_nonpos]
    exact Real.log_le_log hr hs
  have hle : ∀ s, |s * θ s| ≤ |s| := fun s => by
    rw [abs_mul, abs_of_nonneg (hθ01 s).1]
    exact mul_le_of_le_one_right (abs_nonneg s) (hθ01 s).2
  have hsmooth : ∀ s ≠ 0, ContDiffAt ℝ ∞ (fun s => s * θ s) s := fun s hs =>
    contDiffAt_id.mul (hS.contDiffAt.comp s
      (contDiffAt_const.mul (contDiffAt_const.sub (Real.contDiffAt_log.2 hs))))
  have hone : ∀ᶠ s in 𝓝 (0 : ℝ), s * θ s = s := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (mul_pos hr (Real.exp_pos (-κ⁻¹)))] with s hs
    rcases eq_or_ne s 0 with rfl | hne
    · simp
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hs
    have hlog : Real.log s ≤ Real.log r - κ⁻¹ := by
      rw [← Real.log_abs s]
      refine (Real.log_le_log (abs_pos.2 hne) hs.le).trans_eq ?_
      rw [Real.log_mul hr.ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
    have : θ s = 1 := Real.smoothTransition.one_of_one_le (by
      calc (1 : ℝ) = κ * κ⁻¹ := (mul_inv_cancel₀ hκ.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hκ.le)
    rw [this, mul_one]
  refine ⟨fun s => s * θ s, ?_, hone, fun s hs => by simp [hzero s hs], fun s => ?_,
    fun s hs => ⟨le_mul_of_le_one_right hs.le (hθ01 s).2,
      mul_nonpos_of_nonpos_of_nonneg hs.le (hθ01 s).1⟩, fun s hs => ⟨hsmooth s hs, ?_⟩⟩
  · refine continuous_iff_continuousAt.2 fun s => ?_
    rcases eq_or_ne s 0 with rfl | hs
    · exact (continuousAt_id.congr (hone.mono fun t ht => ht.symm))
    · exact (hsmooth s hs).continuousAt
  · rcases le_or_gt r |s| with h | h
    · simp [hzero s h, hr.le]
    · exact (hle s).trans h.le
  · set u := κ * (Real.log r - Real.log s)
    have h1 : HasDerivAt (fun s => κ * (Real.log r - Real.log s)) (κ * -s⁻¹) s :=
      ((Real.hasDerivAt_log hs).const_sub _).const_mul κ
    have h2 := ((hS.differentiable (by simp) u).hasDerivAt).comp s h1
    refine ⟨Real.smoothTransition u - κ * deriv Real.smoothTransition u, ⟨?_, ?_⟩,
      ((hasDerivAt_id s).mul h2).congr_deriv (by simp; field_simp; ring)⟩
    · have := mul_le_mul_of_nonneg_left (hd u) hκ.le
      rw [show κ * M' = ε from div_mul_cancel₀ ε hM'0.ne'] at this
      linarith [(hθ01 s).1]
    · linarith [Real.smoothTransition.le_one u,
        mul_nonneg hκ.le (Real.smoothTransition.monotone.deriv_nonneg (x := u))]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A kink is bent away.**  The shear of the negative side by `V`, near the origin; supported in
a given neighbourhood, fixed on the other side, regular on this one, and along the line of `n`
with velocity `n + d • V` for slopes `d` in `[-ε, 1]`. -/
theorem exists_kinkBend [FiniteDimensional ℝ E] (ℓ : E →L[ℝ] ℝ) {n V : E} (hn : ℓ n = 1)
    (hV : 0 < 1 + ℓ V) {U : Set E} (hU : U ∈ 𝓝 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (e : E ≃ₜ E) (K : Set E), IsCompact K ∧ K ⊆ U ∧ IsKinkMove ℓ K e ∧
      (∀ᶠ z in 𝓝 0, ℓ z ≤ 0 → e z = z + ℓ z • V) ∧
      ∀ s < (0 : ℝ), ∃ d ∈ Icc (-ε) 1, HasDerivAt (fun t : ℝ => e (t • n)) (n + d • V) s := by
  obtain ⟨R, hR, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
  let b : ContDiffBump (0 : E) := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  obtain ⟨L, hL⟩ := (b.contDiff (n := 1)).lipschitzWith_of_hasCompactSupport
    b.hasCompactSupport one_ne_zero
  -- the constants
  set c : ℝ := min 1 (1 + ℓ V) with hc
  have hc0 : 0 < c := lt_min one_pos hV
  have hc1 : c ≤ 1 := min_le_left _ _
  set ε' : ℝ := min ε (c / (4 * (|ℓ V| + 1))) with hε'
  have hε'0 : 0 < ε' := lt_min hε (by positivity)
  set r : ℝ := min (R / (2 * (‖n‖ + 1))) (c / (4 * (L * ‖V‖ + 1))) with hr
  have hr0 : 0 < r := lt_min (by positivity) (by positivity)
  obtain ⟨ρ, hρ, hρ0, hρr, hρle, hρneg, hρd⟩ := exists_bendProfile hr0 hε'0
  set g : E → ℝ := fun z => b z * ρ (min (ℓ z) 0) with hg
  have hρz : ρ 0 = 0 := hρ0.self_of_nhds
  have hgc : Continuous g := b.continuous.mul (hρ.comp (ℓ.continuous.min continuous_const))
  have hgle : ∀ z, |g z| ≤ r := fun z => by
    rw [hg, abs_mul, abs_of_nonneg b.nonneg]
    exact (mul_le_of_le_one_left (abs_nonneg _) b.le_one).trans (hρle _)
  have hgpos : ∀ z, 0 ≤ ℓ z → g z = 0 := fun z hz => by simp [hg, min_eq_right hz, hρz]
  have hev : ∀ z, ℓ z < 0 → g =ᶠ[𝓝 z] fun y => b y * ρ (ℓ y) := fun z hz => by
    filter_upwards [(isOpen_lt ℓ.continuous continuous_const).mem_nhds hz] with y hy
    rw [hg]
    simp [min_eq_left (le_of_lt (show ℓ y < 0 from hy))]
  have hsm : ∀ z, ℓ z < 0 → ContDiffAt ℝ ∞ g z := fun z hz =>
    (b.contDiffAt.mul ((hρd _ hz.ne).1.comp z ℓ.contDiff.contDiffAt)).congr_of_eventuallyEq
      (hev z hz)
  -- the derivative along the direction of the bend
  have hdir : ∀ z, ℓ z < 0 → 0 < 1 + fderiv ℝ g z V := fun z hz => by
    obtain ⟨-, d, hd, hder⟩ := hρd _ hz.ne
    have hfd : HasFDerivAt g
        (b z • (d • ℓ) + ρ (ℓ z) • fderiv ℝ b z) z :=
      (((b.contDiff.differentiable (by simp : (1 : WithTop ℕ∞) ≠ 0) z).hasFDerivAt.mul
        (hder.comp_hasFDerivAt z ℓ.hasFDerivAt))).congr_of_eventuallyEq (hev z hz)
    rw [hfd.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    have h1 : |ρ (ℓ z) * fderiv ℝ b z V| ≤ c / 4 := by
      have hb := (ContinuousLinearMap.le_opNorm (fderiv ℝ b z) V).trans
        (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hL) (norm_nonneg V))
      rw [Real.norm_eq_abs] at hb
      rw [abs_mul]
      calc |ρ (ℓ z)| * |fderiv ℝ b z V| ≤ c / (4 * (L * ‖V‖ + 1)) * (L * ‖V‖) :=
            mul_le_mul ((hρle _).trans (min_le_right _ _)) hb (abs_nonneg _) (by positivity)
        _ ≤ c / 4 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
    have h2 : c - c / 4 - 1 ≤ b z * (d * ℓ V) := by
      have hb0 := b.nonneg (x := z)
      have hb1 := b.le_one (x := z)
      have hsmall : ε' * |ℓ V| ≤ c / 4 := by
        refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)).trans ?_
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [abs_nonneg (ℓ V)]
      have hx0 : -ε' ≤ b z * d := by nlinarith [hd.1, hε'0]
      have hx1 : b z * d ≤ 1 := by nlinarith [hd.2]
      rw [← mul_assoc]
      rcases le_or_gt 0 (ℓ V) with h | h
      · have := mul_le_mul_of_nonneg_right hx0 h
        rw [abs_of_nonneg h] at hsmall
        linarith
      · have := mul_le_mul_of_nonpos_right hx1 h.le
        linarith [min_le_right 1 (1 + ℓ V)]
    linarith [(abs_le.1 h1).1]
  -- a bijection
  have hG : ∀ z, StrictMono fun t : ℝ => t + g (z + t • V) := fun z => by
    have hcont : Continuous fun t : ℝ => t + g (z + t • V) :=
      continuous_id.add (hgc.comp (by fun_prop))
    have hpos : ∀ t : ℝ, ℓ z + t * ℓ V ≠ 0 → 0 < deriv (fun t => t + g (z + t • V)) t :=
      fun t ht => by
      have hline : HasDerivAt (fun t : ℝ => z + t • V) V t := by
        simpa using ((hasDerivAt_id t).smul_const V).const_add z
      have hval : ℓ (z + t • V) = ℓ z + t * ℓ V := by simp
      rcases ht.lt_or_gt with hlt | hgt
      · have hz : ℓ (z + t • V) < 0 := hval ▸ hlt
        have hd := ((hsm _ hz).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hline
        rw [show (fun t => t + g (z + t • V)) = id + g ∘ fun t => z + t • V from rfl,
          ((hasDerivAt_id t).add hd).deriv]
        exact hdir _ hz
      · have hev : (fun t => t + g (z + t • V)) =ᶠ[𝓝 t] id := by
          filter_upwards [((by fun_prop : Continuous fun t => ℓ z + t * ℓ V)).continuousAt
            |>.eventually (eventually_gt_nhds hgt)] with s hs
          simp [hgpos (z + s • V) (by simp; linarith)]
        rw [hev.deriv_eq, deriv_id]
        exact one_pos
    rcases eq_or_ne (ℓ V) 0 with h | h
    · rcases lt_or_ge (ℓ z) 0 with hz | hz
      · exact strictMono_of_deriv_pos fun t => hpos t (by simp [h, hz.ne])
      · intro s t hst
        simpa [hgpos (z + s • V) (by simp [h, hz]), hgpos (z + t • V) (by simp [h, hz])] using hst
    · have hne : ∀ t, t ≠ -ℓ z / ℓ V → ℓ z + t * ℓ V ≠ 0 := fun t ht e => ht (by
        rw [eq_div_iff h]; linarith)
      refine StrictMonoOn.Iic_union_Ici (a := -ℓ z / ℓ V) ?_ ?_
      · refine strictMonoOn_of_deriv_pos (convex_Iic _) hcont.continuousOn fun t ht => ?_
        rw [interior_Iic] at ht
        exact hpos t (hne t (mem_Iio.1 ht).ne)
      · refine strictMonoOn_of_deriv_pos (convex_Ici _) hcont.continuousOn fun t ht => ?_
        rw [interior_Ici] at ht
        exact hpos t (hne t (mem_Ioi.1 ht).ne')
  let f : E → E := fun z => z + g z • V
  have hinj : Injective f := fun z z' he => by
    set t := g z - g z'
    have hz' : z' = z + t • V := by
      rw [show t • V = g z • V - g z' • V from sub_smul _ _ _, ← add_sub_assoc]
      exact eq_sub_of_add_eq he.symm
    have ht : t + g (z + t • V) = 0 + g (z + (0 : ℝ) • V) := by rw [← hz']; simp [t]
    rw [hz', (hG z).injective ht, zero_smul, add_zero]
  have hsurj : Surjective f := fun w => by
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (a := -r) (b := r) (by linarith)
      (f := fun t : ℝ => t + g (w + t • V))
      ((continuous_id.add (hgc.comp (by fun_prop))).continuousOn)
      (show (0 : ℝ) ∈ Icc _ _ from
        ⟨by linarith [(abs_le.1 (hgle (w + (-r) • V))).2],
          by linarith [(abs_le.1 (hgle (w + r • V))).1]⟩)
    refine ⟨w + t • V, ?_⟩
    simp only [f, add_assoc, ← add_smul, ht, zero_smul, add_zero]
  have hoff : ∀ z, z ∉ tsupport b → f z = z := fun z hz => by
    simp [f, hg, image_eq_zero_of_notMem_tsupport hz]
  have hclosed : IsClosedMap f := (isProperMap_iff_tendsto_cocompact.2
    ⟨continuous_id.add (hgc.smul continuous_const), tendsto_id.congr' <| by
      filter_upwards [b.hasCompactSupport.compl_mem_cocompact] with z hz
      exact (hoff z hz).symm⟩).isClosedMap
  let e := (Equiv.ofBijective f ⟨hinj, hsurj⟩).toHomeomorphOfContinuousClosed
    (continuous_id.add (hgc.smul continuous_const)) hclosed
  have he : ∀ z, e z = z + g z • V := fun z => rfl
  refine ⟨e, tsupport b, b.hasCompactSupport, b.tsupport_eq ▸ hball,
    ⟨fun z hz => hoff z hz, fun z hz => by simp [he, hgpos z hz], fun z hz => ?_, fun z hz => ?_⟩,
    ?_, fun s hs => ?_⟩
  · -- the side is kept
    obtain ⟨h1, h2⟩ := hρneg _ hz
    have hb0 := b.nonneg (x := z)
    have hb1 := b.le_one (x := z)
    rw [he, map_add, map_smul, smul_eq_mul, hg]
    simp only [min_eq_left hz.le]
    rcases le_or_gt 0 (ℓ V) with h | h
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos hb0 h2]
    · have hx : ℓ z ≤ b z * ρ (ℓ z) := by nlinarith
      have := mul_le_mul_of_nonpos_right hx h.le
      nlinarith
  · refine IsRegularAt.congr_of_eventuallyEq (f := f) ?_ (Eventually.of_forall he)
    refine .of_injective rfl (contDiffAt_id.add ((hsm z hz).smul contDiffAt_const))
      ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
    have hd : HasFDerivAt f (ContinuousLinearMap.id ℝ E + (fderiv ℝ g z).smulRight V) z :=
      (hasFDerivAt_id z).add (((hsm z hz).differentiableAt (by simp)).hasFDerivAt.smul_const V)
    rw [hd.fderiv] at hv
    simp only [_root_.add_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply] at hv
    set x := fderiv ℝ g z v
    have hx : x * (1 + fderiv ℝ g z V) = 0 := by
      have := congrArg (fderiv ℝ g z) hv
      rw [map_add, map_smul, map_zero, smul_eq_mul] at this
      linear_combination this
    rw [(mul_eq_zero.1 hx).resolve_right (hdir z hz).ne'] at hv
    simpa using hv
  · filter_upwards [b.eventuallyEq_one, ℓ.continuous.tendsto' 0 0 (map_zero ℓ) |>.eventually hρ0]
      with z hz hz' hle
    simp [he, hg, hz, min_eq_left hle, hz']
  · obtain ⟨-, d, hd, hder⟩ := hρd s hs.ne
    refine ⟨d, ⟨(neg_le_neg (min_le_left _ _)).trans hd.1, hd.2⟩, ?_⟩
    refine (((hasDerivAt_id s).smul_const n).add (hder.smul_const V)).congr_deriv (by simp)
      |>.congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds hs] with t ht
    have hval : ℓ (t • n) = t := by simp [hn]
    rw [he, hg]
    simp only [hval, min_eq_left ht.le, id_eq]
    rcases le_or_gt r |t| with h | h
    · simp [hρr t h]
    · rw [show b (t • n) = 1 from b.one_of_mem_closedBall (by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs]
        have hrn := h.le.trans (min_le_left _ _)
        calc |t| * ‖n‖ ≤ R / (2 * (‖n‖ + 1)) * ‖n‖ :=
              mul_le_mul_of_nonneg_right hrn (norm_nonneg n)
          _ ≤ R / 2 := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith [norm_nonneg n]), one_mul]
      rfl

end FieldTheoryResults.Orbifold
