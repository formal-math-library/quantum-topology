/-
Division of smooth functions of several variables by a defining function of a hypersurface.
-/
import Canon.Lemmas.Analysis.Hadamard
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Division by a defining function

Let `f` be a smooth real function on a finite-dimensional space whose differential does not
vanish on its zero set.  A smooth function `g` which vanishes there is a smooth multiple of `f`.
If `g` has moreover a regular zero set and the signs of `f`, the multiplier is positive: two
defining functions of one domain differ by a positive smooth factor.

## Main results

* `DefiningQuotient.exists_contDiffAt_mul`: the local division.
* `DefiningQuotient.exists_contDiffOn_pos_mul`: two defining functions differ by a positive
  smooth factor.
-/

open Filter Set
open scoped ContDiff Topology

noncomputable section

namespace DefiningQuotient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A function smooth at a point agrees near the point with a globally smooth function. -/
theorem exists_contDiff_eventuallyEq {f : E → ℝ} {p : E} {U : Set E} (hU : IsOpen U)
    (hp : p ∈ U) (hf : ContDiffOn ℝ ∞ f U) : ∃ F : E → ℝ, ContDiff ℝ ∞ F ∧ F =ᶠ[𝓝 p] f := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU p hp
  let χ : ContDiffBump p := ⟨r / 4, r / 2, by positivity, by linarith⟩
  refine ⟨fun x => χ x * f x, contDiff_iff_contDiffAt.2 fun x => ?_,
    χ.eventuallyEq_one.mono fun x hx => by simp [hx]⟩
  by_cases hx : x ∈ Metric.ball p r
  · exact χ.contDiff.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds (hrU hx)))
  · have hfar : ∀ᶠ y in 𝓝 x, r / 2 < dist y p := by
      refine (continuous_id.dist continuous_const).continuousAt.eventually_const_lt ?_
      simp only [Metric.mem_ball, not_lt] at hx
      simp only [id_eq]
      linarith
    exact contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq
      (hfar.mono fun y hy => by simp [χ.zero_of_le_dist hy.le])

/-- **Division by a regular function.**  If `f` and `g` are smooth on an open set, `g` vanishes
at the zeros of `f`, and the differential of `f` does not vanish at the zero `p`, then near `p`
the function `g` is the product of `f` and a smooth function. -/
theorem exists_contDiffAt_mul {f g : E → ℝ} {U : Set E} (hU : IsOpen U) {p : E} (hp : p ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (hfp : f p = 0)
    (hdf : fderiv ℝ f p ≠ 0) (hz : ∀ x ∈ U, f x = 0 → g x = 0) :
    ∃ q : E → ℝ, ContDiffAt ℝ ∞ q p ∧ ∀ᶠ x in 𝓝 p, g x = q x * f x := by
  obtain ⟨G, hG, hGg⟩ := exists_contDiff_eventuallyEq hU hp hg
  obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ f p v ≠ 0 := by
    by_contra h
    push Not at h
    exact hdf (ContinuousLinearMap.ext fun v => by simpa using h v)
  set L := fderiv ℝ f p with hL
  set w : E := (L v)⁻¹ • v with hw
  have hLw : L w = 1 := by rw [hw, map_smul, smul_eq_mul, inv_mul_cancel₀ hv]
  -- coordinates in which `f` is the linear function `L`
  set Φ : E → E := fun x => x - p + (f x - L (x - p)) • w with hΦ
  have hfat : ContDiffAt ℝ ∞ f p := hf.contDiffAt (hU.mem_nhds hp)
  have hΦs : ContDiffAt ℝ ∞ Φ p :=
    (contDiffAt_id.sub contDiffAt_const).add
      ((hfat.sub (L.contDiff.contDiffAt.comp p (contDiffAt_id.sub contDiffAt_const))).smul
        contDiffAt_const)
  have hΦd : HasFDerivAt Φ ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) p := by
    have h1 : HasFDerivAt (fun x : E => x - p) (ContinuousLinearMap.id ℝ E) p :=
      (hasFDerivAt_id p).sub_const p
    have h2 : HasFDerivAt (fun x => f x - L (x - p)) (L - L) p := by
      have := (hfat.differentiableAt (by simp)).hasFDerivAt.sub (L.hasFDerivAt.comp p h1)
      rw [ContinuousLinearMap.comp_id] at this
      exact this
    refine (h1.add (h2.smul_const w)).congr_fderiv ?_
    ext x
    simp
  have hLΦ : ∀ x, L (Φ x) = f x := fun x => by
    simp only [hΦ, map_add, map_smul, hLw, smul_eq_mul, mul_one]
    ring
  have hΦp : Φ p = 0 := by simp [hΦ, hfp]
  set e := hΦs.toOpenPartialHomeomorph Φ hΦd (by simp) with he
  have hee : ∀ x, e x = Φ x := fun x => rfl
  have hps : p ∈ e.source := hΦs.mem_toOpenPartialHomeomorph_source hΦd (by simp)
  have h0t : (0 : E) ∈ e.target := by
    have := e.map_source hps
    rwa [hee, hΦp] at this
  have hsymm0 : e.symm 0 = p := by
    have := e.left_inv hps
    rwa [hee, hΦp] at this
  -- near `p` the map `e` has invertible differentials, so its inverse is smooth near `0`
  have hdfc : ContinuousOn (fderiv ℝ f) U := hf.continuousOn_fderiv_of_isOpen hU (by simp)
  let U' : Set E := U ∩ (fun x => fderiv ℝ f x w) ⁻¹' {(0 : ℝ)}ᶜ
  have hU' : IsOpen U' :=
    (hdfc.clm_apply continuousOn_const).isOpen_inter_preimage hU isOpen_compl_singleton
  have hpU' : p ∈ U' := ⟨hp, by simp [← hL, hLw]⟩
  let W : Set E := e.target ∩ e.symm ⁻¹' U'
  have hW : IsOpen W := e.continuousOn_symm.isOpen_inter_preimage e.open_target hU'
  have h0W : (0 : E) ∈ W := ⟨h0t, by rw [Set.mem_preimage, hsymm0]; exact hpU'⟩
  have hes : ContDiffOn ℝ ∞ e.symm W := fun y hy => by
    obtain ⟨hyt, hyU, hyw⟩ := hy
    set x := e.symm y
    have hfx : HasFDerivAt f (fderiv ℝ f x) x :=
      ((hf.contDiffAt (hU.mem_nhds hyU)).differentiableAt (by simp)).hasFDerivAt
    set D := fderiv ℝ f x
    let A : E →L[ℝ] E := ContinuousLinearMap.id ℝ E + (D - L).smulRight w
    let B : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - ((D w)⁻¹ • (D - L)).smulRight w
    have hyw' : D w ≠ 0 := hyw
    have hA : HasFDerivAt Φ A x := by
      have h1 : HasFDerivAt (fun z : E => z - p) (ContinuousLinearMap.id ℝ E) x :=
        (hasFDerivAt_id x).sub_const p
      have h2 : HasFDerivAt (fun z => f z - L (z - p)) (D - L) x := by
        have := hfx.sub (L.hasFDerivAt.comp x h1)
        rw [ContinuousLinearMap.comp_id] at this
        exact this
      exact h1.add (h2.smul_const w)
    have hAB : ∀ z, B (A z) = z ∧ A (B z) = z := fun z => by
      constructor <;>
      · simp only [A, B, add_apply, sub_apply,
          ContinuousLinearMap.coe_id', id_eq, ContinuousLinearMap.smulRight_apply, map_add,
          map_sub, map_smul, smul_apply, smul_eq_mul, hLw]
        match_scalars
        all_goals field_simp
        all_goals ring
    let A' : E ≃L[ℝ] E := ContinuousLinearEquiv.equivOfInverse A B
      (fun z => (hAB z).1) (fun z => (hAB z).2)
    have hΦx : ContDiffAt ℝ ∞ Φ x := by
      refine ContDiffAt.add (contDiffAt_id.sub contDiffAt_const) ?_
      exact ((hf.contDiffAt (hU.mem_nhds hyU)).sub
        (L.contDiff.contDiffAt.comp x (contDiffAt_id.sub contDiffAt_const))).smul contDiffAt_const
    exact (e.contDiffAt_symm (f₀' := A') hyt hA hΦx).contDiffWithinAt
  -- the function `g` in these coordinates, made global
  obtain ⟨V, hV, hHV⟩ : ∃ V ∈ 𝓝 (0 : E), ∀ y ∈ V,
      y ∈ e.target ∧ e.symm y ∈ U ∧ G (e.symm y) = g (e.symm y) := by
    have hc : Tendsto e.symm (𝓝 0) (𝓝 p) := by
      have := (e.continuousAt_symm h0t).tendsto
      rwa [hsymm0] at this
    exact ⟨_, Filter.inter_mem (e.open_target.mem_nhds h0t)
      (hc.eventually (Filter.inter_mem (hU.mem_nhds hp) hGg)),
      fun y hy => ⟨hy.1, hy.2.1, hy.2.2⟩⟩
  obtain ⟨H, hH', hHeq⟩ := exists_contDiff_eventuallyEq hW h0W
    (hG.comp_contDiffOn hes : ContDiffOn ℝ ∞ (fun y => G (e.symm y)) W)
  -- its mean derivative along `w` from the plane `L = 0`
  let Q : E → ℝ := fun y => ∫ s in (0 : ℝ)..1, fderiv ℝ H (y - L y • w + s • (L y • w)) w
  have hQ : ContDiff ℝ ∞ Q := by
    refine contDiff_intervalIntegral_of_contDiff ?_
    have h1 : ContDiff ℝ ∞ (fderiv ℝ H) := hH'.fderiv_right (by simp)
    have h2 : ContDiff ℝ ∞ fun z : E × ℝ => z.1 - L z.1 • w + z.2 • (L z.1 • w) := by fun_prop
    exact (h1.comp h2).clm_apply contDiff_const
  have hQeq : ∀ y, H y - H (y - L y • w) = L y * Q y := fun y => by
    have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => H (y - L y • w + s • (L y • w)))
          (L y * fderiv ℝ H (y - L y • w + s • (L y • w)) w) s := by
      intro s _
      have h1 : HasDerivAt (fun s : ℝ => y - L y • w + s • (L y • w)) (L y • w) s := by
        simpa using ((hasDerivAt_id s).smul_const (L y • w)).const_add (y - L y • w)
      have h2 := ((hH'.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt s h1
      rw [map_smul, smul_eq_mul] at h2
      exact h2
    have hc : Continuous fun s : ℝ => L y * fderiv ℝ H (y - L y • w + s • (L y • w)) w := by
      have h1 : Continuous (fderiv ℝ H) := (hH'.fderiv_right (m := ∞) (by simp)).continuous
      fun_prop
    have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)
    rw [intervalIntegral.integral_const_mul] at h3
    simpa [Q] using h3.symm
  refine ⟨fun x => Q (Φ x), hQ.contDiffAt.comp p hΦs, ?_⟩
  have hΦt : Tendsto Φ (𝓝 p) (𝓝 0) := by
    have := hΦs.continuousAt.tendsto
    rwa [hΦp] at this
  have hproj : Tendsto (fun y : E => y - L y • w) (𝓝 0) (𝓝 0) := by
    have h : Continuous fun y : E => y - L y • w := by fun_prop
    simpa using h.tendsto 0
  filter_upwards [hΦt.eventually (hHeq.and hV), hΦt.eventually (hproj.eventually (hHeq.and hV)),
    e.open_source.mem_nhds hps] with x ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ hxs
  obtain ⟨-, hx3, hx4⟩ := hHV _ hx2
  obtain ⟨hy5, hy3, hy4⟩ := hHV _ hy2
  have hxe : e.symm (Φ x) = x := e.left_inv hxs
  have hy0 : f (e.symm (Φ x - L (Φ x) • w)) = 0 := by
    rw [← hLΦ, ← hee (e.symm _), e.right_inv hy5]
    simp [hLw]
  rw [Function.comp_apply] at hx1 hy1
  have h0 : H (Φ x - L (Φ x) • w) = 0 := by rw [hy1, hy4, hz _ hy3 hy0]
  have := hQeq (Φ x)
  rw [h0, sub_zero, hx1, hx4, hxe, hLΦ] at this
  rw [this, mul_comm]

/-- **Two defining functions differ by a positive factor.**  Let `f` and `g` be smooth on an open
set `U`, negative, zero and positive at the same points, with differentials that do not vanish
at the zeros.  Then `g = q f` on `U` for a positive smooth function `q`. -/
theorem exists_contDiffOn_pos_mul {f g : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (hdf : ∀ x ∈ U, f x = 0 → fderiv ℝ f x ≠ 0) (hdg : ∀ x ∈ U, g x = 0 → fderiv ℝ g x ≠ 0)
    (hneg : ∀ x ∈ U, f x < 0 ↔ g x < 0) (hzero : ∀ x ∈ U, f x = 0 ↔ g x = 0) :
    ∃ q : E → ℝ, ContDiffOn ℝ ∞ q U ∧ (∀ x ∈ U, 0 < q x) ∧ ∀ x ∈ U, g x = q x * f x := by
  classical
  have hdir : ∀ x, x ∈ U ∧ f x = 0 → ∃ v, fderiv ℝ f x v ≠ 0 := fun x hx => by
    by_contra h
    push Not at h
    exact hdf x hx.1 hx.2 (ContinuousLinearMap.ext fun v => by simpa using h v)
  choose v hv using hdir
  let q : E → ℝ := fun x =>
    if h : x ∈ U ∧ f x = 0 then fderiv ℝ g x (v x h) / fderiv ℝ f x (v x h) else g x / f x
  have hoff : ∀ x ∈ U, f x ≠ 0 → q x = g x / f x := fun x hx h => by
    simp [q, dif_neg (fun h' : x ∈ U ∧ f x = 0 => h h'.2)]
  have hpos : ∀ x ∈ U, f x ≠ 0 → 0 < g x / f x := fun x hx h => by
    rcases lt_or_gt_of_ne h with h | h
    · exact div_pos_of_neg_of_neg ((hneg x hx).1 h) h
    · refine div_pos (lt_of_le_of_ne ?_ fun h0 => h.ne' ((hzero x hx).2 h0.symm)) h
      exact not_lt.1 fun h0 => (lt_asymm h) ((hneg x hx).2 h0)
  have hloc : ∀ x ∈ U, ContDiffAt ℝ ∞ q x ∧ 0 < q x ∧ g x = q x * f x := by
    intro x hx
    by_cases hfx : f x = 0
    · obtain ⟨k, hk, hkx⟩ := exists_contDiffAt_mul hU hx hf hg hfx (hdf x hx hfx)
        fun y hy => (hzero y hy).1
      obtain ⟨V, hVo, hxV, hVs⟩ := hk.contDiffOn' (m := 1) (by simp)
        (fun h => absurd h (by simp))
      have hkd : ∀ᶠ y in 𝓝 x, f y = 0 →
          fderiv ℝ g y = k y • fderiv ℝ f y := by
        filter_upwards [hkx.eventually_nhds, hVo.mem_nhds hxV, hU.mem_nhds hx]
          with y hy hyV hyU hfy
        have hy' : g =ᶠ[𝓝 y] fun z => k z * f z := hy
        rw [hy'.fderiv_eq,
          fderiv_fun_mul (((hVs.mono (by simp)).contDiffAt (hVo.mem_nhds hyV)).differentiableAt one_ne_zero)
            ((hf.contDiffAt (hU.mem_nhds hyU)).differentiableAt (by simp)), hfy, zero_smul,
          add_zero]
      have hqk : q =ᶠ[𝓝 x] k := by
        filter_upwards [hkx, hkd, hU.mem_nhds hx] with y hy hd hyU
        by_cases hfy : f y = 0
        · simp only [q, dif_pos (And.intro hyU hfy), hd hfy, smul_apply, smul_eq_mul]
          field_simp [hv y ⟨hyU, hfy⟩]
        · rw [hoff y hyU hfy, hy, mul_div_cancel_right₀ _ hfy]
      have hkx0 : k x ≠ 0 := fun h0 => hdg x hx ((hzero x hx).1 hfx) (by
        rw [(mem_of_mem_nhds hkd : _) hfx, h0, zero_smul])
      have hnn : 0 ≤ k x := by
        by_contra hlt
        push Not at hlt
        obtain ⟨w, hw⟩ : ∃ w, fderiv ℝ f x w ≠ 0 := ⟨_, hv x ⟨hx, hfx⟩⟩
        have hev : ∀ᶠ y in 𝓝 x, f y = 0 := by
          filter_upwards [hk.continuousAt.eventually_lt_const hlt, hkx, hU.mem_nhds hx]
            with y hyk hy hyU
          by_contra hfy
          have := hpos y hyU hfy
          rw [hy, mul_div_cancel_right₀ _ hfy] at this
          linarith
        exact hdf x hx hfx (by
          rw [(show f =ᶠ[𝓝 x] fun _ => 0 from hev).fderiv_eq, fderiv_fun_const]; rfl)
      refine ⟨hk.congr_of_eventuallyEq hqk, ?_, ?_⟩
      · rw [hqk.eq_of_nhds]
        exact lt_of_le_of_ne hnn hkx0.symm
      · rw [hfx, mul_zero, (hzero x hx).1 hfx]
    · have hev : q =ᶠ[𝓝 x] fun y => g y / f y := by
        filter_upwards [hU.mem_nhds hx,
          (hf.continuousOn.continuousAt (hU.mem_nhds hx)).eventually_ne hfx] with y hy hy'
        exact hoff y hy hy'
      refine ⟨((hg.contDiffAt (hU.mem_nhds hx)).div (hf.contDiffAt (hU.mem_nhds hx)) hfx)
        |>.congr_of_eventuallyEq hev, ?_, ?_⟩
      · rw [hoff x hx hfx]
        exact hpos x hx hfx
      · rw [hoff x hx hfx, div_mul_cancel₀ _ hfx]
  exact ⟨q, fun x hx => (hloc x hx).1.contDiffWithinAt, fun x hx => (hloc x hx).2.1,
    fun x hx => (hloc x hx).2.2⟩

end DefiningQuotient
