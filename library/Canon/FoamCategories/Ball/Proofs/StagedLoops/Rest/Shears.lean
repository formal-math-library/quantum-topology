/-
Elementary changes of the plane.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Rest.PlaneChange
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Elementary changes of the plane

A quarter turn, positive scales with shifts, maps that scale each horizontal line by a positive
factor, and maps that move each vertical line increasingly along itself by a bounded amount are
changes of the plane.

## Main results

* `FloerLinks.Sweep.exists_planeChange_squeeze`: a quarter turn, scaled and shifted.
* `FloerLinks.Sweep.exists_planeChange_widen`: horizontal lines scaled.
* `FloerLinks.Sweep.exists_planeChange_raise`: vertical lines moved increasingly.
-/

noncomputable section

open GlFoam FoamCat Set
open scoped Manifold ContDiff

namespace FloerLinks.Sweep

/-- The clamped time. -/
private def clampTime (t : ℝ) : ℝ := max 0 (min 1 t)

private theorem clampTime_mem (t : ℝ) : clampTime t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem continuous_clampTime : Continuous clampTime :=
  continuous_const.max (continuous_const.min continuous_id)

private theorem clampTime_zero : clampTime 0 = 0 := by simp [clampTime]

private theorem clampTime_one : clampTime 1 = 1 := by simp [clampTime]

/-- Horizontal lines scaled by a positive factor. -/
theorem exists_planeChange_widen {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hpos : ∀ y, 0 < a y) :
    ∃ g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), IsPlaneChange g ∧ ∀ p, g p = (p.1 * a p.2, p.2) := by
  have hp : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, 0 < (1 - t) + t * a y := fun t ht y => by
    rcases ht.1.eq_or_lt with rfl | h
    · simp
    · nlinarith [hpos y, ht.2, mul_pos h (hpos y)]
  let G : ∀ t ∈ Icc (0 : ℝ) 1, (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := fun t ht =>
    { toFun := fun p => (p.1 * ((1 - t) + t * a p.2), p.2)
      invFun := fun p => (p.1 / ((1 - t) + t * a p.2), p.2)
      left_inv := fun p => by simp [(hp t ht p.2).ne']
      right_inv := fun p => by simp [(hp t ht p.2).ne']
      continuous_toFun := by
        have := ha.continuous
        fun_prop
      continuous_invFun := ((continuous_fst.div (continuous_const.add
        (continuous_const.mul (ha.continuous.comp continuous_snd)))
          fun p => (hp t ht p.2).ne')).prodMk continuous_snd }
  have hval : ∀ p, G 1 (right_mem_Icc.2 zero_le_one) p = (p.1 * a p.2, p.2) := fun p => by
    simp [G]
  refine ⟨G 1 (right_mem_Icc.2 zero_le_one), ⟨?_, fun p => ?_,
    ⟨fun t => G (clampTime t) (clampTime_mem t), ?_, fun p => ?_⟩, fun p => ?_⟩, hval⟩
  · rw [show ⇑(G 1 (right_mem_Icc.2 zero_le_one)) = fun p : ℝ × ℝ => (p.1 * a p.2, p.2) from
      funext hval]
    exact (contDiff_fst.mul (ha.comp contDiff_snd)).prodMk contDiff_snd
  · rw [show ⇑(G 1 (right_mem_Icc.2 zero_le_one)) = fun p : ℝ × ℝ => (p.1 * a p.2, p.2) from
      funext hval]
    have hd := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).mul
      (((ha.differentiable (by simp)) p.2).hasDerivAt.comp_hasFDerivAt p
        (hasFDerivAt_snd (𝕜 := ℝ) (p := p)))).prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
    erw [hd.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hv
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_snd',
      Prod.snd_zero] at h2
    simp only [ContinuousLinearMap.prod_apply, add_apply,
      smul_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst',
      Function.comp_apply, smul_eq_mul, h2, mul_zero, zero_add, Prod.fst_zero, mul_eq_zero,
      (hpos p.2).ne', false_or] at h1
    exact Prod.ext h1 h2
  · show Continuous fun q : ℝ × (ℝ × ℝ) =>
      (q.2.1 * ((1 - clampTime q.1) + clampTime q.1 * a q.2.2), q.2.2)
    have := ha.continuous
    have := continuous_clampTime
    fun_prop
  · simp [G, clampTime_zero]
  · simp [PlaneIsotopy.toFun, G, clampTime_one]

/-- Vertical lines moved increasingly along themselves by a bounded amount. -/
theorem exists_planeChange_raise {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) {K : ℝ}
    (hK : ∀ p, |F p - p.2| ≤ K) (hpos : ∀ x y, 0 < deriv (fun z => F (x, z)) y) :
    ∃ g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), IsPlaneChange g ∧ ∀ p, g p = (p.1, F p) := by
  set Φ : ℝ → ℝ → ℝ → ℝ := fun t x y => (1 - t) * y + t * F (x, y) with hΦ
  have hline : ∀ x y, HasDerivAt (fun z => F (x, z)) (deriv (fun z => F (x, z)) y) y := fun x y =>
    ((hF.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) y).hasDerivAt
  have hmono : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, StrictMono (Φ t x) := fun t ht x => by
    refine strictMono_of_hasDerivAt_pos
      (fun y => ((hasDerivAt_id y).const_mul (1 - t)).add ((hline x y).const_mul t)) fun y => ?_
    rw [mul_one]
    rcases ht.1.eq_or_lt with rfl | h
    · simp
    · nlinarith [ht.2, mul_pos h (hpos x y)]
  have hnear : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y, |Φ t x y - y| ≤ K := fun t ht x y => by
    rw [hΦ, show (1 - t) * y + t * F (x, y) - y = t * (F (x, y) - y) by ring, abs_mul,
      abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (hK (x, y))
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK (0, 0))
  have hsurj : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x z, ∃ y, Φ t x y = z := fun t ht x z => by
    have hc : Continuous (Φ t x) := by
      have := hF.continuous
      simp only [hΦ]
      fun_prop
    have hz : z ∈ Icc (Φ t x (z - K)) (Φ t x (z + K)) :=
      ⟨by linarith [(abs_le.1 (hnear t ht x (z - K))).2],
        by linarith [(abs_le.1 (hnear t ht x (z + K))).1]⟩
    obtain ⟨y, -, hy⟩ := intermediate_value_Icc (show z - K ≤ z + K by linarith) hc.continuousOn hz
    exact ⟨y, hy⟩
  have hbij : ∀ t ∈ Icc (0 : ℝ) 1,
      Function.Bijective fun p : ℝ × ℝ => (p.1, Φ t p.1 p.2) := fun t ht => by
    refine ⟨fun p q e => ?_, fun q => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 e
      simp only at h1 h2
      rw [h1] at h2
      exact Prod.ext h1 ((hmono t ht q.1).injective h2)
    · obtain ⟨y, hy⟩ := hsurj t ht q.1 q.2
      exact ⟨(q.1, y), Prod.ext rfl hy⟩
  let G : ∀ t ∈ Icc (0 : ℝ) 1, (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := fun t ht =>
    { toEquiv := Equiv.ofBijective _ (hbij t ht)
      continuous_toFun := by
        show Continuous fun p : ℝ × ℝ => (p.1, Φ t p.1 p.2)
        have := hF.continuous
        simp only [hΦ]
        fun_prop
      continuous_invFun := by
        set e := Equiv.ofBijective (fun p : ℝ × ℝ => (p.1, Φ t p.1 p.2)) (hbij t ht) with he
        show Continuous e.symm
        have hfst : ∀ q, (e.symm q).1 = q.1 := fun q => by
          have h := congrArg Prod.fst (e.apply_symm_apply q)
          exact h
        have hsnd : ∀ q, Φ t q.1 (e.symm q).2 = q.2 := fun q => by
          have h := congrArg Prod.snd (e.apply_symm_apply q)
          rw [← hfst q]
          exact h
        have hΦc : ∀ y, Continuous fun q : ℝ × ℝ => Φ t q.1 y := fun y => by
          have := hF.continuous
          simp only [hΦ]
          fun_prop
        refine (continuous_fst.congr fun q => (hfst q).symm).prodMk
          (continuous_iff_continuousAt.2 fun q => ?_)
        refine tendsto_order.2 ⟨fun y hy => ?_, fun y hy => ?_⟩
        · have h0 : Φ t q.1 y < q.2 := hsnd q ▸ hmono t ht q.1 hy
          filter_upwards [(isOpen_lt (hΦc y) continuous_snd).mem_nhds h0] with q' hq'
          exact (hmono t ht q'.1).lt_iff_lt.1 (lt_of_lt_of_eq hq' (hsnd q').symm)
        · have h0 : q.2 < Φ t q.1 y := hsnd q ▸ hmono t ht q.1 hy
          filter_upwards [(isOpen_lt continuous_snd (hΦc y)).mem_nhds h0] with q' hq'
          exact (hmono t ht q'.1).lt_iff_lt.1 (lt_of_eq_of_lt (hsnd q') hq') }
  have hval : ∀ p, G 1 (right_mem_Icc.2 zero_le_one) p = (p.1, F p) := fun p => by
    show (p.1, Φ 1 p.1 p.2) = _
    simp [hΦ]
  refine ⟨G 1 (right_mem_Icc.2 zero_le_one), ⟨?_, fun p => ?_,
    ⟨fun t => G (clampTime t) (clampTime_mem t), ?_, fun p => ?_⟩, fun p => ?_⟩, hval⟩
  · rw [show ⇑(G 1 (right_mem_Icc.2 zero_le_one)) = fun p : ℝ × ℝ => (p.1, F p) from funext hval]
    exact contDiff_fst.prodMk hF
  · rw [show ⇑(G 1 (right_mem_Icc.2 zero_le_one)) = fun p : ℝ × ℝ => (p.1, F p) from funext hval]
    have hd := (hF.differentiable (by simp) p).hasFDerivAt
    rw [((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk hd).fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hv
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      Prod.fst_zero] at h1
    simp only [ContinuousLinearMap.prod_apply, Prod.snd_zero] at h2
    have hv2 : HasDerivAt (fun z => F (p.1, z)) (fderiv ℝ F p (0, 1)) p.2 :=
      hd.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
    have hsplit : v = v.2 • ((0 : ℝ), (1 : ℝ)) := Prod.ext (by simpa using h1) (by simp)
    rw [hsplit, map_smul, smul_eq_mul, mul_eq_zero] at h2
    refine Prod.ext h1 (h2.resolve_right ?_)
    rw [← hv2.deriv]
    exact (hpos _ _).ne'
  · show Continuous fun q : ℝ × (ℝ × ℝ) => (q.2.1, Φ (clampTime q.1) q.2.1 q.2.2)
    have := hF.continuous
    have := continuous_clampTime
    simp only [hΦ]
    fun_prop
  · show (p.1, Φ (clampTime 0) p.1 p.2) = p
    simp [hΦ, clampTime_zero]
  · show (p.1, Φ (clampTime 1) p.1 p.2) = (p.1, Φ 1 p.1 p.2)
    rw [clampTime_one]

/-- A quarter turn, followed by positive scales and shifts of the two coordinates. -/
theorem exists_planeChange_squeeze {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (u₀ v₀ : ℝ) :
    ∃ g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), IsPlaneChange g ∧
      ∀ p, g p = (α * (-p.2 - u₀), β * (p.1 - v₀)) := by
  set A : ℝ → ℝ := fun t => (1 - t) + t * α
  set B : ℝ → ℝ := fun t => (1 - t) + t * β
  have hA : ∀ t ∈ Icc (0 : ℝ) 1, 0 < A t := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | h
    · simp [A]
    · simp only [A]; nlinarith [ht.2, mul_pos h hα]
  have hB : ∀ t ∈ Icc (0 : ℝ) 1, 0 < B t := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | h
    · simp [B]
    · simp only [B]; nlinarith [ht.2, mul_pos h hβ]
  set C : ℝ → ℝ := fun t => Real.cos (Real.pi / 2 * t)
  set S : ℝ → ℝ := fun t => Real.sin (Real.pi / 2 * t)
  have hCS : ∀ t, C t * C t + S t * S t = 1 := fun t => by
    simpa [C, S, sq, add_comm] using Real.sin_sq_add_cos_sq (Real.pi / 2 * t)
  let G : ∀ t ∈ Icc (0 : ℝ) 1, (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := fun t ht =>
    { toFun := fun p => (A t * (C t * p.1 - S t * p.2 - t * u₀),
        B t * (S t * p.1 + C t * p.2 - t * v₀))
      invFun := fun q => (C t * (q.1 / A t + t * u₀) + S t * (q.2 / B t + t * v₀),
        -(S t) * (q.1 / A t + t * u₀) + C t * (q.2 / B t + t * v₀))
      left_inv := fun p => by
        simp only [mul_div_cancel_left₀ _ (hA t ht).ne', mul_div_cancel_left₀ _ (hB t ht).ne']
        exact Prod.ext (by linear_combination p.1 * hCS t) (by linear_combination p.2 * hCS t)
      right_inv := fun q => by
        have h1 : A t * (q.1 / A t) = q.1 := mul_div_cancel₀ _ (hA t ht).ne'
        have h2 : B t * (q.2 / B t) = q.2 := mul_div_cancel₀ _ (hB t ht).ne'
        refine Prod.ext ?_ ?_ <;> simp only
        · linear_combination h1 + A t * (q.1 / A t + t * u₀) * hCS t
        · linear_combination h2 + B t * (q.2 / B t + t * v₀) * hCS t
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hval : ∀ p, G 1 (right_mem_Icc.2 zero_le_one) p = (α * (-p.2 - u₀), β * (p.1 - v₀)) :=
    fun p => by simp [G, A, B, C, S]
  refine ⟨G 1 (right_mem_Icc.2 zero_le_one), ⟨?_, fun p => ?_,
    ⟨fun t => G (clampTime t) (clampTime_mem t), ?_, fun p => ?_⟩, fun p => ?_⟩, hval⟩
  · rw [show ⇑(G 1 (right_mem_Icc.2 zero_le_one)) =
      fun p : ℝ × ℝ => (α * (-p.2 - u₀), β * (p.1 - v₀)) from funext hval]
    fun_prop
  · rw [show ⇑(G 1 (right_mem_Icc.2 zero_le_one)) =
      fun p : ℝ × ℝ => (α * (-p.2 - u₀), β * (p.1 - v₀)) from funext hval]
    have hd := (((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).neg.sub_const u₀).const_mul α).prodMk
      (((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).sub_const v₀).const_mul β)
    erw [hd.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hv
    simp [hα.ne', hβ.ne'] at h1 h2
    exact Prod.ext h2 h1
  · show Continuous fun q : ℝ × (ℝ × ℝ) =>
      (A (clampTime q.1) * (C (clampTime q.1) * q.2.1 - S (clampTime q.1) * q.2.2 -
        clampTime q.1 * u₀), B (clampTime q.1) * (S (clampTime q.1) * q.2.1 +
        C (clampTime q.1) * q.2.2 - clampTime q.1 * v₀))
    have := continuous_clampTime
    fun_prop
  · simp [G, A, B, C, S, clampTime_zero]
  · simp [PlaneIsotopy.toFun, G, clampTime_one]

end FloerLinks.Sweep
