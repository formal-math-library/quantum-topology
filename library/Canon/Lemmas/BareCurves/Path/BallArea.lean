/-
A definite area near a point, in coordinates that are defined near this point only.
-/
import Canon.Lemmas.BareCurves.Monotonicity

/-!
# A definite area near a point

Monotonicity in local coordinates: in the ball of radius `r` a curve has an area of at least `c r²`.

## Main result

* `BareCurves.exists_forall_mul_sq_le_area`
-/

open Filter Manifold Set SkeinCount Topology
open FurtherProofs.OoguriVafa
open scoped ContDiff

noncomputable section

namespace BareCurves

section Extension

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']

open scoped Classical in
/-- A function on an open set, multiplied by a function of the coordinates that vanishes far from a
point, is smooth when it is continued by zero. -/
theorem contMDiff_piecewise_smul {W : Set S} (hW : IsOpen W) {f : S → V} {g : S → V'} {β : V → ℝ}
    {r : ℝ} (hf : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, V) ∞ f W) (hg : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, V') ∞ g W)
    (hβ : ContDiff ℝ ∞ β) (h0 : ∀ v, r ≤ ‖v‖ → β v = 0) {v₀ : V}
    (hc : IsClosed {q | q ∈ W ∧ ‖f q - v₀‖ ≤ r}) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, V') ∞ (W.piecewise (fun q => β (f q - v₀) • g q) 0) := fun q => by
  by_cases hq : q ∈ {q | q ∈ W ∧ ‖f q - v₀‖ ≤ r}
  · have h1 : W ∈ 𝓝 q := hW.mem_nhds hq.1
    refine ((hβ.contMDiff.contMDiffAt.comp q ((hf.contMDiffAt h1).sub
      (contMDiffAt_const (c := v₀)))).smul (hg.contMDiffAt h1)).congr_of_eventuallyEq ?_
    filter_upwards [h1] with y hy using piecewise_eq_of_mem _ _ _ hy
  · refine (contMDiffAt_const (c := (0 : V'))).congr_of_eventuallyEq ?_
    filter_upwards [hc.isOpen_compl.mem_nhds hq] with y hy
    by_cases hyW : y ∈ W
    · rw [piecewise_eq_of_mem _ _ _ hyW, h0 _ (not_le.1 fun h => hy ⟨hyW, h⟩).le, zero_smul]
    · exact piecewise_eq_of_notMem _ _ _ hyW

end Extension

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Type) [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- **Monotonicity in local coordinates** `φ`, which are defined near a point only: the curve has an
area of at least `c r²` in the ball of radius `r`. -/
theorem exists_forall_mul_sq_le_area (C : ℝ) : ∃ c > 0, ∀ (σ : SymplecticForm 𝓘(ℝ, E) X)
    (L : Set X) (u : BareMap L) (O : Set X) (φ : X → V) (κ : X → V →L[ℝ] ℝ) (r : ℝ)
    (p : u.carrier), 0 < r → IsOpen O → u.toFun p ∈ O → ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ φ O →
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] ℝ) ∞ κ O → InjOn φ O →
    IsClosed {x | x ∈ O ∧ ‖φ x - φ (u.toFun p)‖ ≤ r} → ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun →
    (∀ q, 0 ≤ areaDensity σ u q) →
    (∀ q, u.toFun q ∈ O →
      let a : ℝ := (show V →L[ℝ] ℝ from partialDeriv (κ ∘ u.toFun) 1 q)
          (partialDeriv (φ ∘ u.toFun) 0 q) -
        (show V →L[ℝ] ℝ from partialDeriv (κ ∘ u.toFun) 0 q) (partialDeriv (φ ∘ u.toFun) 1 q)
      ‖partialDeriv (φ ∘ u.toFun) 0 q‖ ^ 2 + ‖partialDeriv (φ ∘ u.toFun) 1 q‖ ^ 2 ≤ C * a ∧
        a ≤ C * areaDensity σ u q) →
    (∀ x ∈ O, ∀ y ∈ O, ‖κ x - κ y‖ ≤ C * ‖φ x - φ y‖) → (∀ x ∈ O, x ∈ L → κ x = 0) →
    c * r ^ 2 ≤ area u σ := by
  obtain ⟨C', hC'⟩ : ∃ C', C' = max C 1 := ⟨_, rfl⟩
  have hC1 : 1 ≤ C' := hC' ▸ le_max_right _ _
  have hCC : C ≤ C' := hC' ▸ le_max_left _ _
  have hC0 : 0 < C' := one_pos.trans_le hC1
  obtain ⟨c, hc, hcV⟩ := exists_forall_mfderiv_eq_zero V hC1
  obtain ⟨b, D, hD, hb, hb1, hb2, hb3, hb4⟩ := exists_bump V
  refine ⟨c / (16 * D ^ 2 * C'), by positivity,
    fun σ L u O φ κ r p hr hO hp hφ hκ hi hcl hu hσ ha hl h0 => ?_⟩
  by_contra! hA
  let W : Set u.carrier := u.toFun ⁻¹' O
  have hW : IsOpen W := hO.preimage hu.continuous
  let F : u.carrier → V := φ ∘ u.toFun
  have hF : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, V) ∞ F W := hφ.comp hu.contMDiffOn fun q hq => hq
  have hK : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, V →L[ℝ] ℝ) ∞ (κ ∘ u.toFun) W :=
    hκ.comp hu.contMDiffOn fun q hq => hq
  have hZ : IsClosed {q | q ∈ W ∧ ‖F q - F p‖ ≤ r} := hcl.preimage hu.continuous
  -- the coordinates, continued to the curve
  let β : V → ℝ := fun v => b ((2 * r)⁻¹ • v)
  let G : V → ℝ := fun v => b (r⁻¹ • v)
  have hβ : ContDiff ℝ ∞ β := hb.comp (contDiff_id.const_smul _)
  have hG : ContDiff ℝ ∞ G := hb.comp (contDiff_id.const_smul _)
  have hsm (s : ℝ) (hs : 0 < s) (v : V) : ‖s⁻¹ • v‖ = ‖v‖ / s := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_eq_div]
  have hβ0 (v : V) (hv : r ≤ ‖v‖) : β v = 0 := hb3 _ (by
    rw [hsm _ (by positivity), le_div_iff₀ (by positivity)]
    linarith)
  have hβ1 (v : V) (hv : ‖v‖ ≤ r / 2) : β v = 1 := hb2 _ (by
    rw [hsm _ (by positivity), div_le_iff₀ (by positivity)]
    linarith)
  have hG0 (v : V) (hv : r / 2 ≤ ‖v‖) : G v = 0 := hb3 _ (by
    rw [hsm _ hr, le_div_iff₀ hr]
    linarith)
  classical
  have hf := contMDiff_piecewise_smul hW hF hF hβ hβ0 hZ
  have hk := contMDiff_piecewise_smul hW hF hK hβ hβ0 hZ
  have hρ := contMDiff_piecewise_smul hW hF (contMDiffOn_const (c := r / D)) hG
    (fun v hv => hG0 v ((half_le_self hr.le).trans hv)) hZ
  set f := W.piecewise (fun q => β (F q - F p) • F q) 0 with hfdef
  set k := W.piecewise (fun q => β (F q - F p) • (κ ∘ u.toFun) q) 0 with hkdef
  set ρ : u.carrier → ℝ := W.piecewise (fun q => G (F q - F p) • (r / D)) 0 with hρdef
  have hρm (q) (hq : 0 < ρ q) : q ∈ W ∧ ‖F q - F p‖ < r / 2 := by
    by_cases hqW : q ∈ W
    · refine ⟨hqW, not_le.1 fun h => hq.ne' ?_⟩
      rw [hρdef, piecewise_eq_of_mem _ _ _ hqW, hG0 _ h, zero_smul]
    · exact absurd (piecewise_eq_of_notMem _ _ _ hqW) hq.ne'
  have hfF (q) (hq : 0 < ρ q) : f q = F q ∧ k q = κ (u.toFun q) := by
    obtain ⟨h1, h2⟩ := hρm q hq
    rw [hfdef, hkdef, piecewise_eq_of_mem _ _ _ h1, piecewise_eq_of_mem _ _ _ h1, hβ1 _ h2.le,
      one_smul, one_smul]
    exact ⟨rfl, rfl⟩
  have hnear (q) (hq : 0 < ρ q) : ∀ᶠ y in 𝓝 q, 0 < ρ y :=
    hρ.continuous.continuousAt.eventually_const_lt hq
  have hdf (q) (hq : 0 < ρ q) (j) : partialDeriv f j q = partialDeriv (φ ∘ u.toFun) j q := by
    have h1 : f =ᶠ[𝓝 q] F := (hnear q hq).mono fun y hy => (hfF y hy).1
    rw [partialDeriv, h1.mfderiv_eq]
    rfl
  have hdk (q) (hq : 0 < ρ q) (j) : partialDeriv k j q = partialDeriv (κ ∘ u.toFun) j q := by
    have h1 : k =ᶠ[𝓝 q] κ ∘ u.toFun := (hnear q hq).mono fun y hy => (hfF y hy).2
    rw [partialDeriv, h1.mfderiv_eq]
    rfl
  have hdρ (q) (hq : 0 < ρ q) (j) : |partialDeriv ρ j q| ≤ ‖partialDeriv f j q‖ := by
    have hqW : W ∈ 𝓝 q := hW.mem_nhds (hρm q hq).1
    have h1 : ρ =ᶠ[𝓝 q] (fun v => r / D * G (v - F p)) ∘ F := by
      filter_upwards [hqW] with y hy
      exact (piecewise_eq_of_mem _ _ _ hy).trans (mul_comm _ _)
    have h2 : HasFDerivAt (fun v => r⁻¹ • (v - F p)) (r⁻¹ • ContinuousLinearMap.id ℝ V) (F q) :=
      ((hasFDerivAt_id (F q)).sub_const _).const_smul r⁻¹
    have h3 : partialDeriv ρ j q =
        r / D * fderiv ℝ b (r⁻¹ • (F q - F p)) (r⁻¹ • partialDeriv F j q) := by
      rw [partialDeriv, h1.mfderiv_eq]
      exact DFunLike.congr_fun ((((hb.differentiable (by simp) _).hasFDerivAt.comp (F q)
        h2).const_mul (r / D)).hasMFDerivAt.comp q
          ((hF.contMDiffAt hqW).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv _
    rw [h3, hdf q hq, abs_mul, abs_of_pos (by positivity : 0 < r / D)]
    calc _ ≤ r / D * (D * (‖partialDeriv F j q‖ / r)) := by
          have h4 := (fderiv ℝ b (r⁻¹ • (F q - F p))).le_opNorm (r⁻¹ • partialDeriv F j q)
          rw [hsm r hr, Real.norm_eq_abs] at h4
          exact mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_right (hb4 _)
            (by positivity))) (by positivity)
      _ = _ := by field_simp; rfl
  obtain ⟨α, hα, -, hαd⟩ := exists_oneForm hf hk
  have ha' (q) (hq : 0 < ρ q) : 0 ≤ density (Manifold.extDeriv (𝓡∂ 2) α) q ∧
      ‖partialDeriv f 0 q‖ ^ 2 + ‖partialDeriv f 1 q‖ ^ 2 ≤
        C' * density (Manifold.extDeriv (𝓡∂ 2) α) q ∧
      density (Manifold.extDeriv (𝓡∂ 2) α) q ≤ C' * areaDensity σ u q := by
    obtain ⟨h1, h2⟩ := ha q (hρm q hq).1
    rw [hαd, hdf q hq, hdf q hq, hdk q hq, hdk q hq]
    have h3 : 0 ≤ partialDeriv (κ ∘ u.toFun) 1 q (partialDeriv (φ ∘ u.toFun) 0 q) -
        partialDeriv (κ ∘ u.toFun) 0 q (partialDeriv (φ ∘ u.toFun) 1 q) := by
      rcases le_or_gt C 0 with h | h
      · have h4 : κ ∘ u.toFun =ᶠ[𝓝 q] fun _ => κ (u.toFun q) := by
          filter_upwards [hW.mem_nhds (hρm q hq).1] with y hy
          exact sub_eq_zero.1 (norm_le_zero_iff.1 ((hl _ hy _ (hρm q hq).1).trans
            (mul_nonpos_of_nonpos_of_nonneg h (norm_nonneg _))))
        have h5 (j) : partialDeriv (κ ∘ u.toFun) j q = 0 := by
          rw [partialDeriv, h4.mfderiv_eq, mfderiv_const]
          rfl
        rw [h5, h5]
        simp
      · exact nonneg_of_mul_nonneg_right (le_trans (by positivity) h1) h
    exact ⟨h3, h1.trans (mul_le_mul_of_nonneg_right hCC h3),
      h2.trans (mul_le_mul_of_nonneg_right hCC (hσ q))⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = r / (4 * D) := ⟨_, rfl⟩
  have hm0 : 0 < m := hm ▸ by positivity
  have hrD : r / D = 4 * m := by
    rw [hm]
    field_simp
  have hprim : HasPrimitiveBeyond (Manifold.extDeriv (𝓡∂ 2) α) f k ρ C' m (5 * m) :=
    { sq_norm_le := fun q hq => (ha' q (hm0.trans hq)).2.1
      abs_le := fun q hq => hdρ q (hm0.trans hq.1)
      norm_sub_le := fun q q' hq hq' => by
        have h1 := hfF q (hm0.trans hq.1)
        have h2 := hfF q' (hm0.trans hq'.1)
        rw [h1.1, h1.2, h2.1, h2.2]
        exact (hl _ (hρm q (hm0.trans hq.1)).1 _ (hρm q' (hm0.trans hq'.1)).1).trans
          (mul_le_mul_of_nonneg_right hCC (norm_nonneg _))
      eq_zero := fun q hq hq' => (hfF q (hm0.trans hq'.1)).2.trans
        (h0 _ (hρm q (hm0.trans hq'.1)).1 (u.mapsTo_boundary hq))
      density_eq := Or.inl fun q hq => ⟨hαd q, fun hqb => (hfF q (hm0.trans hq)).2.trans
        (h0 _ (hρm q (hm0.trans hq)).1 (u.mapsTo_boundary hqb))⟩ }
  -- the area where the function is large
  let χ : ℝ → ℝ := fun t => Real.smoothTransition ((t - m) / m)
  have hχ : Continuous χ :=
    Real.smoothTransition.continuous.comp ((continuous_id.sub continuous_const).div_const _)
  have hχm : ∀ t ≤ m, χ t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hm0.le)
  have h1 := hcV hprim (hα.extDeriv.continuousInCharts _) hf hk hρ
    (a := 2 * m) (b := 3 * m) (by linarith) (by linarith) (by linarith) hχ
    (fun t => Real.smoothTransition.nonneg _) hχm
    (fun t ht => Real.smoothTransition.one_of_one_le ((one_le_div hm0).2 (by linarith [ht.le]))) (by
      have hσc : ContinuousInCharts (𝓡∂ 2)
          fun q => C' • pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, E) u.toFun σ.toFun q := fun c v =>
        (((StatementNotions.CurveArea.isSmoothForm_and_extDeriv_eq_zero σ).1.pullback
          hu).continuousInCharts _ c v).const_smul C'
      refine lt_of_le_of_lt (integral_le_integral (fun c v =>
        (hχ.comp hρ.continuous).continuousOn.smul (hα.extDeriv.continuousInCharts _ c v)) hσc
          fun q => ?_) ?_
      · change χ (ρ q) * density (Manifold.extDeriv (𝓡∂ 2) α) q ≤ C' * areaDensity σ u q
        rcases le_or_gt (ρ q) m with h | h
        · rw [hχm _ h, zero_mul]
          exact mul_nonneg hC0.le (hσ q)
        · obtain ⟨h1, -, h2⟩ := ha' q (hm0.trans h)
          exact (mul_le_of_le_one_left h1 (Real.smoothTransition.le_one _)).trans h2
      · rw [integral_const_smul]
        exact (mul_lt_mul_of_pos_left hA hC0).trans_eq (by rw [hm]; field_simp; ring))
  -- the map is constant on the component
  have hρp (q) (hq : u.toFun q = u.toFun p) : ρ q = 4 * m := by
    have h2 : F q - F p = 0 := sub_eq_zero.2 (congrArg φ hq)
    have h3 : q ∈ W := (congrArg (· ∈ O) hq).mpr hp
    rw [hρdef, piecewise_eq_of_mem _ _ _ h3, h2, hrD]
    change b (r⁻¹ • 0) • (4 * m) = 4 * m
    rw [smul_zero, hb2 0 (by simp), one_smul]
  have h2 : {q | u.toFun q = u.toFun p} = {q | ρ q = 4 * m ∧ f q = F p} := by
    ext q
    refine ⟨fun hq => ⟨hρp q hq, (hfF q (hρp q hq ▸ by positivity)).1.trans (congrArg φ hq)⟩,
      fun hq => ?_⟩
    have h3 : 0 < ρ q := hq.1 ▸ by positivity
    exact hi (hρm q h3).1 hp ((hfF q h3).1.symm.trans hq.2)
  have h3 : IsClopen {q | u.toFun q = u.toFun p} := by
    refine ⟨h2 ▸ (isClosed_eq hρ.continuous continuous_const).inter
      (isClosed_eq hf.continuous continuous_const), isOpen_iff_mem_nhds.2 fun q hq => ?_⟩
    have h4 : 3 * m < ρ q := by
      rw [hρp q hq]
      linarith
    filter_upwards [Manifold.eventually_eq_of_mfderiv_eq_zero (I := 𝓡∂ 2)
      (isOpen_lt continuous_const hρ.continuous) (fun y _ => (hf y).mdifferentiableAt (by simp))
      (fun y hy => h1 y hy) h4, hnear q (by linarith)] with y hy hy'
    refine hi (hρm y hy').1 hp ((hfF y hy').1.symm.trans (hy.trans ?_))
    exact (hfF q (by linarith)).1.trans (congrArg φ hq)
  obtain ⟨q, hq, hqp⟩ := u.isBare p
  exact hqp (h3.connectedComponent_subset rfl hq)

end BareCurves
