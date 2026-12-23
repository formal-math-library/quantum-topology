/-
Cancelling a source of a pair against a saddle of index one.
-/
import Canon.Bridge.Proofs.Sutured.EndFlow.Branches
import Canon.Bridge.Proofs.Sutured.EndFlow.Slowing
import Canon.Lemmas.Manifold.GermExtension
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.CancelMinimum

/-!
# Cancelling a source against a saddle

When one branch of a saddle of index one comes from a source and the other falls below that
source, the two zeros are removed by changing height and field on a compact tube about the arc.
The tube exists although the other branch may come from the bottom end: the field is slowed at a
low point of that branch, which then serves as its origin.  Given heights below that point and
above the saddle, the field is also stopped outside the window between them, so that the tube,
which has no other rest points, lies inside the window and the pair is changed only there.

## Main results

* `Sutured.EndFlow.IsEndPair.exists_cancel_between`: the cancellation inside a window of heights
  and off an invariant set.
* `Sutured.EndFlow.IsEndPair.exists_cancel`: the cancellation.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.EndFlow

open Canon Canon.MorseDynamics

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] {P : Type u} [TopologicalSpace P]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) P] [IsManifold (𝓡 (n + 1)) ∞ P] {ι : P → M}
  {v : M → EuclideanSpace ℝ (Fin (n + 1))} {f : M → ℝ} {Θ : Flow ℝ M} {φ : ℝ → P → P}

/-- A curve with limits at both ends has compact closure: itself and the two limits. -/
theorem isCompact_insert_insert_range {Z : Type*} [TopologicalSpace Z] {c : ℝ → Z} {a b : Z}
    (hc : Continuous c) (ha : Tendsto c atBot (𝓝 a)) (hb : Tendsto c atTop (𝓝 b)) :
    IsCompact (insert a (insert b (range c))) := by
  refine isCompact_of_finite_subcover fun U hUo hsub => ?_
  classical
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hsub (mem_insert a _))
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hsub (mem_insert_of_mem a (mem_insert b _)))
  obtain ⟨T₀, h₀⟩ := eventually_atBot.1 (ha ((hUo i).mem_nhds hi))
  obtain ⟨T₁, h₁⟩ := eventually_atTop.1 (hb ((hUo j).mem_nhds hj))
  obtain ⟨t, ht⟩ := ((isCompact_Icc (a := T₀) (b := T₁)).image hc).elim_finite_subcover U hUo
    fun z ⟨s, _, hs⟩ => hsub (Or.inr (Or.inr ⟨s, hs⟩))
  refine ⟨insert i (insert j t), ?_⟩
  rintro z (rfl | rfl | ⟨s, rfl⟩)
  · exact mem_iUnion₂.2 ⟨i, Finset.mem_insert_self _ _, hi⟩
  · exact mem_iUnion₂.2 ⟨j, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hj⟩
  · rcases le_or_gt s T₀ with h | h
    · exact mem_iUnion₂.2 ⟨i, Finset.mem_insert_self _ _, h₀ s h⟩
    rcases le_or_gt T₁ s with h' | h'
    · exact mem_iUnion₂.2 ⟨j, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), h₁ s h'⟩
    obtain ⟨k, hk, hks⟩ := mem_iUnion₂.1 (ht (mem_image_of_mem c ⟨h.le, h'.le⟩))
    exact mem_iUnion₂.2 ⟨k, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hk), hks⟩

/-- The tube field vanishes only at its two rest points. -/
theorem eq_of_tubeField_eq_zero {n : ℕ} {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : y 0 < 1)
    (h0 : tubeField y = 0) : y = EuclideanSpace.single 0 (-1) ∨ y = 0 := by
  have hw : perp y = 0 := by simpa [tubeField, perp_add] using congrArg perp h0
  have hs : tubeSpeed (y 0) = 0 := by
    simpa [tubeField, hw] using congrArg (fun w : EuclideanSpace ℝ (Fin (n + 1)) => w 0) h0
  have hy0 : y = EuclideanSpace.single 0 (y 0) := by
    conv_lhs => rw [← smul_single_add_perp y, hw, add_zero, smul_single_one]
  rcases lt_trichotomy (y 0) 0 with h1 | h1 | h1
  · left
    rcases lt_trichotomy (y 0) (-1) with h2 | h2 | h2
    · exact absurd hs (tubeSpeed_neg_of_lt h2).ne
    · rwa [h2] at hy0
    · exact absurd hs (tubeSpeed_pos_of_mem ⟨h2, h1⟩).ne'
  · right
    rw [hy0, h1]
    ext l
    simp
  · exact absurd hs (tubeSpeed_neg_of_mem ⟨h1, hy⟩).ne

/-- The axis of a tube chart runs along orbits that tend to its two rest points, so it avoids a
closed invariant set that avoids these. -/
theorem notMem_of_tube_axis {n : ℕ} {Z : Type*} [TopologicalSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) Z] [IsManifold (𝓡 (n + 1)) ∞ Z] [T2Space Z]
    {Y : Z → EuclideanSpace ℝ (Fin (n + 1))} {ψ : ℝ → Z → Z} (hψ : IsFlowOf ψ Y)
    (hY : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞
      fun z => (⟨z, Y z⟩ : TangentBundle (𝓡 (n + 1)) Z))
    {e : OpenPartialHomeomorph Z (EuclideanSpace ℝ (Fin (n + 1)))}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 (n + 1)) ∞ Z) {d : ℝ} (hd0 : 0 < d) (hd : d < 1)
    (hseg : ∀ s ∈ Icc (-3) d,
      (EuclideanSpace.single 0 s : EuclideanSpace ℝ (Fin (n + 1))) ∈ e.target)
    (hfield : ∀ y ∈ e.target,
      differential (𝓡 (n + 1)) (𝓡 (n + 1)) e.symm y (tubeField y) = Y (e.symm y))
    {K : Set Z} (hK : IsClosed K) (hinv : ∀ t, ∀ z ∈ K, ψ t z ∈ K)
    (hp : e.symm (EuclideanSpace.single 0 (-1)) ∉ K) (hq : e.symm 0 ∉ K) {r : ℝ}
    (hr : r ∈ Icc (-3) d) : e.symm (EuclideanSpace.single 0 r) ∉ K := by
  set c : ℝ → Z := fun t => e.symm (EuclideanSpace.single 0 t)
  rcases eq_or_ne r 0 with rfl | hr0
  · rwa [show (EuclideanSpace.single 0 (0 : ℝ) : EuclideanSpace ℝ (Fin (n + 1))) = 0 by ext l; simp]
  -- the solution on the axis through the point
  set u : ℝ → ℝ := fun t => (r - r⁻¹) * Real.exp t
  set ε : ℝ := if r < 0 then -1 else 1 with hε
  have hε1 : ε * ε = 1 := by rw [hε]; split_ifs <;> norm_num
  set σ : ℝ → ℝ := fun t => (u t + ε * Real.sqrt (u t ^ 2 + 4)) / 2
  have hsq : ∀ t, 0 < Real.sqrt (u t ^ 2 + 4) := fun t => Real.sqrt_pos.2 (by positivity)
  have hsq2 : ∀ t, Real.sqrt (u t ^ 2 + 4) ^ 2 = u t ^ 2 + 4 := fun t =>
    Real.sq_sqrt (by positivity)
  have hσε : ∀ t, 0 < ε * σ t := fun t => by
    have h1 : |u t| < Real.sqrt (u t ^ 2 + 4) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    have h2 : |ε * u t| = |u t| := by
      rw [abs_mul, hε]; split_ifs <;> simp
    rw [show ε * σ t = (ε * u t + Real.sqrt (u t ^ 2 + 4)) / 2 by
      simp only [σ]; linear_combination (Real.sqrt (u t ^ 2 + 4) / 2) * hε1]
    linarith [neg_abs_le (ε * u t)]
  have hσu : ∀ t, σ t - (σ t)⁻¹ = u t := fun t => by
    have h0 : σ t ≠ 0 := fun h => by simpa [h] using hσε t
    field_simp
    simp only [σ]
    linear_combination (Real.sqrt (u t ^ 2 + 4) ^ 2 / 4) * hε1 + (1 / 4 : ℝ) * hsq2 t
  have hσ0 : σ 0 = r := by
    have h1 : Real.sqrt (u 0 ^ 2 + 4) = ε * (r + r⁻¹) := by
      rw [show u 0 ^ 2 + 4 = (ε * (r + r⁻¹)) ^ 2 by
        simp only [u, Real.exp_zero, mul_one, mul_pow, pow_two ε, hε1]
        field_simp
        ring]
      refine Real.sqrt_sq ?_
      rw [hε]
      split_ifs with h
      · linarith [inv_lt_zero.2 h]
      · have := lt_of_le_of_ne (not_lt.1 h) hr0.symm
        rw [one_mul]
        positivity
    simp only [σ]
    rw [h1]
    simp only [u, Real.exp_zero]
    linear_combination ((r + r⁻¹) / 2) * hε1
  have hσd : ∀ t, HasDerivAt σ (tubeSpeed (σ t)) t := fun t => by
    have hu : HasDerivAt u (u t) t := (Real.hasDerivAt_exp t).const_mul _
    have hv : HasDerivAt (fun w => u w ^ 2 + 4) (2 * u t * u t) t :=
      ((hu.pow 2).add_const 4).congr_deriv (by norm_num)
    have hv' := hv.sqrt (by positivity)
    refine ((hu.add (hv'.const_mul ε)).div_const 2).congr_deriv ?_
    have h0 : σ t ≠ 0 := fun h => by simpa [h] using hσε t
    have h1 : Real.sqrt (u t ^ 2 + 4) = ε * (2 * σ t - u t) := by
      simp only [σ]; linear_combination (-Real.sqrt (u t ^ 2 + 4)) * hε1
    have h2 : σ t ^ 2 - 1 = u t * σ t := by
      have := hσu t
      field_simp at this
      linarith
    have h3 : σ t * (2 * σ t - u t) = σ t ^ 2 + 1 := by linear_combination h2
    have h4 : 2 * σ t - u t ≠ 0 := fun h => by rw [h, mul_zero] at h3; nlinarith
    have h5 : ε ≠ 0 := fun h => by simp [h] at hε1
    rw [tubeSpeed, h2, ← h3, h1]
    field_simp
    ring
  -- it is an orbit where the chart reaches
  have horbit : ∀ a b : ℝ, (0 : ℝ) ∈ Ioo a b →
      (∀ t ∈ Ioo a b, (EuclideanSpace.single 0 (σ t) : EuclideanSpace ℝ (Fin (n + 1))) ∈ e.target) →
      ∀ t ∈ Ioo a b, c (σ t) = ψ t (c r) := fun a b h0 hin t ht => by
    refine isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (I := 𝓡 (n + 1)) h0
      (hY.of_le (by simp)) (fun w hw => ?_) ((hψ.isIntegralCurve (c r)).isMIntegralCurveOn _)
      (γ := fun w => c (σ w)) (show c (σ 0) = ψ 0 (c r) by rw [hσ0, hψ.map_zero]) ht
    have hγ : HasDerivAt (fun w => (EuclideanSpace.single 0 (σ w) : EuclideanSpace ℝ (Fin (n + 1))))
        (tubeField (EuclideanSpace.single 0 (σ w))) w := by
      rw [tubeField_single]
      simpa [smul_single_one] using
        (hσd w).smul_const (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ))
    have hd' := ((mdifferentiableAt_symm_of_mem_maximalAtlas
      (IsManifold.maximalAtlas_subset_of_le (by simp) he) (hin w hw)).hasMFDerivAt.comp w
      hγ.hasFDerivAt.hasMFDerivAt)
    refine (hd'.congr_mfderiv (ContinuousLinearMap.ext fun m => ?_)).hasMFDerivWithinAt
    show mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) e.symm (EuclideanSpace.single 0 (σ w))
      ((show ℝ from m) • tubeField (EuclideanSpace.single 0 (σ w))) =
      (show ℝ from m) • Y (c (σ w))
    exact ((differential (𝓡 (n + 1)) (𝓡 (n + 1)) e.symm _).map_smul _ _).trans
      (congrArg _ (hfield _ (hin w hw)))
  intro hrK
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ),
      (EuclideanSpace.single 0 (σ t) : EuclideanSpace ℝ (Fin (n + 1))) ∈ e.target :=
    ((((continuous_iff_continuousAt.2 fun t => (hσd t).continuousAt).smul (continuous_const
      (y := EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)))).congr fun t => smul_single_one
        (σ t)).continuousAt (x := 0)).eventually_mem (e.open_target.mem_nhds (hσ0 ▸ hseg r hr))
  obtain ⟨δ, hδ, hδσ⟩ := Metric.eventually_nhds_iff.1 hev
  have hcont : ∀ s ∈ Icc (-3) d, ContinuousAt c s := fun s hs =>
    (e.continuousAt_symm (hseg s hs)).comp (f := fun s => EuclideanSpace.single 0 s)
      ((continuous_id.smul (continuous_const
        (y := EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)))).congr
          fun s => smul_single_one s).continuousAt
  -- the two limits
  rcases hr0.lt_or_gt with hneg | hpos
  · have hlim : Tendsto σ atBot (𝓝 (-1)) := by
      have h1 : Tendsto u atBot (𝓝 0) := by simpa using Real.tendsto_exp_atBot.const_mul (r - r⁻¹)
      have h2 : Continuous fun w : ℝ => (w + ε * Real.sqrt (w ^ 2 + 4)) / 2 := by fun_prop
      convert (h2.tendsto 0).comp h1 using 1
      · rfl
      rw [hε, if_pos hneg, show (0 : ℝ) ^ 2 + 4 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    have hrange : ∀ t ≤ 0, σ t ∈ Icc (-3) d := fun t ht => by
      have h0 : σ t < 0 := by
        have := hσε t
        rw [hε, if_pos hneg] at this
        linarith
      refine ⟨not_lt.1 fun h => ?_, by linarith⟩
      have he' : Real.exp t ≤ 1 := Real.exp_le_one_iff.2 ht
      have h1 : σ t - (σ t)⁻¹ < -3 - (-3 : ℝ)⁻¹ := by
        have : (-3 : ℝ)⁻¹ < (σ t)⁻¹ := (inv_lt_inv_of_neg (by norm_num) h0).2 h
        linarith
      have h2 : -3 - (-3 : ℝ)⁻¹ ≤ r - r⁻¹ := by
        have : r⁻¹ ≤ (-3 : ℝ)⁻¹ := (inv_le_inv_of_neg hneg (by norm_num)).2 hr.1
        linarith [hr.1]
      rw [hσu t] at h1
      rcases le_or_gt (r - r⁻¹) 0 with h3 | h3
      · nlinarith [show r - r⁻¹ ≤ u t by
          simp only [u]; nlinarith]
      · nlinarith [show 0 ≤ u t by simp only [u]; positivity]
    refine hp (hK.mem_of_tendsto ((hcont (-1) ⟨by norm_num, by linarith⟩).tendsto.comp hlim) ?_)
    filter_upwards [eventually_le_atBot 0] with t ht
    show c (σ t) ∈ K
    rw [horbit (t - 1) δ ⟨by linarith, hδ⟩ (fun w hw => by
      rcases le_or_gt w 0 with h | h
      · exact hseg _ (hrange w h)
      · exact hδσ (by rw [Real.dist_eq, sub_zero, abs_of_pos h]; exact hw.2)) t
      ⟨by linarith, by linarith⟩]
    exact hinv t _ hrK
  · have hpos' : ∀ t, 0 < σ t := fun t => by
      have := hσε t
      rwa [hε, if_neg (not_lt.2 hpos.le), one_mul] at this
    have hu0 : r - r⁻¹ < 0 := by
      have : 1 < r⁻¹ := (one_lt_inv₀ hpos).2 (hr.2.trans_lt hd)
      linarith [hr.2]
    have hrange : ∀ t, 0 ≤ t → σ t ∈ Icc (-3) d := fun t ht => by
      refine ⟨by linarith [hpos' t], le_of_not_gt fun h => ?_⟩
      have h' : r < σ t := hr.2.trans_lt h
      have h1 : (σ t)⁻¹ < r⁻¹ := inv_strictAnti₀ hpos h'
      have h2 : u t ≤ r - r⁻¹ := by
        simp only [u]; nlinarith [Real.one_le_exp ht]
      linarith [hσu t]
    have hlim : Tendsto σ atTop (𝓝 0) := by
      have h1 : Tendsto (fun t => (-u t)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp <| by
        have := Real.tendsto_exp_atTop.const_mul_atTop (neg_pos.2 hu0)
        exact this.congr fun t => by simp only [u]; ring
      refine squeeze_zero (fun t => (hpos' t).le) (fun t => ?_) h1
      have hu : 0 < -u t := by simp only [u]; nlinarith [Real.exp_pos t]
      have h3 : σ t * (σ t - u t) = 1 := by
        have := (hpos' t).ne'
        rw [← hσu t]; field_simp; ring
      rw [le_inv_comm₀ (hpos' t) hu, inv_eq_of_mul_eq_one_right h3]
      linarith [hpos' t]
    refine hq ?_
    rw [show (0 : EuclideanSpace ℝ (Fin (n + 1))) = EuclideanSpace.single 0 0 by ext l; simp]
    refine hK.mem_of_tendsto ((hcont 0 ⟨by norm_num, hd0.le⟩).tendsto.comp hlim) ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    show c (σ t) ∈ K
    rw [horbit (-δ) (t + 1) ⟨by linarith, by linarith⟩ (fun w hw => by
      rcases le_or_gt 0 w with h | h
      · exact hseg _ (hrange w h)
      · exact hδσ (by rw [Real.dist_eq, sub_zero, abs_of_neg h]; linarith [hw.1])) t
      ⟨by linarith, by linarith⟩]
    exact hinv t _ hrK

/-- A closed set made of orbits of a field is invariant under the flow of every smooth multiple
of the field. -/
theorem mem_of_isFlowOf_smul [T2Space P] {X : P → EuclideanSpace ℝ (Fin (n + 1))} {c : P → ℝ}
    {ψ : ℝ → P → P} (hφ : IsFlowOf φ X) (hψ : IsFlowOf ψ fun z => c z • X z)
    (hX : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 (n + 1)) P))
    (hc : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ c) {G : Set P} (hG : IsClosed G)
    (hinv : ∀ t, ∀ y ∈ G, φ t y ∈ G) {y : P} (hy : y ∈ G) (t : ℝ) : ψ t y ∈ G := by
  have hψc : Continuous fun s => ψ s y :=
    hψ.continuous.comp (continuous_id.prodMk continuous_const)
  suffices h : {s | ψ s y ∈ G} = univ from h.superset (mem_univ t)
  refine IsClopen.eq_univ ⟨hG.preimage hψc, isOpen_iff_mem_nhds.2 fun s₀ hs₀ => ?_⟩
    ⟨0, by simpa [hψ.map_zero] using hy⟩
  set z := ψ s₀ y
  have hcurve : ContMDiff 𝓘(ℝ, ℝ) (𝓡 (n + 1)) ∞ fun s => φ s z :=
    hφ.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  have hg : ContDiff ℝ ∞ fun s => c (φ s z) := (hc.comp hcurve).contDiff
  obtain ⟨τ, hτ0, ε, hε, hτ⟩ := (hg.contDiffAt.of_le (m := 1)
    (by simp)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ (x₀ := 0) 0
  rw [zero_sub, zero_add] at hτ
  have hY : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞
      fun x => (⟨x, c x • X x⟩ : TangentBundle (𝓡 (n + 1)) P) := hc.smul_section hX
  refine Filter.mem_of_superset (Ioo_mem_nhds (show s₀ - ε < s₀ by linarith)
    (show s₀ < s₀ + ε by linarith)) fun s hs => ?_
  have hrel : φ (τ (s - s₀)) z = ψ (s - s₀) z := by
    refine isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (I := 𝓡 (n + 1))
      (γ := fun u => φ (τ u) z) (γ' := fun u => ψ u z) (t₀ := 0) (a := -ε) (b := ε)
      ⟨neg_neg_iff_pos.2 hε, hε⟩ (hY.of_le (by simp)) (fun u hu => ?_)
      ((hψ.isIntegralCurve z).isMIntegralCurveOn _) (by simp [hτ0, hψ.map_zero, hφ.map_zero])
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine (((hφ.isIntegralCurve z (τ u)).comp u (hτ u hu).hasFDerivAt.hasMFDerivAt).congr_mfderiv
      ?_).hasMFDerivWithinAt
    refine ContinuousLinearMap.ext_ring ?_
    show ((1 : ℝ) • c (φ (τ u) z)) • X (φ (τ u) z) =
      (1 : ℝ) • (c (φ (τ u) z) • X (φ (τ u) z))
    rw [one_smul, one_smul]
  show ψ s y ∈ G
  rw [← sub_add_cancel s s₀, hψ.map_add, ← hrel]
  exact hinv _ _ hs₀

variable [T2Space M] [T2Space P] [CompactSpace M]

namespace IsEndPair

variable (h : IsEndPair ι v f) (hF : IsPairFlow ι v Θ φ) {p q x x' : P} {T : ℝ}
  (hp : IsLinearZero (pullField ι v) p 0) (hq : IsLinearZero (pullField ι v) q 1)
  (hxp : Tendsto (fun t => φ t x) atBot (𝓝 p)) (hxq : Tendsto (fun t => φ t x) atTop (𝓝 q))
  (hx'q : Tendsto (fun t => φ t x') atTop (𝓝 q)) (hne : x' ≠ q)
  (hlow : f (ι (φ T x')) < f (ι p))
include h hF hp hq hxp hxq hx'q hne hlow

/-- A chart about the arc from the source through the saddle to a lower point, in which a
positive multiple of the field is the tube field, between the heights `c₀` and `c₁` and outside a
closed invariant set that the two zeros avoid. -/
theorem exists_tube {G : Set P} (hG : IsClosed G) (hinv : ∀ t, ∀ y ∈ G, φ t y ∈ G) (hpG : p ∉ G)
    (hqG : q ∉ G) {c₀ c₁ : ℝ} (hc₀ : c₀ < f (ι (φ T x'))) (hc₁ : f (ι q) < c₁) :
    ∃ (e : OpenPartialHomeomorph P (EuclideanSpace ℝ (Fin (n + 1)))) (a d : ℝ),
      e ∈ IsManifold.maximalAtlas (𝓡 (n + 1)) ∞ P ∧ 0 < a ∧ a < d ∧ d < 1 ∧
        (∀ s ∈ Icc (-3) d, (EuclideanSpace.single 0 s : EuclideanSpace ℝ (Fin (n + 1))) ∈ e.target) ∧
        e.symm (EuclideanSpace.single 0 (-1)) = p ∧ e.symm 0 = q ∧
        f (ι (e.symm (EuclideanSpace.single 0 a))) < f (ι p) ∧ Disjoint e.source G ∧
        ∀ y ∈ e.target,
          (pullField ι v (e.symm y) = 0 → y = EuclideanSpace.single 0 (-1) ∨ y = 0) ∧
          (y ≠ EuclideanSpace.single 0 (-1) → y ≠ 0 → pullField ι v (e.symm y) ≠ 0 ∧
            ∃ r : ℝ, 0 < r ∧ differential (𝓡 (n + 1)) (𝓡 (n + 1)) e.symm y (tubeField y) =
              r • pullField ι v (e.symm y)) ∧
          f (ι (e.symm y)) ∈ Ioo c₀ c₁ := by
  have hι := h.isInteriorModel
  have hX := h.contMDiff_pull
  have hp0 := pullField_eq_zero_of_isLinearZero hp
  have hq0 := pullField_eq_zero_of_isLinearZero hq
  set x₁ := φ T x' with hx₁
  have hX₁ : pullField ι v x₁ ≠ 0 := fun h0 => hne <| by
    have h1 : x' = x₁ := by
      rw [← hF.flow_eq_self h h0 (-T), hx₁, hF.isFlowOf.neg_apply]
    refine h1.trans (tendsto_nhds_unique tendsto_const_nhds (hx'q.congr fun t => ?_))
    rw [h1, hF.flow_eq_self h h0 t]
  have hstrict : StrictMono fun t => f (ι (φ t x₁)) := by
    simp only [hF.map_flow]
    exact hF.strictMono_height h fun h0 => hX₁ ((hι.pullField_eq_zero_iff v x₁).2 h0)
  have hfp : ∀ t, f (ι p) ≤ f (ι (φ t x)) := fun t =>
    (hF.monotone_comp h x).le_of_tendsto
      ((h.contMDiff_comp.continuous.tendsto p).comp hxp) t
  set A : Set P := insert p (insert q (range fun t => φ t x)) ∪
    ((fun t => φ t x₁) '' Ici 1 ∪ {q}) with hA
  have hclosed : IsClosed A := by
    have hc1 := (isCompact_insert_insert_range
      (hF.isFlowOf.continuous.comp (continuous_id.prodMk continuous_const)) hxp hxq).isClosed
    rw [hA]
    refine hc1.union (isClosed_of_closure_subset ?_)
    rw [closure_union, closure_singleton, union_subset_iff]
    refine ⟨fun z hz => ?_, subset_union_right⟩
    by_contra hzn
    have hq' : Tendsto (fun t => φ t x₁) atTop (𝓝 q) :=
      (hx'q.comp (tendsto_atTop_add_const_right _ T tendsto_id)).congr fun t =>
        hF.isFlowOf.map_add t T x'
    by_cases hzq : z = q
    · exact hzn (Or.inr hzq)
    · obtain ⟨U, V, hU, hV, hzU, hqV, hUV⟩ := t2_separation hzq
      obtain ⟨S, hS⟩ := eventually_atTop.1 (hq' (hV.mem_nhds hqV))
      have hK := ((isCompact_Icc (a := (1 : ℝ)) (b := max 1 S)).image
        (hF.isFlowOf.continuous.comp
          (continuous_id.prodMk (continuous_const (y := x₁))))).isClosed
      obtain ⟨w, ⟨hwU, hwK⟩, t, ht, rfl⟩ := mem_closure_iff.1 hz _ (hU.inter hK.isOpen_compl)
        ⟨hzU, fun ⟨t, ht, e⟩ => hzn (Or.inl ⟨t, ht.1, e⟩)⟩
      rcases le_or_gt t (max 1 S) with h' | h'
      · exact hwK ⟨t, ⟨ht, h'⟩, rfl⟩
      · exact hUV.le_bot ⟨hwU, hS t (le_max_right 1 S |>.trans h'.le)⟩
  have hx₁A : x₁ ∉ A := by
    rintro ((h1 | h1 | ⟨t, h1⟩) | ⟨t, ht, h1⟩ | h1)
    · exact hX₁ (h1.symm ▸ hp0)
    · exact hX₁ (h1.symm ▸ hq0)
    · exact absurd (h1 ▸ hfp t) (not_le.2 hlow)
    · have := hstrict.injective (a₁ := t) (a₂ := 0) (by
        show f (ι (φ t x₁)) = f (ι (φ 0 x₁))
        rw [show φ t x₁ = x₁ from h1, hF.isFlowOf.map_zero])
      rw [this] at ht
      exact absurd (show (1 : ℝ) ≤ 0 from ht) (by norm_num)
    · exact hX₁ ((mem_singleton_iff.1 h1).symm ▸ hq0)
  have hGlim : ∀ {z y} {l : Filter ℝ} [l.NeBot], z ∉ G →
      Tendsto (fun t => φ t y) l (𝓝 z) → y ∉ G := fun hz hlim hy =>
    hz (hG.mem_of_tendsto hlim (Eventually.of_forall fun t => hinv t _ hy))
  have hx₁G : x₁ ∉ G := fun hy => hGlim hqG hx'q (by
    simpa [hx₁, hF.isFlowOf.neg_apply] using hinv (-T) x₁ hy)
  obtain ⟨ρ, K, hρ, hK, hKAG, hρ1, hρ0, hρx, hslow⟩ := exists_slowed hX hF.isFlowOf
    (fun s hs e => hs (hstrict.injective (a₁ := s) (a₂ := 0) (by
      simp [e, hF.isFlowOf.map_zero]))) (hclosed.union hG) (fun h' => h'.elim hx₁A hx₁G)
  have hKA : Disjoint K A := hKAG.mono_right subset_union_left
  -- a cut off of the heights
  have hmonx := hF.monotone_comp h x
  have hfq : ∀ t, f (ι (φ t x)) ≤ f (ι q) := fun t =>
    hmonx.ge_of_tendsto ((h.contMDiff_comp.continuous.tendsto q).comp hxq) t
  have hpq' : f (ι p) ≤ f (ι q) := (hfp 0).trans (hfq 0)
  have hfq₁ : ∀ t, f (ι (φ t x₁)) ≤ f (ι q) := fun t =>
    hstrict.monotone.ge_of_tendsto ((h.contMDiff_comp.continuous.tendsto q).comp
      ((hx'q.comp (tendsto_atTop_add_const_right _ T tendsto_id)).congr fun t =>
        hF.isFlowOf.map_add t T x')) t
  set lo : ℝ := (c₀ + f (ι x₁)) / 2 with hlo
  set hi : ℝ := (f (ι q) + c₁) / 2 with hhi
  have hlo₀ : 0 < lo - c₀ := by rw [hlo]; linarith
  have hhi₁ : 0 < c₁ - hi := by rw [hhi]; linarith
  set θ : ℝ → ℝ := fun t => Real.smoothTransition ((t - c₀) / (lo - c₀)) *
    Real.smoothTransition ((c₁ - t) / (c₁ - hi)) with hθ
  have hθs : ContDiff ℝ ∞ θ := (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hθ0 : ∀ t, 0 ≤ θ t := fun t =>
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hθne : ∀ t, θ t ≠ 0 → t ∈ Ioo c₀ c₁ := fun t ht => by
    refine ⟨not_le.1 fun h0 => ht ?_, not_le.1 fun h0 => ht ?_⟩
    · exact mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h0) hlo₀.le)) _
    · exact mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h0) hhi₁.le))
  have hθ1 : ∀ t ∈ Icc lo hi, θ t = 1 := fun t ht => by
    simp only [θ]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hlo₀).2 (by linarith [ht.1])),
      Real.smoothTransition.one_of_one_le ((one_le_div hhi₁).2 (by linarith [ht.2])), one_mul]
  set μ : P → ℝ := fun z => θ (f (ι z)) with hμ
  have hμ1 : ∀ z, f (ι x₁) ≤ f (ι z) → f (ι z) ≤ f (ι q) → ∀ᶠ w in 𝓝 z, μ w = 1 :=
    fun z h1 h2 => (h.contMDiff_comp.continuous.continuousAt.eventually
      (Ioo_mem_nhds (show lo < f (ι z) by rw [hlo]; linarith)
        (show f (ι z) < hi by rw [hhi]; linarith))).mono fun w hw => hθ1 _ (Ioo_subset_Icc_self hw)
  have hAh : ∀ z ∈ A, f (ι x₁) ≤ f (ι z) ∧ f (ι z) ≤ f (ι q) := by
    rintro z ((rfl | rfl | ⟨t, rfl⟩) | ⟨t, ht, rfl⟩ | rfl)
    · exact ⟨hlow.le, hpq'⟩
    · exact ⟨hlow.le.trans hpq', le_rfl⟩
    · exact ⟨hlow.le.trans (hfp t), hfq t⟩
    · refine ⟨?_, hfq₁ t⟩
      simpa [hF.isFlowOf.map_zero] using hstrict.monotone (zero_le_one.trans (show 1 ≤ t from ht))
    · exact ⟨hlow.le.trans hpq', le_rfl⟩
  have hA1 : ∀ z ∈ A, ∀ᶠ w in 𝓝 z, (ρ w * μ w) • pullField ι v w = pullField ι v w :=
    fun z hz => by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun hzK => hKA.le_bot ⟨hzK, hz⟩,
        hμ1 z (hAh z hz).1 (hAh z hz).2] with w hw hw'
      rw [hρ1 w hw, hw', one_mul, one_smul]
  set Z : P → EuclideanSpace ℝ (Fin (n + 1)) := fun z => (ρ z - 1) • pullField ι v z
  have hZ : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞ fun z => (⟨z, Z z⟩ : TangentBundle (𝓡 (n + 1)) P) :=
    (hρ.sub contMDiff_const).smul_section hX
  have hZK : ∀ z ∉ K, Z z = 0 := fun z hz => by simp [Z, hρ1 z hz]
  have hb : ∀ z, (𝓡∂ (n + 1)).IsBoundaryPoint z → extendField ι Z z = 0 := fun z hz =>
    hι.extendField_eq_zero hZK fun ⟨y, _, hy⟩ =>
      ((𝓡∂ (n + 1)).isBoundaryPoint_iff_not_isInteriorPoint z).1 hz (hy ▸ hι.mem_interior y)
  have hvZ := h.contMDiff_field.add_section (hι.contMDiff_extendField hZ hK hZK)
  obtain ⟨Θ₀, ψ₀, -, hψ₀, -⟩ := hι.exists_flow (v := fun z => v z + extendField ι Z z) hvZ
    fun z hz => by rw [hb z hz, add_zero]; exact h.tangent z hz
  have he : pullField ι (fun z => v z + extendField ι Z z) = fun z => ρ z • pullField ι v z :=
    funext fun z => by
      rw [hι.pullField_add, hι.pullField_extendField]
      simp [Z, sub_smul]
  rw [he] at hψ₀
  obtain ⟨Θ₁, ψ, -, hψ, -⟩ := hι.exists_flow
    (v := fun z => θ (f z) • (v z + extendField ι Z z))
    ((hθs.contMDiff.comp h.contMDiff_height).smul_section hvZ) fun z hz => by
      rw [hb z hz, add_zero, PiLp.smul_apply, h.tangent z hz, smul_zero]
  have he' : pullField ι (fun z => θ (f z) • (v z + extendField ι Z z)) =
      fun z => (ρ z * μ z) • pullField ι v z := funext fun z => by
    refine Eq.trans ?_ ((congrArg (μ z • ·) (congrFun he z)).trans (by
      rw [smul_smul, mul_comm]))
    refine hι.injective_mfderiv z ?_
    rw [hι.mfderiv_pullField]
    refine Eq.trans ?_ (map_smul _ _ _).symm
    rw [hι.mfderiv_pullField]
    rfl
  rw [he'] at hψ
  have hμs : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ μ := hθs.contMDiff.comp h.contMDiff_comp
  have hY : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞
      fun z => (⟨z, (ρ z * μ z) • pullField ι v z⟩ : TangentBundle (𝓡 (n + 1)) P) :=
    (hρ.mul hμs).smul_section hX
  have hsame : ∀ t, ψ t x = φ t x := hF.isFlowOf.eq_of_forall_eq hψ hY fun t =>
    (hA1 _ (Or.inl (Or.inr (Or.inr ⟨t, rfl⟩)))).self_of_nhds
  have hyq : Tendsto (fun t => ψ t (φ 1 x₁)) atTop (𝓝 q) := by
    have h1 : Tendsto (fun t => φ t (φ 1 x₁)) atTop (𝓝 q) :=
      (hx'q.comp (tendsto_atTop_add_const_right _ (1 + T) tendsto_id)).congr fun t => by
        rw [hx₁, ← hF.isFlowOf.map_add, ← hF.isFlowOf.map_add]
        simp [add_assoc]
    obtain ⟨ε, hε, hεK⟩ := Metric.mem_nhds_iff.1
      ((hF.isFlowOf.continuous.comp (continuous_id.prodMk (continuous_const (y := φ 1 x₁))))
        |>.continuousAt.preimage_mem_nhds (x := 0)
        (hA1 _ (by
          simp only [Function.comp_apply, id, hF.isFlowOf.map_zero]
          exact Or.inr (Or.inl ⟨1, self_mem_Ici, rfl⟩))))
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    refine (hF.isFlowOf.eqOn_of_forall_eq hψ hY (a := -ε) (b := t + 1)
      ⟨by linarith, by linarith⟩ (fun s hs => ?_) ⟨by linarith, by linarith⟩).symm
    by_cases hs0 : 0 ≤ s
    · refine (hA1 _ (Or.inr (Or.inl ⟨s + 1, by simp [hs0], ?_⟩))).self_of_nhds
      exact hF.isFlowOf.map_add s 1 x₁
    · exact hεK (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg (not_le.1 hs0)]
        linarith [hs.1])
  -- the backward orbit to the slow point keeps to the window
  have hback : Tendsto (fun t => ψ t (φ 1 x₁)) atBot (𝓝 x₁) := by
    have h0 := hslow ψ₀ hψ₀
    have hρn : ∀ z, 0 ≤ ρ z := fun z => by
      by_cases hz : z = x₁
      · rw [hz, hρx]
      · exact (hρ0 z hz).le
    have hd : ∀ s, HasDerivAt (fun t => f (ι (ψ₀ t (φ 1 x₁))))
        (ρ (ψ₀ s (φ 1 x₁)) * differential (𝓡 (n + 1)) 𝓘(ℝ, ℝ) (f ∘ ι) (ψ₀ s (φ 1 x₁))
          (pullField ι v (ψ₀ s (φ 1 x₁)))) s := fun s =>
      (hψ₀.hasDerivAt_comp (h.contMDiff_comp.mdifferentiable (by simp)) (φ 1 x₁) s).congr_deriv
        ((map_smul _ _ _).trans (smul_eq_mul _ _))
    have hmono : Monotone fun t => f (ι (ψ₀ t (φ 1 x₁))) :=
      monotone_of_deriv_nonneg (fun s => (hd s).differentiableAt) fun s => by
        rw [(hd s).deriv]
        by_cases hz : pullField ι v (ψ₀ s (φ 1 x₁)) = 0
        · rw [hz, map_zero, mul_zero]
        · exact mul_nonneg (hρn _) (h.differential_pos hz).le
    obtain ⟨ε₁, hε₁0, hε₁⟩ := Metric.mem_nhds_iff.1
      ((hψ₀.continuous.comp (continuous_id.prodMk (continuous_const (y := φ 1 x₁))))
        |>.continuousAt.preimage_mem_nhds (x := 0) (hμ1 _ (by
          simpa [hψ₀.map_zero, hF.isFlowOf.map_zero] using hstrict.monotone zero_le_one) (by
          simpa [hψ₀.map_zero] using hfq₁ 1)))
    refine h0.congr' ?_
    filter_upwards [eventually_le_atBot 0] with t ht
    rcases ht.eq_or_lt with rfl | ht
    · rw [hψ.map_zero, hψ₀.map_zero]
    refine (hψ₀.eqOn_of_forall_eq hψ hY (a := t - 1) (b := ε₁) ⟨by linarith, by linarith⟩
      (fun s hs => ?_) ⟨by linarith, by linarith⟩).symm
    have hμ' : μ (ψ₀ s (φ 1 x₁)) = 1 := by
      rcases le_or_gt s 0 with hs0 | hs0
      · refine (hμ1 _ ?_ ?_).self_of_nhds
        · exact hmono.le_of_tendsto ((h.contMDiff_comp.continuous.tendsto x₁).comp h0) s
        · exact (hmono hs0).trans (by simpa [hψ₀.map_zero] using hfq₁ 1)
      · exact hε₁ (by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs0]
          linarith [hs.2])
    rw [hμ', mul_one]
  obtain ⟨e, a, d, he', ha, had, hd, hseg, hep, heq, hel, hlt, hfield⟩ :=
    exists_branchTube hψ hY h.contMDiff_comp.continuous
      (hp.congr (hA1 p (Or.inl (Or.inl rfl))))
      (hq.congr (hA1 q (Or.inr (Or.inr rfl)))) (fun e => zero_ne_one ((e ▸ hp).unique hq))
      (fun e => hX₁ ((show x₁ = q from e).symm ▸ hq0))
      (hxp.congr fun t => (hsame t).symm) (hxq.congr fun t => (hsame t).symm) hback hyq hlow
  have hsegG : ∀ s ∈ Icc (-3) d, e.symm (EuclideanSpace.single 0 s) ∉ G := fun s hs =>
    notMem_of_tube_axis hψ hY he' (ha.trans had) hd hseg hfield hG
      (fun t y hy => mem_of_isFlowOf_smul hF.isFlowOf hψ hX (hρ.mul hμs) hG hinv hy t)
      (by rwa [hep]) (by rwa [heq]) hs
  refine ⟨e.restr Gᶜ, a, d, restr_mem_maximalAtlas _ he' hG.isOpen_compl, ha, had, hd,
    fun s hs => ?_, by simpa using hep, by simpa using heq, by simpa using hel, ?_,
    fun y hy => ?_⟩
  · refine ⟨hseg s hs, ?_⟩
    change e.symm (EuclideanSpace.single 0 s) ∈ interior Gᶜ
    rw [hG.isOpen_compl.interior_eq]
    exact hsegG s hs
  · rw [OpenPartialHomeomorph.restr_source' _ _ hG.isOpen_compl]
    exact disjoint_left.2 fun z hz => hz.2
  replace hy : y ∈ e.target := hy.1
  rw [show (e.restr Gᶜ).symm y = e.symm y by simp]
  have hne0 : y ≠ EuclideanSpace.single 0 (-1) → y ≠ 0 →
      (ρ (e.symm y) * μ (e.symm y)) • pullField ι v (e.symm y) ≠ 0 := fun h1 h2 h0 => by
    have h3 := differential_mfderiv_symm he' hy (tubeField y)
    rw [hfield y hy, h0, map_zero, eq_comm] at h3
    rcases eq_of_tubeField_eq_zero (hlt y hy) h3 with h4 | h4
    exacts [h1 h4, h2 h4]
  refine ⟨fun h0 => ?_, fun h1 h2 => ?_, ?_⟩
  · refine eq_of_tubeField_eq_zero (hlt y hy) ?_
    have h1 := differential_mfderiv_symm he' hy (tubeField y)
    rwa [hfield y hy, h0, smul_zero, map_zero, eq_comm] at h1
  · obtain ⟨hr, hX0⟩ := smul_ne_zero_iff.1 (hne0 h1 h2)
    obtain ⟨hr1, hr2⟩ := mul_ne_zero_iff.1 hr
    exact ⟨hX0, _, mul_pos (hρ0 _ fun e' => hr1 (by rw [e', hρx])) ((hθ0 _).lt_of_ne' hr2),
      hfield y hy⟩
  · have hp' : f (ι (φ T x')) ≤ f (ι p) := hlow.le
    by_cases h1 : y = EuclideanSpace.single 0 (-1)
    · rw [h1, hep]
      exact ⟨hc₀.trans_le hp', hpq'.trans_lt hc₁⟩
    by_cases h2 : y = 0
    · rw [h2, heq]
      exact ⟨hc₀.trans_le (hp'.trans hpq'), hc₁⟩
    exact hθne _ (mul_ne_zero_iff.1 (smul_ne_zero_iff.1 (hne0 h1 h2)).1).2

/-- A source and a saddle of index one are removed when one branch of the saddle comes from the
source and the other falls below it; the pair is changed on a compact part of the interior between
the heights `c₀` and `c₁` and off a closed invariant set that the two zeros avoid. -/
theorem exists_cancel_between {G : Set P} (hG : IsClosed G) (hinv : ∀ t, ∀ y ∈ G, φ t y ∈ G)
    (hpG : p ∉ G) (hqG : q ∉ G) {c₀ c₁ : ℝ} (hc₀ : c₀ < f (ι (φ T x'))) (hc₁ : f (ι q) < c₁) :
    ∃ v' f', IsEndPair ι v' f' ∧ IsChange ι v f v' f' ∧
      (EqOn (pullField ι v') (pullField ι v) G ∧ EqOn (f' ∘ ι) (f ∘ ι) G) ∧
      ((∀ z, f z ∉ Ioo c₀ c₁ → v' z = v z ∧ f' z = f z) ∧
        ∀ y, pullField ι v' y = 0 → f' (ι y) = f (ι y)) ∧
      ∀ y, pullField ι v' y = 0 ↔ pullField ι v y = 0 ∧ y ≠ p ∧ y ≠ q := by
  have hι := h.isInteriorModel
  obtain ⟨e, a, d, he, ha, had, hd, hseg, hep, heq, hel, heG, htube⟩ :=
    h.exists_tube hF hp hq hxp hxq hx'q hne hlow hG hinv hpG hqG hc₀ hc₁
  set F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := (f ∘ ι) ∘ e.symm
  have hFs : ContDiffOn ℝ ∞ F e.target := contMDiffOn_iff_contDiffOn.1
    (h.contMDiff_comp.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he))
  have hpos : ∀ y ∈ e.target, y ≠ EuclideanSpace.single 0 (-1) → y ≠ 0 →
      0 < fderiv ℝ F y (tubeField y) := fun y hy h1 h2 => by
    obtain ⟨hX0, r, hr, hd'⟩ := (htube y hy).2.1 h1 h2
    have key : fderiv ℝ F y (tubeField y) =
        differential (𝓡 (n + 1)) 𝓘(ℝ, ℝ) (f ∘ ι) (e.symm y) (r • pullField ι v (e.symm y)) := by
      rw [← hd', ← mfderiv_eq_fderiv]
      simp only [F, differential]
      rw [mfderiv_comp y (h.contMDiff_comp.mdifferentiable (by simp) _)
        ((mdifferentiable_chart he).mdifferentiableAt_symm hy)]
      rfl
    rw [key, map_smul, smul_eq_mul]
    exact mul_pos hr (h.differential_pos hX0)
  obtain ⟨g₀, K, hK, hKV, hKp, hKq, hg₀, hg₀F, hg₀d⟩ :=
    exists_forall_fderiv_ne_zero e.open_target hFs hpos ha had hd hseg
      (by simpa [F, hep] using hel)
  obtain ⟨χ, hχs, hχ01, hχ1, C, hC, hCV, hχ0⟩ :=
    Manifold.exists_contDiff_eq_one_near hK e.open_target hKV
  have hKC : K ⊆ C := fun y hy => by_contra fun h' =>
    one_ne_zero ((hχ1.self_of_nhdsSet y hy).symm.trans (hχ0 y h'))
  set C' : Set P := e.symm '' C
  have hC' : IsCompact C' := hC.image_of_continuousOn (e.continuousOn_symm.mono hCV)
  have hC's : C' ⊆ e.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact e.map_target (hCV hy)
  -- the new height
  classical
  set D : P → ℝ := fun z => if z ∈ e.source then g₀ (e z) - f (ι z) else 0
  have hD0 : ∀ z ∉ C', D z = 0 := fun z hz => by
    by_cases hze : z ∈ e.source
    · simp only [D, if_pos hze]
      rw [hg₀F fun hK' => hz ⟨e z, hKC hK', e.left_inv hze⟩]
      simp [F, e.left_inv hze]
    · exact if_neg hze
  set f' : M → ℝ := fun z => f z + Function.extend ι D 0 z
  have hf'ι : ∀ z, f' (ι z) = f (ι z) + D z := fun z => by
    simp [f', hι.isOpenEmbedding.injective.extend_apply]
  have hf'out : ∀ z ∉ ι '' C', f' z = f z := fun z hz => by
    by_cases hzr : z ∈ range ι
    · obtain ⟨w, rfl⟩ := hzr
      rw [hf'ι, hD0 w fun hw => hz (mem_image_of_mem ι hw), add_zero]
    · simp [f', Function.extend_apply' _ _ _ fun ⟨w, hw⟩ => hzr ⟨w, hw⟩]
  have hcl : IsClosed (ι '' C') := (hC'.image hι.contMDiff.continuous).isClosed
  have hf's : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ f' := fun z => by
    by_cases hz : z ∈ ι '' C'
    · obtain ⟨w, hw, rfl⟩ := hz
      have hl := hι.isLocalDiffeomorph w
      have hsm : ContMDiffAt (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ (fun u => g₀ (e u)) w :=
        ((hg₀.contDiffAt (e.open_target.mem_nhds (e.map_source (hC's hw)))).contMDiffAt).comp w
          (contMDiffAt_of_mem_maximalAtlas he (hC's hw))
      have hback : hl.localInverse (ι w) = w := hl.localInverse_left_inv hl.localInverse_mem_target
      rw [← hback] at hsm
      refine (hsm.comp (ι w) hl.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
      have hcont : ContinuousAt hl.localInverse (ι w) := hl.localInverse_contMDiffAt.continuousAt
      filter_upwards [hcont.preimage_mem_nhds (e.open_source.mem_nhds (hback.symm ▸ hC's hw)),
        hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source] with u hu hu'
      obtain ⟨w', hw', rfl⟩ : ∃ w', hl.localInverse u = w' ∧ ι w' = u :=
        ⟨_, rfl, hl.localInverse_right_inv hu'⟩
      show f' (ι w') = g₀ (e (hl.localInverse (ι w')))
      rw [hf'ι, hw']
      have : w' ∈ e.source := hw' ▸ hu
      simp [D, if_pos this]
    · refine (h.contMDiff_height z).congr_of_eventuallyEq ?_
      filter_upwards [hcl.isOpen_compl.mem_nhds hz] with u hu
      exact hf'out u hu
  -- the gradient in the tube, blended with the old field
  set w : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) := fun y =>
    χ y • WithLp.toLp 2 fun l => fderiv ℝ g₀ y (EuclideanSpace.single l 1)
  have hwV : ContDiffOn ℝ ∞ w e.target := by
    refine hχs.contDiffOn.smul ?_
    exact (contDiffOn_piLp 2).2 fun l =>
      ((hg₀.fderiv_of_isOpen e.open_target (le_refl _)).clm_apply contDiffOn_const)
  have hw : ContDiff ℝ ∞ w := contDiff_iff_contDiffAt.2 fun y => by
    by_cases hy : y ∈ C
    · exact hwV.contDiffAt (e.open_target.mem_nhds (hCV hy))
    · refine (contDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin (n + 1))))).congr_of_eventuallyEq ?_
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hy] with u hu
      simp [w, hχ0 u hu]
  have hw0 : ∀ y ∉ C, w y = 0 := fun y hy => by simp [w, hχ0 y hy]
  set c : P → ℝ := fun z => if z ∈ e.source then χ (e z) else 0
  have hc0 : ∀ z ∉ C', c z = 0 := fun z hz => by
    by_cases hze : z ∈ e.source
    · simp only [c, if_pos hze]
      exact hχ0 _ fun hz' => hz ⟨e z, hz', e.left_inv hze⟩
    · exact if_neg hze
  have hcs : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ c := fun z => by
    by_cases hze : z ∈ e.source
    · refine (hχs.contMDiff.contMDiffAt.comp z
        (contMDiffAt_of_mem_maximalAtlas he hze)).congr_of_eventuallyEq ?_
      filter_upwards [e.open_source.mem_nhds hze] with u hu
      exact if_pos hu
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hC'.isClosed.isOpen_compl.mem_nhds fun h' => hze (hC's h')] with u hu
      exact hc0 u hu
  set Z : P → EuclideanSpace ℝ (Fin (n + 1)) := fun z => chartPush e w z + (-c z) • pullField ι v z
  have hZs : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞ fun z => (⟨z, Z z⟩ : TangentBundle (𝓡 (n + 1)) P) :=
    (contMDiff_chartPush he hw hCV hC hw0).add_section (hcs.neg.smul_section h.contMDiff_pull)
  have hZ0 : ∀ z ∉ C', Z z = 0 := fun z hz => by
    simp [Z, chartPush_eq_zero (e := e) hw0 hz, hc0 z hz]
  set v' : M → EuclideanSpace ℝ (Fin (n + 1)) := fun z => v z + extendField ι Z z
  have hv'ι : ∀ z, pullField ι v' z = pullField ι v z + Z z := fun z => by
    rw [hι.pullField_add, hι.pullField_extendField]
  have hv'out : ∀ z ∉ ι '' C', v' z = v z := fun z hz => by
    simp [v', hι.extendField_eq_zero hZ0 hz]
  -- the new height increases along the new field in the tube
  have hin : ∀ z ∈ e.source,
      0 < differential (𝓡 (n + 1)) 𝓘(ℝ, ℝ) (f' ∘ ι) z (pullField ι v' z) := fun z hz => by
    have hy : e z ∈ e.target := e.map_source hz
    have hdg : DifferentiableAt ℝ g₀ (e z) :=
      (hg₀.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)
    have hrate : ∀ u : EuclideanSpace ℝ (Fin (n + 1)), differential (𝓡 (n + 1)) 𝓘(ℝ, ℝ) (f' ∘ ι) z u =
        fderiv ℝ g₀ (e z) (differential (𝓡 (n + 1)) (𝓡 (n + 1)) e z u) := fun u =>
      differential_apply_of_eq_comp he hz hdg (fun u hu => by simp [hf'ι, D, if_pos hu]) u
    have hgrad : 0 < fderiv ℝ g₀ (e z)
        (WithLp.toLp 2 fun l => fderiv ℝ g₀ (e z) (EuclideanSpace.single l 1)) := by
      set L := fderiv ℝ g₀ (e z)
      have hL : ∀ u : EuclideanSpace ℝ (Fin (n + 1)),
          L u = ∑ l, u l * L (EuclideanSpace.single l 1) := fun u => by
        conv_lhs => rw [← (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).sum_repr u, map_sum]
        simp
      rw [hL]
      obtain ⟨l, hl⟩ : ∃ l, L (EuclideanSpace.single l 1) ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hg₀d (e z) hy (ContinuousLinearMap.ext fun u => by rw [hL u]; simp [hcon])
      exact Finset.sum_pos' (fun i _ => mul_self_nonneg _)
        ⟨l, Finset.mem_univ l, mul_self_pos.2 hl⟩
    have hsplit : differential (𝓡 (n + 1)) (𝓡 (n + 1)) e z (pullField ι v' z) =
        χ (e z) • WithLp.toLp 2 (fun l => fderiv ℝ g₀ (e z) (EuclideanSpace.single l 1)) +
          (1 - χ (e z)) • differential (𝓡 (n + 1)) (𝓡 (n + 1)) e z (pullField ι v z) := by
      rw [hv'ι, map_add]
      simp only [Z, c, if_pos hz]
      rw [map_add, differential_chartPush he w hz, map_smul, neg_smul, sub_smul, one_smul]
      simp only [w]
      abel
    rw [hrate, hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rcases (hχ01 (e z)).2.lt_or_eq with h1 | h1
    · refine add_pos_of_nonneg_of_pos (mul_nonneg (hχ01 _).1 hgrad.le) (mul_pos (by linarith) ?_)
      have hKe : e z ∉ K := fun hk => h1.ne (hχ1.self_of_nhdsSet _ hk)
      have hX0 : pullField ι v z ≠ 0 := fun h0 => by
        rcases (htube _ hy).1 (by rw [e.left_inv hz]; exact h0) with h2 | h2
        exacts [hKe (h2 ▸ hKp), hKe (h2 ▸ hKq)]
      have hF' : fderiv ℝ g₀ (e z) = fderiv ℝ F (e z) :=
        Filter.EventuallyEq.fderiv_eq (eventuallyEq_of_mem
          (hK.isClosed.isOpen_compl.mem_nhds hKe) fun u hu => hg₀F hu)
      have h2 : differential (𝓡 (n + 1)) 𝓘(ℝ, ℝ) (f ∘ ι) z (pullField ι v z) =
          fderiv ℝ F (e z) (differential (𝓡 (n + 1)) (𝓡 (n + 1)) e z (pullField ι v z)) :=
        differential_apply_of_eq_comp he hz
          ((hFs.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp))
          (fun u hu => by simp [F, e.left_inv hu]) _
      rw [hF', ← h2]
      exact h.differential_pos hX0
    · rw [h1]
      simpa using hgrad
  have hdiff : ∀ z, differential (𝓡 (n + 1)) 𝓘(ℝ, ℝ) (f' ∘ ι) z (pullField ι v' z) =
      mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) f' (ι z) (v' (ι z)) := fun z => by
    rw [differential, mfderiv_comp z (hf's.mdifferentiable (by simp) _)
      (hι.contMDiff.mdifferentiable (by simp) _)]
    show mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) f' (ι z) (mfderiv (𝓡 (n + 1)) (𝓡∂ (n + 1)) ι z (pullField ι v' z)) = _
    rw [hι.mfderiv_pullField]
  have hnear : ∀ z ∉ e.source, ∀ᶠ u in 𝓝 z, pullField ι v' u = pullField ι v u := fun z hz => by
    filter_upwards [hC'.isClosed.isOpen_compl.mem_nhds fun h' => hz (hC's h')] with u hu
    rw [hv'ι, hZ0 u hu, add_zero]
  have hiff : ∀ y, pullField ι v' y = 0 ↔ pullField ι v y = 0 ∧ y ≠ p ∧ y ≠ q := fun y => by
    by_cases hy : y ∈ e.source
    · refine iff_of_false (fun h0 => ?_) fun ⟨h0, h1, h2⟩ => ?_
      · have := hin y hy
        rw [h0, map_zero] at this
        exact lt_irrefl _ this
      · rw [← e.left_inv hy] at h0 h1 h2
        rcases (htube _ (e.map_source hy)).1 h0 with h3 | h3 <;> rw [h3] at h1 h2
        exacts [h1 hep, h2 heq]
    · rw [(hnear y hy).self_of_nhds]
      refine (and_iff_left ⟨?_, ?_⟩).symm <;> rintro rfl
      exacts [hy (hep ▸ e.map_target (hKV hKp)), hy (heq ▸ e.map_target (hKV hKq))]
  have hbd : ∀ z, (𝓡∂ (n + 1)).IsBoundaryPoint z → z ∉ ι '' C' := fun z hz ⟨u, _, hu⟩ =>
    ((𝓡∂ (n + 1)).isBoundaryPoint_iff_not_isInteriorPoint z).1 hz (hu ▸ hι.mem_interior u)
  have hzero : ∀ z, pullField ι v' z = 0 → z ∉ e.source ∧ pullField ι v z = 0 := fun z h0 =>
    ⟨fun hze => by
      have := hin z hze
      rw [h0, map_zero] at this
      exact lt_irrefl _ this, ((hiff z).1 h0).1⟩
  have hinc : ∀ z, v' z ≠ 0 → 0 < (show ℝ from mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) f' z (v' z)) := by
    intro z hz
    by_cases hzs : z ∈ ι '' e.source
    · obtain ⟨u, hu, rfl⟩ := hzs
      rw [← hdiff]
      exact hin u hu
    · have hzC : z ∉ ι '' C' := fun h' => hzs (image_mono hC's h')
      have e1 : f' =ᶠ[𝓝 z] f := by
        filter_upwards [hcl.isOpen_compl.mem_nhds hzC] with u hu
        exact hf'out u hu
      rw [e1.mfderiv_eq, hv'out z hzC]
      exact h.increases z (hv'out z hzC ▸ hz)
  -- the new height stays between the ends
  have hrange : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ z, s * f' z ≤ 1 ∧ (z ∈ range ι → s * f' z < 1) := by
    intro s hs
    have hs1 : |s| = 1 := by rcases hs with e | e <;> simp [e]
    rcases isEmpty_or_nonempty M with hM | hM
    · exact fun z => hM.elim z
    obtain ⟨z₀, hz₀⟩ := Continuous.exists_forall_ge' (α := ℝ) (f := fun z => s * f' z)
      (continuous_const.mul hf's.continuous) hM.some (by simp [Filter.cocompact_eq_bot])
    have hsmall : ∀ z, f' z = f z → s * f' z ≤ 1 := fun z hz => by
      rw [hz]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, hs1, one_mul]
      exact h.abs_le z
    have hint : ∀ u, (∀ z, s * f' z ≤ s * f' (ι u)) → s * f' (ι u) < 1 := fun u hu => by
      by_cases hX : pullField ι v' u = 0
      · have : f' (ι u) = f (ι u) := by
          rw [hf'ι, hD0 u fun hu' => (hzero u hX).1 (hC's hu'), add_zero]
        rw [this]
        refine (le_abs_self _).trans_lt ?_
        rw [abs_mul, hs1, one_mul]
        exact h.abs_lt u
      · exfalso
        obtain ⟨Θ₁, φ₁, -, hφ₁, -⟩ := hι.exists_flow (v := v')
          (h.contMDiff_field.add_section (hι.contMDiff_extendField hZs hC' hZ0))
          (fun z hz => by rw [hv'out z (hbd z hz)]; exact h.tangent z hz)
        have hmax : IsLocalMax (fun t => s * f' (ι (φ₁ t u))) 0 :=
          Eventually.of_forall fun t => by simpa [hφ₁.map_zero] using hu (ι (φ₁ t u))
        have h1 := (((hf's.comp hι.contMDiff).mdifferentiable (by simp) _).hasMFDerivAt.comp (0 : ℝ)
          (hφ₁.isIntegralCurve u 0))
        rw [hasMFDerivAt_iff_hasFDerivAt] at h1
        have h1' : HasFDerivAt (fun t => f' (ι (φ₁ t u)))
            ((show EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ from
              mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) (f' ∘ ι) (φ₁ 0 u)).comp
              ((1 : ℝ →L[ℝ] ℝ).smulRight (pullField ι v' (φ₁ 0 u)))) 0 := h1
        have h2 := (hmax.hasDerivAt_eq_zero ((h1'.hasDerivAt).const_mul s))
        have h3 : ∀ w, w = u →
            0 < differential (𝓡 (n + 1)) 𝓘(ℝ, ℝ) (f' ∘ ι) w (pullField ι v' w) := by
          rintro w rfl
          rw [hdiff]
          exact hinc _ fun h0 => hX ((hι.pullField_eq_zero_iff v' w).2 h0)
        have h4 : s * differential (𝓡 (n + 1)) 𝓘(ℝ, ℝ) (f' ∘ ι) (φ₁ 0 u)
            (pullField ι v' (φ₁ 0 u)) = 0 := by
          refine Eq.trans ?_ h2
          show _ = s * (show EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ from
            mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) (f' ∘ ι) (φ₁ 0 u)) ((1 : ℝ) • pullField ι v' (φ₁ 0 u))
          rw [one_smul]
          rfl
        rcases mul_eq_zero.1 h4 with h5 | h5
        · rw [h5] at hs1; simp at hs1
        · exact (h3 _ (hφ₁.map_zero u)).ne' h5
    have hle : s * f' z₀ ≤ 1 := by
      by_cases hz : z₀ ∈ ι '' C'
      · obtain ⟨u, -, rfl⟩ := hz
        exact (hint u hz₀).le
      · exact hsmall z₀ (hf'out z₀ hz)
    refine fun z => ⟨(hz₀ z).trans hle, ?_⟩
    rintro ⟨u, rfl⟩
    refine lt_of_le_of_ne ((hz₀ _).trans hle) fun he1 => ?_
    exact (hint u fun z => he1.symm ▸ (hz₀ z).trans hle).ne he1
  refine ⟨v', f', ⟨hι, h.contMDiff_field.add_section (hι.contMDiff_extendField hZs hC' hZ0), hf's,
    fun z => ?_, fun y => ?_, fun z hz => ?_, fun z hz => ?_, fun y hy => ?_,
    h.finite_zero.subset fun y hy => ((hiff y).1 hy).1, hinc⟩,
    ⟨⟨C', hC', fun z hz => ⟨hv'out z hz, hf'out z hz⟩⟩,
      fun y hy => ⟨((hiff y).1 hy).1, hnear y (hzero y hy).1⟩⟩, ⟨fun y hy => ?_, fun y hy => ?_⟩,
    ⟨fun z hz => ?_, fun y hy => ?_⟩, hiff⟩
  · rw [_root_.abs_le]
    exact ⟨by linarith [(hrange (-1) (Or.inr rfl) z).1], by linarith [(hrange 1 (Or.inl rfl) z).1]⟩
  · rw [_root_.abs_lt]
    exact ⟨by linarith [(hrange (-1) (Or.inr rfl) (ι y)).2 (mem_range_self y)],
      by linarith [(hrange 1 (Or.inl rfl) (ι y)).2 (mem_range_self y)]⟩
  · rw [hv'out z (hbd z hz)]
    exact h.tangent z hz
  · rw [hv'out z (hbd z hz), hf'out z (hbd z hz)]
    exact h.eq_zero_iff z hz
  · obtain ⟨i, hi⟩ := h.linear y ((hiff y).1 hy).1
    exact ⟨i, hi.congr (hnear y (hzero y hy).1)⟩
  · exact (hnear y fun h' => heG.le_bot ⟨h', hy⟩).self_of_nhds
  · show f' (ι y) = f (ι y)
    rw [hf'ι, hD0 y fun h' => heG.le_bot ⟨hC's h', hy⟩, add_zero]
  · have hzC : z ∉ ι '' C' := by
      rintro ⟨u, hu, rfl⟩
      have := (htube _ (e.map_source (hC's hu))).2.2
      rw [e.left_inv (hC's hu)] at this
      exact hz this
    exact ⟨hv'out z hzC, hf'out z hzC⟩
  · rw [hf'ι, hD0 y fun h' => (hzero y hy).1 (hC's h'), add_zero]

/-- A source and a saddle of index one are removed when one branch of the saddle comes from the
source and the other falls below it; the pair is changed on a compact part of the interior off a
closed invariant set that the two zeros avoid. -/
theorem exists_cancel_off {G : Set P} (hG : IsClosed G) (hinv : ∀ t, ∀ y ∈ G, φ t y ∈ G)
    (hpG : p ∉ G) (hqG : q ∉ G) :
    ∃ v' f', IsEndPair ι v' f' ∧ IsChange ι v f v' f' ∧
      (EqOn (pullField ι v') (pullField ι v) G ∧ EqOn (f' ∘ ι) (f ∘ ι) G) ∧
      ∀ y, pullField ι v' y = 0 ↔ pullField ι v y = 0 ∧ y ≠ p ∧ y ≠ q := by
  obtain ⟨v', f', h', hc, hG', -, hiff⟩ := h.exists_cancel_between hF hp hq hxp hxq hx'q hne hlow
    hG hinv hpG hqG (c₀ := -1) (_root_.abs_lt.1 (h.abs_lt _)).1 (_root_.abs_lt.1 (h.abs_lt q)).2
  exact ⟨v', f', h', hc, hG', hiff⟩

/-- A source and a saddle of index one are removed when one branch of the saddle comes from the
source and the other falls below it; the pair is changed on a compact part of the interior. -/
theorem exists_cancel :
    ∃ v' f', IsEndPair ι v' f' ∧ IsChange ι v f v' f' ∧
      ∀ y, pullField ι v' y = 0 ↔ pullField ι v y = 0 ∧ y ≠ p ∧ y ≠ q := by
  obtain ⟨v', f', h', hc, -, hiff⟩ := h.exists_cancel_off hF hp hq hxp hxq hx'q hne hlow
    isClosed_empty (by simp) (notMem_empty p) (notMem_empty q)
  exact ⟨v', f', h', hc, hiff⟩

end IsEndPair

end Sutured.EndFlow
