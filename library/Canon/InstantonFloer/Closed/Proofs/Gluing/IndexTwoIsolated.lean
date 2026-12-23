/-
Normalised trajectories of index two near one of them are told apart by one number.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.IndexTwoNear
import Canon.InstantonFloer.Closed.Proofs.Gluing.IndexTwoTest
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingDynamics
import Canon.Lemmas.Analysis.SmoothDivision
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TrajectoryLevel

/-!
# One reading on the normalised trajectories of index two

Near a trajectory `Z` of index two translate each normalised trajectory so that its pairing with
a test path which sees the velocity is that of `Z`: the translation is unique and continuous, as
the pairing rises strictly with the time.  If two trajectories have the same pairing also with a
second test path after these translations then their translates are equal by uniqueness near
`Z`, so as they are normalised they are equal.  So the sum of the two pairings after the
translations is continuous and injective near each point of the moduli space.

## Main results

* `FarTopology.InstantonClosed.exists_continuousOn_zero_phase`: the translation.
* `FarTopology.InstantonClosed.exists_kernel_ne_velocity`: the second line of the kernel.
* `FarTopology.InstantonClosed.exists_injOn_reading_trajectoryModuli`: the reading.
-/

open Set Module MeasureTheory Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

/-- **Translations with zero phase.**  Near a path along which the pairing with a test path rises
with the time, each path of a continuous family has a small translation of pairing zero, which
depends continuously on the path. -/
theorem exists_continuousOn_zero_phase {W X : Type*} [TopologicalSpace W] [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {w : W → ℝ → X} (hw : Continuous (Function.uncurry w)) {x : W}
    {V c c' : ℝ → X} (hV : ∀ t, HasDerivAt (w x) (V t) t) (hVc : Continuous V)
    (hc : ∀ t, HasDerivAt c (c' t) t) (hc' : Continuous c') {l r : ℝ} (hlr : l ≤ r)
    (hs : ∀ t, t ∉ Icc l r → c t = 0) (hJ : 0 < ∫ t in l..r, ⟪V t, c t⟫) {η : ℝ} (hη : 0 < η) :
    ∃ σ : W → ℝ, ∃ U ∈ 𝓝 x, ContinuousOn σ U ∧ ∀ y ∈ U, |σ y| ≤ η ∧
      ∫ t in l..r, ⟪w y (t + σ y) - w x t, c t⟫ = 0 := by
  classical
  have hcc : Continuous c := continuous_iff_continuousAt.2 fun t => (hc t).continuousAt
  have hwc : ∀ y, Continuous (w y) := fun y => hw.comp (Continuous.prodMk_right y)
  set F : W → ℝ → ℝ := fun y σ =>
    (∫ s in (l - 1)..(r + 1), ⟪w y s, c (s - σ)⟫) - ∫ t in l..r, ⟪w x t, c t⟫
  set F' : W → ℝ → ℝ := fun y σ => ∫ s in (l - 1)..(r + 1), ⟪w y s, -c' (s - σ)⟫
  have hFc : ∀ σ, Continuous fun y => F y σ := fun σ =>
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y s => ⟪w y s, c (s - σ)⟫)
      (hw.inner (hcc.comp (continuous_snd.sub continuous_const))) _ _).sub continuous_const
  have hF'c : Continuous fun p : W × ℝ => F' p.1 p.2 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : W × ℝ) s => ⟪w p.1 s, -c' (s - p.2)⟫)
      ((hw.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).inner
        (hc'.comp (continuous_snd.sub (continuous_snd.comp continuous_fst))).neg) _ _
  have hFd : ∀ y σ, HasDerivAt (F y) (F' y σ) σ := fun y σ =>
    (SmoothDivision.hasDerivAt_intervalIntegral_of_continuous
      (F := fun σ s => ⟪w y s, c (s - σ)⟫) (F' := fun σ s => ⟪w y s, -c' (s - σ)⟫)
      (fun σ s => by
        simpa using (hasDerivAt_const σ (w y s)).inner ℝ
          ((hc (s - σ)).scomp σ ((hasDerivAt_id σ).const_sub s)))
      (fun σ => (hwc y).inner (hcc.comp (continuous_id.sub continuous_const)))
      (((hwc y).comp continuous_snd).inner (hc'.comp (continuous_snd.sub continuous_fst)).neg)
      _ _ σ).sub_const _
  have hwin : ∀ {f : ℝ → ℝ}, (∀ t, t ∉ Icc l r → f t = 0) →
      ∫ t in (l - 1)..(r + 1), f t = ∫ t in l..r, f t := fun {f} hf => by
    rw [← integral_eq_intervalIntegral_of_forall (by linarith) fun t ht =>
      hf t fun h => ht ⟨by linarith [h.1], by linarith [h.2]⟩,
      integral_eq_intervalIntegral_of_forall hlr hf]
  -- the pairing rises at the given path
  have hF'0 : 0 < F' x 0 := by
    have hend : ∀ t, t ∉ Icc l r → ⟪w x t, c t⟫ = 0 := fun t ht => by
      rw [hs t ht, inner_zero_right]
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := l - 1) (b := r + 1)
      (f := fun t => ⟪w x t, c t⟫) (fun t _ => (hV t).inner ℝ (hc t))
      ((((hwc x).inner hc').add (hVc.inner hcc)).intervalIntegrable _ _)
    rw [hend _ fun h => by linarith [h.2], hend _ fun h => by linarith [h.1], sub_zero,
      intervalIntegral.integral_add (((hwc x).inner hc').intervalIntegrable _ _)
        ((hVc.inner hcc).intervalIntegrable _ _),
      hwin (f := fun t => ⟪V t, c t⟫) fun t ht => by rw [hs t ht, inner_zero_right]] at h
    simp only [F', sub_zero, inner_neg_right, intervalIntegral.integral_neg]
    linarith
  obtain ⟨U₀, hU₀, S, hS, hpos⟩ := mem_nhds_prod_iff.1
    ((hF'c.tendsto (x, 0)).eventually (eventually_gt_nhds hF'0))
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hS
  set ρ := min δ (min η 1)
  have hρ : 0 < ρ := lt_min hδ (lt_min hη one_pos)
  have hρ1 : ρ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hmono : ∀ y ∈ U₀, StrictMonoOn (F y) (Icc (-ρ) ρ) := fun y hy =>
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t _ => (hFd y t).continuousAt.continuousWithinAt) fun t ht => by
      rw [(hFd y t).deriv]
      refine hpos (Set.mk_mem_prod hy (hball ?_))
      rw [interior_Icc] at ht
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      exact (abs_le.2 ⟨ht.1.le, ht.2.le⟩).trans (min_le_left _ _)
  have hFx : F x 0 = 0 := by
    simp only [F, sub_zero]
    rw [hwin (f := fun t => ⟪w x t, c t⟫) fun t ht => by rw [hs t ht, inner_zero_right], sub_self]
  have hm := hmono x (mem_of_mem_nhds hU₀)
  have hneg : F x (-ρ) < 0 :=
    (hm (by constructor <;> linarith) (by constructor <;> linarith) (neg_lt_zero.2 hρ)).trans_eq
      hFx
  have hpos' : 0 < F x ρ :=
    hFx.symm.trans_lt (hm (by constructor <;> linarith) (by constructor <;> linarith) hρ)
  set U := U₀ ∩ ({y | F y (-ρ) < 0} ∩ {y | 0 < F y ρ})
  have hU : U ∈ 𝓝 x := inter_mem hU₀ (inter_mem ((hFc _).tendsto x (Iio_mem_nhds hneg))
    ((hFc _).tendsto x (Ioi_mem_nhds hpos')))
  have hzero : ∀ y, ∃ σ, y ∈ U → σ ∈ Icc (-ρ) ρ ∧ F y σ = 0 := fun y => by
    by_cases hy : y ∈ U
    · obtain ⟨σ, hσ, h0⟩ := intermediate_value_Icc (show -ρ ≤ ρ by linarith)
        (fun t _ => (hFd y t).continuousAt.continuousWithinAt)
        (show (0 : ℝ) ∈ Icc (F y (-ρ)) (F y ρ) from ⟨hy.2.1.le, hy.2.2.le⟩)
      exact ⟨σ, fun _ => ⟨hσ, h0⟩⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose σ hσ using hzero
  refine ⟨σ, U, hU, fun y hy => tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩,
    fun y hy => ⟨(abs_le.2 (hσ y hy).1).trans ((min_le_right _ _).trans (min_le_left _ _)), ?_⟩⟩
  · rcases lt_or_ge a (-ρ) with h | h
    · filter_upwards [self_mem_nhdsWithin] with y' hy'
      exact h.trans_le (hσ y' hy').1.1
    have hmem : a ∈ Icc (-ρ) ρ := ⟨h, ha.le.trans (hσ y hy).1.2⟩
    filter_upwards [self_mem_nhdsWithin,
      ((hFc a).tendsto y).mono_left nhdsWithin_le_nhds (Iio_mem_nhds
        ((hmono y hy.1 hmem (hσ y hy).1 ha).trans_eq (hσ y hy).2))] with y' hy' h'
    exact (hmono y' hy'.1).lt_iff_lt hmem (hσ y' hy').1 |>.1 (h'.trans_eq (hσ y' hy').2.symm)
  · rcases lt_or_ge ρ a with h | h
    · filter_upwards [self_mem_nhdsWithin] with y' hy'
      exact (hσ y' hy').1.2.trans_lt h
    have hmem : a ∈ Icc (-ρ) ρ := ⟨(hσ y hy).1.1.trans ha.le, h⟩
    filter_upwards [self_mem_nhdsWithin,
      ((hFc a).tendsto y).mono_left nhdsWithin_le_nhds (Ioi_mem_nhds
        ((hσ y hy).2.symm.trans_lt (hmono y hy.1 (hσ y hy).1 hmem ha)))] with y' hy' h'
    exact (hmono y' hy'.1).lt_iff_lt (hσ y' hy').1 hmem |>.1 ((hσ y' hy').2.trans_lt h')
  · obtain ⟨⟨h1, h2⟩, h0⟩ := hσ y hy
    have hi₁ : Continuous fun t => ⟪w y (t + σ y), c t⟫ :=
      ((hwc y).comp (continuous_id.add continuous_const)).inner hcc
    simp only [inner_sub_left]
    rw [intervalIntegral.integral_sub (hi₁.intervalIntegrable _ _)
      (((hwc x).inner hcc).intervalIntegrable _ _)]
    have hsh : ∫ t in l..r, ⟪w y (t + σ y), c t⟫ =
        ∫ s in (l + σ y)..(r + σ y), ⟪w y s, c (s - σ y)⟫ := by
      rw [← intervalIntegral.integral_comp_add_right (fun s => ⟪w y s, c (s - σ y)⟫)]
      simp only [add_sub_cancel_right]
    have hs' : ∀ s, s ∉ Icc (l + σ y) (r + σ y) → ⟪w y s, c (s - σ y)⟫ = 0 := fun s h => by
      rw [hs _ fun h' => h ⟨by linarith [h'.1], by linarith [h'.2]⟩, inner_zero_right]
    rw [hsh, ← integral_eq_intervalIntegral_of_forall (by linarith) hs',
      integral_eq_intervalIntegral_of_forall (by linarith : l - 1 ≤ r + 1) fun s h =>
        hs' s fun h' => h ⟨by linarith [h'.1], by linarith [h'.2]⟩]
    exact h0

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [CompactSpace M] {e : OrientedFrame o} {P : PerturbationFamily e} {π : P.Element}
  {α β : Form M} {Z : ℝ → Form M}

/-- The velocity field of a trajectory between two connections vanishes nowhere. -/
theorem vectorFieldForm_ne_zero_of_isFlowLine (hZ : IsFlowLine P π α β Z) (hne : α ≠ β) (t : ℝ) :
    vectorFieldForm P π (hZ.1 t) ≠ 0 := fun h0 =>
  formVelocity_ne_zero_of_isFlowLine hZ hne t <| by
    have h := congrArg (fun x : formFields e => (toPair (x : PairFields e)).2) h0
    simp only [vectorFieldForm, toPair_toFormFields, ZeroMemClass.coe_zero, map_zero,
      Prod.snd_zero] at h
    rw [formVelocity_of_isFlowLine hZ, h]

/-- **The second line of the kernel**: along a trajectory of index two between two connections
the kernel is spanned by the velocity and a section which is no multiple of it. -/
theorem exists_kernel_ne_velocity (h : IsIndexTwoTrajectory P π α β Z) (hne : α ≠ β) :
    ∃ k ∈ sections e, linearizedOperator P π Z k = 0 ∧ (∀ r : ℝ, k ≠ r • velocity Z) ∧
      ∀ u ∈ sections e, linearizedOperator P π Z u = 0 →
        ∃ r s : ℝ, u = r • velocity Z + s • k := by
  obtain ⟨hZ, v₁, v₂, hv₁, hv₂, hli, hv₁0, hv₂0, hspan⟩ := h
  obtain ⟨r₁, r₂, hr⟩ := hspan _ (velocity_mem_sections hZ) (linearizedOperator_velocity hZ)
  have hli' := LinearIndependent.pair_iff.1 hli
  by_cases hr1 : r₁ = 0
  · subst hr1
    rw [zero_smul, zero_add] at hr
    have hr2 : r₂ ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hr
      refine vectorFieldForm_ne_zero_of_isFlowLine hZ hne 0
        ((toPair_injective.comp Subtype.val_injective) ?_)
      simp only [Function.comp_apply, ZeroMemClass.coe_zero, map_zero]
      rw [toPair_vectorFieldForm_flowLine hZ, hr]
      rfl
    refine ⟨v₁, hv₁, hv₁0, fun r h => one_ne_zero
      (hli' 1 (-(r * r₂)) (by rw [h, hr, one_smul, neg_smul, mul_smul, add_neg_cancel])).1,
      fun u hu hu0 => ?_⟩
    obtain ⟨p, q, hpq⟩ := hspan u hu hu0
    exact ⟨q / r₂, p, by rw [hpq, hr, smul_smul, div_mul_cancel₀ _ hr2, add_comm]⟩
  · refine ⟨v₂, hv₂, hv₂0, fun r h => hr1 ?_, fun u hu hu0 => ?_⟩
    · have h2 := hli' (r * r₁) (r * r₂ - 1) (by
        rw [sub_smul, one_smul, mul_smul, mul_smul, ← add_sub_assoc, ← smul_add, ← hr, ← h,
          sub_self])
      rcases mul_eq_zero.1 h2.1 with h3 | h3
      · rw [h3] at h2
        norm_num at h2
      · exact h3
    · obtain ⟨p, q, hpq⟩ := hspan u hu hu0
      refine ⟨p / r₁, q - p / r₁ * r₂, ?_⟩
      rw [hpq, hr, smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ hr1, sub_smul]
      abel

/-- A smooth test path of compact support is continuously differentiable in square mean. -/
theorem exists_hasDerivAt_testPath {h : ℝ → formFields e} {l r : ℝ}
    (hsm : (fun t => toPair (h t : PairFields e)) ∈ smoothPaths M)
    (hs : ∀ t, t ∉ Icc l r → h t = 0) :
    ∃ h' : ℝ → formFields e, Continuous h' ∧ ∀ t, HasDerivAt h (h' t) t := by
  have hsec : (fun t => toPair (h t : PairFields e)) ∈ sections e :=
    mem_sections_of_eq_zero hsm (R := |l| + |r|) fun t ht => by
      rw [hs t fun h' => ht.not_ge (abs_le.2 ⟨by linarith [h'.1, neg_abs_le l, abs_nonneg r],
        by linarith [h'.2, le_abs_self r, abs_nonneg l]⟩)]
      simp
  have hu := isBddPairPath_of_mem_sections hsec
  set proj := (formProj (e := e)).mkContinuous 1
    fun v => (norm_formProj_le v).trans_eq (one_mul _).symm
  refine ⟨fun t => proj (hu.timeDeriv.fieldPath t),
    proj.continuous.comp (continuous_iff_continuousAt.2 fun t =>
      (hasDerivAt_fields hu.timeDeriv t).continuousAt), fun t =>
    (proj.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_fields hu t)).congr_of_eventuallyEq
      (.of_forall fun s => ?_)⟩
  show h s = formProj (hu.fieldPath s)
  rw [show hu.fieldPath s = (h s : PairFields e) from
    toPair_injective (IsBddPairPath.toPair_fieldPath hu s), formProj_coe]

variable (d : OrientationData P π) {η : ℝ} {a c : IrreducibleCriticalClass P π}

omit [T2Space M] in
/-- **The differences from a connection are jointly continuous** on a moduli space whose points
are uniformly near the points near them. -/
theorem continuous_diffField_trajectoryModuli (hα : IsConnection α)
    {A : trajectoryModuli d η a c → ℝ → Form M} (hA : ∀ y t, IsConnection (A y t))
    (hyA : ∀ (y : trajectoryModuli d η a c) t z i, y.1 (t, z) i = A y t i z)
    (hcont : ∀ y, Continuous fun t => diffField e hα (hA y t))
    (hnear : ∀ y : trajectoryModuli d η a c, ∀ ε > 0,
      ∀ᶠ y' in 𝓝 y, ∀ t z i, ‖y'.1 (t, z) i - y.1 (t, z) i‖ ≤ ε) :
    Continuous (Function.uncurry fun y t => diffField e hα (hA y t)) := by
  refine continuous_iff_continuousAt.2 fun ⟨y, t⟩ => Metric.tendsto_nhds.2 fun ε hε => ?_
  set m := 2 * meanNorm e.toFun (fun _ : M => (1 : ℝ))
  have hm : 0 ≤ m := mul_nonneg zero_le_two ENNReal.toReal_nonneg
  rw [nhds_prod_eq]
  filter_upwards [(hnear y (ε / 2 / (m + 1)) (by positivity)).prod_inl (𝓝 t),
    ((Metric.tendsto_nhds.1 (hcont y).continuousAt _ (half_pos hε))).prod_inr (𝓝 y)]
    with ⟨y', t'⟩ h1 h2
  refine (dist_triangle _ (diffField e hα (hA y t')) _).trans_lt ?_
  refine (add_lt_add_of_le_of_lt ?_ h2).trans_eq (add_halves ε)
  rw [dist_eq_norm]
  simp only [Function.uncurry_apply_pair, ← diffField_sub, Submodule.coe_norm]
  refine (norm_fields_le _ (C := ε / 2 / (m + 1)) (by positivity) fun z => ?_).trans ?_
  · rw [toPair_diffField]
    refine ⟨by simpa using (by positivity : (0 : ℝ) ≤ ε / 2 / (m + 1)), fun i => ?_⟩
    simpa [hyA] using h1 t' z i
  · rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith

variable [ConnectedSpace M] (hπ : IsAdmissible P π)
  {f : Form M → ℝ} (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
  (hone : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w,
    InstantonFloer.Closed.IsFlowLine P π p q w →
      perturbedChernSimons P π q < perturbedChernSimons P π p →
        1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))
  (hindexTwo : ∀ p ∈ criticalSet P π, IsIrreducible e p → ∀ q ∈ criticalSet P π,
    IsIrreducible e q → ∀ w, InstantonFloer.Closed.IsFlowLine P π p q w →
      (IsIndexTwoTrajectory P π p q w ↔
        f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q) = 2))
  (hη : 0 < η)
  (hquantum : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ k : ℤ,
    0 < perturbedChernSimons P π p - perturbedChernSimons P π q + k →
      2 * η ≤ perturbedChernSimons P π p - perturbedChernSimons P π q + k)

include hπ hinv hone hindexTwo hη hquantum

/-- **One reading tells near normalised trajectories apart**: near each point the moduli space of
trajectories of index two has a continuous injective real function, the sum of the pairings with
two test paths after the translation which keeps one of them. -/
theorem exists_injOn_reading_trajectoryModuli (x : trajectoryModuli d η a c) :
    ∃ U ∈ 𝓝 x, ∃ l : trajectoryModuli d η a c → ℝ, ContinuousOn l U ∧ InjOn l U := by
  classical
  choose A g hg hA hlost hyA using fun y : trajectoryModuli d η a c => y.2
  have hpath : ∀ y : trajectoryModuli d η a c, ∀ t, pathForm y.1 t = A y t := fun y t =>
    funext fun i => funext fun z => hyA y t z i
  obtain ⟨ρ₀, hρ₀, hred⟩ := hπ.1
  have hred := hred π hρ₀
  have ha := rep_mem_criticalSet d a
  have hai := isIrreducible_rep d a
  have hb : ∀ y, gaugeTransform e (g y) (d.rep c) ∈ criticalSet P π := fun y =>
    gaugeTransform_mem_criticalSet P π (hg y) (rep_mem_criticalSet d c)
  have hbi : ∀ y, IsIrreducible e (gaugeTransform e (g y) (d.rep c)) := fun y =>
    isIrreducible_gaugeTransform (isIrreducible_rep d c) (hg y)
  have hne : ∀ y, d.rep a ≠ gaugeTransform e (g y) (d.rep c) := fun y he => by
    have h := (hindexTwo _ ha hai _ (hb y) (hbi y) _ (hA y).1).1 (hA y)
    rw [← he] at h
    linarith
  set β := gaugeTransform e (g x) (d.rep c)
  set Z := A x
  have hZ : InstantonFloer.Closed.IsFlowLine P π (d.rep a) β Z := (hA x).1
  have hreg : IsRegular P π Z := hπ.2.2 _ ha _ (hb x) _ hZ
  obtain ⟨κ, hκ, hκd⟩ := exists_mul_norm_le_gaugeEnd_flowLine hZ ha.1 (hb x).1
    (isIrreducible_of_isFlowLine hred hZ ha (hb x) (hne x)) hai (hbi x)
  have hV0 : ∃ t, vectorFieldForm P π (hZ.1 t) ≠ 0 :=
    ⟨0, vectorFieldForm_ne_zero_of_isFlowLine hZ (hne x) 0⟩
  obtain ⟨k, hk, hk0, hkv, hkspan⟩ := exists_kernel_ne_velocity (hA x) (hne x)
  obtain ⟨h, l, r, hlr, hh, hhs, horth, hsm, hdet⟩ :=
    exists_testPaths hZ ha.1 (hb x).1 (isIrreducible_of_isFlowLine hred hZ ha (hb x) (hne x))
      hκ hκd hV0 hk hk0 hkv
  obtain ⟨C, hC, hadj⟩ := exists_adjoint_bound_of_testPaths hZ ha.1 (hb x).1 hreg
    (injective_hessianEnd_of_isNondegenerate ha.1 hai (hπ.2.1 _ ha))
    (injective_hessianEnd_of_isNondegenerate (hb x).1 (hbi x) (hπ.2.1 _ (hb x)))
    hk hk0 hkspan hlr hh hhs hsm hdet
  set V : ℝ → formFields e := fun t => vectorFieldForm P π (hZ.1 t)
  have hVc : Continuous V := (exists_norm_vectorFieldForm_le hZ ha.1 (hb x).1).1
  -- a test path which sees the velocity
  obtain ⟨i₀, hi₀⟩ : ∃ i, ∫ t in l..r, ⟪h i t, V t⟫ ≠ 0 := by
    by_contra! hall
    refine hdet (Matrix.det_eq_zero_of_column_eq_zero (0 : Fin 2) fun i => ?_)
    show ∫ t, ⟪h i t, V t⟫ = 0
    rw [integral_eq_intervalIntegral_of_forall hlr fun t ht => by rw [hhs i t ht, inner_zero_left]]
    exact hall i
  set J := ∫ t in l..r, ⟪h i₀ t, V t⟫
  obtain ⟨c', hcc, hc'⟩ := exists_hasDerivAt_testPath (hsm i₀) (hhs i₀)
  -- the family of paths
  set w : trajectoryModuli d η a c → ℝ → formFields e :=
    fun y t => diffField e ha.1 ((hA y).1.1 t)
  have hwd : ∀ y t, HasDerivAt (w y) (vectorFieldForm P π ((hA y).1.1 t)) t := fun y t =>
    hasDerivAt_of_isometry (formFields e).subtypeₗᵢ
      (hasDerivAt_diffField_flowLine (hA y).1 ha.1 (hb y).1 t)
  have hwc : Continuous (Function.uncurry w) :=
    continuous_diffField_trajectoryModuli d ha.1 (fun y => (hA y).1.1) hyA
      (fun y => continuous_iff_continuousAt.2 fun t => (hwd y t).continuousAt)
      fun y ε hε =>
        eventually_norm_sub_le_trajectoryModuli d hπ hinv hone hindexTwo hη hquantum y hε
  obtain ⟨Lip, hLip0, hLip⟩ := exists_lipschitz_flowLine hZ ha.1 (hb x).1
  obtain ⟨K, hK⟩ := exists_rate_trajectoryModuli d hπ hinv hone hindexTwo hη hquantum (a := a)
    (c := c)
  obtain ⟨R, hR, huniq⟩ := exists_radius_eq_of_phases_near P π (K := K + K) hκ hC
  obtain ⟨σ, U, hU, hσc, hσ⟩ := exists_continuousOn_zero_phase hwc (x := x) (hwd x) hVc
    (fun t => (hc' t).const_smul J) (hcc.const_smul J)
    hlr (fun t ht => (congrArg (J • ·) (hhs i₀ t ht)).trans (smul_zero J))
    (show 0 < ∫ t in l..r, ⟪V t, J • h i₀ t⟫ by
      simp only [real_inner_smul_right, intervalIntegral.integral_const_mul,
        real_inner_comm (h i₀ _)]
      exact mul_self_pos.2 hi₀)
    (η := R / (2 * Lip)) (by positivity)
  set G : trajectoryModuli d η a c × ℝ → ℝ :=
    fun p => ∑ i, ∫ t in l..r, ⟪w p.1 (t + p.2) - w x t, h i t⟫
  have hG : Continuous G := continuous_finsetSum _ fun i _ =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : trajectoryModuli d η a c × ℝ) t => ⟪w p.1 (t + p.2) - w x t, h i t⟫)
      (((hwc.comp ((continuous_fst.comp continuous_fst).prodMk
        (continuous_snd.add (continuous_snd.comp continuous_fst)))).sub
          (hwc.comp (continuous_const.prodMk continuous_snd))).inner
            ((hh i).comp continuous_snd)) _ _
  refine ⟨U ∩ {y | ∀ t z i, ‖y.1 (t, z) i - x.1 (t, z) i‖ ≤ R / 2},
    inter_mem hU (eventually_norm_sub_le_trajectoryModuli d hπ hinv hone hindexTwo hη hquantum x
      (half_pos hR)), fun y => G (y, σ y),
    hG.comp_continuousOn (continuousOn_id.prodMk (hσc.mono inter_subset_left)), ?_⟩
  rintro y ⟨hy, hyx⟩ y' ⟨hy', hy'x⟩ heq
  obtain ⟨hσy, hy0⟩ := hσ y hy
  obtain ⟨hσy', hy'0⟩ := hσ y' hy'
  have hB := isFlowLine_translate (hA y).1 ha.1 (hb y).1 (σ y)
  have hB' := isFlowLine_translate (hA y').1 ha.1 (hb y').1 (σ y')
  obtain ⟨ν, n, hν, hν0, hn, hnK, hnv⟩ := hK y
  obtain ⟨ν', n', hν', hν'0, hn', hnK', hnv'⟩ := hK y'
  have hnear : ∀ (z : trajectoryModuli d η a c),
      (∀ t p i, ‖z.1 (t, p) i - x.1 (t, p) i‖ ≤ R / 2) → |σ z| ≤ R / (2 * Lip) →
      ∀ t i p, ‖A z (t + σ z) i p - Z t i p‖ ≤ R := fun z hz hσz t i p => by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (Z (t + σ z) i p) _).trans ?_
    have h1 : ‖Z (t + σ z) i p - Z t i p‖ ≤ R / 2 := by
      refine (hLip t (t + σ z) i p).trans ?_
      rw [add_sub_cancel_left]
      refine (mul_le_mul_of_nonneg_left hσz hLip0.le).trans_eq ?_
      field_simp
    have h2 := hz (t + σ z) p i
    rw [hyA, hyA] at h2
    linarith
  have hphases : ∀ i, ∫ t in l..r, ⟪w y (t + σ y) - w x t, h i t⟫ =
      ∫ t in l..r, ⟪w y' (t + σ y') - w x t, h i t⟫ := by
    have h0 : ∀ z : trajectoryModuli d η a c,
        ∫ t in l..r, ⟪w z (t + σ z) - w x t, J • h i₀ t⟫ = 0 →
          ∫ t in l..r, ⟪w z (t + σ z) - w x t, h i₀ t⟫ = 0 := fun z hz => by
      simp only [real_inner_smul_right, intervalIntegral.integral_const_mul, mul_eq_zero] at hz
      exact hz.resolve_left hi₀
    have h1 := h0 y hy0
    have h2 := h0 y' hy'0
    simp only [G, Fin.sum_univ_two] at heq
    intro i
    fin_cases i₀ <;> fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] at h1 h2 ⊢ <;> linarith
  have key := huniq ha.1 (hb x).1 (hb y).1 (hb y').1 hZ hB hB' hκd h hh horth hadj
    (fun t => ν (t + σ y) + ν' (t + σ y')) (fun t => n (t + σ y) + n' (t + σ y'))
    ((hν.comp (continuous_id.add continuous_const)).add
      (hν'.comp (continuous_id.add continuous_const)))
    (fun t => add_nonneg (hν0 _) (hν'0 _))
    (fun t => ((hn _).comp_add_const t (σ y)).add ((hn' _).comp_add_const t (σ y')))
    (fun t => ⟨add_nonneg (hnK _).1 (hnK' _).1, add_le_add (hnK _).2 (hnK' _).2⟩)
    (fun t i p => ⟨(hpath y (t + σ y) ▸ hnv (t + σ y) i p).trans (le_add_of_nonneg_right (hν'0 _)),
      (hpath y' (t + σ y') ▸ hnv' (t + σ y') i p).trans (le_add_of_nonneg_left (hν0 _))⟩)
    (fun t i p => ⟨hnear y hyx hσy t i p, hnear y' hy'x hσy' t i p⟩) fun i => ?_
  · -- normalised translates of one trajectory agree
    have hshift : ∀ t, A y' t = A y (t + (σ y - σ y')) := fun t => by
      have h := congrFun key (t - σ y')
      simp only [sub_add_cancel] at h
      rw [h]
      ring_nf
    have h0 : σ y - σ y' = 0 := by
      refine (strictAnti_perturbedChernSimons (hA y).1 (hne y)).injective ?_
      have h1 := hlost y'
      have h2 := hlost y
      rw [hshift 0, zero_add] at h1
      linarith
    refine Subtype.ext (ContinuousMap.ext fun ⟨t, p⟩ => funext fun i => ?_)
    rw [hyA, hyA, hshift, h0, add_zero]
  · filter_upwards [eventually_ge_atTop (|l| + |r|)] with T hT
    have hz : ∀ t, t ∉ Icc l r → ⟪diffField e (hB.1 t) (hB'.1 t), h i t⟫ = 0 := fun t ht => by
      rw [hhs i t ht, inner_zero_right]
    rw [← integral_eq_intervalIntegral_of_forall
        (by linarith [abs_nonneg l, abs_nonneg r]) fun t ht => hz t fun h' =>
          ht ⟨by linarith [h'.1, neg_abs_le l, abs_nonneg r],
            by linarith [h'.2, le_abs_self r, abs_nonneg l]⟩,
      integral_eq_intervalIntegral_of_forall hlr hz]
    have hwz : ∀ z, Continuous (w z) := fun z =>
      continuous_iff_continuousAt.2 fun t => (hwd z t).continuousAt
    have hi : ∀ z, IntervalIntegrable (fun t => ⟪w z (t + σ z) - w x t, h i t⟫) volume l r :=
      fun z => ((((hwz z).comp (continuous_add_const (σ z))).sub (hwz x)).inner
        (hh i)).intervalIntegrable _ _
    refine Eq.trans ?_ (sub_eq_zero.2 (hphases i).symm)
    rw [← intervalIntegral.integral_sub (hi y') (hi y)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [← inner_sub_left, w, ← diffField_sub]

end FarTopology.InstantonClosed

end
