/-
Trajectories near a broken pair are translates of glued ones.
-/
import Canon.InstantonFloer.Closed.Proofs.Compact.CriticalClassFinite
import Canon.InstantonFloer.Closed.Proofs.Gluing.NearGluedGauge
import Canon.InstantonFloer.Closed.Proofs.Gluing.NearGluedVelocity
import Canon.InstantonFloer.Closed.Proofs.Gluing.NearUnique
import Canon.InstantonFloer.Closed.Proofs.Gluing.PairAdjoint
import Canon.InstantonFloer.Closed.Proofs.Gluing.PairVelocity
import Canon.InstantonFloer.Closed.Proofs.Gluing.TrajectoryEnds
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PhasePair
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TrajectoryLevel
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TranslatePhase

/-!
# The glued trajectories of a pair contain what comes near it

A trajectory near the paths spliced from two trajectories has a translate with the phases of a
glued trajectory on windows about the times `0` and twice the length: the first phase falls under
translations and does not feel the length, the second grows with the length.  Both move at rates
of bounded integral, so with the adjoint solutions along the glued trajectories for the two window
fields as test paths the translate is that glued trajectory.

## Main results

* `FarTopology.InstantonClosed.eventually_exists_translate_eq_phases`: the translate.
* `FarTopology.InstantonClosed.exists_adjointBound_glued`: the adjoint solutions along the glued
  trajectories.
* `FarTopology.InstantonClosed.eventually_exists_translate_eq_glued`: the sequences clause of
  `exists_pairHalfLine`.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Filter MeasureTheory InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {χ : ℝ → ℝ} {R : ℝ}

omit [T2Space M] in
/-- Equal phases on a window, where the field is the vector field of the first path, make the
pairings of the difference with the window times that vector field integrate to zero. -/
theorem eventually_integral_window_eq_zero {Z B : C(ℝ × M, Fin 3 → ℍ[ℝ])}
    (hZ : ∀ t, IsConnection (pathForm Z t)) (hB : ∀ t, IsConnection (pathForm B t))
    (hχ : Continuous χ) (hχs : ∀ s, R < |s| → χ s = 0) {V : ℝ → Form M} {c : ℝ}
    (hV : ∀ i, Continuous fun q : ℝ × M => V q.1 i q.2)
    (hVE : ∀ t, |t - c| ≤ R → V t = vectorField P π (pathForm Z t))
    (hph : neckPhase e χ 1 (fun _ => V) c B = neckPhase e χ 1 (fun _ => V) c Z) :
    ∀ᶠ R' in atTop, ∫ t in -R'..R', ⟪diffField e (hZ t) (hB t),
      χ (t - c) • vectorFieldForm P π (hZ t)⟫ = 0 := by
  have hpair : ∀ t, ⟪diffField e (hZ t) (hB t), χ (t - c) • vectorFieldForm P π (hZ t)⟫ =
      χ (t - c) * l2Inner e (pathForm (B - Z) t) (V t) := fun t => by
    rw [real_inner_smul_right]
    rcases lt_or_ge R |t - c| with h | h
    · rw [hχs _ h, zero_mul, zero_mul]
    · rw [hVE t h, l2Inner_comm, real_inner_comm, Submodule.coe_inner]
      congr 1
      show ⟪formField e (vectorField P π (pathForm Z t)) (isConnection_vectorField P π (hZ t)),
        (diffField e (hZ t) (hB t) : PairFields e)⟫ = _
      rw [inner_formField, toPair_diffField]
      rfl
  have h0 : neckPhase e χ 1 (fun _ => V) c (B - Z) = 0 := by
    rw [neckPhase_sub hχ hχs fun _ => hV, hph, sub_self]
  rw [neckPhase_eq, mul_eq_zero] at h0
  simp only [one_mul] at h0
  simp only [hpair]
  filter_upwards [eventually_gt_atTop (|c| + R)] with R' hR'
  rw [intervalIntegral.integral_eq_integral_of_support_subset, h0.resolve_left (by norm_num)]
  intro t ht
  have hle : |t - c| ≤ R := not_lt.1 fun h => left_ne_zero_of_mul ht (hχs _ h)
  have : |t| < R' :=
    (sub_le_iff_le_add'.1 ((abs_sub_abs_le_abs_sub t c).trans hle)).trans_lt hR'
  exact ⟨(abs_lt.1 this).1, (abs_lt.1 this).2.le⟩

variable [ConnectedSpace M] {α β γ : Form M} {A A' : ℝ → Form M}
  {P₀ : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])}

/-- **Near the paths spliced from two trajectories** between irreducible connections the gauge
action is bounded below, uniformly in the length. -/
theorem exists_mul_norm_le_gaugeEnd_pair (hA : IsFlowLine P π α β A)
    (hA' : IsFlowLine P π β γ A') (hα : IsConnection α) (hβ : IsConnection β)
    (hγ : IsConnection γ) (hαi : IsIrreducible e α) (hβi : IsIrreducible e β)
    (hγi : IsIrreducible e γ)
    (hP : ∀ T t i x, P₀ T (t, x) i = preglue β A A' T (t - T) i x) :
    ∃ κ > 0, ∃ r > 0, ∀ᶠ T in atTop, ∀ t (B : Form M) (hB : IsConnection B),
      (∀ i x, ‖B i x - P₀ T (t, x) i‖ ≤ r) →
        ∀ ψ : functionFields e, κ * ‖ψ‖ ≤ ‖gaugeEnd hB ψ‖ := by
  obtain ⟨H, hf, -⟩ := exists_constantData P π
  obtain ⟨D, hD, hDb⟩ := exists_isFramePathBounded_homotopy H
  obtain ⟨κ, hκ, r, hr, T₁, h⟩ := exists_mul_norm_le_frameGauge_rightPreglue H.smooth_frame hD
    (fun t x a k => (hDb.entries t x a k).2.1) ((eventually_le_atBot 0).mono H.frame_left)
    H.frame_right
    (isEndPath_of_isFlowLine hA) (isEndPath_of_isFlowLine hA') hα hβ hγ
    (fun t => by rw [hf]; exact isIrreducible_flowLine_of_start hA hα hβ hαi t)
    (isIrreducible_flowLine_of_start hA' hβ hγ hβi) hαi hβi hγi
  refine ⟨κ, hκ, r, hr, (eventually_ge_atTop T₁).mono fun T hT t B hB hd ψ => ?_⟩
  have hfg : frameGauge (H.frame t) hB ψ = gaugeEnd hB ψ := formFields_ext <| by
    rw [toPair_frameGauge, toPair_gaugeEnd, hf]
  rw [← hfg]
  exact h T hT t B hB (fun i x => hP T t i x ▸ hd i x) ψ

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [ConnectedSpace M] [CompactSpace M]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The velocity of paths near spliced paths with their derivatives is on bounded windows about
`0` near that of the first piece. -/
theorem eventually_formVelocity_near_start {B : ℕ → ℝ → Form M} {S : ℕ → ℝ}
    (hS : Tendsto S atTop atTop)
    (hclose : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i x, ‖formVelocity (B n) t i x -
      formVelocity (fun s => preglue β A A' (S n) (s - S n)) t i x‖ ≤ ε)
    (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc (-K) K, ∀ i x,
      ‖formVelocity (B n) t i x - formVelocity A t i x‖ ≤ ε := by
  filter_upwards [hclose ε hε, hS.eventually_ge_atTop (K + 2)] with n hn hSn t ht i x
  have heq : formVelocity (fun s => preglue β A A' (S n) (s - S n)) t i x =
      formVelocity A t i x := by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Iio_mem_nhds (show t < K + 1 by linarith [ht.2])] with s hs
    rw [preglue_of_le β A A' (S n) (by linarith [mem_Iio.1 hs]), sub_add_cancel]
  exact heq ▸ hn t i x

omit [T2Space M] [ConnectedSpace M] in
/-- The velocities in square mean are within a multiple of their supremum distance. -/
theorem norm_vectorFieldForm_sub_le {X Y : Form M} (hX : IsConnection X) (hY : IsConnection Y)
    {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i x, ‖vectorField P π X i x - vectorField P π Y i x‖ ≤ ε) :
    ‖vectorFieldForm P π hX - vectorFieldForm P π hY‖ ≤
      2 * meanNorm e.toFun (fun _ : M => (1 : ℝ)) * ε := by
  rw [Submodule.coe_norm]
  refine norm_fields_le _ hε fun x => ?_
  simp only [vectorFieldForm, Submodule.coe_sub, map_sub, toPair_toFormFields]
  exact ⟨by simpa using hε, fun i => h i x⟩

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [ConnectedSpace M] [CompactSpace M]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- **Long spliced paths are near each piece on its side**, also a bounded time into the other. -/
theorem eventually_preglue_sub_pieces_le
    (hA : ∀ ε > 0, ∀ᶠ t in atTop, ∀ i x, ‖A t i x - β i x‖ ≤ ε)
    (hA' : ∀ ε > 0, ∀ᶠ t in atBot, ∀ i x, ‖A' t i x - β i x‖ ≤ ε) (L : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ t i x,
      (t ≤ T + L → ‖preglue β A A' T (t - T) i x - A t i x‖ ≤ ε) ∧
      (T - L ≤ t → ‖preglue β A A' T (t - T) i x - A' (t - 2 * T) i x‖ ≤ ε) := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 (hA _ (half_pos hε))
  obtain ⟨R', hR'⟩ := eventually_atBot.1 (hA' _ (half_pos hε))
  obtain ⟨T₀, hT₀⟩ := exists_norm_preglue_neck_sub_le β hA hA' (half_pos hε)
  filter_upwards [eventually_ge_atTop T₀, eventually_ge_atTop (R + |L| + 1),
    eventually_ge_atTop (-R' + |L| + 1)] with T h0 h1 h2 t i x
  have hL := le_abs_self L
  have hsum : ∀ {a b : ℍ[ℝ]}, ‖a - β i x‖ ≤ ε / 2 → ‖b - β i x‖ ≤ ε / 2 → ‖a - b‖ ≤ ε :=
    fun {a b} ha hb => by
      rw [norm_sub_rev b] at hb
      linarith [norm_sub_le_norm_sub_add_norm_sub a (β i x) b]
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · rcases le_or_gt (t - T) (-1) with hs | hs
    · rw [preglue_of_le _ _ _ _ hs, sub_add_cancel, sub_self, norm_zero]
      exact hε.le
    refine hsum ?_ (hR t (by linarith [abs_nonneg L]) i x)
    rcases le_or_gt (t - T) 1 with hs' | hs'
    · exact hT₀ T h0 (t - T) (abs_le.2 ⟨hs.le, hs'⟩) i x
    · rw [preglue_of_ge _ _ _ _ hs'.le]
      exact hR' _ (by linarith) i x
  · rcases le_or_gt 1 (t - T) with hs | hs
    · rw [preglue_of_ge _ _ _ _ hs, show t - T - T = t - 2 * T by ring, sub_self, norm_zero]
      exact hε.le
    refine hsum ?_ (hR' (t - 2 * T) (by linarith [abs_nonneg L]) i x)
    rcases le_or_gt (-1) (t - T) with hs' | hs'
    · exact hT₀ T h0 (t - T) (abs_le.2 ⟨hs', hs.le⟩) i x
    · rw [preglue_of_le _ _ _ _ hs'.le, sub_add_cancel]
      exact hR t (by linarith) i x

/-- **The adjoint solutions along glued trajectories.**  Trajectories uniformly near the paths
spliced from two regular trajectories of index one, with velocities near theirs on the two
windows, have far out adjoint solutions with one bound for the windows of their velocity. -/
theorem exists_adjointBound_glued (hπ : IsAdmissible P π) (hA : IsFlowLine P π α β A)
    (hA' : IsFlowLine P π β γ A') (hα : α ∈ criticalSet P π) (hβ : β ∈ criticalSet P π)
    (hγ : γ ∈ criticalSet P π) (hαi : IsIrreducible e α) (hβi : IsIrreducible e β)
    (hγi : IsIrreducible e γ) (hreg : IsRegular P π A) (hidx : HasIndexOne P π A)
    (hreg' : IsRegular P π A') (hidx' : HasIndexOne P π A') (hχ : ContDiff ℝ ∞ χ)
    (hχs : ∀ s, R < |s| → χ s = 0)
    (hpos : 0 < ∫ s, χ s * l2Inner e (vectorField P π (A s)) (vectorField P π (A s)))
    (hpos' : 0 < ∫ s, χ s * l2Inner e (vectorField P π (A' s)) (vectorField P π (A' s)))
    {Z : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])} {g : ℝ → M → ℍ[ℝ]} {T₁ : ℝ}
    (hflow : ∀ T, T₁ ≤ T → g T ∈ gaugeGroup M ∧
      IsFlowLine P π α (gaugeTransform e (g T) γ) (pathForm (Z T)))
    (hP : ∀ T t i x, P₀ T (t, x) i = preglue β A A' T (t - T) i x)
    (hEP : ∀ ε > 0, ∀ᶠ T in atTop, ∀ z, ‖Z T z - P₀ T z‖ ≤ ε)
    (hvel : ∀ ε > 0, ∀ᶠ T in atTop, ∀ s ∈ Icc (-R) R, ∀ i x,
      ‖vectorField P π (pathForm (Z T) s) i x - vectorField P π (A s) i x‖ ≤ ε ∧
        ‖vectorField P π (pathForm (Z T) (2 * T + s)) i x - vectorField P π (A' s) i x‖ ≤ ε) :
    ∃ c ≥ 0, ∀ᶠ T in atTop, ∀ hZc : ∀ t, IsConnection (pathForm (Z T) t),
      ∀ (σ : ℝ → ℝ) (f : formFields e) (l r : ℝ), l ≤ r → ContDiff ℝ ∞ σ →
      (∀ t, t ∉ Icc l r → σ t = 0) →
      ∃ (u : PairPath M) (hu : IsBddPairPath e u) (m : Fin 2 → ℝ),
        Tendsto (fun t => ‖hu.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
        Tendsto (fun t => ‖hu.timeDeriv.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
        (∀ t, hu.timeDeriv.fieldPath t + hessianEnd P π (hZc t) (hu.fieldPath t) =
          ((∑ j, m j • χ (t - ![0, 2 * T] j) • vectorFieldForm P π (hZc t) - σ t • f :
            formFields e) : PairFields e)) ∧
        ∀ R', 0 ≤ R' → ∫ t in -R'..R', ‖formProj (hu.fieldPath t)‖ ≤
          c * ∫ t in l..r, ‖σ t • f‖ := by
  have hinj : ∀ {γ' : Form M} (h : γ' ∈ criticalSet P π), IsIrreducible e γ' →
      Function.Injective (hessianEnd P π h.1) := fun h hi =>
    injective_hessianEnd_of_isNondegenerate h.1 hi (hπ.2.1 _ h)
  have hsq : ∀ {α' β' : Form M} {Y : ℝ → Form M} (hY : IsFlowLine P π α' β' Y) t,
      ‖vectorFieldForm P π (hY.1 t)‖ ^ 2 =
        l2Inner e (vectorField P π (Y t)) (vectorField P π (Y t)) := fun hY t => by
    rw [← real_inner_self_eq_norm_sq, Submodule.coe_inner]
    exact inner_formField_formField (isConnection_vectorField P π (hY.1 t))
      (isConnection_vectorField P π (hY.1 t))
  obtain ⟨c, L, ε, hc, hε, h⟩ := exists_adjointPair_bound hA hA' hα.1 hβ.1 hγ.1 hreg hidx hreg'
    hidx' (hinj hα hαi) (hinj hβ hβi) (hinj hγ hγi) hχ hχs (by simpa only [hsq hA] using hpos.ne')
    (by simpa only [hsq hA'] using hpos'.ne')
  set m := 2 * meanNorm e.toFun (fun _ : M => (1 : ℝ))
  have hm : 0 ≤ m := mul_nonneg zero_le_two ENNReal.toReal_nonneg
  have hmε : m * (ε / (m + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨c, hc, ?_⟩
  filter_upwards [eventually_ge_atTop L, eventually_ge_atTop T₁,
    eventually_preglue_sub_pieces_le
      (fun ε hε => eventually_norm_sub_le_of_isExpSmall (Ici_mem_atTop 0) tendsto_abs_atTop_atTop
        hA.2.2.2.2 hε)
      (fun ε hε => eventually_norm_sub_le_of_isExpSmall (Iic_mem_atBot 0) tendsto_abs_atBot_atTop
        hA'.2.2.2.1 hε) L (half_pos hε),
    hEP (ε / 2) (half_pos hε), hvel (ε / (m + 1)) (by positivity)] with T hTL hT₁ hpre hnear hv hZc
  obtain ⟨hg, hfl⟩ := hflow T hT₁
  have hsplit : ∀ t i x (Y : ℍ[ℝ]), ‖preglue β A A' T (t - T) i x - Y‖ ≤ ε / 2 →
      ‖pathForm (Z T) t i x - Y‖ ≤ ε := fun t i x Y hY => by
    have h1 := (norm_le_pi_norm (Z T (t, x) - P₀ T (t, x)) i).trans (hnear (t, x))
    rw [Pi.sub_apply, hP] at h1
    show ‖Z T (t, x) i - Y‖ ≤ ε
    linarith [norm_sub_le_norm_sub_add_norm_sub (Z T (t, x) i)
      (preglue β A A' T (t - T) i x) Y]
  refine h T hTL _ _ (isConnection_gaugeTransform e hg hγ.1) hfl
    (hinj (gaugeTransform_mem_criticalSet P π hg hγ) (isIrreducible_gaugeTransform hγi hg))
    (fun t ht i x => hsplit t i x _ ((hpre t i x).1 ht))
    (fun t ht i x => hsplit t i x _ ((hpre t i x).2 ht))
    (fun t ht => (norm_vectorFieldForm_sub_le _ _ (by positivity)
      fun i x => (hv t (abs_le.1 ht) i x).1).trans hmε)
    (fun t ht => (norm_vectorFieldForm_sub_le _ _ (by positivity) fun i x => ?_).trans hmε)
  have h' := (hv (t - 2 * T) (abs_le.1 ht) i x).2
  rwa [add_sub_cancel] at h'

omit [T2Space M] in
/-- **Two phases near a pair.**  Paths near long spliced paths, with bounded velocities near that
of the first piece about `0`, have far out small translates near the members of a family near the
spliced paths with the same phases on the windows about `0` and twice the length. -/
theorem eventually_exists_translate_eq_phases (hA : IsFlowLine P π α β A)
    (hA' : IsFlowLine P π β γ A') (hχ : Continuous χ) (hχs : ∀ s, R < |s| → χ s = 0)
    (hpos : 0 < ∫ s, χ s * l2Inner e (vectorField P π (A s)) (vectorField P π (A s)))
    (hpos' : 0 < ∫ s, χ s * l2Inner e (vectorField P π (A' s)) (vectorField P π (A' s)))
    {L₀ T₂ : ℝ} (hP : ∀ T t i x, P₀ T (t, x) i = preglue β A A' T (t - T) i x)
    (hlip : ∀ T Δ z, ‖P₀ (T + Δ) z - P₀ T z‖ ≤ L₀ * |Δ|)
    {Z : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])} (hZ : ContinuousOn Z (Ici T₂))
    (hEP : ∀ ε > 0, ∀ᶠ T in atTop, ∀ z, ‖Z T z - P₀ T z‖ ≤ ε)
    {V : ℝ → ℝ → Form M} {K : ℝ} (hV : ∀ T i, Continuous fun q : ℝ × M => V T q.1 i q.2)
    (hVT : ∀ t i x, ContinuousOn (fun T => V T t i x) (Ici T₂))
    (hVK : ∀ T s, |s| ≤ R → ∀ i x, ‖V T s i x‖ ≤ K ∧ ‖V T (2 * T + s) i x‖ ≤ K)
    (hVA : ∀ ε > 0, ∀ᶠ T in atTop, ∀ s ∈ Icc (-R) R, ∀ i x,
      ‖V T s i x - vectorField P π (A s) i x‖ ≤ ε)
    (hVA' : ∀ ε > 0, ∀ᶠ T in atTop, ∀ s ∈ Icc (-R) R, ∀ i x,
      ‖V T (2 * T + s) i x - vectorField P π (A' s) i x‖ ≤ ε)
    {F : ℕ → C(ℝ × M, Fin 3 → ℍ[ℝ])} {w : ℕ → ℝ → Form M} {S : ℕ → ℝ}
    (hS : Tendsto S atTop atTop)
    (hF : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z, ‖F n z - P₀ (S n) z‖ ≤ ε)
    (hd : ∀ n t i x, HasDerivAt (fun r => F n (r, x) i) (w n t i x) t)
    (hw : ∀ n, ∃ C, 0 ≤ C ∧ ∀ t i x, ‖w n t i x‖ ≤ C)
    {C : ℝ} (hC : 0 ≤ C) (hwC : ∀ᶠ n in atTop, ∀ t i x, ‖w n t i x‖ ≤ C)
    (hwA : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc (-R - 1) (R + 1), ∀ i x,
      ‖w n t i x - vectorField P π (A t) i x‖ ≤ ε)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (T : ℝ) :
    ∀ᶠ n in atTop, ∃ T' s, T < T' ∧ (∀ z, ‖timeTranslate s (F n) z - Z T' z‖ ≤ ε₀) ∧
      ∀ j : Fin 2, neckPhase e χ 1 (fun _ => V T') (![0, 2 * T'] j) (timeTranslate s (F n)) =
        neckPhase e χ 1 (fun _ => V T') (![0, 2 * T'] j) (Z T') := by
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  have hεnn : ∀ {F G : C(ℝ × M, Fin 3 → ℍ[ℝ])} {ε : ℝ}, (∀ z, ‖F z - G z‖ ≤ ε) → 0 ≤ ε :=
    fun h => (norm_nonneg _).trans (h (0, x₀))
  rcases lt_or_ge R 0 with hR | hR
  · have hχ0 : ∀ s, χ s = 0 := fun s => hχs s (hR.trans_le (abs_nonneg s))
    simp [hχ0] at hpos
  have hK : 0 ≤ K := (norm_nonneg _).trans (hVK 0 0 (by simpa using hR) 0 x₀).1
  have hvc := fun {α' β' : Form M} {Y : ℝ → Form M} (hY : IsFlowLine P π α' β' Y) =>
    fun i => continuous_vectorField_path P π hY.2.1 hY.1 i
  have hderiv : ∀ t i x,
      HasDerivAt (fun r => A' r i x) (vectorField P π (A' t) i x) t := fun t i x => by
    have h := hasDerivAt_formVelocity (isSmoothPath_of_isFlowLine hA') t i x
    rwa [formVelocity_of_isFlowLine hA'] at h
  -- the late phase
  obtain ⟨η₀, k, hη₀, hk, hmove⟩ := exists_neckPhase_growth (f := e) (κ := 2) hχ hχs hV two_ne_zero
    hderiv (hvc hA') hpos' hVA' one_pos (eventually_spliced_window_right 1 R hP)
  obtain ⟨L₂, hL₂, hl₂⟩ := exists_abs_neckPhase_sub_le (f := e) (κ := 2) hχ hχs hV
    (fun T s hs i x => (hVK T s hs i x).2) hK
  -- the early phase
  obtain ⟨k', η₁, ε₁, hk', hη₁, hε₁, hfall⟩ :=
    exists_mul_le_neckPhase_translate_sub (f := e) hχ hχs (hvc hA) hpos
  obtain ⟨W, hW⟩ : ∃ W : ℝ → ℝ → Form M, ∀ T t, W T t = V T (t - T) := ⟨_, fun _ _ => rfl⟩
  have hψW : ∀ T G, neckPhase e χ 1 W T (timeTranslate (-T) G) =
      neckPhase e χ 1 (fun _ => V T) 0 G := fun T G => by
    simp only [neckPhase, pathForm_timeTranslate, hW, one_mul, mul_zero, zero_add,
      add_neg_cancel_comm, add_sub_cancel_left]
  obtain ⟨L₁, hL₁, hl₁⟩ := exists_abs_neckPhase_sub_le (f := e) (κ := 1) (V := W) hχ hχs
    (fun T i => by
      simp only [hW]
      exact (hV T i).comp (f := fun q : ℝ × M => (q.1 - T, q.2))
        ((continuous_fst.sub continuous_const).prodMk continuous_snd))
    (fun T s hs i x => by rw [hW, one_mul, add_sub_cancel_left]; exact (hVK T s hs i x).1) hK
  set L := |L₀| + L₁ + L₂
  have hℓ : ∀ T F G (ε : ℝ), (∀ z, ‖F z - G z‖ ≤ ε) →
      |neckPhase e χ 2 V T F - neckPhase e χ 2 V T G| ≤ L * ε := fun T F G ε h =>
    (hl₂ T F G ε h).trans (mul_le_mul_of_nonneg_right
      (by linarith [abs_nonneg L₀]) (hεnn h))
  have hψ : ∀ T F G (ε : ℝ), (∀ z, ‖F z - G z‖ ≤ ε) →
      |neckPhase e χ 1 (fun _ => V T) 0 F - neckPhase e χ 1 (fun _ => V T) 0 G| ≤ L * ε :=
    fun T F G ε h => by
      rw [← hψW, ← hψW]
      exact (hl₁ T (timeTranslate (-T) F) (timeTranslate (-T) G) ε fun z => h _).trans
        (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg L₀]) (hεnn h))
  have hL : 0 ≤ L := by positivity
  have hstill : ∀ᶠ T in atTop, ∀ Δ ∈ Icc (-(min η₀ 1)) (min η₀ 1),
      neckPhase e χ 1 (fun _ => V T) 0 (P₀ (T + Δ)) =
        neckPhase e χ 1 (fun _ => V T) 0 (P₀ T) := by
    filter_upwards [eventually_ge_atTop (R + 2)] with T hT Δ hΔ
    have hΔ1 : -1 ≤ Δ := (neg_le_neg (min_le_right η₀ 1)).trans hΔ.1
    have hA₀ : ∀ T' s, s + 1 ≤ T' → pathForm (P₀ T') s = A s := fun T' s hs =>
      funext fun i => funext fun x => by
        rw [pathForm, hP, preglue_of_le _ _ _ _ (by linarith), sub_add_cancel]
    simp only [neckPhase, one_mul, zero_add]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    show χ s * _ = χ s * _
    rcases lt_or_ge R |s| with h | h
    · rw [hχs s h, zero_mul, zero_mul]
    · rw [hA₀ _ s (by linarith [(abs_le.1 h).2]), hA₀ _ s (by linarith [(abs_le.1 h).2])]
  obtain ⟨T₃, hT₃⟩ := eventually_atTop.1 (hVA ε₁ hε₁)
  have hphases := eventually_exists_phases_eq (act := timeTranslate) (E := Z) (P := P₀)
    (ℓ := fun T G => neckPhase e χ 2 V T G)
    (ψ := fun T G => neckPhase e χ 1 (fun _ => V T) 0 G) (T₀ := T₂) (ε₀ := ε₀)
    (η₀ := min η₀ 1) (η₁ := η₁) (k := min k k') (L := L) hε₀ (lt_min hη₀ one_pos) hη₁
    (lt_min hk hk') hL hℓ hψ
    (continuousOn_neckPhase hχ hχs hV (fun T s hs i x => (hVK T s hs i x).2) hVT hZ)
    (continuousOn_neckPhase_zero hχ hχs hV (fun T s hs i x => (hVK T s hs i x).1) hVT hZ) hEP
    (.of_forall fun T Δ _ z => (hlip T Δ z).trans (mul_le_mul_of_nonneg_right
      (by linarith [le_abs_self L₀]) (abs_nonneg Δ)))
    (hmove.mono fun T h Δ hΔ => (mul_le_mul_of_nonneg_right (min_le_left k k') (sq_nonneg Δ)).trans
      (h Δ (Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _ _) hΔ)))
    hstill F S hS hF (fun n => timeTranslate_zero _)
    (fun ε hε => ⟨ε / (C + 1), by positivity, hwC.mono fun n hn s hs z => ?_⟩)
    (fun n => ?_) (fun n => ?_) ?_ 1 one_pos T
  · filter_upwards [hphases] with n ⟨T', s, hT', _, _, hclose, h₂, h₀⟩
    refine ⟨T', s, hT', hclose, fun j => ?_⟩
    have hdouble : ∀ G, neckPhase e χ 2 V T' G =
        2 * neckPhase e χ 1 (fun _ => V T') (2 * T') G := fun G => by
      simp only [neckPhase, one_mul]
      ring
    rw [hdouble, hdouble] at h₂
    fin_cases j
    exacts [h₀, mul_left_cancel₀ two_ne_zero h₂]
  · have h := norm_timeTranslate_sub_le hC (hd n) hn s 0 z
    rw [timeTranslate_zero, sub_zero] at h
    refine h.trans ((mul_le_mul_of_nonneg_left (abs_le.2 hs) hC).trans ?_)
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  · obtain ⟨Cn, hCn, hwn⟩ := hw n
    exact continuousOn_phase_timeTranslate hL hCn hℓ (hd n) hwn fun s =>
      continuousOn_neckPhase hχ hχs hV (fun T s hs i x => (hVK T s hs i x).2) hVT
        continuousOn_const
  · obtain ⟨Cn, hCn, hwn⟩ := hw n
    exact continuousOn_phase_timeTranslate hL hCn hψ (hd n) hwn fun s =>
      continuousOn_neckPhase_zero hχ hχs hV (fun T s hs i x => (hVK T s hs i x).1) hVT
        continuousOn_const
  · filter_upwards [hwA ε₁ hε₁, hS.eventually_ge_atTop (T₃ + 1)] with n hn hSn T' hT' s hs s' hs'
      hle
    have hT'3 : T₃ ≤ T' := by linarith [(abs_le.1 hT').1, min_le_right η₀ (1 : ℝ)]
    exact (mul_le_mul_of_nonneg_right (min_le_right k k') (sub_nonneg.2 hle)).trans
      (hfall (V T') (F n) (w n) (hV T') (hd n) hn (hT₃ T' hT'3) s hs s' hs' hle)

/-- **The rate of trajectories near a pair.**  For an admissible perturbation trajectories near
spliced paths with their derivatives have uniformly bounded velocities below rates whose
primitives take values in one interval. -/
theorem exists_rate_near_pair (hπ : IsAdmissible P π) (hA : IsFlowLine P π α β A)
    (hA' : IsFlowLine P π β γ A') (hα : IsConnection α) (hβ : IsConnection β)
    (hγ : IsConnection γ) {B : ℕ → ℝ → Form M} {γB : ℕ → Form M}
    (hγB : ∀ n, IsConnection (γB n)) (hB : ∀ n, IsFlowLine P π α (γB n) (B n))
    {S : ℕ → ℝ} (hS : Tendsto S atTop atTop)
    (hclose : ∀ j w, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i x,
      ‖e.iteratedDeriv w (formVelocity^[j] (B n) t i) x - e.iteratedDeriv w
        (formVelocity^[j] (fun s => preglue β A A' (S n) (s - S n)) t i) x‖ ≤ ε) :
    ∃ C K : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, (∀ t i x, ‖formVelocity (B n) t i x‖ ≤ C) ∧
      ∃ ν N : ℝ → ℝ, Continuous ν ∧ (∀ t, 0 ≤ ν t) ∧ (∀ t, HasDerivAt N (ν t) t) ∧
        (∀ t, N t ∈ Icc 0 K) ∧ ∀ t i x, ‖formVelocity (B n) t i x‖ ≤ ν t := by
  have := finite_criticalClass P π hπ
  obtain ⟨H, hf, hc⟩ := exists_constantData P π
  have hgap := exists_gap_of_isGeneric P π hπ.2
  have hBH : ∀ n, H.IsFlowLine α (γB n) (B n) := fun n =>
    (isFlowLine_constantData_iff hf hc _ _ _).2 (hB n)
  have hclose' : ∀ j w, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i x,
      ‖e.iteratedDeriv w (formVelocity^[j] (B n) t i) x - e.iteratedDeriv w
        (formVelocity^[j] (fun s => preglue β A A' (S n) (s + -1 * S n)) t i) x‖ ≤ ε := by
    simpa only [neg_one_mul, ← sub_eq_add_neg] using hclose
  obtain ⟨δ, hδ, _, D, hD⟩ := exists_velocity_decay_near_preglue hgap hgap H hα hα hβ hγ
    (isEndPath_of_isFlowLine hA) (isEndPath_of_isFlowLine hA') hγB hBH hS (Or.inr rfl) hclose'
  obtain ⟨K, hK⟩ := exists_velocity_primitive_near_preglue hgap hgap H hα hα hβ hγ
    (isEndPath_of_isFlowLine hA) (isEndPath_of_isFlowLine hA') hγB hBH hS (Or.inr rfl) hclose'
  refine ⟨|D 0 []| * 2, K, by positivity, ?_⟩
  filter_upwards [hD, hK] with n hn ⟨ν, N, h1, h2, h3, h4, _, h5⟩
  refine ⟨fun t i x => ?_, ν, N, h1, h2, h3, h4, fun t i x => (h5 t i x).2.1⟩
  have h := (hn t i x).2 0 []
  simp only [zero_add, Function.iterate_one, OrientedFrame.iteratedDeriv] at h
  have he : ∀ z : ℝ, Real.exp (-δ * |z|) ≤ 1 := fun z =>
    Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg z])
  refine h.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans ?_)
  exact mul_le_mul_of_nonneg_left (by linarith [he t, he (t + 2 * -1 * S n)]) (abs_nonneg _)

variable {δ T₁ L₀ R₀ : ℝ} {ρ : ℝ → ℝ} {v : ℝ → PairPath M} {g : ℝ → ℝ → M → ℍ[ℝ]}
  {B : ℝ → ℝ → Form M} {Z : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])}

/-- **What comes near a pair is a translate of a glued trajectory.**  Let `Z T` be the transforms
to the temporal gauge of the paths spliced from two regular trajectories of index one and
corrected by decaying sections.  Then trajectories of the moduli space near the pair with all
derivatives are far out translates of the `Z T`. -/
theorem eventually_exists_translate_eq_glued (d : OrientationData P π) (hπ : IsAdmissible P π)
    {η : ℝ} {a c : IrreducibleCriticalClass P π} (hA : IsFlowLine P π (d.rep a) β A)
    (hA' : IsFlowLine P π β γ A') (hβ : β ∈ criticalSet P π) (hγ : γ ∈ criticalSet P π)
    (hβi : IsIrreducible e β) (hγi : IsIrreducible e γ) (hne : d.rep a ≠ β) (hne' : β ≠ γ)
    (hreg : IsRegular P π A) (hidx : HasIndexOne P π A) (hreg' : IsRegular P π A')
    (hidx' : HasIndexOne P π A')
    (hδ : 0 < δ) (hρ : Tendsto ρ atTop (𝓝 0)) (hρK : ∃ K, ∀ T, T₁ ≤ T → ρ T ≤ K)
    (hsec : ∀ T, T₁ ≤ T → v T ∈ sections e)
    (hv : ∀ T, T₁ ≤ T → ∀ t x, ‖(v T t).1 x‖ ≤ ρ T * Real.exp (-δ * |t|) ∧
      ∀ i, ‖e.deriv i (v T t).1 x‖ ≤ ρ T * Real.exp (-δ * |t|) ∧ ‖(v T t).2 i x‖ ≤ ρ T ∧
        ∀ k, ‖e.deriv k ((v T t).2 i) x‖ ≤ ρ T)
    (hd : ∀ T, T₁ ≤ T → ∀ T' ∈ Icc T (T + 1), ∀ t x,
      ‖(v T t).1 x - (v T' t).1 x‖ ≤ ρ T * |T - T'| * Real.exp (-δ * |t|) ∧
      ∀ i, ‖e.deriv i (v T t).1 x - e.deriv i (v T' t).1 x‖ ≤
          ρ T * |T - T'| * Real.exp (-δ * |t|) ∧
        ‖(v T t).2 i x - (v T' t).2 i x‖ ≤ ρ T * |T - T'| ∧
        ∀ k, ‖e.deriv k ((v T t).2 i) x - e.deriv k ((v T' t).2 i) x‖ ≤ ρ T * |T - T'|)
    (hb : ∀ T, T₁ ≤ T → ∀ t i x, ‖(v T t).2 i x‖ ≤ R₀ * Real.exp (-δ * |t|) ∧
      ∀ k, ‖e.deriv k ((v T t).2 i) x‖ ≤ R₀ * Real.exp (-δ * |t|))
    (hu : ∀ T, T₁ ≤ T → IsSmoothFamily (fun t => (v T t).1) ∧ (∀ t x, ((v T t).1 x).re = 0) ∧
      IsSmoothFamily (g T) ∧ (∀ t, g T t ∈ gaugeGroup M) ∧
      (∀ t x, HasDerivAt (fun s => g T s x) (-(v T t).1 x * g T t x) t) ∧
      (∀ x, Tendsto (fun t => g T t x) atBot (𝓝 1)) ∧
      ∀ i x, Tendsto (fun t => e.deriv i (g T t) x) atBot (𝓝 0))
    (hB : ∀ T, T₁ ≤ T → ∀ t,
      B T t = gaugeTransform e (g T t) (preglue β A A' T (t - T) + (v T t).2))
    {g' : ℝ → M → ℍ[ℝ]} (hflow : ∀ T, T₁ ≤ T → g' T ∈ gaugeGroup M ∧
      IsFlowLine P π (d.rep a) (gaugeTransform e (g' T) γ) (B T))
    (hZB : ∀ T, T₁ ≤ T → ∀ t x i, Z T (t, x) i = B T t i x) (hZ : ContinuousOn Z (Ici T₁))
    (hP : ∀ T t i x, P₀ T (t, x) i = preglue β A A' T (t - T) i x)
    (hlip : ∀ T Δ z, ‖P₀ (T + Δ) z - P₀ T z‖ ≤ L₀ * |Δ|)
    (hEP : ∀ ε > 0, ∀ᶠ T in atTop, ∀ z, ‖Z T z - P₀ T z‖ ≤ ε)
    (u : ℕ → trajectoryModuli d η a c) (B' : ℕ → ℝ → Form M) (S : ℕ → ℝ) (r : ℝ)
    (hS : Tendsto S atTop atTop) (huB : ∀ n t x i, (u n).1 (t, x) i = B' n t i x)
    (hsup : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z, ‖(u n).1 z - P₀ (S n / 2 + -(r / 2)) z‖ ≤ ε)
    (hjets : ∀ j w, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i x,
      ‖e.iteratedDeriv w (formVelocity^[j] (B' n) t i) x - e.iteratedDeriv w
        (formVelocity^[j] (fun s => preglue β A (fun t => A' (t + r)) (S n / 2) (s - S n / 2))
          t i) x‖ ≤ ε)
    (T : ℝ) : ∀ᶠ n in atTop, ∃ R, T < R ∧ ∃ s, (u n).1 = timeTranslate s (Z R) := by
  have hα := isConnection_rep d a
  choose B₁ h₁ hh₁ hB₁ _ hu₁ using fun n => (u n).2
  have hpath : ∀ n, pathForm (u n).1 = B' n := fun n =>
    funext fun t => funext fun i => funext fun x => huB n t x i
  have hend : ∀ n, IsConnection (gaugeTransform e (h₁ n) (d.rep c)) := fun n =>
    isConnection_gaugeTransform e (hh₁ n) (isConnection_rep d c)
  have hline : ∀ n, IsFlowLine P π (d.rep a) (gaugeTransform e (h₁ n) (d.rep c)) (B' n) :=
    fun n => by
      rw [← hpath n, show pathForm (u n).1 = B₁ n from
        funext fun t => funext fun i => funext fun x => hu₁ n t x i]
      exact (hB₁ n).1
  -- the windows
  obtain ⟨χ, R, hχ, -, hχs, hpos, hpos'⟩ := exists_window_pos_pair (f := e) P π hA hne hA' hne'
  -- the rates and the gauge action
  obtain ⟨KZ, hKZ⟩ := exists_rate_pair hA hA' hsec hu hB hα hγ.1 hβ hδ hb
  have hS2 : Tendsto (fun n => S n / 2) atTop atTop := hS.atTop_div_const two_pos
  have hA'r := isFlowLine_translate hA' hβ.1 hγ.1 r
  obtain ⟨C, KF, hC, hKF⟩ := exists_rate_near_pair hπ hA hA'r hα hβ.1 hγ.1 hend hline hS2 hjets
  obtain ⟨κ, hκ, r₁, hr₁, hκd⟩ := exists_mul_norm_le_gaugeEnd_pair hA hA' hα hβ.1 hγ.1
    (isIrreducible_rep d a) hβi hγi hP
  -- the field
  have hleft := fun ε hε => eventually_vectorField_pair_left hA hA' hβ.1 hδ hρ hρK hsec hv hd hu
    hB R (ε := ε) hε
  have hright := fun ε hε => eventually_vectorField_pair_right hA hA' hβ.1 hδ hρ hρK hsec hv hd hu
    hB R (ε := ε) hε
  have hwinK : ∀ {α' β' : Form M} {Y : ℝ → Form M}, IsFlowLine P π α' β' Y → ∃ K : ℝ,
      ∀ s ∈ Icc (-R) R, ∀ i x, ‖vectorField P π (Y s) i x‖ ≤ K := fun {α' β' Y} hY => by
    choose K hK using fun i => ((isCompact_Icc (a := -R) (b := R)).prod
      (isCompact_univ (X := M))).exists_bound_of_continuousOn
        (continuous_vectorField_path P π hY.2.1 hY.1 i).continuousOn
    exact ⟨∑ i, |K i|, fun s hs i x => (hK i (s, x) ⟨hs, mem_univ x⟩).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |K i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)))⟩
  obtain ⟨KA, hKA⟩ := hwinK hA
  obtain ⟨KA', hKA'⟩ := hwinK hA'
  have hZp : ∀ T, T₁ ≤ T → pathForm (Z T) = B T := fun T hT =>
    funext fun t => funext fun i => funext fun x => hZB T hT t x i
  obtain ⟨c₀, hc₀, hadj⟩ := exists_adjointBound_glued hπ hA hA' (rep_mem_criticalSet d a) hβ hγ
    (isIrreducible_rep d a) hβi hγi hreg hidx hreg' hidx' hχ hχs hpos hpos' (T₁ := T₁)
    (fun T hT => ⟨(hflow T hT).1, (hZp T hT).symm ▸ (hflow T hT).2⟩) hP hEP
    (fun ε hε => by
      filter_upwards [hleft ε hε, hright ε hε, eventually_ge_atTop T₁] with T h h' hT s hs i x
      rw [hZp T hT]
      exact ⟨h s hs i x, h' s hs i x⟩)
  obtain ⟨ε₀, hε₀, huniq⟩ := exists_radius_eq_of_phases P π (K := KZ + KF) hκ hc₀
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.1
    ((eventually_ge_atTop T₁).and ((hleft 1 one_pos).and (hright 1 one_pos)))
  have hT₁₂ : T₁ ≤ T₂ := (hT₂ T₂ le_rfl).1
  classical
  obtain ⟨V, hV⟩ : ∃ V : ℝ → ℝ → Form M, ∀ T t,
      V T t = if T₂ ≤ T then vectorField P π (B T t) else 0 := ⟨_, fun _ _ => rfl⟩
  have hVeq : ∀ {T}, T₂ ≤ T → ∀ t, V T t = vectorField P π (B T t) := fun {T} hT t => by
    rw [hV, if_pos hT]
  have hVc : ∀ T i, Continuous fun q : ℝ × M => V T q.1 i q.2 := fun T i => by
    by_cases hT : T₂ ≤ T
    · obtain ⟨-, hfl⟩ := hflow T (hT₁₂.trans hT)
      simp only [hVeq hT]
      exact continuous_vectorField_path P π hfl.2.1 hfl.1 i
    · simp only [hV, if_neg hT, Pi.zero_apply]
      exact continuous_const
  have hVK : ∀ T s, |s| ≤ R → ∀ i x, ‖V T s i x‖ ≤ |KA| + |KA'| + 1 ∧
      ‖V T (2 * T + s) i x‖ ≤ |KA| + |KA'| + 1 := fun T s hs i x => by
    by_cases hT : T₂ ≤ T
    · have hs' : s ∈ Icc (-R) R := abs_le.1 hs
      obtain ⟨-, hl, hr'⟩ := hT₂ T hT
      rw [hVeq hT, hVeq hT]
      constructor
      · linarith [norm_le_norm_add_norm_sub' (vectorField P π (B T s) i x)
          (vectorField P π (A s) i x), hl s hs' i x, hKA s hs' i x, le_abs_self KA,
          abs_nonneg KA']
      · linarith [norm_le_norm_add_norm_sub' (vectorField P π (B T (2 * T + s)) i x)
          (vectorField P π (A' s) i x), hr' s hs' i x, hKA' s hs' i x, le_abs_self KA',
          abs_nonneg KA]
    · simp only [hV, if_neg hT, Pi.zero_apply, norm_zero]
      constructor <;> positivity
  have hwC : ∀ᶠ n in atTop, ∀ t i x, ‖formVelocity (B' n) t i x‖ ≤ C := hKF.mono fun n h => h.1
  have hwA : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc (-R - 1) (R + 1), ∀ i x,
      ‖formVelocity (B' n) t i x - vectorField P π (A t) i x‖ ≤ ε := fun ε hε => by
    have h := eventually_formVelocity_near_start hS2 (fun ε hε => by
      simpa [OrientedFrame.iteratedDeriv] using hjets 1 [] ε hε) (R + 1) hε
    filter_upwards [h] with n hn t ht i x
    rw [← formVelocity_of_isFlowLine hA]
    exact hn t ⟨by linarith [ht.1], ht.2⟩ i x
  -- the translate
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (hadj.and (hKZ.and (hκd.and (hEP r₁ hr₁))))
  have hS' : Tendsto (fun n => S n / 2 + -(r / 2)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ hS2
  filter_upwards [eventually_exists_translate_eq_phases hA hA' hχ.continuous hχs hpos hpos' hP
    hlip (hZ.mono (Ici_subset_Ici.2 hT₁₂)) hEP hVc
    (fun t i x => ((continuousOn_vectorField_pair hA hA' hβ.1 hδ hρK hsec hv hd hu hB t i x).mono
      (Ici_subset_Ici.2 hT₁₂)).congr fun T' hT' => by rw [hVeq hT'])
    hVK
    (fun ε hε => by
      filter_upwards [hleft ε hε, eventually_ge_atTop T₂] with T' h hT' s hs i x
      rw [hVeq hT']
      exact h s hs i x)
    (fun ε hε => by
      filter_upwards [hright ε hε, eventually_ge_atTop T₂] with T' h hT' s hs i x
      rw [hVeq hT']
      exact h s hs i x)
    (F := fun n => (u n).1) (w := fun n => formVelocity (B' n)) hS' hsup
    (fun n t i x => by
      simpa only [huB] using hasDerivAt_formVelocity (hline n).2.1 t i x)
    (fun n => by
      obtain ⟨δ', hδ', K, hK0, hK⟩ :=
        exists_norm_velocity_isEndPath_le (isEndPath_of_isFlowLine (hline n))
      exact ⟨K, hK0, fun t i x => (hK t i x).trans (mul_le_of_le_one_right hK0
        (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t])))⟩)
    hC hwC hwA hε₀ (max (max T T₂) T₀), hKF] with n ⟨T', s, hT', hclose, hph⟩
    ⟨_, ν', N', hν', hν0', hN', hNK', hle'⟩
  have hT2 : T₂ ≤ T' := ((le_max_right T T₂).trans (le_max_left _ _)).trans hT'.le
  have hT1 : T₁ ≤ T' := hT₁₂.trans hT2
  obtain ⟨hadjT, ⟨ν, N, hν, hν0, hN, hNK, hle⟩, hκT, hnear⟩ :=
    hT₀ T' ((le_max_right _ _).trans hT'.le)
  refine ⟨T', ((le_max_left T T₂).trans (le_max_left _ _)).trans_lt hT', -s, ?_⟩
  obtain ⟨hg', hfl⟩ := hflow T' hT1
  have hγ' := isConnection_gaugeTransform e hg' hγ.1
  have hFl : IsFlowLine P π (d.rep a) (gaugeTransform e (g' T') γ) (pathForm (Z T')) :=
    (hZp T' hT1).symm ▸ hfl
  have hFs : IsFlowLine P π (d.rep a) (gaugeTransform e (h₁ n) (d.rep c))
      (pathForm (timeTranslate s (u n).1)) := by
    rw [funext (pathForm_timeTranslate s (u n).1), hpath n]
    exact isFlowLine_translate (hline n) hα (hend n) s
  have hVZ : ∀ t, V T' t = vectorField P π (pathForm (Z T') t) := fun t => by
    rw [hVeq hT2, hZp T' hT1]
  have key := huniq hα hγ' (hend n) hFl hFs
    (fun t ψ => hκT t _ (hFl.1 t)
      (fun i x => (norm_le_pi_norm (Z T' (t, x) - P₀ T' (t, x)) i).trans (hnear (t, x))) ψ)
    (fun (j : Fin 2) t => χ (t - ![0, 2 * T'] j) • vectorFieldForm P π (hFl.1 t))
    (fun j => (hχ.continuous.comp (continuous_id.sub continuous_const)).smul
      (exists_norm_vectorFieldForm_le hFl hα hγ').1)
    (fun j t ψ => by rw [real_inner_smul_left, inner_vectorFieldForm_gaugeEnd, mul_zero])
    (hadjT hFl.1) (fun t => ν t + ν' (t + s)) (fun t => N t + N' (t + s))
    (hν.add (hν'.comp (continuous_id.add continuous_const)))
    (fun t => add_nonneg (hν0 t) (hν0' _))
    (fun t => (hN t).add ((hN' (t + s)).comp_add_const t s))
    (fun t => ⟨add_nonneg (hNK t).1 (hNK' _).1, add_le_add (hNK t).2 (hNK' _).2⟩)
    (fun t i x => ⟨?_, ?_⟩)
    (fun t i x => (norm_le_pi_norm (timeTranslate s (u n).1 (t, x) - Z T' (t, x)) i).trans
      (hclose (t, x)))
    fun j => eventually_integral_window_eq_zero hFl.1 hFs.1 hχ.continuous hχs (hVc T')
      (fun t _ => hVZ t) (hph j)
  · have heq : timeTranslate s (u n).1 = Z T' :=
      ContinuousMap.ext fun z => funext fun i => congrFun (congrFun (congrFun key z.1) i) z.2
    rw [← heq, timeTranslate_timeTranslate, neg_add_cancel, timeTranslate_zero]
  · rw [hZp T' hT1]
    exact (hle t i x).trans (le_add_of_nonneg_right (hν0' _))
  · rw [pathForm_timeTranslate, hpath n, ← formVelocity_of_isFlowLine (hline n)]
    exact (hle' (t + s) i x).trans (le_add_of_nonneg_left (hν0 t))

end FarTopology.InstantonClosed

end
