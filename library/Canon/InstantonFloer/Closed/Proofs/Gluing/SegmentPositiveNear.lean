/-
Positive tangents of the parameter near a positive one, along a regular segment.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.BasePathFamily
import Canon.InstantonFloer.Closed.Proofs.Gluing.ContractionNear
import Canon.InstantonFloer.Closed.Proofs.Gluing.FixedFrameSwitch
import Canon.InstantonFloer.Closed.Proofs.Gluing.ContinuationSplices
import Canon.InstantonFloer.Closed.Proofs.Gluing.NearFraming
import Canon.InstantonFloer.Closed.Proofs.Gluing.PairBorder
import Canon.InstantonFloer.Closed.Proofs.Gluing.ParameterFramingNear
import Canon.InstantonFloer.Closed.Proofs.Gluing.ParameterPointFraming
import Canon.InstantonFloer.Closed.Proofs.Gluing.PathSplicedTheory
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentFieldMaps
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentPointRegular
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ParametrisedReading

/-!
# Positive tangents of the parameter along a regular segment

Along a regular contraction at fixed frames one direction of the line at each point of the moduli
space has sign one.  The border which frames a point and is positive on this direction frames the
operators at the near parameters and paths with the near columns, with the same sign where the
ends are fixed.  A nearby point with a moved end, continued back to the first end far out, is such
a path and keeps its sign, so the solution of the border there is a positive tangent, near the
first one at each time.

## Main results

* `FarTopology.InstantonClosed.exists_radius_parameterColumn_near`: the column moves continuously.
* `FarTopology.InstantonClosed.eventually_isPathSign_continued_end`: near paths with a moved end
  keep the sign.
* `FarTopology.InstantonClosed.exists_isPositiveParameterTangent_segment`: a positive tangent at
  each point.
* `FarTopology.InstantonClosed.eventually_isPositiveParameterTangent_near_segment`: near points
  have positive tangents near it.
-/

open Set Filter Topology UniformSpace MeasureTheory InstantonFloer.Closed
open FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border relSign)
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {F : ℝ → OrientedFrame o}

omit [T2Space M] [ConnectedSpace M] in
/-- The form of a slice is bounded in square mean by the fields at the time. -/
theorem exists_l2Inner_snd_le_pathPairFields (t : ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ u : smoothPaths M,
      l2Inner e ((u : PairPath M) t).2 ((u : PairPath M) t).2 ≤
        c * ‖pathPairFields e F u t‖ ^ 2 := by
  obtain ⟨K, hK⟩ := (isCompact_univ (X := M)).exists_bound_of_continuousOn
    (((contMDiff_rootDensity e (F t)).continuous.inv₀
      fun x => (rootDensity_pos e (F t) x).ne').continuousOn)
  have := SeibergWitten.isFiniteMeasure_frameVolume (e := e.toFun) e.isFrame
  refine ⟨K ^ 2, sq_nonneg _, fun u => ?_⟩
  have hpt : ∀ x, smoothField e u t x =
      (rootDensity e (F t) x)⁻¹ • pathPairFields e F u t x := fun x => by
    rw [pathPairFields_apply, inv_smul_smul₀ (rootDensity_pos _ _ _).ne']
  have hle : ‖smoothField e u t‖ ≤ |K| * ‖pathPairFields e F u t‖ :=
    norm_le_mul_of_pointwise (abs_nonneg K) fun x => by
      rw [hpt, norm_smul]
      exact mul_le_mul_of_nonneg_right ((hK x (mem_univ x)).trans (le_abs_self K)) (norm_nonneg _)
  calc l2Inner e ((u : PairPath M) t).2 ((u : PairPath M) t).2
      ≤ ⟪smoothField e u t, smoothField e u t⟫ := by
        rw [inner_eq_integral_pairInner, toPair_smoothField]
        have hs : ∀ i, Continuous (((u : PairPath M) t).2 i) := fun i =>
          (contMDiff_slice (F := fun s x => ((u : PairPath M) s).2 i x) (u.2.1.2 i) t).continuous
        have h₁ : Continuous ((u : PairPath M) t).1 :=
          (contMDiff_slice (F := fun s x => ((u : PairPath M) s).1 x) u.2.1.1 t).continuous
        refine integral_mono ?_ ?_ fun x => le_add_of_nonneg_left real_inner_self_nonneg
        · exact Continuous.integrable_of_hasCompactSupport
            (continuous_finsetSum _ fun i _ => (hs i).inner (hs i)) (.of_compactSpace _)
        · exact Continuous.integrable_of_hasCompactSupport ((h₁.inner h₁).add
            (continuous_finsetSum _ fun i _ => (hs i).inner (hs i))) (.of_compactSpace _)
    _ ≤ K ^ 2 * ‖pathPairFields e F u t‖ ^ 2 := by
        rw [real_inner_self_eq_norm_sq, ← sq_abs K, ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2

omit [ConnectedSpace M] in
/-- Connections near with their derivatives along the frame are near in an order. -/
theorem exists_norm_embed_formField_sub_le (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b b' : Form M) (hb : IsConnection b) (hb' : IsConnection b') (δ : ℝ),
      0 ≤ δ → (∀ w : List (Fin 3), w.length ≤ n → ∀ i x,
        ‖e.iteratedDeriv w (b i) x - e.iteratedDeriv w (b' i) x‖ ≤ δ) →
      ‖(trivialScale e).embed n (formField e b hb) -
        (trivialScale e).embed n (formField e b' hb')‖ ≤ C * δ := by
  obtain ⟨C, hC, hle⟩ := exists_norm_embed_formField_le_sup (e := e) n
  refine ⟨C, hC, fun b b' hb hb' δ hδ h => ?_⟩
  rw [← map_sub, show formField e b hb - formField e b' hb' = formField e (b - b') (hb.sub hb')
    from toPair_injective (by
      rw [map_sub, toPair_formField, toPair_formField, toPair_formField, Prod.mk_sub_mk,
        sub_zero])]
  exact hle _ _ δ hδ fun w hw i x => by
    rw [Pi.sub_apply, iteratedDeriv_sub_apply e w (hb i).1 (hb' i).1]
    exact h w hw i x

omit [ConnectedSpace M] in
/-- Paths near in an order uniformly in the time have near late ends. -/
theorem norm_embed_formField_end_sub_le {α q q' : Form M} {A A' : ℝ → Form M}
    (hA : IsEndPath e α q A) (hA' : IsEndPath e α q' A') (hα : IsConnection α)
    (hq : IsConnection q) (hq' : IsConnection q') {n : ℕ} {ε : ℝ}
    (h : ∀ t, ‖(trivialScale e).embed n (formField e (A t) (hA.1 t)) -
      (trivialScale e).embed n (formField e (A' t) (hA'.1 t))‖ ≤ ε) :
    ‖(trivialScale e).embed n (formField e q hq) -
      (trivialScale e).embed n (formField e q' hq')‖ ≤ ε := by
  have hlim : ∀ {p : Form M} {B : ℝ → Form M} (hB : IsEndPath e α p B) (hp : IsConnection p),
      Tendsto (fun t => (trivialScale e).embed n (formField e (B t) (hB.1 t))) atTop
        (𝓝 ((trivialScale e).embed n (formField e p hp))) := fun {p B} hB hp => by
    obtain ⟨C, θ, hθ, -, hl, -⟩ :=
      exists_bound_connectionEmbed isConnection_trivial hB hα hp n
    simp only [connectionEmbed_trivial] at hl
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      ((eventually_ge_atTop 0).mono hl) ?_)
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hθ))).const_mul C
  exact le_of_tendsto ((hlim hA hq).sub (hlim hA' hq')).norm (.of_forall h)

omit [ConnectedSpace M] in
/-- **Continued back to a fixed end far out** a path stays as near to a path with that end. -/
theorem eventually_norm_embed_continued_le {α q β : Form M} {A A' : ℝ → Form M}
    (hA : IsEndPath e α q A) (hA' : IsEndPath e α β A') (hα : IsConnection α)
    (hq : IsConnection q) (hβ : IsConnection β) {n : ℕ} {ε ε' : ℝ} (hε : ε < ε')
    (h : ∀ t, ‖(trivialScale e).embed n (formField e (A t) (hA.1 t)) -
      (trivialScale e).embed n (formField e (A' t) (hA'.1 t))‖ ≤ ε) :
    ∀ᶠ S : ℝ in atTop, ∀ t (hW : IsConnection (preglue q A
        (fun u => preglue β (fun _ => q) (fun _ => β) 0 u) S (t - S))),
      ‖(trivialScale e).embed n (formField e _ hW) -
        (trivialScale e).embed n (formField e (A' t) (hA'.1 t))‖ ≤ ε' := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (h 0)
  have hend := norm_embed_formField_end_sub_le hA hA' hα hq hβ h
  obtain ⟨C, θ, hθ, -, hlate, -⟩ :=
    exists_bound_connectionEmbed isConnection_trivial hA' hα hβ n
  simp only [connectionEmbed_trivial] at hlate
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((eventually_ge_atTop 0).and
    (((Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hθ))).const_mul C).eventually
        (eventually_le_nhds (show C * 0 < ε' - ε by rw [mul_zero]; exact sub_pos.2 hε))))
  filter_upwards [eventually_ge_atTop (N + 1)] with S hS t hW
  set c := fun u => preglue β (fun _ => q) (fun _ => β) 0 u
  have hc : IsConnection (c (t - S - S)) := (isEndPath_splice_const (e := e) hq hβ).1 _
  have hmix : preglue q A c S (t - S) =
      (1 - (1 - spliceCutOff (t - S))) • A t +
        (1 - spliceCutOff (t - S)) • c (t - S - S) := funext fun i => funext fun y => by
    simp only [preglue_eq_mix, Pi.add_apply, Pi.smul_apply, sub_sub_cancel]
    rw [show t - S + S = t by ring]
  have hm := spliceCutOff_mem (t - S)
  rw [formField_congr hmix hW (hmix ▸ hW)]
  refine norm_embed_formField_mix_le ⟨sub_nonneg.2 hm.2, sub_le_self _ hm.1⟩ (hA.1 t) hc _ _ n
    ((h t).trans hε.le) fun hne => ?_
  have ht : N ≤ t := by
    by_contra hlt
    exact hne (by rw [spliceCutOff_of_le (by linarith [not_le.1 hlt]), sub_self])
  have hl : ‖(trivialScale e).embed n (formField e (A' t) (hA'.1 t)) -
      (trivialScale e).embed n (formField e β hβ)‖ ≤ ε' - ε :=
    (hlate t (hN t ht).1).trans (hN t ht).2
  have hc' : ‖(trivialScale e).embed n (formField e (c (t - S - S)) hc) -
      (trivialScale e).embed n (formField e β hβ)‖ ≤ ε := by
    have hmix' : c (t - S - S) = (1 - (1 - spliceCutOff (t - S - S))) • q +
        (1 - spliceCutOff (t - S - S)) • β := funext fun i => funext fun y => by
      simp only [c, preglue_eq_mix, Pi.add_apply, Pi.smul_apply, sub_sub_cancel]
    have hm' := spliceCutOff_mem (t - S - S)
    rw [formField_congr hmix' hc (hmix' ▸ hc)]
    exact norm_embed_formField_mix_le ⟨sub_nonneg.2 hm'.2, sub_le_self _ hm'.1⟩ hq hβ hβ _ n
      hend fun _ => by simpa using hε0
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((trivialScale e).embed n (formField e β hβ)) _).trans
    ?_
  rw [norm_sub_rev ((trivialScale e).embed n (formField e β hβ))]
  linarith

section Column

variable (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j) {a : ℝ}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'}
  {σ : ℝ × ℝ → P.Element} (hσ : ContDiff ℝ ∞ σ) (hσa : ∀ r t, a ≤ |t| → σ (r, t) = π)
  {σ' : ℝ × ℝ → P'.Element} (hσ' : ContDiff ℝ ∞ σ') (hσ'a : ∀ r t, a ≤ |t| → σ' (r, t) = 0)
  {G : ℝ → ℝ → Form M → Form M}
  (hG : ∀ r t X, IsConnection X → G r t X = P.gradient (σ (r, t)) X +
    matForm (cofactorField e' e) (P'.gradient (σ' (r, t)) (matForm (e.transition e') X)))
  (hFe : ∀ t, a ≤ |t| → F t = e)

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
include hσa hσ'a hG in
/-- Where the elements rest there is no column. -/
theorem parameterColumn_twoSegment_eq_zero (r : ℝ) {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t))
    {t : ℝ} (ht : a ≤ |t|) : parameterColumn e (fun _ => F) G r A t = 0 := by
  have h : ∀ (i : Fin 3) (x : M), deriv (fun s => pathField e F (G s) t (A t) i x) r = 0 :=
    fun i x => by
    have hB := isConnection_matForm (F t) e (hA t)
    have hcon : (fun s => pathField e F (G s) t (A t) i x) =
        fun _ => pathField e F (G r) t (A t) i x := funext fun s => by
      simp only [pathField, pathGradient_eq, hG _ _ _ hB, hσa s t ht, hσa r t ht, hσ'a s t ht,
        hσ'a r t ht]
    rw [hcon, deriv_const]
  simp only [parameterColumn, h]
  exact neg_zero

include hF hσ hσa hσ' hσ'a hG hFe

-- the fields on the completions unfold slowly
set_option maxHeartbeats 800000 in
/-- **The column of the parameter moves continuously** with the parameter and the path in an
order, uniformly in the time. -/
theorem exists_radius_parameterColumn_near {k : ℕ} (hk : 2 ≤ k) (r₀ : ℝ) {A₀ : ℝ → Form M}
    (hA₀ : ∀ t, IsConnection (A₀ t)) {L₀ : ℝ}
    (hL₀ : ∀ t, ‖(trivialScale e).embed k (formField e (A₀ t) (hA₀ t))‖ ≤ L₀) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ r, |r - r₀| ≤ δ → ∀ {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t)),
      (∀ t, ‖(trivialScale e).embed k (formField e (A t) (hA t)) -
        (trivialScale e).embed k (formField e (A₀ t) (hA₀ t))‖ ≤ δ) →
      ∀ (c₀ c : smoothPaths M), (c₀ : PairPath M) = parameterColumn e (fun _ => F) G r₀ A₀ →
      (c : PairPath M) = parameterColumn e (fun _ => F) G r A → ∀ t,
        ‖(trivialScale e).embed k (pathPairFields e F c t) -
          (trivialScale e).embed k (pathPairFields e F c₀ t)‖ ≤ ε := by
  have hGc : ∀ r t b, IsConnection b → IsConnection (G r t b) := fun r t b hb => by
    rw [hG r t b hb]
    exact isConnection_twoGradient P P' _ _ hb
  obtain ⟨Φ, Λ, hΦ⟩ := exists_twoSegmentFieldData hF hσ hσ' hG hGc hFe hσa hσ'a
  obtain ⟨hΦk, -, -, -, -, -, -, -, -, hcol⟩ := hΦ k hk
  have hl : ∀ t, t ≤ -a → F t = e := fun t ht => hFe t (le_abs.2 (Or.inr (by linarith)))
  have hr : ∀ t, a ≤ t → F t = e := fun t ht => hFe t (le_abs.2 (Or.inl ht))
  obtain ⟨L, hL, hLv⟩ := exists_smooth_multiplier_lifts (e := e) hk (R := a)
    (Z := fun t x => rootDensity e (F t) x • (1 : imaginaryValues →L[ℝ] imaginaryValues))
    (ContMDiff.smul (isSmoothFamily_rootDensity (e := e) F hF) contMDiff_const)
    (fun t ht => by simp only [hl t ht, hl (-a) le_rfl])
    (fun t ht => by simp only [hr t ht, hr a le_rfl])
  obtain ⟨CL, hCL⟩ := (hL 0).exists_bound
  have hCL0 : 0 ≤ CL := (norm_nonneg _).trans (hCL 0)
  set p : ∀ {A : ℝ → Form M}, (∀ t, IsConnection (A t)) → ℝ → Completion (PairFields e) :=
    fun {A} hA t => (trivialScale e).embed k (frameFields e (F t) (formField (F t) (A t) (hA t)))
  have hp : ∀ {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t)) t,
      p hA t = L t ((trivialScale e).embed k (formField e (A t) (hA t))) := fun {A} hA t => by
    rw [hLv]
    exact congrArg ((trivialScale e).embed k) (frameFields_formField_eq_mulField (F t) (hA t) _)
  -- the column is the derivative in the parameter of one time map
  set Ψ : ℝ × (ℝ × Completion (PairFields e)) → Completion (PairFields e) :=
    fun z => fderiv ℝ (Φ k) z (0, (1, 0))
  have hval : ∀ (r : ℝ) {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t)) (c : smoothPaths M),
      (c : PairPath M) = parameterColumn e (fun _ => F) G r A → ∀ t,
        (trivialScale e).embed k (pathPairFields e F c t) = -Ψ (t, (r, p hA t)) :=
    fun r {A} hA c hc t => by
    obtain ⟨hY, hd⟩ := hcol t r (hA t)
    simp only [Ψ, p]
    rw [hd, ← map_neg, ← map_neg]
    refine congrArg _ (congrArg (frameFields e (F t)) (toPair_injective ?_))
    rw [map_neg, toPair_formField, toPair_smoothField, hc]
    rfl
  have hΨ : IsTimeMap Ψ := hΦk.fderiv.map
    (ContinuousLinearMap.apply ℝ (Completion (PairFields e)) (0, (1, 0)))
  set R := max (|r₀| + 1) (CL * (L₀ + 1))
  obtain ⟨C, hC⟩ := hΨ.bound 1 R
  have hlip : ∀ z w : ℝ × (ℝ × Completion (PairFields e)), ‖z.2‖ ≤ R → ‖w.2‖ ≤ R →
      ‖Ψ z - Ψ w‖ ≤ |C| * ‖z - w‖ := fun z w hz hw =>
    Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (s := {v : ℝ × (ℝ × Completion (PairFields e)) | ‖v.2‖ ≤ R})
      (fun v _ => (hΨ.contDiff.differentiable (by simp)) v)
      (fun v hv => by
        rw [← norm_iteratedFDeriv_one]
        exact (hC v hv).trans (le_abs_self C))
      (by
        have h := (convex_closedBall (0 : ℝ × Completion (PairFields e)) R).linear_preimage
          (LinearMap.snd ℝ ℝ (ℝ × Completion (PairFields e)))
        simpa [Set.preimage, mem_closedBall_zero_iff] using h) hw hz
  refine ⟨min 1 (ε / ((|C| + 1) * (CL + 1))), lt_min one_pos (by positivity),
    fun r hr' A hA hAn c₀ c hc₀ hc t => ?_⟩
  set δ := min 1 (ε / ((|C| + 1) * (CL + 1)))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hp₀ : ‖p hA₀ t‖ ≤ CL * L₀ := by
    rw [hp]
    exact ((L t).le_of_opNorm_le (hCL t) _).trans (mul_le_mul_of_nonneg_left (hL₀ t) hCL0)
  have hd : ‖p hA t - p hA₀ t‖ ≤ CL * δ := by
    rw [hp, hp, ← map_sub]
    exact ((L t).le_of_opNorm_le (hCL t) _).trans (mul_le_mul_of_nonneg_left (hAn t) hCL0)
  have hr₁ : |r| ≤ |r₀| + 1 := by linarith [abs_sub_abs_le_abs_sub r r₀]
  have hz : ‖((r, p hA t) : ℝ × Completion (PairFields e))‖ ≤ R :=
    norm_prod_le_iff.2 ⟨hr₁.trans (le_max_left _ _),
      (norm_le_norm_add_norm_sub' _ _).trans ((add_le_add hp₀ hd).trans
        (le_trans (by nlinarith) (le_max_right _ _)))⟩
  have hw : ‖((r₀, p hA₀ t) : ℝ × Completion (PairFields e))‖ ≤ R :=
    norm_prod_le_iff.2 ⟨(le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _),
      hp₀.trans (le_trans (by nlinarith) (le_max_right _ _))⟩
  rw [hval r hA c hc, hval r₀ hA₀ c₀ hc₀, neg_sub_neg, norm_sub_rev]
  refine (hlip _ _ hz hw).trans ?_
  have hn : ‖(t, (r, p hA t)) - (t, (r₀, p hA₀ t))‖ ≤ (CL + 1) * δ := by
    rw [Prod.mk_sub_mk, sub_self, Prod.mk_sub_mk, Prod.norm_mk, norm_zero, Prod.norm_mk,
      Real.norm_eq_abs]
    have : 0 ≤ δ := (abs_nonneg _).trans hr'
    exact max_le (by positivity) (max_le (by nlinarith) (by nlinarith))
  calc |C| * ‖(t, (r, p hA t)) - (t, (r₀, p hA₀ t))‖ ≤ |C| * ((CL + 1) * δ) :=
        mul_le_mul_of_nonneg_left hn (abs_nonneg C)
    _ ≤ (|C| + 1) * ((CL + 1) * (ε / ((|C| + 1) * (CL + 1)))) := by
        refine mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left (min_le_right _ _)
          (by positivity)) (mul_nonneg (by positivity) (le_min zero_le_one (by positivity)))
          (by positivity)
    _ = ε := by field_simp

end Column

section Continued

variable {P : PerturbationFamily e} {π : P.Element} {Φ : ℝ → ℝ → Form M → Pair M → Pair M}
  (hS : HasSwitchTheory P π) (hsw : HasMovingSwitchTheory P π P π Φ)
  (hspl : ∀ r, HasSplicedSwitchTheory P π P π P π (Φ r) (fun _ => hessian P π)
    (fun _ => Φ r) (-1))
  (d : OrientationData P π) {β : Form M} (hβ : β ∈ criticalSet P π) (hβi : IsIrreducible e β)
  {ε₀ : ℝ} (hε₀ : 0 < ε₀)
  (hzero : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ C, IsEndPath e p q C →
    (∀ t i x, ‖C t i x - β i x‖ ≤ ε₀) →
      ∃ c, c.m = 0 ∧ c.n = 0 ∧ IsPathFraming e (fun t => hessian P π (C t)) c)

omit [ConnectedSpace M] in
include hS hsw hspl hβ hβi hε₀ hzero in
/-- **Near paths with a moved end keep the sign** of a border which frames, with a parameter
between, all near paths with the first end. -/
theorem eventually_isPathSign_continued_end {α : Form M} {fα : Border (PairPath M) (PairPath M)}
    (hα : IsEndFraming P π α fα) {r₀ : ℝ} {A₀ : ℝ → Form M} (hA₀ : IsEndPath e α β A₀) (n : ℕ) :
    ∃ δ > 0, ∀ {k : M → ℍ[ℝ]} {r : ℝ} {A : ℝ → Form M}, k ∈ gaugeGroup M →
      ∀ hA : IsEndPath e α (gaugeTransform e k β) A, (∀ t i x, ‖A t i x - A₀ t i x‖ ≤ δ) →
      ∀ {ε ε' : ℝ}, ε < ε' → (∀ t, ‖(trivialScale e).embed n (formField e (A t) (hA.1 t)) -
        (trivialScale e).embed n (formField e (A₀ t) (hA₀.1 t))‖ ≤ ε) →
      ∀ {b : Border (PairPath M) (PairPath M)},
      (∀ σ ∈ Icc (0 : ℝ) 1, ∀ C, ∀ hC : IsEndPath e α β C,
        (∀ t, ‖(trivialScale e).embed n (formField e (C t) (hC.1 t)) -
          (trivialScale e).embed n (formField e (A₀ t) (hA₀.1 t))‖ ≤ ε') →
          IsPathFraming e (fun t => Φ ((1 - σ) * r₀ + σ * r) t (C t)) b) →
      IsPathFraming e (fun t => Φ r t (A t)) b →
      ∀ {s : ℤ}, IsPathSign e (fun t => Φ r₀ t (A₀ t)) b fα (pointFraming d β) s →
        IsPathSign e (fun t => Φ r t (A t)) b fα (pointFraming d (gaugeTransform e k β)) s := by
  obtain ⟨δ, hδ, -, hcont⟩ :=
    exists_radius_eventually_isPathSign_splice hS d hβ hβi hzero hε₀
  refine ⟨δ, hδ, fun {k r A} hk hA hnear {ε ε'} hε he {b} hframe hb {s} hs => ?_⟩
  set q := gaugeTransform e k β
  have hαc : IsConnection α := hα.1.1
  have hq : q ∈ criticalSet P π := gaugeTransform_mem_criticalSet P π hk hβ
  have hfq := isEndFraming_pointFraming d hq (isIrreducible_gaugeTransform hβi hk)
  have hf₀ := isEndFraming_pointFraming d hβ hβi
  have hqn : ∀ i x, ‖q i x - β i x‖ ≤ δ := fun i x =>
    le_of_tendsto (((tendsto_form_of_isExpSmall hA.1 hq.1 (S := Ici (0 : ℝ)) (s := id) (l := atTop)
      (Ici_mem_atTop 0) tendsto_abs_atTop_atTop hA.2.2.2 i x).sub
        (tendsto_form_of_isExpSmall hA₀.1 hβ.1 (S := Ici (0 : ℝ)) (s := id) (l := atTop)
          (Ici_mem_atTop 0) tendsto_abs_atTop_atTop hA₀.2.2.2 i x)).norm)
      (.of_forall fun t => hnear t i x)
  have hswA := hsw.switchable r _ _ _ _ _ hα hfq hA
  obtain ⟨σ₀, hσ₀u, hσ₀⟩ := hswA.exists_isPathSign hb
  obtain ⟨bc, hm, hn, hev⟩ := hcont (Φ r) (hspl r) α fα k A hα hk hA hqn b σ₀ hb hσ₀ hσ₀u
  obtain ⟨S, ⟨hW, -, hWs⟩, hWn⟩ :=
    (hev.and (eventually_norm_embed_continued_le hA hA₀ hαc hq.1 hβ.1 hε he)).exists
  simp only [neg_one_mul, ← sub_eq_add_neg, sub_neg_eq_add, neg_add_cancel, gluedBorder,
    transport_shift_zero] at hW hWs
  rw [append_of_level_zero (by obtain ⟨m', n', ψ, Q, N⟩ := bc; exact hm)
    (by obtain ⟨m', n', ψ, Q, N⟩ := bc; exact hn)] at hWs
  set W := fun t => preglue q A (fun u => preglue β (fun _ => q) (fun _ => β) 0 u) S (t - S)
  have hWn' : ∀ t, ‖(trivialScale e).embed n (formField e (W t) (hW.1 t)) -
      (trivialScale e).embed n (formField e (A₀ t) (hA₀.1 t))‖ ≤ ε' := fun t => hWn t (hW.1 t)
  have hε' : 0 ≤ ε' := (norm_nonneg _).trans (hWn' 0)
  have hseg : ∀ σ ∈ Icc (0 : ℝ) 1, IsPathFraming e
      (fun t => Φ ((1 - σ) * r₀ + σ * r) t ((1 - σ) • A₀ t + σ • W t)) b := fun σ hσ => by
    have hC := hA₀.segment hW hαc hβ.1 σ
    exact hframe σ hσ _ hC fun t => norm_embed_formField_mix_le hσ (hA₀.1 t) (hW.1 t) _ _ n
      (by simpa using hε') fun _ => hWn' t
  have hfam := hsw.family (fun σ => (1 - σ) * r₀ + σ * r) α β _ _ _ (by fun_prop) hα hf₀
    (isEndCurve_segment hA₀ hW hαc hβ.1)
  have h1 := hfam.isPathSign_right (bA := b) hseg (s := s) (by simpa using hs)
  have hbW : IsPathFraming e (fun t => Φ r t (W t)) b := by
    simpa using hseg 1 ⟨zero_le_one, le_rfl⟩
  obtain rfl := (hsw.switchable r _ _ _ _ _ hα hf₀ hW).isPathSign_unique hbW
    (by simpa using h1) hWs
  exact hσ₀

end Continued

section Segment

variable {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j)
  {H : Homotopy P π P' π'} {K : Homotopy P' π' P π} {T : ℝ} {c : ℝ → ℝ → ℕ → ℝ}
  (hT : 1 ≤ T) {ρ : ℝ × ℝ → P.Element} (hρ : ContDiff ℝ ∞ ρ)
  (hc : ∀ r t i, c r t i = (ρ (r, t)).1 i) (hρout : ∀ r t, T + 1 ≤ |t| → ρ (r, t) = 0)
  (hFe : ∀ t, T + 1 ≤ |t| → F t = e)
  {δ : ℝ} (hδ : IsShift P π δ) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
  (hπ : IsAdmissible P π) {f : Form M → ℝ}
  (hadd : ∀ A A' D (n : ℤ), IsPath A A' D →
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (D t)) 0 1 n →
      (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') = f A' - f A)
  (hreg : IsRegularContraction H K T c fun _ => F)
  (hrest : ∀ r ∈ Ioo (0 : ℝ) 1, r ∉ Ioo (1 / 4 : ℝ) (3 / 4) →
    ∀ t, deriv (fun s => ρ (s, t)) r = 0)
  {d : OrientationData P π} {a z : IrreducibleCriticalClass P π}
  (hgood : ∀ r ∈ Ioo (0 : ℝ) 1, r ∉ Ioo (1 / 4 : ℝ) (3 / 4) → ∀ g ∈ gaugeGroup M, ∀ B,
    IsPathSolution e F (contractionGradient H K T c r) (d.rep a) (gaugeTransform e g (d.rep z))
        B →
      pathValue P π f (d.rep a) (gaugeTransform e g (d.rep z)) ≤ 0 →
        pathValue P π f (d.rep a) (gaugeTransform e g (d.rep z)) = 0 ∧ ∀ u ∈ sections e,
          pathLinearization e F (contractionGradient H K T c r) B u = 0 → u = 0)

include hF hT hρ hc hρout hFe hπ

/-- The operators along the segment have their switch theory. -/
theorem hasMovingSwitchTheory_segment :
    HasMovingSwitchTheory P π P π
      fun r t A => pathOperatorAt e F (contractionGradient H K T c r) t A := by
  obtain rfl : c = fun r t => (ρ (r, t)).1 :=
    funext fun r => funext fun t => funext fun i => hc r t i
  exact hasMovingSwitchTheory_contraction H K hT (isSmoothFramePath_of_smooth hF) hFe hρ hρout
    fun c hc _ => hπ.2.1 c hc

include hδ hM hadd hreg hrest hgood

/-- **At each point of the moduli space along a regular segment one direction of the line has sign
one.** -/
theorem exists_isPositiveParameterTangent_segment
    (x : parametrisedModuli H K T c (fun _ => F) d a z) :
    ∃ τ k, IsPositiveParameterTangent H K T c (fun _ => F) d a z x.1 τ k := by
  obtain ⟨hx, B, g, hg, hsol, ⟨τ₀, v₀, hv₀, hne, h0, hline⟩, hB⟩ := x.2
  obtain rfl : pathForm x.1.2 = B := funext fun t => funext fun i => funext fun y => hB t y i
  have hα : d.rep a ∈ criticalSet P π ∧ IsIrreducible e (d.rep a) :=
    ⟨rep_mem_criticalSet d a, isIrreducible_rep d a⟩
  have hβ : gaugeTransform e g (d.rep z) ∈ criticalSet P π ∧
      IsIrreducible e (gaugeTransform e g (d.rep z)) :=
    ⟨gaugeTransform_mem_criticalSet P π hg (rep_mem_criticalSet d z),
      isIrreducible_gaugeTransform (isIrreducible_rep d z) hg⟩
  have hpair := isRegularPair_of_line_segment hF hT hρ hc hρout hFe hδ hM hπ.1 hadd hreg hrest hx
    hα hβ hsol (fun hmid => hgood _ hx hmid g hg _ hsol) ⟨τ₀, v₀, hv₀, hne, h0, hline⟩
  obtain ⟨Φ, Φ', hΦ, hΦ', hG, hfar, -⟩ :=
    exists_twoGradient_contraction H K hT hρ hc hρout
  obtain ⟨hcol, -⟩ := parameterColumn_contraction_mem_sections hF hT hρ hc hρout hFe hsol hα.1.1
    hβ.1.1
  have hslice : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (Ψ : ℝ × ℝ → X) (y : X),
      ContDiff ℝ ∞ Ψ → (∀ t, T + 1 < |t| → Ψ (x.1.1, t) = y) →
        ∀ j, IsBddSmooth j fun t => Ψ (x.1.1, t) := fun {X} _ _ Ψ y hΨ hy j => by
    simpa using isBddSmooth_add_of_support y ((hΨ.comp (by fun_prop : ContDiff ℝ ∞ fun t : ℝ =>
      (x.1.1, t))).sub contDiff_const) (a := T + 2)
      (fun t ht => sub_eq_zero.2 (hy t (by linarith))) j
  have hsw := (hasMovingSwitchTheory_segment (H := H) (K := K) hF hT hρ hc hρout hFe hπ).switchable
    x.1.1 _ _ (pathForm x.1.2) _ _ (isEndFraming_pointFraming d hα.1 hα.2)
    (isEndFraming_pointFraming d hβ.1 hβ.2) ⟨hsol.1, hsol.2.1, hsol.2.2.2⟩
  rw [pointFraming_rep d a, pointFraming_rep_gauge d z hg] at hsw
  obtain ⟨r, -, hr⟩ := exists_isParameterSign_one_twoGradient hF
    (show (0 : ℝ) ≤ T + 2 by linarith) (fun t ht => hFe t (by linarith)) (hG x.1.1)
    (hslice Φ π hΦ fun t ht => (hfar x.1.1 t ht).1)
    (hslice Φ' 0 hΦ' fun t ht => (hfar x.1.1 t ht).2)
    (fun t ht => (hfar x.1.1 t (by linarith)).1) (fun t ht => (hfar x.1.1 t (by linarith)).2)
    (fun c hc _ => hπ.2.1 c hc) hM hα hβ hsol hcol
    (fun w hw => by
      obtain ⟨τ, u, hu, h⟩ := hpair w hw
      exact ⟨τ, u, hu, fun t => by
        rw [← h t, parametrisedLinearization_eq_add_column]
        rfl⟩)
    hsw hv₀ hne (by rw [← parametrisedLinearization_eq_add_column]; exact h0)
    fun τ u hu h => hline τ u hu (by rw [parametrisedLinearization_eq_add_column]; exact h)
  refine ⟨r * τ₀, r • v₀, ?_, ?_, g, hg, hsol, hr⟩
  · rw [← coe_sectionsSubmodule] at hv₀ ⊢
    exact Submodule.smul_mem _ r hv₀
  · obtain ⟨K₀, B₀, C, κ, -, -, -, -, -, -, hD, -⟩ :=
      exists_twoGradientTerm_operator (hG x.1.1) hF (show (0 : ℝ) ≤ T + 2 by linarith)
        (fun t ht => hFe t (by linarith)) (hslice Φ π hΦ fun t ht => (hfar x.1.1 t ht).1)
        (hslice Φ' 0 hΦ' fun t ht => (hfar x.1.1 t ht).2)
        (fun t ht => (hfar x.1.1 t (by linarith)).1) (fun t ht => (hfar x.1.1 t (by linarith)).2)
        hsol hα.1.1 hβ.1.1
    have hlin := hD.isLinearMap (sectionsSubmodule_le_smoothPaths (e := e))
    rw [parametrisedLinearization_eq_add_column] at h0 ⊢
    rw [← coe_sectionsSubmodule] at hv₀
    rw [show pathLinearization e F (contractionGradient H K T c x.1.1) (pathForm x.1.2) (r • v₀) =
      r • pathLinearization e F (contractionGradient H K T c x.1.1) (pathForm x.1.2) v₀ from
        hlin.map_smul r ⟨v₀, hv₀⟩, mul_smul, ← smul_add, h0, smul_zero]

variable (hone : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w, IsFlowLine P π p q w →
    perturbedChernSimons P π q < perturbedChernSimons P π p →
      1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))
  (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
  (hleast : ∀ r ∈ Icc (0 : ℝ) 1, ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w,
    IsPathSolution e F (contractionGradient H K T c r) p q w →
      -1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))
  (hS : HasSwitchTheory P π)

include hone hinv hleast hS in
-- the borders and the fields on the completions unfold slowly
set_option maxHeartbeats 1600000 in
/-- **Near points have positive tangents near a positive one**, in the parameter and in square mean
at a time. -/
theorem eventually_isPositiveParameterTangent_near_segment
    (x : parametrisedModuli H K T c (fun _ => F) d a z) {τ : ℝ} {k : PairPath M}
    (hk : IsPositiveParameterTangent H K T c (fun _ => F) d a z x.1 τ k) (t₀ : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∃ τ₁ k₁, IsPositiveParameterTangent H K T c (fun _ => F) d a z y.1 τ₁ k₁ ∧
      |τ₁ - τ| ≤ ε ∧ l2Inner e ((k₁ t₀).2 - (k t₀).2) ((k₁ t₀).2 - (k t₀).2) ≤ ε := by
  obtain ⟨hkO, hker⟩ := hk.pathOperator_add
  obtain ⟨-, -, g₀, hg₀, hsol₀, Q, m, hfr₀, hpos, hsign₀⟩ := hk
  set r₀ := x.1.1
  set A₀ := pathForm x.1.2
  set β₀ := gaugeTransform e g₀ (d.rep z)
  have hα : d.rep a ∈ criticalSet P π ∧ IsIrreducible e (d.rep a) :=
    ⟨rep_mem_criticalSet d a, isIrreducible_rep d a⟩
  have hβ₀ : β₀ ∈ criticalSet P π ∧ IsIrreducible e β₀ :=
    ⟨gaugeTransform_mem_criticalSet P π hg₀ (rep_mem_criticalSet d z),
      isIrreducible_gaugeTransform (isIrreducible_rep d z) hg₀⟩
  have hA₀ : IsEndPath e (d.rep a) β₀ A₀ := ⟨hsol₀.1, hsol₀.2.1, hsol₀.2.2.2⟩
  obtain ⟨Φ, Φ', hΦ, hΦ', hG, hfar, -⟩ := exists_twoGradient_contraction H K hT hρ hc hρout
  have ha : (0 : ℝ) ≤ T + 2 := by linarith
  have hFe' : ∀ t, T + 2 ≤ |t| → F t = e := fun t ht => hFe t (by linarith)
  have hslice : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (Ψ : ℝ × ℝ → X) (y : X),
      ContDiff ℝ ∞ Ψ → ∀ r, (∀ t, T + 1 < |t| → Ψ (r, t) = y) →
        ∀ j, IsBddSmooth j fun t => Ψ (r, t) := fun {X} _ _ Ψ y hΨ r hy j => by
    simpa using isBddSmooth_add_of_support y ((hΨ.comp (by fun_prop : ContDiff ℝ ∞ fun t : ℝ =>
      (r, t))).sub contDiff_const) (a := T + 2)
      (fun t ht => sub_eq_zero.2 (hy t (by linarith))) j
  have hη := fun r => hslice Φ π hΦ r fun t ht => (hfar r t ht).1
  have hη' := fun r => hslice Φ' 0 hΦ' r fun t ht => (hfar r t ht).2
  have hηπ : ∀ r t, T + 2 < |t| → Φ (r, t) = π := fun r t ht => (hfar r t (by linarith)).1
  have hη0 : ∀ r t, T + 2 < |t| → Φ' (r, t) = 0 := fun r t ht => (hfar r t (by linarith)).2
  have hσa : ∀ r t, T + 2 ≤ |t| → Φ (r, t) = π := fun r t ht => (hfar r t (by linarith)).1
  have hσ'a : ∀ r t, T + 2 ≤ |t| → Φ' (r, t) = 0 := fun r t ht => (hfar r t (by linarith)).2
  have hsw := hasMovingSwitchTheory_segment (H := H) (K := K) hF hT hρ hc hρout hFe hπ
  have hspl : ∀ r, HasSplicedSwitchTheory P π P π P π
      (pathOperatorAt e F (contractionGradient H K T c r)) (fun _ => hessian P π)
      (fun _ => pathOperatorAt e F (contractionGradient H K T c r)) (-1) := fun r =>
    hasSplicedSwitchTheory_pathOperatorAt hF ha hFe' (hη r) (hη' r) (hηπ r) (hη0 r) (hG r)
      (fun c hc _ => hπ.2.1 c hc) glued_of_splicedModels (hsw.switchable r)
  obtain ⟨ε₀, hε₀, hzero⟩ := exists_radius_isPathFraming_rep d (fun c hc _ => hπ.2.1 c hc) z hg₀
  -- the columns
  have hcolS : ∀ (r : ℝ) {β : Form M} {A : ℝ → Form M},
      IsPathSolution e F (contractionGradient H K T c r) (d.rep a) β A → IsConnection β →
      parameterColumn e (fun _ => F) (contractionGradient H K T c) r A ∈ sections e :=
    fun r {β A} hA hβ => (parameterColumn_contraction_mem_sections hF hT hρ hc hρout hFe hA hα.1.1
      hβ).1
  have hcolO : ∀ {u : PairPath M}, u ∈ sections e → u ∈ orientationSubmodule e := fun hu =>
    sectionsSubmodule_le_orientationSubmodule (by rwa [← SetLike.mem_coe, coe_sectionsSubmodule])
  set col₀ := parameterColumn e (fun _ => F) (contractionGradient H K T c) r₀ A₀
  have hcol₀ : col₀ ∈ orientationSubmodule e := hcolO (hcolS r₀ hsol₀ hβ₀.1.1)
  -- the border
  obtain ⟨n, hn, hrad⟩ := exists_radius_relSign_parameterBorder hF ha hFe'
    (fun c hc _ => hπ.2.1 c hc) hα.1 hα.2 (hη r₀) (hηπ r₀) (hη' r₀) (hη0 r₀) (hG r₀) hβ₀.1 hβ₀.2
    hA₀ hcol₀ hfr₀
  set y₀ : Fin 2 → ℝ := Fin.cons 0 fun i => Q k i + m i * τ
  have hs₀ : Border.extend (pathOperator (fun t => pathOperatorAt e F
      (contractionGradient H K T c r₀) t (A₀ t)) fun _ => 0) (parameterBorder col₀ Q m).ψ
      (parameterBorder col₀ Q m).Q (parameterBorder col₀ Q m).M (k, ![0, τ]) = (0, y₀) :=
    (extend_parameterBorder_apply _ col₀ Q m k ![0, τ]).trans (Prod.ext hker rfl)
  obtain ⟨c₂, hc₂, hl2⟩ := exists_l2Inner_snd_le_pathPairFields (e := e) (F := F) t₀
  set I := ‖((trivialScale e).inclusion ^ n :
    Completion (PairFields e) →L[ℝ] Completion (PairFields e))‖
  obtain ⟨ε₁, hε₁, hεε, hεl⟩ : ∃ ε₁ > 0, ε₁ ≤ ε ∧ c₂ * (I * ε₁) ^ 2 ≤ ε := by
    have h : Tendsto (fun s : ℝ => c₂ * (I * s) ^ 2) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_const.mul ((continuous_const.mul continuous_id).pow 2)).tendsto' 0 _
        (by simp)).mono_left nhdsWithin_le_nhds
    exact ((((continuous_id.tendsto' (0 : ℝ) 0 rfl).mono_left nhdsWithin_le_nhds).eventually
      (eventually_le_nhds hε)).and ((h.eventually (eventually_le_nhds hε)).and
        self_mem_nhdsWithin)).exists.imp fun s h => ⟨h.2.2, h.1, h.2.1⟩
  obtain ⟨η, hη₀, hball⟩ := hrad y₀ k hkO ![0, τ] hs₀ t₀ ε₁ hε₁
  obtain ⟨L₀, -, -, -, -, hL₀⟩ :=
    exists_bound_connectionEmbed isConnection_trivial hA₀ hα.1.1 hβ₀.1.1 n
  simp only [connectionEmbed_trivial] at hL₀
  obtain ⟨δc, hδc, hcolnear⟩ := exists_radius_parameterColumn_near hF hΦ hσa hΦ' hσ'a hG hFe' hn
    r₀ hA₀.1 hL₀ hη₀
  obtain ⟨δs, hδs, hmoved⟩ := eventually_isPathSign_continued_end hS hsw hspl d hβ₀.1 hβ₀.2 hε₀
    hzero (fα := pointFraming d (d.rep a)) (isEndFraming_pointFraming d hα.1 hα.2) (r₀ := r₀) hA₀ n
  obtain ⟨C, hC, hjet⟩ := exists_norm_embed_formField_sub_le (e := e) n
  set ν := min δc η / (2 * (C + 1))
  have hν : 0 < ν := by positivity
  have hνle : C * ν ≤ min δc η / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [lt_min hδc hη₀]
  have hjets : ∀ᶠ y in 𝓝 x, ∀ w ∈ {w : List (Fin 3) | w.length ≤ n}, ∀ t i p,
      ‖e.iteratedDeriv w (pathForm y.1.2 t i) p - e.iteratedDeriv w (A₀ t i) p‖ ≤ ν :=
    (List.finite_length_le (Fin 3) n).eventually_all.2 fun w _ =>
      eventually_iteratedDeriv_near_segment hF hT hρ hc hρout hFe hδ hM hπ hadd hinv hone hreg
        hrest hleast hgood x w hν
  have hrx : Tendsto (fun y : parametrisedModuli H K T c (fun _ => F) d a z => y.1.1) (𝓝 x)
      (𝓝 r₀) := (continuous_fst.comp continuous_subtype_val).tendsto x
  have hparam : ∀ᶠ r in 𝓝 r₀, |r - r₀| ≤ δc ∧ (∀ t, ‖Φ (r, t) - Φ (r₀, t)‖ ≤ η) ∧
      ∀ t, ‖Φ' (r, t) - Φ' (r₀, t)‖ ≤ η := by
    refine Filter.Eventually.and ?_ ((eventually_norm_sub_le_of_rest hΦ.continuous
      (fun s t ht => (hfar s t ht).1) r₀ hη₀).and (eventually_norm_sub_le_of_rest hΦ'.continuous
      (fun s t ht => (hfar s t ht).2) r₀ hη₀))
    filter_upwards [Metric.closedBall_mem_nhds r₀ hδc] with r hr
    simpa [Real.dist_eq] using hr
  obtain ⟨ρ', hρ', hparam⟩ := Metric.eventually_nhds_iff.1 hparam
  filter_upwards [hjets,
    eventually_iteratedDeriv_near_segment hF hT hρ hc hρout hFe hδ hM hπ hadd hinv hone hreg
      hrest hleast hgood x [] hδs,
    hrx.eventually (Metric.ball_mem_nhds r₀ hρ')] with y hyj hy0 hyr
  -- the data at the point
  obtain ⟨hy, B, g, hg, hsol, ⟨τ₁, v₁, hv₁, hne₁, hline₁, -⟩, hB⟩ := y.2
  obtain rfl : pathForm y.1.2 = B := funext fun t => funext fun i => funext fun p => hB t p i
  set r := y.1.1
  set A := pathForm y.1.2
  set h : M → ℍ[ℝ] := fun p => star (g₀ p) * g p
  have hh : h ∈ gaugeGroup M := mul_mem_gaugeGroup (star_mem_gaugeGroup hg₀) hg
  have hgh : gaugeTransform e h β₀ = gaugeTransform e g (d.rep z) := by
    rw [← gaugeTransform_mul e hg₀ hh]
    congr 1
    funext p
    simp only [h, ← mul_assoc, mul_star_of_mem_gaugeGroup hg₀, one_mul]
  have hq : gaugeTransform e g (d.rep z) ∈ criticalSet P π ∧
      IsIrreducible e (gaugeTransform e g (d.rep z)) :=
    ⟨gaugeTransform_mem_criticalSet P π hg (rep_mem_criticalSet d z),
      isIrreducible_gaugeTransform (isIrreducible_rep d z) hg⟩
  have hA : IsEndPath e (d.rep a) (gaugeTransform e g (d.rep z)) A :=
    ⟨hsol.1, hsol.2.1, hsol.2.2.2⟩
  have hAn : ∀ t, ‖(trivialScale e).embed n (formField e (A t) (hA.1 t)) -
      (trivialScale e).embed n (formField e (A₀ t) (hA₀.1 t))‖ ≤ min δc η / 2 := fun t =>
    (hjet _ _ _ _ ν hν.le fun w hw i p => hyj w hw t i p).trans hνle
  have hcol := hcolS r hsol hq.1.1
  set col := parameterColumn e (fun _ => F) (contractionGradient H K T c) r A
  have hcout : ∀ t, T + 2 < |t| → col t = col₀ t := fun t ht => by
    simp only [col, col₀, parameterColumn_twoSegment_eq_zero hσa hσ'a hG _ hA.1 ht.le,
      parameterColumn_twoSegment_eq_zero hσa hσ'a hG _ hA₀.1 ht.le]
  have hcn := hcolnear r ((hparam hyr).1) hA.1
    (fun t => (hAn t).trans (by linarith [min_le_left δc η]))
    ⟨col₀, orientationSubmodule_le_smoothPaths hcol₀⟩
    ⟨col, orientationSubmodule_le_smoothPaths (hcolO hcol)⟩ rfl rfl
  -- the border frames along the parameters and paths between
  have hseg : ∀ σ ∈ Icc (0 : ℝ) 1, dist ((1 - σ) * r₀ + σ * r) r₀ < ρ' := fun σ hσ => by
    rw [Real.dist_eq, show (1 - σ) * r₀ + σ * r - r₀ = σ * (r - r₀) by ring, abs_mul,
      abs_of_nonneg hσ.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hσ.2) hyr
  have hat := fun (s : ℝ) (hs : dist s r₀ < ρ') (q : Form M) (hq : q ∈ criticalSet P π)
      (hqi : IsIrreducible e q) (C' : ℝ → Form M) (hC' : IsEndPath e (d.rep a) q C')
      (hCn : ∀ t, ‖(trivialScale e).embed n (formField e (C' t) (hC'.1 t)) -
        (trivialScale e).embed n (formField e (A₀ t) (hA₀.1 t))‖ ≤ η) =>
    hball (fun t => Φ (s, t)) (fun t => Φ' (s, t)) (contractionGradient H K T c s) (hη s) (hηπ s)
      (hη' s) (hη0 s) (hG s) (hparam hs).2.1 (hparam hs).2.2 q C' hq hqi hC' hCn col (hcolO hcol)
      hcout hcn
  obtain ⟨hfr₁, hrel, -⟩ := hat r₀ (by simpa using hρ') β₀ hβ₀.1 hβ₀.2 A₀ hA₀
    fun t => by simpa using hη₀.le
  obtain ⟨hfr, -, hclose⟩ := hat r hyr _ hq.1 hq.2 A hA
    fun t => (hAn t).trans (by linarith [min_le_right δc η, lt_min hδc hη₀])
  -- the sign
  have hfβ : pointFraming d β₀ = (d.framing z).transport (gaugeConj g₀) (gaugeConj g₀⁻¹) :=
    pointFraming_rep_gauge d z hg₀
  have hsw₀ := hsw.switchable r₀ _ _ A₀ _ _ (isEndFraming_pointFraming d hα.1 hα.2)
    (isEndFraming_pointFraming d hβ₀.1 hβ₀.2) hA₀
  have hsign₀' : IsPathSign e (fun t => pathOperatorAt e F (contractionGradient H K T c r₀) t
      (A₀ t)) (parameterBorder col₀ Q m) (pointFraming d (d.rep a)) (pointFraming d β₀) 1 := by
    rw [pointFraming_rep d a, hfβ]
    exact hsign₀
  obtain ⟨σ₁, -, hσ₁⟩ := hsw₀.exists_isPathSign hfr₁
  obtain rfl : σ₁ = 1 := by
    rw [hsw₀.eq_relSign_mul hfr₀ hfr₁ hsign₀' hσ₁, hrel, mul_one]
  have hsign := hmoved hh (hgh.symm ▸ hA) (fun t i p => hy0 t i p) (ε := min δc η / 2)
    (ε' := η) (by linarith [min_le_right δc η, lt_min hδc hη₀]) hAn (b := parameterBorder col Q m)
    (fun σ hσ C' hC' hCn => (hat _ (hseg σ hσ) β₀ hβ₀.1 hβ₀.2 C' hC' hCn).1) hfr hσ₁
  rw [hgh, pointFraming_rep d a, pointFraming_rep_gauge d z hg] at hsign
  -- the tangent solves the border, so it is a multiple of the vector of the line
  obtain ⟨-, -, hQadd, hQsmul, hex⟩ := hfr.2
  set L := pathOperator (fun t => pathOperatorAt e F (contractionGradient H K T c r) t (A t))
    fun _ => 0 with hLdef
  have hLlin : IsLinearMap ℝ fun u : orientationSubmodule e => L u :=
    (hsw.switchable r _ _ A _ _ (isEndFraming_pointFraming d hα.1 hα.2)
      (isEndFraming_pointFraming d hq.1 hq.2) hA).linear
  have hv₁O := hcolO hv₁
  have hL₁ : L v₁ + τ₁ • col = 0 := by
    rw [hLdef, pathOperator_pathOperatorAt_zero]
    rw [parametrisedLinearization_eq_add_column] at hline₁
    exact hline₁
  have hext : ∀ s : ℝ, Border.extend L (parameterBorder col Q m).ψ (parameterBorder col Q m).Q
      (parameterBorder col Q m).M (s • v₁, ![0, s * τ₁]) =
        (0, Fin.cons 0 fun i => s * (Q v₁ i + m i * τ₁)) := fun s => by
    refine (extend_parameterBorder_apply L col Q m _ _).trans (Prod.ext ?_ (funext fun i => ?_))
    · show L (s • v₁) + (s * τ₁) • col = 0
      rw [show L (s • v₁) = s • L v₁ from hLlin.map_smul s ⟨v₁, hv₁O⟩, mul_smul, ← smul_add, hL₁,
        smul_zero]
    · refine Fin.cases rfl (fun i => ?_) i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      show Q (s • v₁) 0 + m 0 * (s * τ₁) = s * (Q v₁ 0 + m 0 * τ₁)
      rw [show Q (s • v₁) 0 = s * Q v₁ 0 from congrFun (hQsmul s v₁ hv₁O) (1 : Fin 2)]
      ring
  have hval : Q v₁ 0 + m 0 * τ₁ ≠ 0 := fun h0 => by
    have hz : (v₁, ![0, τ₁]) = ((0 : PairPath M), (0 : Fin 2 → ℝ)) := by
      refine (hex 0 (zero_mem _) 0).unique ⟨hv₁O, ?_⟩ ⟨zero_mem _, ?_⟩
      · have h1 := hext 1
        simp only [one_smul, one_mul] at h1
        refine h1.trans (Prod.ext rfl (funext fun i => Fin.cases rfl (fun i => ?_) i))
        obtain rfl : i = 0 := Subsingleton.elim _ _
        exact h0
      · have h1 := hext 0
        simp only [zero_smul, zero_mul] at h1
        rw [show (![0, 0] : Fin 2 → ℝ) = 0 from funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)] at h1
        exact h1.trans (Prod.ext rfl (funext fun i => Fin.cases rfl (fun _ => rfl) i))
    rw [Prod.mk.injEq] at hz
    rcases hne₁ with hne₁ | hne₁
    · exact hne₁ (congrFun hz.2 1)
    · exact hne₁ hz.1
  set s := (Q k 0 + m 0 * τ) / (Q v₁ 0 + m 0 * τ₁)
  have hs : s * (Q v₁ 0 + m 0 * τ₁) = Q k 0 + m 0 * τ := div_mul_cancel₀ _ hval
  have hsy : Border.extend L (parameterBorder col Q m).ψ (parameterBorder col Q m).Q
      (parameterBorder col Q m).M (s • v₁, ![0, s * τ₁]) = (0, y₀) :=
    (hext s).trans (Prod.ext rfl (funext fun i => Fin.cases rfl (fun i => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact hs) i))
  obtain ⟨hp, hu⟩ := hclose _ (Submodule.smul_mem _ s hv₁O) _ hsy
  refine ⟨s * τ₁, s • v₁, ⟨?_, ?_, g, hg, hsol, Q, m, hfr, ?_, hsign⟩, ?_, ?_⟩
  · rw [← coe_sectionsSubmodule] at hv₁ ⊢
    exact Submodule.smul_mem _ s hv₁
  · rw [parametrisedLinearization_eq_add_column, ← pathOperator_pathOperatorAt_zero]
    show L (s • v₁) + (s * τ₁) • col = 0
    rw [show L (s • v₁) = s • L v₁ from hLlin.map_smul s ⟨v₁, hv₁O⟩, mul_smul, ← smul_add, hL₁,
      smul_zero]
  · rw [show Q (s • v₁) 0 = s * Q v₁ 0 from congrFun (hQsmul s v₁ hv₁O) (1 : Fin 2)]
    linarith [mul_assoc s (m 0) τ₁, mul_left_comm s (m 0) τ₁, hs, mul_add s (Q v₁ 0) (m 0 * τ₁)]
  · exact ((Real.dist_eq _ _).symm.trans_le ((dist_le_pi_dist _ _ (1 : Fin 2)).trans hp)).trans hεε
  · set us : smoothPaths M := ⟨s • v₁,
      orientationSubmodule_le_smoothPaths (Submodule.smul_mem _ s hv₁O)⟩
    set ks : smoothPaths M := ⟨k, orientationSubmodule_le_smoothPaths hkO⟩
    have hb : ‖pathPairFields e F (us - ks) t₀‖ ≤ I * ε₁ := by
      rw [← Completion.norm_coe, ← inclusion_pow_embed_self (trivialScale e) n, map_sub,
        Pi.sub_apply, map_sub]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
    exact ((hl2 (us - ks)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hb 2) hc₂)).trans hεl

end Segment

end FarTopology.InstantonClosed

end
