/-
Compact pieces of the spaces of solutions of interpolating data.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.RegularHomotopy
import Canon.InstantonFloer.Closed.Proofs.Generic.TrajectoryPieces
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.HomotopyUniqueness
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.HomotopyGauge
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.ComponentsEnds
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.GaugeDecay
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.GaugeSpaceCountable

/-!
# The pieces of the spaces of solutions

The solutions of the data `withPath H a` whose velocity in the components of the first frame is at
most `(k + 1) exp (-|t| / (k + 1))` form the piece `k`, and the pieces cover all solutions.  A
uniform bound of the velocity gives bounds of all derivatives in local gauges, so solutions of one
piece for converging sequences of perturbations subconverge in gauges constant in time to a
solution of the piece: a piece is compact on classes at the time zero, and solutions with near
classes are near in a gauge, with weights.

## Main definitions

* `FarTopology.InstantonClosed.solutionPiece`: the pieces.

## Main results

* `FarTopology.InstantonClosed.exists_mem_solutionPiece`: the pieces cover.
* `FarTopology.InstantonClosed.exists_subseq_solutionClass`: they are compact on classes.
* `FarTopology.InstantonClosed.exists_nhds_solutionClass_close`: near classes give near paths.
* `FarTopology.InstantonClosed.exists_isRegular_of_models`: regular data from jet bounds and
  models.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}

/-- The solutions of the data of a sequence between critical points with velocity in the
components of the first frame at most `(k + 1) exp (-|t| / (k + 1))`. -/
def solutionPiece (H : Homotopy P π P' π') (k : ℕ) (a : lp (fun _ : ℕ => P.Element) 1) :
    Set (ℝ → Form M) :=
  {A | ∃ α ∈ criticalSet P π, ∃ β ∈ criticalSet P' π', (withPath H a).IsFlowLine α β A ∧
    ∀ t i x, ‖formVelocity (fixedComponents e H.frame A) t i x‖ ≤
      (k + 1) * Real.exp (-|t| / (k + 1))}

/-- Bounds of all derivatives in a gauge from a bound of the velocity along solutions in the
components of the first frame, uniform in the sequences of bounded norm. -/
def HasUniformSolutionJetBounds (H : Homotopy P π P' π') : Prop :=
  ∀ N V L, ∀ δ > 0, ∃ B : ℕ → List (Fin 3) → ℝ, ∀ q : lp (fun _ : ℕ => P.Element) 1, ‖q‖ ≤ N →
    ∀ A : ℝ → Form M, IsSmoothPath A → (∀ t, IsConnection (A t)) → ∀ a b, b - a ≤ L →
    (∀ t ∈ Icc a b, formVelocity A t = continuationField (withPath H q) t (A t)) →
    (∀ t ∈ Icc a b, ∀ i x, ‖formVelocity A t i x‖ ≤ V) →
    ∃ g ∈ gaugeGroup M, ∀ t ∈ Icc (a + δ) (b - δ), ∀ j w i x, ‖e.iteratedDeriv w
      (formVelocity^[j] (fun s => gaugeTransform e g (A s)) t i) x‖ ≤ B j w

variable {H : Homotopy P π P' π'}

/-- The field of the data of a sequence splits off the gradient of its path. -/
theorem continuationField_withPath (q : lp (fun _ : ℕ => P.Element) 1) (t : ℝ) {B : Form M}
    (hB : IsConnection B) :
    continuationField (withPath H q) t B = continuationField H t B +
      matForm (symmMatrix e H.frame t)
        (matForm (cofactorField e (H.frame t)) (P.gradient (coefficientPath P q t) B)) := by
  show matForm (symmMatrix e H.frame t) (matForm (cofactorField e (H.frame t))
    (starCurvature e B + (withPath H q).baseGradient t B)) = _
  rw [withPath, baseGradient_addPath H _ _ _ t hB, ← add_assoc, matForm_add, matForm_add]
  rfl

variable [CompactSpace M] [T2Space M]

omit [T2Space M] in
/-- **The pieces cover.** -/
theorem exists_mem_solutionPiece {a : lp (fun _ : ℕ => P.Element) 1} {α β : Form M}
    (hα : α ∈ criticalSet P π) (hβ : β ∈ criticalSet P' π') {A : ℝ → Form M}
    (h : (withPath H a).IsFlowLine α β A) : ∃ k, A ∈ solutionPiece H k a := by
  obtain ⟨δ, hδ, C, hb⟩ := exists_norm_velocity_components_le (withPath H a) h
  obtain ⟨k, hk⟩ := exists_nat_ge (max C (1 / δ))
  rw [max_le_iff] at hk
  refine ⟨k, α, hα, β, hβ, h, fun t i x => (hb t i x).trans
    (mul_le_mul (by linarith) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity))⟩
  rw [le_div_iff₀ (by positivity)]
  have := (div_le_iff₀ hδ).1 hk.2
  nlinarith [abs_nonneg t, mul_nonneg hδ.le (abs_nonneg t)]

variable [ConnectedSpace M]

/-- **Decay on a piece**, in a gauge which bounds all derivatives at the time zero. -/
theorem exists_gauge_decay_of_solutionPiece (hjet : HasUniformSolutionJetBounds H) (k : ℕ)
    (N : ℝ) :
    ∃ (D : List (Fin 3) → ℝ) (C : ℕ → List (Fin 3) → ℝ), ∀ q : lp (fun _ : ℕ => P.Element) 1,
      ‖q‖ ≤ N → ∀ A ∈ solutionPiece H k q, ∃ g ∈ gaugeGroup M,
        (∀ w i x, ‖e.iteratedDeriv w (gaugeTransform e g (A 0) i) x‖ ≤ D w) ∧
        ∀ j w t i x, ‖e.iteratedDeriv w (formVelocity^[j + 1]
          (fun r => gaugeTransform e g (fixedComponents e H.frame A r)) t i) x‖ ≤
            C j w * Real.exp (-(12 * (k + 1) : ℝ)⁻¹ * |t|) := by
  obtain ⟨B, hB⟩ := hjet N (k + 1) 3 1 one_pos
  obtain ⟨C, hC⟩ := exists_gauge_decay_of_windows e B (V := (k + 1 : ℝ)) (r := (k + 1 : ℝ)⁻¹)
    (by positivity) (by positivity)
  refine ⟨B 0, C, fun q hq A ⟨α, _, β, _, hA, hv⟩ => ?_⟩
  set c := fixedComponents e H.frame A
  have hc : IsSmoothPath c := isSmoothPath_fixedComponents (isSmoothFramePath_homotopy H) hA.2.1
  have hc' : ∀ t, IsConnection (c t) := isConnection_fixedComponents hA.1
  have hv' : ∀ t i x, ‖formVelocity c t i x‖ ≤ (k + 1) * Real.exp (-(k + 1 : ℝ)⁻¹ * |t|) :=
    fun t i x => by
      rw [neg_mul, inv_mul_eq_div, ← neg_div]
      exact hv t i x
  rw [show (12 * (k + 1) : ℝ)⁻¹ = (k + 1 : ℝ)⁻¹ / 12 by rw [mul_inv]; ring,
    ← fixedComponents_of_nonpos H A le_rfl]
  refine hC c hc hc' hv' fun t => ?_
  obtain ⟨h, hh, hb⟩ := hB q hq c hc hc' (t - 1) (t + 2) (by linarith)
    (fun s _ => formVelocity_components_of_isFlowLine (withPath H q) hA s) fun s _ i x =>
      (hv' s i x).trans (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2
        (mul_nonpos_of_nonpos_of_nonneg (by simp; positivity) (abs_nonneg s))))
  exact ⟨h, hh, fun s hs => hb s ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩

/-- **Solutions of a piece subconverge** in gauges constant in time, with all derivatives
uniformly on the line and with differences of the velocities decaying at one rate. -/
theorem exists_subseq_of_solutionPieces (hjet : HasUniformSolutionJetBounds H) {k : ℕ} {N : ℝ}
    {a : lp (fun _ : ℕ => P.Element) 1} {q : ℕ → lp (fun _ : ℕ => P.Element) 1}
    (hN : ∀ n, ‖q n‖ ≤ N) (hq : Tendsto q atTop (𝓝 a)) {B : ℕ → ℝ → Form M}
    (hB : ∀ n, B n ∈ solutionPiece H k (q n)) :
    ∃ (φ : ℕ → ℕ) (g : ℕ → M → ℍ[ℝ]) (L : ℝ → Form M), StrictMono φ ∧
      (∀ n, g n ∈ gaugeGroup M) ∧ L ∈ solutionPiece H k a ∧
      Tendsto (fun n => trajectoryClass e (B (φ n))) atTop (𝓝 (trajectoryClass e L)) ∧
      (∀ j w, ∀ η > 0, ∀ᶠ n in atTop, ∀ t i x, ‖e.iteratedDeriv w (formVelocity^[j]
          (fun r => gaugeTransform e (g n) (fixedComponents e H.frame (B (φ n)) r)) t i) x -
        e.iteratedDeriv w (formVelocity^[j] (fixedComponents e H.frame L) t i) x‖ ≤ η) ∧
      ∀ j w, ∃ C, ∀ n t i x, ‖e.iteratedDeriv w (formVelocity^[j + 1]
          (fun r => gaugeTransform e (g n) (fixedComponents e H.frame (B (φ n)) r)) t i) x -
        e.iteratedDeriv w (formVelocity^[j + 1] (fixedComponents e H.frame L) t i) x‖ ≤
          C * Real.exp (-(12 * (k + 1) : ℝ)⁻¹ * |t|) := by
  have := P.completeSpace_element
  obtain ⟨D, C, hDC⟩ := exists_gauge_decay_of_solutionPiece hjet k N
  choose g hg hD hC using fun n => hDC (q n) (hN n) (B n) (hB n)
  choose α hα β hβ hl hv using hB
  set δ : ℝ := (12 * (k + 1) : ℝ)⁻¹
  have hδ : 0 < δ := by positivity
  have hc : ∀ n, IsSmoothPath (fixedComponents e H.frame (B n)) := fun n =>
    isSmoothPath_fixedComponents (isSmoothFramePath_homotopy H) (hl n).2.1
  set A := fun n r => gaugeTransform e (g n) (fixedComponents e H.frame (B n) r)
  have hA : ∀ n, IsSmoothPath (A n) := fun n => (isSmoothPath_gaugeTransform (hc n) (hg n)).1
  have hA' : ∀ n t, IsConnection (A n t) := fun n t =>
    isConnection_gaugeTransform e (hg n) (isConnection_fixedComponents (hl n).1 t)
  have hflow : ∀ n t, formVelocity (A n) t = continuationField (withPath H (q n)) t (A n t) :=
    fun n t => by
      funext i x
      rw [(isSmoothPath_gaugeTransform (hc n) (hg n)).2,
        show fixedComponents e H.frame (B n) = fixedComponents e (withPath H (q n)).frame (B n)
          from rfl, formVelocity_components_of_isFlowLine _ (hl n)]
      exact (congrFun (congrFun ((isFlowField_continuationField (withPath H (q n))).covariant t _ _
        (isConnection_fixedComponents (hl n).1 t) (hg n)) i) x).symm
  have hvA : ∀ n t i x, ‖formVelocity (A n) t i x‖ ≤ (k + 1) * Real.exp (-|t| / (k + 1)) :=
    fun n t i x => by
      rw [(isSmoothPath_gaugeTransform (hc n) (hg n)).2, norm_star_mul_mul (hg n)]
      exact hv n t i x
  obtain ⟨φ, L, -, -, hφ, hL, hL', -, -, -, -, hpt, hunif⟩ :=
    exists_subseq_limit_of_decay hA hA' (I := fun _ => univ) (fun _ => ordConnected_univ)
      (fun K => .of_forall fun _ => subset_univ _) (fun _ => trivial) hδ
      (fun n j w t _ => hC n j w t) fun w => ⟨D w, fun n i x => by
        show ‖e.iteratedDeriv w (gaugeTransform e (g n) (fixedComponents e H.frame (B n) 0) i) x‖ ≤ _
        rw [fixedComponents_of_nonpos H _ le_rfl]
        exact hD n w i x⟩
  have hLdec : ∀ j w t i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] L t i) x‖ ≤
      C j w * Real.exp (-δ * |t|) := fun j w t i x =>
    le_of_tendsto' (hpt (j + 1) w t i x).norm fun n => hC (φ n) j w t i x
  have hvel : ∀ t i x, Tendsto (fun n => formVelocity (A (φ n)) t i x) atTop
      (𝓝 (formVelocity L t i x)) := fun t i x => hpt 1 [] t i x
  -- the limit solves the equation of the limit
  obtain ⟨K, hK⟩ := P.exists_norm_gradient_le
  obtain ⟨-, hbound⟩ := contDiff_coefficientPath P
  obtain ⟨C₀, -, hC₀⟩ := hbound 0
  have hpath : ∀ t, Tendsto (fun n => ‖coefficientPath P (q (φ n)) t - coefficientPath P a t‖)
      atTop (𝓝 0) := fun t => by
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
      (g := fun n => C₀ * ‖q (φ n) - a‖)
      (by simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 hq).comp hφ.tendsto_atTop).const_mul C₀)
    have h := (norm_iteratedFDeriv_zero (f := coefficientPath P (q (φ n) + (-1 : ℝ) • a))
      (x := t)).symm.trans_le (hC₀ _ t)
    rwa [coefficientPath_add_smul, neg_one_smul, neg_one_smul, ← sub_eq_add_neg,
      ← sub_eq_add_neg] at h
  have hLflow : ∀ t, formVelocity L t = continuationField (withPath H a) t (L t) := fun t => by
    funext i x
    refine tendsto_nhds_unique (hvel t i x) ?_
    have h1 := tendsto_continuationField (withPath H a) t (fun n => hA' (φ n) t) (hL' t) x
      (fun b c => hpt 0 [b] t c x) (fun ε hε => (hunif 0 [] ε hε).mono fun n hn c y => by
        rw [← dist_eq_norm]
        exact (hn t trivial c y).le) i
    have hgrad : ∀ c, Tendsto (fun n => P.gradient
        (coefficientPath P (q (φ n)) t - coefficientPath P a t) (A (φ n) t) c x) atTop (𝓝 0) :=
      fun c => squeeze_zero_norm (fun n => hK _ _ (hA' (φ n) t) c x) (by
        show Tendsto (fun n => K * ‖coefficientPath P (q (φ n)) t - coefficientPath P a t‖)
          atTop (𝓝 0)
        simpa using (hpath t).const_mul K)
    have h2 : Tendsto (fun n => matForm (symmMatrix e H.frame t)
        (matForm (cofactorField e (H.frame t)) (P.gradient
          (coefficientPath P (q (φ n)) t - coefficientPath P a t) (A (φ n) t))) i x)
        atTop (𝓝 0) := by
      have h3 := tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun b _ =>
        (tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun c _ =>
          (hgrad c).const_smul (cofactorField e (H.frame t) x b c)).const_smul
            (symmMatrix e H.frame t x i b)
      simpa only [matForm, smul_zero, Finset.sum_const_zero] using h3
    refine ((h2.add h1).congr fun n => ?_).trans (by rw [zero_add])
    rw [hflow, continuationField_withPath _ _ (hA' (φ n) t),
      continuationField_withPath _ _ (hA' (φ n) t)]
    simp only [Pi.add_apply, matForm, gradient_sub_apply P _ _ (hA' (φ n) t), smul_sub,
      Finset.sum_sub_distrib]
    abel
  obtain ⟨γ, hγ, γ', hγ', hLl⟩ :=
    exists_isFlowLine_of_components_decay (withPath H a) hL hL' hLflow hδ hLdec
  set L₁ := fun t => matForm (pathMatrix e H.frame t) (L t)
  have hcomp : fixedComponents e H.frame L₁ = L := funext fun t =>
    matForm_transition_symm e (H.frame t) (L t)
  have hL0 : L₁ 0 = L 0 := by
    rw [← fixedComponents_of_nonpos H L₁ le_rfl, hcomp]
  refine ⟨φ, fun n => g (φ n), L₁, hφ, fun n => hg _,
    ⟨γ, hγ, γ', hγ', hLl, fun t i x => ?_⟩, ?_, ?_, ?_⟩
  · rw [hcomp]
    exact le_of_tendsto' (hvel t i x).norm fun n => hvA (φ n) t i x
  · rw [trajectoryClass_eq (hLl.1 0), Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hunif 0 [] (ε / 2) (half_pos hε)] with n hn
    rw [trajectoryClass_eq ((hl (φ n)).1 0),
      ← GaugeSpace.point_gaugeTransform ((hl (φ n)).1 0) (hg (φ n))]
    refine (GaugeSpace.dist_point_le _ _ (half_pos hε).le fun i x => ?_).trans_lt (half_lt_self hε)
    rw [hL0, ← fixedComponents_of_nonpos H (B (φ n)) le_rfl, ← dist_eq_norm]
    exact (hn 0 trivial i x).le
  · intro j w η hη
    filter_upwards [hunif j w η hη] with n hn t i x
    rw [hcomp, ← dist_eq_norm]
    exact (hn t trivial i x).le
  · exact fun j w => ⟨2 * C j w, fun n t i x => by
      rw [hcomp]
      exact (norm_sub_le _ _).trans
        ((add_le_add (hC (φ n) j w t i x) (hLdec j w t i x)).trans_eq (by ring))⟩

/-- **The pieces are compact on classes.** -/
theorem exists_subseq_solutionClass (hjet : HasUniformSolutionJetBounds H) (k : ℕ)
    {q : ℕ → lp (fun _ : ℕ => P.Element) 1} {a : lp (fun _ : ℕ => P.Element) 1}
    (hq : Tendsto q atTop (𝓝 a)) {B : ℕ → ℝ → Form M}
    (hB : ∀ n, B n ∈ solutionPiece H k (q n)) :
    ∃ (φ : ℕ → ℕ) (B₀ : ℝ → Form M), StrictMono φ ∧ B₀ ∈ solutionPiece H k a ∧
      Tendsto (fun n => trajectoryClass e (B (φ n))) atTop (𝓝 (trajectoryClass e B₀)) := by
  obtain ⟨N, hN⟩ := hq.norm.bddAbove_range
  obtain ⟨φ, -, L, hφ, -, hL, hcls, -⟩ :=
    exists_subseq_of_solutionPieces hjet (fun n => hN (mem_range_self n)) hq hB
  exact ⟨φ, L, hφ, hL, hcls⟩

/-- **Near classes give near paths.**  A solution of the piece for a near sequence whose class is
near that of `u` is, in a gauge constant in time, near `u` in the components of the first frame
with all derivatives up to any order, those of the velocity with an exponential weight. -/
theorem exists_nhds_solutionClass_close (hjet : HasUniformSolutionJetBounds H) (k : ℕ)
    {a : lp (fun _ : ℕ => P.Element) 1} {u : ℝ → Form M} (hu : u ∈ solutionPiece H k a) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (m : ℕ) (ε : ℝ), 0 < ε → ∃ N ∈ 𝓝 (trajectoryClass e u),
      ∀ᶠ q in 𝓝 a, ∀ v ∈ solutionPiece H k q, trajectoryClass e v ∈ N →
        ∃ g ∈ gaugeGroup M, ∀ t i x, ∀ w : List (Fin 3), w.length ≤ m →
          (∀ j ≤ m, Real.exp (ρ * |t|) * ‖e.iteratedDeriv w (formVelocity^[j + 1]
              (fun r => gaugeTransform e g (fixedComponents e H.frame v r)) t i) x -
            e.iteratedDeriv w (formVelocity^[j + 1] (fixedComponents e H.frame u) t i) x‖ ≤ ε) ∧
          ‖e.iteratedDeriv w (gaugeTransform e g (fixedComponents e H.frame v t) i) x -
            e.iteratedDeriv w (fixedComponents e H.frame u t i) x‖ ≤ ε := by
  have := P.completeSpace_element
  set δ : ℝ := (12 * (k + 1) : ℝ)⁻¹
  refine ⟨δ / 2, by positivity, fun m ε hε => by_contra fun hcon => ?_⟩
  have hex : ∀ n : ℕ, ∃ q : lp (fun _ : ℕ => P.Element) 1, dist q a < 1 / (n + 1) ∧
      ∃ v ∈ solutionPiece H k q, dist (trajectoryClass e v) (trajectoryClass e u) < 1 / (n + 1) ∧
      ∀ g ∈ gaugeGroup M, ¬∀ t i x, ∀ w : List (Fin 3), w.length ≤ m →
          (∀ j ≤ m, Real.exp (δ / 2 * |t|) * ‖e.iteratedDeriv w (formVelocity^[j + 1]
              (fun r => gaugeTransform e g (fixedComponents e H.frame v r)) t i) x -
            e.iteratedDeriv w (formVelocity^[j + 1] (fixedComponents e H.frame u) t i) x‖ ≤ ε) ∧
          ‖e.iteratedDeriv w (gaugeTransform e g (fixedComponents e H.frame v t) i) x -
            e.iteratedDeriv w (fixedComponents e H.frame u t i) x‖ ≤ ε := fun n =>
    by_contra fun h' => hcon ⟨Metric.ball (trajectoryClass e u) (1 / (n + 1)),
      Metric.ball_mem_nhds _ (by positivity), by
      filter_upwards [Metric.ball_mem_nhds a (show (0 : ℝ) < 1 / (n + 1) by positivity)]
        with q hq v hv hvN
      exact by_contra fun h'' => h' ⟨q, hq, v, hv, hvN, fun g hg hg' => h'' ⟨g, hg, hg'⟩⟩⟩
  choose q hq v hv hvN hbad using hex
  have hq' : Tendsto q atTop (𝓝 a) := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun n => dist_nonneg) (fun n => (hq n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨N, hN⟩ := hq'.norm.bddAbove_range
  obtain ⟨φ, g, L, hφ, hg, hL, hcls, hunif, hdec⟩ :=
    exists_subseq_of_solutionPieces hjet (fun n => hN (mem_range_self n)) hq' hv
  have heq : trajectoryClass e L = trajectoryClass e u := tendsto_nhds_unique hcls
    ((tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun n => dist_nonneg) (fun n => (hvN n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)).comp hφ.tendsto_atTop)
  choose αn hαn βn hβn hvl hvv using hv
  obtain ⟨αL, hαL, βL, hβL, hLl, -⟩ := hL
  obtain ⟨αu, -, βu, -, hul, -⟩ := hu
  rw [trajectoryClass_eq (hLl.1 0), trajectoryClass_eq (hul.1 0)] at heq
  obtain ⟨h, hh, hh0⟩ := exists_gauge_of_point_eq (hLl.1 0) (hul.1 0) heq
  have hF := isSmoothFramePath_homotopy H
  have hg₁ := homotopy_isFlowLine_gaugeTransform (withPath H a) hh hαL.1 hβL.1 hLl
  have hu' : (fun r => gaugeTransform ((withPath H a).frame r) h (L r)) = u :=
    eq_of_homotopy_flow_of_eq (withPath H a) hg₁.2.1 hg₁.1
      (fun t => funext fun i => funext fun x => hg₁.2.2.1 t i x) hul.2.1 hul.1
      (fun t => funext fun i => funext fun x => hul.2.2.1 t i x) (c := 0)
      (by rw [(withPath H a).frame_left 0 le_rfl]; exact hh0)
  have hcu : fixedComponents e H.frame u =
      fun r => gaugeTransform e h (fixedComponents e H.frame L r) := by
    rw [← hu']
    exact fixedComponents_gaugeTransform (withPath H a) L h
  choose C hC using hdec
  obtain ⟨n, hn⟩ := (exists_weighted_close_gaugeTransform (C := C) (δ := δ) hh
    (fun n => (isSmoothPath_gaugeTransform
      (isSmoothPath_fixedComponents hF (hvl (φ n)).2.1) (hg n)).1)
    (fun n t => isConnection_gaugeTransform e (hg n) (isConnection_fixedComponents (hvl (φ n)).1 t))
    (isSmoothPath_fixedComponents hF hLl.2.1) (isConnection_fixedComponents hLl.1)
    hunif (fun j w n => hC j w n) m hε).exists
  refine hbad (φ n) _ (mul_mem_gaugeGroup (hg n) hh) fun t i x w hw => ?_
  simp only [gaugeTransform_mul e (hg n) hh, hcu]
  exact hn t i x w hw

/-- **Regular data from models**: with jet bounds along solutions, data of arbitrarily small
sequences are regular if the solutions of the pieces of small sequences have regularity models. -/
theorem exists_isRegular_of_models (hjet : HasUniformSolutionJetBounds H) {δ : ℝ} (hδ : 0 < δ)
    (dirs : Set (lp (fun _ : ℕ => P.Element) 1))
    (hmodel : ∀ k a, ‖a‖ < δ → ∀ B ∈ solutionPiece H k a, HasRegularityModel (solutionPiece H k)
      (fun a A => IsRegularSolution (withPath H a) A) (trajectoryClass e) dirs a B) :
    ∃ a, ‖a‖ < δ ∧ (withPath H a).IsRegular := by
  refine exists_isRegular_of_pieces H hδ (trajectoryClass e) (solutionPiece H) dirs
    (fun a _ α hα β hβ A hA => ?_)
    (fun k q _ a _ hlim B hB => exists_subseq_solutionClass hjet k hlim hB) hmodel
  obtain ⟨k, hk⟩ := exists_mem_solutionPiece hα hβ hA
  exact .inr ⟨k, A, hk, id⟩

end FarTopology.InstantonClosed

end
