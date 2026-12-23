/-
Limits of solutions of value at most zero along converging paths of frames.
-/
import Canon.InstantonFloer.Closed.Proofs.Compact.CriticalClassFinite
import Canon.InstantonFloer.Closed.Proofs.Grading.Inputs
import Canon.InstantonFloer.Closed.Proofs.Trajectory.Continuations
import Canon.InstantonFloer.Closed.Proofs.Trajectory.JetBound
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionLimit
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.FiniteSolutions
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GoodPath
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.OrbitSign
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PathComponents
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.RigidCount
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.ContinuationDescent
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.HomotopyNoBreaking
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.PiecewiseLimit
import Canon.Lemmas.InstantonFloer.Closed.GradientCovariance

/-!
# Limits along converging paths of frames

In a family of paths of frames which are the fixed frame outside an interval let the data at one
parameter be good.  Let solutions between two classes at parameters tending to it have value at
most zero.  A bubble costs eight, a moving trajectory at the ends one and the limit is not
negative, so nothing is lost: the solutions decay uniformly along a subsequence and converge
uniformly on the line to a solution of value zero, which is rigid.

## Main results

* `FarTopology.InstantonClosed.isEndedSolution_of_pathSolution`: the autonomous ends.
* `FarTopology.InstantonClosed.hasBubbleLimits_of_rise`: bubbled limits in the ends.
* `FarTopology.InstantonClosed.exists_rise_le_of_descent`: a descent field rises boundedly.
* `FarTopology.InstantonClosed.exists_subseq_isPathSolution_of_frameDecay`: the limit of uniformly
  decaying solutions.
* `FarTopology.InstantonClosed.exists_rigidSolution_of_frameDecay`: it is rigid.
* `FarTopology.InstantonClosed.exists_decay_of_frameLimits`: solutions of value at most zero decay.
* `FarTopology.InstantonClosed.exists_rigidSolution_of_frameLimits`: solutions of value at most
  zero come frequently near a rigid one.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {R : ℝ} {η : ℝ → P.Element}

/-- **A solution along frames and gradients at rest outside an interval** solves the equation of
the perturbation there. -/
theorem isEndedSolution_of_pathSolution {F : ℝ → OrientedFrame o} {G : ℝ → Form M → Form M}
    (hFe : ∀ t, R ≤ |t| → F t = e) (hGe : ∀ t, R < |t| → G t = P.gradient π) {α β : Form M}
    {A : ℝ → Form M} (hA : IsPathSolution e F G α β A) :
    IsEndedSolution P π P π R α β A where
  conn := hA.1
  smooth := hA.2.1
  flow_left t ht := funext fun a => funext fun x => (hA.2.2.1 t a x).trans
    (congrFun (congrFun (pathField_of_lt_abs hFe hGe (lt_abs.2 (Or.inr (by linarith))) _) a) x)
  flow_right t ht := funext fun a => funext fun x => (hA.2.2.1 t a x).trans
    (congrFun (congrFun (pathField_of_lt_abs hFe hGe (lt_abs.2 (Or.inl ht)) _) a) x)
  left := hA.2.2.2.1
  right := hA.2.2.2.2

variable [CompactSpace M] [T2Space M]

/-- The functional passes to uniform limits of critical points. -/
theorem tendsto_perturbedChernSimons_of_critical {β : ℕ → Form M} {γ : Form M}
    (hβ : ∀ n, β n ∈ criticalSet P π) (hγ : γ ∈ criticalSet P π)
    (h : ∀ i, TendstoUniformly (fun n => β n i) (γ i) atTop) :
    Tendsto (fun n => perturbedChernSimons P π (β n)) atTop
      (𝓝 (perturbedChernSimons P π γ)) := by
  obtain ⟨K, hK, hle⟩ := exists_abs_perturbedChernSimons_sub_le_of_vectorField P π
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set r := min 1 (ε / (2 * K + 1)) with hr
  have hr0 : 0 < r := lt_min one_pos (by positivity)
  filter_upwards [eventually_all.2 fun i => Metric.tendstoUniformly_iff.1 (h i) r hr0] with n hn
  have hd : |perturbedChernSimons P π (β n) - perturbedChernSimons P π γ| ≤
      K * (1 + 0 + r ^ 2) * r :=
    hle γ (β n) 0 r hγ.1 (hβ n).1 le_rfl hr0.le (fun a x => by simp [hγ.2])
      (fun a x => by simp [(hβ n).2]) fun a x => by
        rw [← dist_eq_norm, dist_comm]; exact (hn a x).le
  rw [Real.dist_eq]
  refine hd.trans_lt ?_
  have h1 : r ^ 2 ≤ 1 := pow_le_one₀ hr0.le (min_le_left _ _)
  calc K * (1 + 0 + r ^ 2) * r ≤ 2 * K * (ε / (2 * K + 1)) := by
        refine mul_le_mul ?_ (min_le_right _ _) hr0.le (by positivity)
        nlinarith
    _ < ε := by
        rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
        linarith

omit [CompactSpace M] [T2Space M] in
/-- **A descent field rises boundedly across the interval**: the functional of the perturbation
does, along the solutions of the paths of frames of the family. -/
theorem exists_rise_le_of_descent {ι : Type*} {Φ : ι → ℝ → OrientedFrame o}
    (hΦ : ∀ i, IsSmoothFramePath e (Φ i)) (hΦe : ∀ i t, R ≤ |t| → Φ i t = e) (hR : 0 ≤ R)
    {G : ι → ℝ → Form M → Form M}
    (hdesc : IsDescentFamily P P.zero fun i => componentsField e (Φ i) (G i)) :
    ∃ C : ℝ, ∀ i (α β : Form M) (A : ℝ → Form M), IsPathSolution e (Φ i) (G i) α β A →
      perturbedChernSimons P π (A (R + 1)) ≤ perturbedChernSimons P π (A (-(R + 1))) + C := by
  obtain ⟨κ, hκ, C, hC, he⟩ := hdesc.energy
  obtain ⟨E, hE⟩ := P.exists_abs_eval_le
  refine ⟨C * (2 * (R + 1)) + 2 * (1 / (2 * Real.pi ^ 2) * (E * P.norm π)),
    fun i α β A hA => ?_⟩
  have hend : ∀ t, R ≤ |t| → fixedComponents e (Φ i) A t = A t := fun t ht => by
    rw [fixedComponents, symmMatrix, hΦe i t ht, transition_self_eq_one]
    exact matForm_one _
  have h := (he i (fixedComponents e (Φ i) A) (isSmoothPath_fixedComponents (hΦ i) hA.2.1)
    (isConnection_fixedComponents hA.1) (-(R + 1)) (R + 1) (by linarith) fun t _ =>
      (formVelocity_eq_componentsField_iff (hΦ i) hA.2.1 hA.1 t).2
        (funext fun a => funext fun x => hA.2.2.1 t a x)).1
  rw [hend _ (by rw [abs_neg, abs_of_nonneg (by linarith)]; linarith),
    hend _ (by rw [abs_of_nonneg (by linarith)]; linarith),
    perturbedChernSimons_zero_element, perturbedChernSimons_zero_element] at h
  have h0 : 0 ≤ κ * ∫ t in Icc (-(R + 1)) (R + 1),
      l2Inner e (formVelocity (fixedComponents e (Φ i) A) t)
        (formVelocity (fixedComponents e (Φ i) A) t) :=
    mul_nonneg hκ.le (setIntegral_nonneg measurableSet_Icc fun t _ => l2Inner_self_nonneg _)
  have hc : 0 ≤ 1 / (2 * Real.pi ^ 2) := by positivity
  have h1 := mul_le_mul_of_nonneg_left (abs_le.1 (hE π _ (hA.1 (R + 1)))).1 hc
  have h2 := mul_le_mul_of_nonneg_left (abs_le.1 (hE π _ (hA.1 (-(R + 1))))).2 hc
  simp only [perturbedChernSimons]
  linarith

/-- **Bubbled limits in the two ends** of paths with autonomous ends and bounded drop, whose
functional rises boundedly in between. -/
theorem hasBubbleLimits_of_rise [ConnectedSpace M]
    (hgap : ∀ γ ∈ criticalSet P π, ∃ C₀ > 0, ∀ u, IsSmoothPair u → u.1 = 0 →
      ∫ x, pairInner u u x ∂Manifold.frameVolume e.toFun ≤ C₀ *
        ∫ x, pairInner (hessian P π γ u) (hessian P π γ u) x ∂Manifold.frameVolume e.toFun)
    {A : ℕ → ℝ → Form M} {α β : ℕ → Form M}
    (hA : ∀ n, IsEndedSolution P π P π R (α n) (β n) (A n)) (hα : ∀ n, IsConnection (α n))
    (hβ : ∀ n, IsConnection (β n)) {E C : ℝ}
    (hE : ∀ n, perturbedChernSimons P π (α n) - perturbedChernSimons P π (β n) ≤ E)
    (hrise : ∀ n, perturbedChernSimons P π (A n (R + 1)) ≤
      perturbedChernSimons P π (A n (-(R + 1))) + C) :
    HasBubbleLimits P π A (fun n => (hA n).conn) (fun _ => Iic (-R)) ∧
      HasBubbleLimits P π A (fun n => (hA n).conn) fun _ => Ici R := by
  have hl : ∀ n p q, p ≤ q → q < -R →
      perturbedChernSimons P π (A n q) ≤ perturbedChernSimons P π (A n p) := fun n p q hpq hq =>
    sub_nonneg.1 (drop_mem_Icc (hA n).smooth (hA n).conn hpq
      (fun t ht => (hA n).flow_left t (ht.2.trans_lt hq)) le_rfl).1
  have hr : ∀ n p q, p ≤ q → R < p →
      perturbedChernSimons P π (A n q) ≤ perturbedChernSimons P π (A n p) := fun n p q hpq hp =>
    sub_nonneg.1 (drop_mem_Icc (hA n).smooth (hA n).conn hpq
      (fun t ht => (hA n).flow_right t (hp.trans_le ht.1)) le_rfl).1
  have hα' : ∀ n t, t < -R → perturbedChernSimons P π (A n t) ≤ perturbedChernSimons P π (α n) :=
    fun n t ht => ge_of_tendsto (tendsto_perturbedChernSimons (P := P) (π := π) (Iic_mem_atBot 0)
      tendsto_abs_atBot_atTop (hα n) (hA n).conn (hA n).left)
      ((eventually_le_atBot t).mono fun p hp => hl n p t hp ht)
  have hβ' : ∀ n t, R < t → perturbedChernSimons P π (β n) ≤ perturbedChernSimons P π (A n t) :=
    fun n t ht => le_of_tendsto (tendsto_perturbedChernSimons (P := P) (π := π) (Ici_mem_atTop 0)
      tendsto_abs_atTop_atTop (hβ n) (hA n).conn (hA n).right)
      ((eventually_ge_atTop t).mono fun q hq => hr n t q hq ht)
  refine ⟨fun φ τ hφ hτ => ?_, fun φ τ hφ hτ => ?_⟩
  · refine hasBubbleLimits_segments (hasJetBounds P π) (hasContinuations P π) hgap
      (A := fun k => A (φ k)) (fun k => (hA _).smooth) (fun k => (hA _).conn)
      (a := fun k => min (τ k - k) (-(R + 1))) (b := fun _ => -(R + 1))
      (fun k t ht => (hA _).flow_left t (by linarith [ht.2])) (E := E + C) (fun k => ?_)
      id τ strictMono_id fun r => ?_
    · linarith [hα' (φ k) (min (τ k - k) (-(R + 1)))
          (lt_of_le_of_lt (min_le_right _ _) (by linarith)),
        hβ' (φ k) (R + 1) (by linarith), hE (φ k), hrise (φ k)]
    · filter_upwards [hτ (max r 0 + 1),
        (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop r] with k hk hk' t ht
      have h := hk (right_mem_Icc.2 (by linarith [le_max_right r 0]))
      simp only [mem_Iic] at h
      exact ⟨(min_le_left _ _).trans (by simp only [id_eq]; linarith [ht.1]),
        by linarith [ht.2, le_max_left r 0]⟩
  · refine hasBubbleLimits_segments (hasJetBounds P π) (hasContinuations P π) hgap
      (A := fun k => A (φ k)) (fun k => (hA _).smooth) (fun k => (hA _).conn)
      (a := fun _ => R + 1) (b := fun k => max (τ k + k) (R + 1))
      (fun k t ht => (hA _).flow_right t (by linarith [ht.1])) (E := E + C) (fun k => ?_)
      id τ strictMono_id fun r => ?_
    · linarith [hβ' (φ k) (max (τ k + k) (R + 1))
          (lt_of_lt_of_le (by linarith) (le_max_right _ _)),
        hα' (φ k) (-(R + 1)) (by linarith), hE (φ k), hrise (φ k)]
    · filter_upwards [hτ (max r 0 + 1),
        (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop r] with k hk hk' t ht
      have h := hk (left_mem_Icc.2 (by linarith [le_max_right r 0]))
      simp only [mem_Ici] at h
      exact ⟨by linarith [ht.1, le_max_left r 0],
        le_trans (by simp only [id_eq]; linarith [ht.2]) (le_max_left _ _)⟩

variable [ConnectedSpace M] {F : ℝ → ℝ → OrientedFrame o}
  (hF : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
    fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 a b)
  {s : ℕ → ℝ} {s₀ : ℝ} (hs : Tendsto s atTop (𝓝 s₀))

include hF hs

/-- **Uniformly decaying solutions at converging parameters subconverge**, uniformly on the line
with all derivatives, to a solution at the limit parameter, and their ends to its end. -/
theorem exists_subseq_isPathSolution_of_frameDecay {α : Form M} (hα : IsConnection α)
    {β : ℕ → Form M} {A : ℕ → ℝ → Form M}
    (hA : ∀ n, IsPathSolution e (F (s n)) (fun t => P.gradient (η t)) α (β n) (A n))
    {δ : ℝ} (hδ : 0 < δ) {C : ℕ → List (Fin 3) → ℝ}
    (hdec : ∀ n j w t i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] (A n) t i) x‖ ≤
      C j w * Real.exp (-δ * |t|)) :
    ∃ (φ : ℕ → ℕ) (L : ℝ → Form M) (γ : Form M), StrictMono φ ∧ IsConnection γ ∧
      IsPathSolution e (F s₀) (fun t => P.gradient (η t)) α γ L ∧
      (∀ i, TendstoUniformly (fun n => β (φ n) i) (γ i) atTop) ∧
      ∀ j w i, TendstoUniformly
        (fun n (p : ℝ × M) => e.iteratedDeriv w (formVelocity^[j] (A (φ n)) p.1 i) p.2)
        (fun p => e.iteratedDeriv w (formVelocity^[j] L p.1 i) p.2) atTop := by
  obtain ⟨φ, L, γ, hφ, hγ, hL, hLs, hL0, hL1, hend, hu⟩ := exists_subseq_limit_from_start hα
    (fun n => (hA n).1) (fun n => (hA n).2.1) (fun n => (hA n).2.2.2.1) (fun n => (hA n).2.2.2.2)
    hδ hdec
  refine ⟨φ, L, γ, hφ, hγ, ⟨hL, hLs, fun t a x => ?_, hL0, hL1⟩, hend, hu⟩
  have hr := hs.comp hφ.tendsto_atTop
  have h0 : ∀ b, TendstoUniformly (fun n => A (φ n) t b) (L t b) atTop := fun b =>
    Metric.tendstoUniformly_iff.2 fun ε hε =>
      (Metric.tendstoUniformly_iff.1 (hu 0 [] b) ε hε).mono fun n hn y => hn (t, y)
  refine tendsto_nhds_unique ((hu 1 [] a).tendsto_at (t, x)) (Tendsto.congr
    (fun n => ((hA (φ n)).2.2.1 t a x).symm) ?_)
  refine tendsto_pathField (G := fun _ r => P.gradient (η r)) hF hr t x
    (fun b => (h0 b).tendsto_at x) (fun k b => (hu 0 [k] b).tendsto_at (t, x))
    (fun b => ?_) a
  exact tendsto_gradient P (η t) (fun n => isConnection_matForm _ _ ((hA (φ n)).1 t))
    (isConnection_matForm _ _ (hL t)) (fun i => tendstoUniformly_matForm_parameter hr
      (T := fun r => (F r t).transition e)
      (fun a b => ((isSmoothFramePath_parameter hF t).smooth_symm a b).continuous)
      (fun i => (hL t i).1.continuous) h0 i) b x

variable {d : OrientationData P π} {a b : IrreducibleCriticalClass P π} {f : Form M → ℝ}
  (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
  (hgood : IsGoodPath P π f (F s₀) fun t => P.gradient (η t))
  {g : ℕ → M → ℍ[ℝ]} (hg : ∀ n, g n ∈ gaugeGroup M) {A : ℕ → ℝ → Form M}
  (hA : ∀ n, IsPathSolution e (F (s n)) (fun t => P.gradient (η t)) (d.rep a)
    (gaugeTransform e (g n) (d.rep b)) (A n))
  (hval : ∀ n, pathValue P π f (d.rep a) (gaugeTransform e (g n) (d.rep b)) ≤ 0)

include hinv hgood hg hA hval

/-- **The limit of decaying solutions of value at most zero at good data is rigid.** -/
theorem exists_rigidSolution_of_frameDecay {δ : ℝ} (hδ : 0 < δ) {C : ℕ → List (Fin 3) → ℝ}
    (hdec : ∀ n j w t i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] (A n) t i) x‖ ≤
      C j w * Real.exp (-δ * |t|)) :
    ∃ u₀ ∈ rigidSolutions (F s₀) (fun t => P.gradient (η t)) d a b, ∀ ε > 0,
      ∃ᶠ n in atTop, ∀ t i x, ‖A n t i x - u₀ t i x‖ ≤ ε := by
  have ha := rep_mem_criticalSet d a
  have hb := rep_mem_criticalSet d b
  obtain ⟨φ, L, γ, hφ, hγ, hL, hend, hu⟩ :=
    exists_subseq_isPathSolution_of_frameDecay hF hs ha.1 hA hδ hdec
  obtain ⟨k, hk, rfl⟩ := exists_gauge_eq_of_tendstoUniformly hb.1 (fun n => hg _) hγ hend
  have hβ : ∀ n, gaugeTransform e (g n) (d.rep b) ∈ criticalSet P π := fun n =>
    gaugeTransform_mem_criticalSet P π (hg n) hb
  have hk' := gaugeTransform_mem_criticalSet P π hk hb
  have hlim := tendsto_perturbedChernSimons_of_critical (fun n => hβ (φ n)) hk' hend
  have hle : pathValue P π f (d.rep a) (gaugeTransform e k (d.rep b)) ≤ 0 := by
    have hlim' : Tendsto (fun n => pathValue P π f (d.rep a) (gaugeTransform e (g (φ n)) (d.rep b)))
        atTop (𝓝 (pathValue P π f (d.rep a) (gaugeTransform e k (d.rep b)))) := by
      simp only [pathValue, hinv _ (hg _) _ hb.1, hinv _ hk _ hb.1]
      exact ((hlim.const_sub _).const_mul 8).const_add _
    exact le_of_tendsto hlim' (.of_forall fun n => hval (φ n))
  have h0 := le_antisymm hle (hgood.nonneg _ ha _ hk' L hL)
  refine ⟨L, ⟨k, hk, hL, hgood.rigid _ ha (isIrreducible_rep d a) _ hk'
    (isIrreducible_gaugeTransform (isIrreducible_rep d b) hk) L hL h0⟩, fun ε hε => ?_⟩
  refine hφ.tendsto_atTop.frequently (Eventually.frequently ?_)
  filter_upwards [eventually_all.2 fun i =>
    Metric.tendstoUniformly_iff.1 (hu 0 [] i) ε hε] with n hn t i x
  rw [← dist_eq_norm, dist_comm]
  exact (hn i (t, x)).le

/-- **Solutions of value at most zero decay uniformly** at converging parameters with good data at
the limit, from bounds of all derivatives by the velocity, descent and limits off bubbles in
between. -/
theorem exists_decay_of_frameLimits (hπ : IsAdmissible P π) (hR : 0 ≤ R)
    (hFe : ∀ r t, R ≤ |t| → F r t = e) (hη : ∀ t, R < |t| → η t = π)
    (hone : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w, IsFlowLine P π p q w →
      perturbedChernSimons P π q < perturbedChernSimons P π p →
        1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))
    (hjet : HasUniformJetBounds e
      fun n => componentsField e (F (s n)) fun t => P.gradient (η t))
    (hdesc : IsDescentFamily P P.zero
      fun n => componentsField e (F (s n)) fun t => P.gradient (η t))
    (hmid : ∀ (r : ℕ → ℝ) (α β : ℕ → Form M) (B : ℕ → ℝ → Form M) (E : ℝ)
      (hB : ∀ n, IsPathSolution e (F (r n)) (fun t => P.gradient (η t)) (α n) (β n) (B n)),
      Tendsto r atTop (𝓝 s₀) → (∀ n, IsConnection (α n)) → (∀ n, IsConnection (β n)) →
      (∀ n, perturbedChernSimons P π (α n) - perturbedChernSimons P π (β n) ≤ E) →
      ∃ (χ : ℕ → ℕ) (p q : Form M) (w : ℝ → Form M)
        (hw : IsPathSolution e (F s₀) (fun t => P.gradient (η t)) p q w) (R' L : ℝ),
        StrictMono χ ∧ 0 ≤ L ∧ p ∈ criticalSet P π ∧ q ∈ criticalSet P π ∧
        IsOuterLimit P π P π (fun n => B (χ n)) (fun n => (hB (χ n)).1) w hw.1 R' L ∧
        (L < 1 → ∀ T : ℝ, ∃ V, ∀ᶠ n in atTop, ∀ t ∈ Icc (-T) T, ∀ i x,
          ‖formVelocity (fixedComponents e (F (r (χ n))) (B (χ n))) t i x‖ ≤ V)) :
    ∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ, ∀ᶠ n in atTop, ∀ j w t i x,
      ‖e.iteratedDeriv w (formVelocity^[j + 1] (A n) t i) x‖ ≤ C j w * Real.exp (-δ * |t|) := by
  have := finite_criticalClass P π hπ
  have hgap := exists_gap_of_isGeneric P π hπ.2
  have ha := rep_mem_criticalSet d a
  have hb := rep_mem_criticalSet d b
  set β := fun n => gaugeTransform e (g n) (d.rep b) with hβdef
  have hβ : ∀ n, IsConnection (β n) := fun n => isConnection_gaugeTransform e (hg n) hb.1
  have hN : ∀ n, f (d.rep a) - f (d.rep b) + 8 * (perturbedChernSimons P π (d.rep a) -
      perturbedChernSimons P π (β n)) ≤ 0 := fun n => by
    simpa only [pathValue, hinv _ (hg n) _ hb.1] using hval n
  set E := (f (d.rep b) - f (d.rep a)) / 8 with hE
  have hdrop : ∀ n, perturbedChernSimons P π (d.rep a) - perturbedChernSimons P π (β n) ≤ E :=
    fun n => by rw [hE]; linarith [hN n]
  have hend := fun n => isEndedSolution_of_pathSolution (hFe (s n))
    (fun t ht => by rw [hη t ht]) (hA n)
  have hFp : ∀ n, IsSmoothFramePath e (F (s n)) := fun n => isSmoothFramePath_of_smooth
    fun a b => isSmoothFamily_member (F := fun r t x => e.transition (F r t) x a b) (hF a b) (s n)
  obtain ⟨C', hC'⟩ := exists_rise_le_of_descent hFp (fun n => hFe (s n)) hR hdesc (π := π)
  obtain ⟨hbefore, hafter⟩ := hasBubbleLimits_of_rise hgap hend (fun _ => ha.1) hβ hdrop
    fun n => hC' n _ _ _ (hA n)
  have hαa : ∀ n : ℕ, GaugeSpace.point (e := e) (d.rep a) ha.1 = GaugeSpace.point (d.rep a) ha.1 :=
    fun _ => rfl
  have hβb : ∀ n, GaugeSpace.point (e := e) (β n) (hβ n) = GaugeSpace.point (d.rep b) hb.1 :=
    fun n => GaugeSpace.point_gaugeTransform hb.1 (hg n)
  have hpos := fun p hp q hq w h hlt => zero_le_one.trans (hone p hp q hq w h hlt)
  -- limits lose nothing
  have hlimit : ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ (χ : ℕ → ℕ) (p q : Form M) (w : ℝ → Form M)
        (hw : IsEndedSolution P π P π R p q w) (R' L : ℝ), StrictMono χ ∧ 0 ≤ L ∧
        p ∈ criticalSet P π ∧ q ∈ criticalSet P π ∧
        0 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q) ∧
        IsOuterLimit P π P π (fun k => A (φ (χ k))) (fun _ => (hend _).conn) w hw.conn R' L ∧
        ∀ T : ℝ, ∃ V, ∀ᶠ n in atTop, ∀ t ∈ Icc (-T) T, ∀ i x,
          ‖formVelocity (fixedComponents e (F (s (φ (χ n)))) (A (φ (χ n)))) t i x‖ ≤ V := by
    intro φ hφ
    obtain ⟨χ, p, q, w, hw, R', L, hχ, hL, hp, hq, hl, hbd⟩ :=
      hmid (fun n => s (φ n)) _ (fun n => β (φ n)) (fun n => A (φ n)) E (fun n => hA _)
        (hs.comp hφ.tendsto_atTop) (fun _ => ha.1) (fun n => hβ _) fun n => hdrop _
    have hw' := isEndedSolution_of_pathSolution (hFe s₀) (fun t ht => by rw [hη t ht]) hw
    have hpq : 0 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q) :=
      hgood.nonneg p hp q hq w hw
    refine ⟨χ, p, q, w, hw', R', L, hχ, hL, hp, hq, hpq, hl, hbd ?_⟩
    obtain ⟨θ, c, u, e', x, y, hθ, hin, h1, h2, h3, h4, hx, hy, -, hsum⟩ :=
      exists_continuation_segments (fun k => hend (φ (χ k))) (fun _ => ha.1) (fun k => hβ _)
        ha.1 hb.1 (fun k => hαa k) (fun k => hβb _) hp.1 hq.1 hw' hl (E := E)
        (fun k => hdrop _) tendsto_natCast_atTop_atTop (↑·)
    have hψ := hφ.comp (hχ.comp hθ)
    have hx0 := nonneg_of_isSettled hinv hpos
      (isSegmentSeq_of_solution (fun k => (hend _).smooth) (fun k => (hend _).conn)
        (fun k => (hin k).1) fun k t ht =>
          (hend _).flow_left t (by linarith [ht.2, (hin k).2.1]))
      (hbefore.comp hψ fun k t ht => show t ≤ -R by linarith [ht.2, (hin k).2.1]) ha hp h1 h2 hx
    have hy0 := nonneg_of_isSettled hinv hpos
      (isSegmentSeq_of_solution (fun k => (hend _).smooth) (fun k => (hend _).conn)
        (fun k => (hin k).2.2) fun k t ht =>
          (hend _).flow_right t (by linarith [ht.1, (hin k).2.1]))
      (hafter.comp hψ fun k t ht => show R ≤ t by linarith [ht.1, (hin k).2.1]) hq hb h3 h4 hy
    linarith
  -- nothing escapes
  have hsmall : ∀ ε > 0, ∃ T : ℝ, ∀ᶠ n in atTop,
      (∀ t ≤ -T, ∀ i x, ‖vectorField P π (A n t) i x‖ ≤ ε) ∧
        ∀ t ≥ T, ∀ i x, ‖vectorField P π (A n t) i x‖ ≤ ε := fun ε hε => by
    refine exists_radius_velocity_le hinv hinv hone hone hend hbefore hafter (fun _ => ha.1) hβ
      ha hb hαa hβb hN (fun φ hφ => ?_) hε
    obtain ⟨χ, p, q, w, hw, R', L, hχ, hL, hp, hq, hpq, hl, -⟩ := hlimit φ hφ
    exact ⟨χ, p, q, w, hw, R', L, hχ, hL, hp, hq, hpq, hl⟩
  -- the velocity in fixed components is bounded
  obtain ⟨T, hT⟩ := hsmall 1 one_pos
  have hinside : ∀ r : ℝ, ∃ V, ∀ᶠ n in atTop, ∀ t ∈ Icc (-r) r, ∀ i x,
      ‖formVelocity (fixedComponents e (F (s n)) (A n)) t i x‖ ≤ V := fun r => by
    by_contra hne
    push Not at hne
    obtain ⟨φ, hφ, hbad⟩ := extraction_forall_of_frequently fun k : ℕ => hne k
    obtain ⟨χ, -, -, -, -, -, -, hχ, -, -, -, -, -, hbd⟩ := hlimit φ hφ
    obtain ⟨V, hV⟩ := hbd r
    obtain ⟨k, hk, hkV⟩ := (hV.and ((tendsto_natCast_atTop_atTop.comp hχ.tendsto_atTop).eventually
      (eventually_ge_atTop V))).exists
    obtain ⟨t, ht, i, x, htx⟩ := hbad (χ k)
    exact ((hk t ht i x).trans hkV).not_gt htx
  have hout : ∀ n t, R < |t| → formVelocity (fixedComponents e (F (s n)) (A n)) t =
      vectorField P π (A n t) := fun n t ht => by
    have hev : ∀ᶠ r in 𝓝 t, fixedComponents e (F (s n)) (A n) r = A n r :=
      (continuous_abs.continuousAt.eventually (lt_mem_nhds ht)).mono fun r hr => by
        rw [fixedComponents, symmMatrix, hFe (s n) r hr.le, transition_self_eq_one]
        exact matForm_one _
    rw [show formVelocity (fixedComponents e (F (s n)) (A n)) t = formVelocity (A n) t from
      (eventually_formVelocity_iterate_eq hev 1).self_of_nhds]
    rcases lt_abs.1 ht with h | h
    exacts [(hend n).flow_right t h, (hend n).flow_left t (by linarith)]
  obtain ⟨V, hV⟩ := hinside (max T (R + 1))
  have hbound : ∀ᶠ n in atTop, ∀ t i x,
      ‖formVelocity (fixedComponents e (F (s n)) (A n)) t i x‖ ≤ max V 1 := by
    filter_upwards [hV, hT] with n hn hn' t i x
    rcases le_or_gt |t| (max T (R + 1)) with ht | ht
    · exact (hn t (abs_le.1 ht) i x).trans (le_max_left _ _)
    · obtain ⟨htT, htR⟩ := max_lt_iff.1 ht
      rw [hout n t (by linarith)]
      rcases lt_abs.1 htT with h | h
      exacts [(hn'.2 t h.le i x).trans (le_max_right _ _),
        (hn'.1 t (by linarith) i x).trans (le_max_right _ _)]
  -- so the derivatives decay
  obtain ⟨B, hB⟩ := hjet (max V 1) 3 1 one_pos
  obtain ⟨N, hN'⟩ := eventually_atTop.1
    (hbound.and (hs.eventually (Icc_mem_nhds (sub_one_lt s₀) (lt_add_one s₀))))
  obtain ⟨C₀, hC₀, hgap₀⟩ := hgap _ ha
  obtain ⟨C₁, hC₁, hgap₁⟩ := hgap _ hb
  obtain ⟨δ, hδ, C, hC⟩ := exists_uniform_decay_of_velocity_small (P := P) (P' := P) hF
    isCompact_Icc (r := fun n => s (n + N)) (fun n => (hN' _ (Nat.le_add_left N n)).2) hR
    (fun n t ht => hFe _ t (le_abs.2 (Or.inr (by linarith))))
    (fun n t ht => hFe _ t (le_abs.2 (Or.inl (le_of_lt ht)))) ha.1 hb.1 hC₀ hgap₀ hC₁ hgap₁
    (g := fun n => g (n + N)) (fun n => hg _) (fun n => hend (n + N)) (B := B) (fun n t => by
      have hc := isSmoothPath_fixedComponents (hFp (n + N)) (hA (n + N)).2.1
      obtain ⟨h, hh, hhB⟩ := hB (n + N) (fixedComponents e (F (s (n + N))) (A (n + N))) hc
        (isConnection_fixedComponents (hA _).1) (t - 1) (t + 2) (by linarith)
        (fun r _ => (formVelocity_eq_componentsField_iff (hFp _) (hA _).2.1 (hA _).1 r).2
          (funext fun i => funext fun x => (hA _).2.2.1 r i x))
        fun r _ => (hN' _ (Nat.le_add_left N n)).1 r
      exact ⟨h, hh, fun r hr => hhB r ⟨by linarith [hr.1], by linarith [hr.2]⟩⟩)
    fun ε hε => (hsmall ε hε).imp fun T hT => (tendsto_add_atTop_nat N).eventually hT
  obtain ⟨K, hK⟩ := eventually_atTop.1 hC
  refine ⟨δ, hδ, C, eventually_atTop.2 ⟨K + N, fun n hn => ?_⟩⟩
  have h := hK (n - N) (by omega)
  rwa [show n - N + N = n by omega] at h

/-- **Solutions of value at most zero come frequently near a rigid solution of good data**, from
bounds of all derivatives by the velocity, descent and limits off bubbles in between. -/
theorem exists_rigidSolution_of_frameLimits (hπ : IsAdmissible P π) (hR : 0 ≤ R)
    (hFe : ∀ r t, R ≤ |t| → F r t = e) (hη : ∀ t, R < |t| → η t = π)
    (hone : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w, IsFlowLine P π p q w →
      perturbedChernSimons P π q < perturbedChernSimons P π p →
        1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))
    (hjet : HasUniformJetBounds e
      fun n => componentsField e (F (s n)) fun t => P.gradient (η t))
    (hdesc : IsDescentFamily P P.zero
      fun n => componentsField e (F (s n)) fun t => P.gradient (η t))
    (hmid : ∀ (r : ℕ → ℝ) (α β : ℕ → Form M) (B : ℕ → ℝ → Form M) (E : ℝ)
      (hB : ∀ n, IsPathSolution e (F (r n)) (fun t => P.gradient (η t)) (α n) (β n) (B n)),
      Tendsto r atTop (𝓝 s₀) → (∀ n, IsConnection (α n)) → (∀ n, IsConnection (β n)) →
      (∀ n, perturbedChernSimons P π (α n) - perturbedChernSimons P π (β n) ≤ E) →
      ∃ (χ : ℕ → ℕ) (p q : Form M) (w : ℝ → Form M)
        (hw : IsPathSolution e (F s₀) (fun t => P.gradient (η t)) p q w) (R' L : ℝ),
        StrictMono χ ∧ 0 ≤ L ∧ p ∈ criticalSet P π ∧ q ∈ criticalSet P π ∧
        IsOuterLimit P π P π (fun n => B (χ n)) (fun n => (hB (χ n)).1) w hw.1 R' L ∧
        (L < 1 → ∀ T : ℝ, ∃ V, ∀ᶠ n in atTop, ∀ t ∈ Icc (-T) T, ∀ i x,
          ‖formVelocity (fixedComponents e (F (r (χ n))) (B (χ n))) t i x‖ ≤ V)) :
    ∃ u₀ ∈ rigidSolutions (F s₀) (fun t => P.gradient (η t)) d a b, ∀ ε > 0,
      ∃ᶠ n in atTop, ∀ t i x, ‖A n t i x - u₀ t i x‖ ≤ ε := by
  obtain ⟨δ, hδ, C, hC⟩ := exists_decay_of_frameLimits hF hs hinv hgood hg hA hval hπ hR hFe hη
    hone hjet hdesc hmid
  obtain ⟨K, hK⟩ := eventually_atTop.1 hC
  obtain ⟨u₀, hu₀, hfr⟩ := exists_rigidSolution_of_frameDecay hF (s := fun n => s (n + K))
    (hs.comp (tendsto_add_atTop_nat K)) hinv hgood (fun n => hg _) (fun n => hA _) (fun n => hval _)
    hδ fun n => hK (n + K) (Nat.le_add_left K n)
  exact ⟨u₀, hu₀, fun ε hε => (tendsto_add_atTop_nat K).frequently (hfr ε hε)⟩

end FarTopology.InstantonClosed

end
