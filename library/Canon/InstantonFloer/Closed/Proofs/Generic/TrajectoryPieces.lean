/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.InstantonFloer.Closed.Proofs.Trajectory.JetBound
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.GaugeRow
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.BackwardUniqueness
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.Breaking
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.Bubbles
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.DecayLimit
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.EndClass
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.GaugeDecay

/-!
# The pieces of the space of trajectories

The trajectories with drop at least `1 / (k + 1)` and velocity at most
`(k + 1) exp (-|t| / (k + 1))` form the piece `k`.  Every trajectory is constant or lies in some
piece.  A uniform bound of the velocity gives bounds of all derivatives in local gauges, so in the
gauge of the time zero all derivatives of the velocity decay at one rate on the whole piece, for
all perturbations of bounded norm.  Hence trajectories of one piece for converging perturbations
subconverge, in time independent gauges, uniformly on the line and with weights, to a trajectory
of the piece.  So a piece is compact on classes at the time zero, and a trajectory whose class is
near that of a trajectory `u` of the piece is, in a gauge, near `u` with weights.

## Main definitions

* `FarTopology.InstantonClosed.trajectoryPiece`: the pieces.
* `FarTopology.InstantonClosed.trajectoryClass`: the point at the time zero.

## Main results

* `FarTopology.InstantonClosed.eq_or_mem_trajectoryPiece`: the pieces cover.
* `FarTopology.InstantonClosed.exists_subseq_trajectoryClass`: they are compact on classes.
* `FarTopology.InstantonClosed.exists_nhds_trajectoryClass_close`: near classes give near paths.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Filter MeasureTheory

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- The trajectories between critical points with drop at least `1 / (k + 1)` and velocity at most
`(k + 1) exp (-|t| / (k + 1))`. -/
def trajectoryPiece (P : PerturbationFamily e) (k : ℕ) (π : P.Element) : Set (ℝ → Form M) :=
  {B | ∃ α ∈ criticalSet P π, ∃ β ∈ criticalSet P π, IsFlowLine P π α β B ∧
    1 / (k + 1 : ℝ) ≤ perturbedChernSimons P π α - perturbedChernSimons P π β ∧
    ∀ t a x, ‖vectorField P π (B t) a x‖ ≤ (k + 1) * Real.exp (-|t| / (k + 1))}

open Classical in
/-- The point of the gauge distance at the time zero, that of zero if there is no connection
there. -/
def trajectoryClass (e : OrientedFrame o) (B : ℝ → Form M) :
    SeparationQuotient (GaugeSpace e) :=
  if h : IsConnection (B 0) then GaugeSpace.point (B 0) h
  else GaugeSpace.point 0 fun _ => ⟨contMDiff_const, fun _ => rfl⟩

omit [MeasurableSpace M] [BorelSpace M] in
/-- At a path starting at a connection the class is the point of that connection. -/
theorem trajectoryClass_eq {B : ℝ → Form M} (h : IsConnection (B 0)) :
    trajectoryClass e B = GaugeSpace.point (B 0) h :=
  dif_pos h

omit [CompactSpace M] in
/-- The perturbations depend linearly on their coefficients. -/
theorem gradient_sub_apply (P : PerturbationFamily e) (q π : P.Element) {A : Form M}
    (hA : IsConnection A) (a : Fin 3) (x : M) :
    P.gradient (q - π) A a x = P.gradient q A a x - P.gradient π A a x := by
  simp only [PerturbationFamily.gradient]
  rw [← Summable.tsum_sub (P.summable_gradient q hA a x) (P.summable_gradient π hA a x)]
  exact tsum_congr fun i => sub_smul (q.1 i) (π.1 i) (P.grad i A a x)

/-- The weight of the piece `k` is below the slower weight of its derivatives. -/
theorem exp_neg_abs_div_le (k : ℕ) (s : ℝ) :
    Real.exp (-|s| / (k + 1)) ≤ Real.exp (-(12 * (k + 1) : ℝ)⁻¹ * |s|) := by
  refine Real.exp_le_exp.2 ?_
  rw [div_le_iff₀ (by positivity), mul_inv]
  field_simp
  linarith [abs_nonneg s]

variable [T2Space M] {P : PerturbationFamily e}

/-- **The pieces cover**: a trajectory is constant or lies in a piece. -/
theorem eq_or_mem_trajectoryPiece {π : P.Element} {α β : Form M} (hα : α ∈ criticalSet P π)
    (hβ : β ∈ criticalSet P π) {A : ℝ → Form M} (h : IsFlowLine P π α β A) :
    (∀ t, A t = α) ∨ ∃ k, A ∈ trajectoryPiece P k π := by
  have hd := perturbedChernSimons_mem_Icc h hα.1 hβ.1 0
  rcases (hd.1.trans hd.2).eq_or_lt with heq | hlt
  · exact Or.inl (eq_left_of_perturbedChernSimons_eq h hα.1 hβ.1 heq.symm)
  obtain ⟨δ, hδ, C, hC, hb⟩ := exists_norm_vectorField_le_exp h
  set d := perturbedChernSimons P π α - perturbedChernSimons P π β
  have hd0 : 0 < d := sub_pos.2 hlt
  obtain ⟨k, hk⟩ := exists_nat_ge (max C (max (1 / δ) (1 / d)))
  simp only [max_le_iff] at hk
  refine Or.inr ⟨k, α, hα, β, hβ, h, ?_, fun t a x => (hb t a x).trans ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    have := (div_le_iff₀ hd0).1 hk.2.2
    nlinarith
  · refine mul_le_mul (by linarith) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
    rw [le_div_iff₀ (by positivity)]
    have := (div_le_iff₀ hδ).1 hk.2.1
    nlinarith [abs_nonneg t, mul_nonneg hδ.le (abs_nonneg t)]

variable [ConnectedSpace M]

/-- **Decay on a piece.**  In a gauge which bounds all derivatives at the time zero the derivatives
of the velocity decay at one rate, uniformly on a piece and for perturbations of bounded norm. -/
theorem exists_gauge_decay_of_piece (P : PerturbationFamily e) (k : ℕ) (N : ℝ) :
    ∃ (D : List (Fin 3) → ℝ) (C : ℕ → List (Fin 3) → ℝ), ∀ π : P.Element, ‖π‖ ≤ N →
      ∀ A ∈ trajectoryPiece P k π, ∃ g ∈ gaugeGroup M,
        (∀ w i x, ‖e.iteratedDeriv w (gaugeTransform e g (A 0) i) x‖ ≤ D w) ∧
        ∀ j w t i x, ‖e.iteratedDeriv w
          (formVelocity^[j + 1] (fun r => gaugeTransform e g (A r)) t i) x‖ ≤
            C j w * Real.exp (-(12 * (k + 1) : ℝ)⁻¹ * |t|) := by
  obtain ⟨B, hB⟩ := exists_jet_bound P N (k + 1) 3 one_pos
  obtain ⟨C, hC⟩ := exists_gauge_decay_of_windows e B (V := (k + 1 : ℝ)) (r := (k + 1 : ℝ)⁻¹)
    (by positivity) (by positivity)
  refine ⟨B 0, C, fun π hπ A ⟨α, _, β, _, hA, _, hv⟩ => ?_⟩
  have hv' : ∀ t i x, ‖formVelocity A t i x‖ ≤ (k + 1) * Real.exp (-(k + 1 : ℝ)⁻¹ * |t|) :=
    fun t i x => by
      rw [formVelocity_of_isFlowLine hA, neg_mul, inv_mul_eq_div, ← neg_div]
      exact hv t i x
  rw [show (12 * (k + 1) : ℝ)⁻¹ = (k + 1 : ℝ)⁻¹ / 12 by rw [mul_inv]; ring]
  refine hC A (isSmoothPath_of_isFlowLine hA) hA.1 hv' fun t => ?_
  obtain ⟨h, hh, hb⟩ := hB π hπ A (isSmoothPath_of_isFlowLine hA) hA.1 (t - 1) (t + 2)
    (by linarith) fun s _ => ⟨formVelocity_of_isFlowLine hA s, fun i x =>
      (hv' s i x).trans (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2
        (mul_nonpos_of_nonpos_of_nonneg (by simp; positivity) (abs_nonneg s))))⟩
  exact ⟨h, hh, fun s hs => hb s ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩

/-- **Trajectories of a piece subconverge**, in time independent gauges, with all derivatives
uniformly on the line and with differences of the velocities decaying at one rate. -/
theorem exists_subseq_of_pieces {k : ℕ} {N : ℝ} {π : P.Element}
    {q : ℕ → P.Element} (hN : ∀ n, ‖q n‖ ≤ N) (hq : Tendsto q atTop (𝓝 π))
    {B : ℕ → ℝ → Form M} (hB : ∀ n, B n ∈ trajectoryPiece P k (q n)) :
    ∃ (φ : ℕ → ℕ) (g : ℕ → M → ℍ[ℝ]) (L : ℝ → Form M), StrictMono φ ∧
      (∀ n, g n ∈ gaugeGroup M) ∧ L ∈ trajectoryPiece P k π ∧
      Tendsto (fun n => trajectoryClass e (B (φ n))) atTop (𝓝 (trajectoryClass e L)) ∧
      (∀ j w, ∀ η > 0, ∀ᶠ n in atTop, ∀ t i x, ‖e.iteratedDeriv w
        (formVelocity^[j] (fun r => gaugeTransform e (g n) (B (φ n) r)) t i) x -
          e.iteratedDeriv w (formVelocity^[j] L t i) x‖ ≤ η) ∧
      ∀ j w, ∃ C, ∀ n t i x, ‖e.iteratedDeriv w
        (formVelocity^[j + 1] (fun r => gaugeTransform e (g n) (B (φ n) r)) t i) x -
          e.iteratedDeriv w (formVelocity^[j + 1] L t i) x‖ ≤
            C * Real.exp (-(12 * (k + 1) : ℝ)⁻¹ * |t|) := by
  obtain ⟨D, C, hDC⟩ := exists_gauge_decay_of_piece P k N
  choose g hg hD hC using fun n => hDC (q n) (hN n) (B n) (hB n)
  choose α hα β hβ hl hdrop hv using hB
  set δ : ℝ := (12 * (k + 1) : ℝ)⁻¹ with hδdef
  have hδ : 0 < δ := by positivity
  set A := fun n r => gaugeTransform e (g n) (B n r) with hAdef
  have hA : ∀ n, IsSmoothPath (A n) := fun n =>
    (isSmoothPath_gaugeTransform (isSmoothPath_of_isFlowLine (hl n)) (hg n)).1
  have hA' : ∀ n t, IsConnection (A n t) := fun n t =>
    isConnection_gaugeTransform e (hg n) ((hl n).1 t)
  have hflow : ∀ n t, formVelocity (A n) t = vectorField P (q n) (A n t) := fun n t =>
    (formVelocity_gaugeTransform (isSmoothPath_of_isFlowLine (hl n)) (hl n).1 (hg n)
      (formVelocity_of_isFlowLine (hl n) t)).1
  have hvA : ∀ n t i x, ‖formVelocity (A n) t i x‖ ≤ (k + 1) * Real.exp (-|t| / (k + 1)) :=
    fun n t i x => by
      rw [(isSmoothPath_gaugeTransform (isSmoothPath_of_isFlowLine (hl n)) (hg n)).2,
        norm_star_mul_mul (hg n), formVelocity_of_isFlowLine (hl n)]
      exact hv n t i x
  obtain ⟨φ, L, -, -, hφ, hL, hL', -, -, -, -, hpt, hunif⟩ :=
    exists_subseq_limit_of_decay hA hA' (I := fun _ => univ) (fun _ => ordConnected_univ)
      (fun K => .of_forall fun _ => subset_univ _) (fun _ => trivial) hδ
      (fun n j w t _ => hC n j w t) fun w => ⟨D w, fun n => hD n w⟩
  have hLdec : ∀ j w t i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] L t i) x‖ ≤
      C j w * Real.exp (-δ * |t|) := fun j w t i x =>
    le_of_tendsto' (hpt (j + 1) w t i x).norm fun n => hC (φ n) j w t i x
  have hvel : ∀ t i x, Tendsto (fun n => formVelocity (A (φ n)) t i x) atTop
      (𝓝 (formVelocity L t i x)) := fun t i x => by
    exact hpt 1 [] t i x
  -- the limit solves the equation of the limit
  obtain ⟨K, hK⟩ := P.exists_norm_gradient_le
  have hLflow : ∀ t, formVelocity L t = vectorField P π (L t) := fun t => by
    funext a x
    refine tendsto_nhds_unique (hvel t a x) ?_
    have h1 := tendsto_vectorField (P := P) (π := π) (fun n => hA' (φ n) t) (hL' t) x
      (fun i j => hpt 0 [i] t j x) (fun ε hε => (hunif 0 [] ε hε).mono fun n hn i y => by
        rw [← dist_eq_norm]
        exact (hn t trivial i y).le) a
    have h2 : Tendsto (fun n => P.gradient (q (φ n) - π) (A (φ n) t) a x) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => hK _ _ (hA' (φ n) t) a x) (by
        show Tendsto (fun n => K * ‖q (φ n) - π‖) atTop (𝓝 0)
        simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 hq).comp hφ.tendsto_atTop).const_mul K)
    refine ((h2.add h1).congr fun n => ?_).trans (by rw [zero_add])
    rw [hflow, gradient_sub_apply P _ _ (hA' (φ n) t)]
    simp only [vectorField, Pi.add_apply]
    abel
  obtain ⟨γ', hγ', hend'⟩ := exists_end_atTop_of_decay (a := 0) hL hL' hδ (fun t _ => hLflow t)
    fun j w => ⟨C j w, fun t ht i x => (hLdec j w t i x).trans_eq
      (by rw [abs_of_nonneg ht, sub_zero])⟩
  obtain ⟨γ, hγ, hend⟩ := exists_end_atBot_of_decay (b := 0) hL hL' hδ (fun t _ => hLflow t)
    fun j w => ⟨C j w, fun t ht i x => (hLdec j w t i x).trans_eq
      (by rw [abs_of_nonpos ht, zero_sub])⟩
  have hLl : IsFlowLine P π γ γ' L :=
    ⟨hL', hL, fun t a x => congrFun (congrFun (hLflow t) a) x, hend, hend'⟩
  have hvL : ∀ t a x, ‖formVelocity L t a x‖ ≤ (k + 1) * Real.exp (-|t| / (k + 1)) :=
    fun t a x => le_of_tendsto' (hvel t a x).norm fun n => hvA (φ n) t a x
  -- the energies converge
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (Manifold.frameVolume e.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  have hk : (0 : ℝ) ≤ k + 1 := by positivity
  have hle1 : ∀ t : ℝ, Real.exp (-|t| / (k + 1)) ≤ 1 := fun t =>
    Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by simp) hk)
  have hE : ∀ t, Tendsto (fun n => l2Inner e (formVelocity (A (φ n)) t) (formVelocity (A (φ n)) t))
      atTop (𝓝 (l2Inner e (formVelocity L t) (formVelocity L t))) := fun t => by
    have hc : ∀ n i, Continuous (formVelocity (A (φ n)) t i) := fun n i =>
      (contMDiff_slice (isSmoothPath_formVelocity (hA (φ n)) i) t).continuous
    refine tendsto_integral_of_dominated_convergence (fun _ => ∑ _i : Fin 3, (k + 1 : ℝ) * (k + 1))
      (fun n => (integrable_inner_forms e (hc n) (hc n)).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun y => ?_)
      (ae_of_all _ fun y => tendsto_finsetSum _ fun i _ => (hvel t i y).inner (hvel t i y))
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have hb := (hvA (φ n) t i y).trans (mul_le_of_le_one_right hk (hle1 t))
    exact (norm_inner_le_norm _ _).trans (mul_le_mul hb hb (norm_nonneg _) hk)
  have hint : Tendsto (fun n => ∫ t, l2Inner e (formVelocity (A (φ n)) t)
      (formVelocity (A (φ n)) t)) atTop
      (𝓝 (∫ t, l2Inner e (formVelocity L t) (formVelocity L t))) := by
    refine tendsto_integral_of_dominated_convergence (fun t =>
      3 * (k + 1) * (k + 1) * (Manifold.frameVolume e.toFun).real univ * Real.exp (-δ * |t|))
      (fun n => (continuous_energy e (hA (φ n))).aestronglyMeasurable)
      ((Cylinder.integrable_exp_neg_abs_time hδ).const_mul _) (fun n => ae_of_all _ fun t => ?_)
      (ae_of_all _ hE)
    rw [Real.norm_eq_abs]
    refine (abs_l2Inner_le hk (fun i x => (hvA (φ n) t i x).trans
      (mul_le_of_le_one_right hk (hle1 t))) (hvA (φ n) t)).trans ?_
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (exp_neg_abs_div_le k t) hk) (by positivity))
        measureReal_nonneg).trans_eq (by ring)
  have hdropL : 1 / (k + 1 : ℝ) ≤
      perturbedChernSimons P π γ - perturbedChernSimons P π γ' := by
    refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < 2 * Real.pi ^ 2 by positivity)
    rw [← (integral_energy hLl hγ.1 hγ'.1).2]
    refine ge_of_tendsto' hint fun n => ?_
    have hsame : ∀ t, l2Inner e (formVelocity (A (φ n)) t) (formVelocity (A (φ n)) t) =
        l2Inner e (formVelocity (B (φ n)) t) (formVelocity (B (φ n)) t) := fun t =>
      (formVelocity_gaugeTransform (isSmoothPath_of_isFlowLine (hl _)) (hl _).1 (hg _)
        (formVelocity_of_isFlowLine (hl _) t)).2
    rw [integral_congr_ae (ae_of_all _ hsame),
      (integral_energy (hl _) (hα _).1 (hβ _).1).2]
    exact mul_le_mul_of_nonneg_left (hdrop _) (by positivity)
  refine ⟨φ, fun n => g (φ n), L, hφ, fun n => hg _,
    ⟨γ, hγ, γ', hγ', hLl, hdropL, fun t a x => by rw [← hLflow]; exact hvL t a x⟩, ?_, ?_, ?_⟩
  · rw [trajectoryClass_eq (hL' 0), Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hunif 0 [] (ε / 2) (half_pos hε)] with n hn
    rw [trajectoryClass_eq ((hl (φ n)).1 0),
      ← GaugeSpace.point_gaugeTransform ((hl (φ n)).1 0) (hg (φ n))]
    refine (GaugeSpace.dist_point_le _ _ (half_pos hε).le fun a x => ?_).trans_lt (half_lt_self hε)
    rw [← dist_eq_norm]
    exact (hn 0 trivial a x).le
  · intro j w η hη
    filter_upwards [hunif j w η hη] with n hn t i x
    rw [← dist_eq_norm]
    exact (hn t trivial i x).le
  · exact fun j w => ⟨2 * C j w, fun n t i x => (norm_sub_le _ _).trans
      ((add_le_add (hC (φ n) j w t i x) (hLdec j w t i x)).trans_eq (by ring))⟩

/-- **The pieces are compact on classes.** -/
theorem exists_subseq_trajectoryClass (k : ℕ) {q : ℕ → P.Element}
    {π : P.Element} (hq : Tendsto q atTop (𝓝 π)) {B : ℕ → ℝ → Form M}
    (hB : ∀ n, B n ∈ trajectoryPiece P k (q n)) :
    ∃ (φ : ℕ → ℕ) (B₀ : ℝ → Form M), StrictMono φ ∧ B₀ ∈ trajectoryPiece P k π ∧
      Tendsto (fun n => trajectoryClass e (B (φ n))) atTop (𝓝 (trajectoryClass e B₀)) := by
  obtain ⟨N, hN⟩ := hq.norm.bddAbove_range
  obtain ⟨φ, -, L, hφ, -, hL, hcls, -⟩ :=
    exists_subseq_of_pieces (fun n => hN (mem_range_self n)) hq hB
  exact ⟨φ, L, hφ, hL, hcls⟩

/-- **Near classes give near paths.**  A trajectory of the piece for a near perturbation whose
class is near that of `u` is, in a time independent gauge, near `u` with all derivatives up to any
order, those of the velocity with an exponential weight. -/
theorem exists_nhds_trajectoryClass_close (k : ℕ) {π : P.Element}
    {u : ℝ → Form M} (hu : u ∈ trajectoryPiece P k π) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (m : ℕ) (ε : ℝ), 0 < ε → ∃ N ∈ 𝓝 (trajectoryClass e u),
      ∀ᶠ q in 𝓝 π, ∀ v ∈ trajectoryPiece P k q, trajectoryClass e v ∈ N →
        ∃ g ∈ gaugeGroup M, ∀ t a x, ∀ w : List (Fin 3), w.length ≤ m →
          (∀ j ≤ m, Real.exp (ρ * |t|) * ‖e.iteratedDeriv w
            (formVelocity^[j + 1] (fun r => gaugeTransform e g (v r)) t a) x -
              e.iteratedDeriv w (formVelocity^[j + 1] u t a) x‖ ≤ ε) ∧
          ‖e.iteratedDeriv w (gaugeTransform e g (v t) a) x -
            e.iteratedDeriv w (u t a) x‖ ≤ ε := by
  set δ : ℝ := (12 * (k + 1) : ℝ)⁻¹
  refine ⟨δ / 2, by positivity, fun m ε hε => by_contra fun hcon => ?_⟩
  have hex : ∀ n : ℕ, ∃ q : P.Element, dist q π < 1 / (n + 1) ∧ ∃ v ∈ trajectoryPiece P k q,
      dist (trajectoryClass e v) (trajectoryClass e u) < 1 / (n + 1) ∧
      ∀ g ∈ gaugeGroup M, ¬∀ t a x, ∀ w : List (Fin 3), w.length ≤ m →
          (∀ j ≤ m, Real.exp (δ / 2 * |t|) * ‖e.iteratedDeriv w
            (formVelocity^[j + 1] (fun r => gaugeTransform e g (v r)) t a) x -
              e.iteratedDeriv w (formVelocity^[j + 1] u t a) x‖ ≤ ε) ∧
          ‖e.iteratedDeriv w (gaugeTransform e g (v t) a) x -
            e.iteratedDeriv w (u t a) x‖ ≤ ε := fun n => by_contra fun h' => hcon
    ⟨Metric.ball (trajectoryClass e u) (1 / (n + 1)),
      Metric.ball_mem_nhds _ (by positivity), by
      filter_upwards [Metric.ball_mem_nhds π (show (0 : ℝ) < 1 / (n + 1) by positivity)]
        with q hq v hv hvN
      exact by_contra fun h'' => h' ⟨q, hq, v, hv, hvN, fun g hg hg' => h'' ⟨g, hg, hg'⟩⟩⟩
  choose q hq v hv hvN hbad using hex
  have hq' : Tendsto q atTop (𝓝 π) := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun n => dist_nonneg) (fun n => (hq n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
  have hqN : ∀ n, ‖q n‖ ≤ ‖π‖ + 1 := fun n => by
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact le_add_of_nonneg_left n.cast_nonneg
    have h2 := (hq n).le
    rw [dist_eq_norm] at h2
    linarith [norm_le_norm_add_norm_sub' (q n) π]
  obtain ⟨φ, g, L, hφ, hg, hL, hcls, hunif, hdec⟩ := exists_subseq_of_pieces hqN hq' hv
  have heq : trajectoryClass e L = trajectoryClass e u := tendsto_nhds_unique hcls
    ((tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun n => dist_nonneg) (fun n => (hvN n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)).comp hφ.tendsto_atTop)
  have hvl : ∀ n, ∃ α β, IsFlowLine P (q (φ n)) α β (v (φ n)) := fun n => by
    obtain ⟨α, -, β, -, hl, -⟩ := hv (φ n)
    exact ⟨α, β, hl⟩
  choose αn βn hln using hvl
  obtain ⟨αL, -, βL, -, hLl, -⟩ := hL
  obtain ⟨αu, -, βu, -, hul, -⟩ := hu
  rw [trajectoryClass_eq (hLl.1 0), trajectoryClass_eq (hul.1 0)] at heq
  obtain ⟨h, hh, hh0⟩ := exists_gauge_of_point_eq (hLl.1 0) (hul.1 0) heq
  have hLs := isSmoothPath_of_isFlowLine hLl
  have hu : (fun r => gaugeTransform e h (L r)) = u :=
    eq_of_flow_of_eq (isSmoothPath_gaugeTransform hLs hh).1
      (fun t => isConnection_gaugeTransform e hh (hLl.1 t))
      (fun t => (formVelocity_gaugeTransform hLs hLl.1 hh (formVelocity_of_isFlowLine hLl t)).1)
      (isSmoothPath_of_isFlowLine hul) hul.1 (formVelocity_of_isFlowLine hul) hh0
  choose C hC using hdec
  obtain ⟨n, hn⟩ := (exists_weighted_close_gaugeTransform (C := C) (δ := δ) hh
    (fun n => (isSmoothPath_gaugeTransform (isSmoothPath_of_isFlowLine (hln n)) (hg n)).1)
    (fun n t => isConnection_gaugeTransform e (hg n) ((hln n).1 t))
    hLs hLl.1 hunif (fun j w n => hC j w n) m hε).exists
  refine hbad (φ n) _ (mul_mem_gaugeGroup (hg n) hh) fun t a x w hw => ?_
  simp only [gaugeTransform_mul e (hg n) hh, ← hu]
  exact hn t a x w hw

end FarTopology.InstantonClosed

end
