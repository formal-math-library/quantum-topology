/-
Solutions of interpolating data near a solution without kernel are that solution.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedUniqueness
import Canon.InstantonFloer.Closed.Proofs.Gluing.TrajectoryIsolation

/-!
# Isolation of solutions of index zero

Let solutions of interpolating data with the start of a solution `L` converge to it uniformly,
with uniformly exponentially decaying velocity.  Where the adjoint linearised equation along `L`
has solutions of bounded integral with zero test path, as it does at index zero, and the gauge
action along `L` is bounded below, late solutions are `L`.

* `FarTopology.InstantonClosed.exists_uniform_rate_of_decay`,
  `FarTopology.InstantonClosed.exists_rate_of_decay`: the rate along decaying solutions.
* `FarTopology.InstantonClosed.eventually_eq_of_adjoint`: the isolation.
* `FarTopology.InstantonClosed.eventually_eq_of_jets`: isolation from convergence of all jets.
* `FarTopology.InstantonClosed.eventually_eq_of_mem_indexZeroSolutions`: isolation among the
  solutions of index zero between two classes.
-/

open Set Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  {H : Homotopy P π P' π'} {K₂ : ℝ} (hD : IsSliceData e H.frame H.baseGradient K₂)
  {α β : Form M} {L : ℝ → Form M} {A : ℕ → ℝ → Form M} {γ : ℕ → Form M}

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- **The rate along decaying solutions, of the bounds alone.**  One integrable rate bounds, for all
frames moving only in the window with bounded velocity, that velocity and the curvature and
gradient term along every solution with exponentially decaying velocity, bounded in the window. -/
theorem exists_uniform_rate_of_decay (e : OrientedFrame o) {lo hi Cv S₀ δ : ℝ} (hCv : 0 ≤ Cv)
    (hS₀ : 0 ≤ S₀) (hδ : 0 < δ) (C : ℝ) :
    ∃ (ν N : ℝ → ℝ) (K : ℝ), Continuous ν ∧ (∀ t, 0 ≤ ν t) ∧ (∀ t, HasDerivAt N (ν t) t) ∧
      (∀ t, N t ∈ Icc 0 K) ∧ ∀ F : ℝ → OrientedFrame o,
        (∀ t, t ∉ Icc lo hi → pathVelocity e F t = 0) →
        (∀ t x i j, |pathVelocity e F t x i j| ≤ Cv) →
        (∀ t x i j, |pathVelocity e F t x i j| ≤ ν t) ∧
        ∀ {G : ℝ → Form M → Form M} {α γ : Form M} {Z : ℝ → Form M},
          IsPathSolution e F G α γ Z →
          (∀ t i x, ‖formVelocity Z t i x‖ ≤ C * Real.exp (-δ * |t|)) →
          (∀ t ∈ Icc lo hi, ∀ i x, ‖Z t i x‖ ≤ S₀) →
          ∀ t i x, ‖moverForm e F G t (Z t) i x‖ ≤ ν t := by
  set E := Real.exp (δ * max |lo| |hi|)
  have hE : 0 < E := Real.exp_pos _
  set D := |C| + (3 * Cv * S₀ + Cv) * E
  obtain ⟨ν, N, K, hν, hν0, hN, hNK, hle⟩ :=
    exists_primitive_bound hδ (show 0 ≤ D by positivity)
  have hin : ∀ t ∈ Icc lo hi, 1 ≤ E * Real.exp (-δ * |t|) := fun t ht => by
    rw [← Real.exp_add, Real.one_le_exp_iff]
    nlinarith [abs_le_max_abs_abs ht.1 ht.2]
  refine ⟨ν, N, K, hν, hν0, hN, hNK, fun F hwin hVb =>
    ⟨fun t x i j => ?_, fun {G α γ Z} hZ hv hb t i x => ?_⟩⟩
  · by_cases ht : t ∈ Icc lo hi
    · refine (hVb t x i j).trans (le_trans ?_ (hle t))
      simp only [D]
      nlinarith [hin t ht, Real.exp_pos (-δ * |t|), abs_nonneg C,
        mul_nonneg (mul_nonneg hCv hS₀) hE.le]
    · simpa [hwin t ht] using hν0 t
  have h := congrFun (congrFun (formVelocity_eq hZ t) i) x
  rw [Pi.add_apply, Pi.add_apply, ← sub_eq_iff_eq_add'] at h
  rw [← h]
  refine (norm_sub_le _ _).trans (le_trans ?_ (hle t))
  have hC : C ≤ |C| := le_abs_self C
  by_cases ht : t ∈ Icc lo hi
  · have hm : ‖matForm (pathVelocity e F t) (Z t) i x‖ ≤ 3 * Cv * S₀ :=
      norm_matForm_apply_le hCv (fun x a k => hVb t x a k) (fun a x => hb t ht a x) i x
    refine (add_le_add (hv t i x) hm).trans ?_
    simp only [D]
    nlinarith [hin t ht, Real.exp_pos (-δ * |t|), mul_nonneg hCv hE.le, mul_nonneg hCv hS₀]
  · rw [hwin t ht]
    simp only [matForm, Pi.zero_apply, Matrix.zero_apply, zero_smul, Finset.sum_const_zero,
      norm_zero, add_zero]
    refine (hv t i x).trans ?_
    simp only [D]
    nlinarith [Real.exp_pos (-δ * |t|), mul_nonneg (add_nonneg
      (mul_nonneg (mul_nonneg zero_le_three hCv) hS₀) hCv) hE.le]

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- **The rate along decaying solutions.**  Where the frames move only in a window there, bounded,
one integrable rate bounds the velocity of the frames and the curvature and gradient term along
every solution with exponentially decaying velocity, bounded in the window. -/
theorem exists_rate_of_decay {F : ℝ → OrientedFrame o} {lo hi Cv S₀ δ : ℝ}
    (hwin : ∀ t, t ∉ Icc lo hi → pathVelocity e F t = 0) (hCv : 0 ≤ Cv)
    (hVb : ∀ t x i j, |pathVelocity e F t x i j| ≤ Cv) (hS₀ : 0 ≤ S₀) (hδ : 0 < δ) (C : ℝ) :
    ∃ (ν N : ℝ → ℝ) (K : ℝ), Continuous ν ∧ (∀ t, 0 ≤ ν t) ∧ (∀ t, HasDerivAt N (ν t) t) ∧
      (∀ t, N t ∈ Icc 0 K) ∧ (∀ t x i j, |pathVelocity e F t x i j| ≤ ν t) ∧
      ∀ {G : ℝ → Form M → Form M} {α γ : Form M} {Z : ℝ → Form M},
        IsPathSolution e F G α γ Z →
        (∀ t i x, ‖formVelocity Z t i x‖ ≤ C * Real.exp (-δ * |t|)) →
        (∀ t ∈ Icc lo hi, ∀ i x, ‖Z t i x‖ ≤ S₀) →
        ∀ t i x, ‖moverForm e F G t (Z t) i x‖ ≤ ν t := by
  obtain ⟨ν, N, K, hν, hν0, hN, hNK, h⟩ :=
    exists_uniform_rate_of_decay e (lo := lo) (hi := hi) hCv hS₀ hδ C
  obtain ⟨h1, h2⟩ := h F hwin hVb
  exact ⟨ν, N, K, hν, hν0, hN, hNK, h1, h2⟩

omit [ConnectedSpace M] in
/-- **A solution without test paths is isolated** among the solutions with the same start and
uniformly decaying velocity. -/
theorem eventually_eq_of_adjoint (hK₂ : 0 ≤ K₂) (hL : H.IsFlowLine α β L)
    (hA : ∀ n, H.IsFlowLine α (γ n) (A n)) {κ : ℝ} (hκ : 0 < κ)
    (hκd : ∀ t (ψ : functionFields e), κ * ‖ψ‖ ≤ ‖frameGauge (H.frame t) (hL.1 t) ψ‖)
    (hadj : ∃ c, 0 ≤ c ∧ HasTestAdjoint hD hL.1 0 c)
    {δ C : ℝ} (hδ : 0 < δ)
    (hdec : ∀ t a x, ‖formVelocity L t a x‖ ≤ C * Real.exp (-δ * |t|) ∧
      ∀ n, ‖formVelocity (A n) t a x‖ ≤ C * Real.exp (-δ * |t|))
    (huni : ∀ a, TendstoUniformly (fun n (p : ℝ × M) => A n p.1 a p.2)
      (fun p => L p.1 a p.2) atTop) :
    ∀ᶠ n in atTop, A n = L := by
  obtain ⟨c, hc, hadj⟩ := hadj
  obtain ⟨a, C₀, ha, hC₀, hw⟩ := exists_density_homotopy_mem_Icc H hD
  obtain ⟨Cv, hCv, hVb⟩ := exists_abs_pathVelocity_homotopy_le H
  have hwin : ∀ t, t ∉ Icc (0 : ℝ) 1 → pathVelocity e H.frame t = 0 := fun t ht =>
    frameVelocity_eq_zero_of_notMem H ht
  choose S hS using fun i => ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_univ (X := M))).exists_bound_of_continuousOn
      (f := fun p : ℝ × M => L p.1 i p.2) (hL.2.1 i).continuous.continuousOn
  set S₀ := ∑ i, |S i| + 1
  have hS₀ : 0 ≤ S₀ := by positivity
  obtain ⟨ν, N, K, hν, hν0, hN, hNK, hV, hmover⟩ :=
    exists_rate_of_decay hwin hCv hVb hS₀ hδ C
  have hLb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i x, ‖L t i x‖ ≤ S₀ - 1 := fun t ht i x =>
    ((hS i (t, x) ⟨ht, trivial⟩).trans (le_abs_self _)).trans <| by
      simpa [S₀] using Finset.single_le_sum (f := fun k => |S k|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)
  obtain ⟨r, hr, huniq⟩ := exists_radius_eq_of_phases_path hD hK₂ (K := K) ha hκ hc hC₀ hw
    zero_le_one hwin
  filter_upwards [eventually_all.2 fun i =>
    Metric.tendstoUniformly_iff.1 (huni i) (min r 1) (lt_min hr one_pos)] with n hn
  have hclose : ∀ t i x, ‖A n t i x - L t i x‖ ≤ min r 1 := fun t i x => by
    rw [← dist_eq_norm, dist_comm]
    exact (hn i (t, x)).le
  refine huniq ((isPathSolution_homotopy H α β L).2 hL)
    ((isPathSolution_homotopy H α (γ n) (A n)).2 (hA n)) hκd (ι := Fin 0) Fin.elim0
    (fun i => i.elim0) (fun i => i.elim0) (fun ρ f l r' hlr hρ hρs => ?_) ν N hν hν0 hN hNK hV
    (fun t i x => ⟨hmover ((isPathSolution_homotopy H α β L).2 hL) (fun t i x => (hdec t i x).1)
      (fun t ht i x => (hLb t ht i x).trans (by linarith)) t i x,
      hmover ((isPathSolution_homotopy H α (γ n) (A n)).2 (hA n)) (fun t i x => (hdec t i x).2 n)
        (fun t ht i x => ?_) t i x⟩)
    (fun t i x => (hclose t i x).trans (min_le_left _ _)) fun i => i.elim0
  · obtain ⟨u, hu, m, h0, h0', hrow, hrow', hint⟩ := hadj ρ f l r' hlr hρ hρs
    exact ⟨u, hu, 0, h0, h0', hrow, fun t x => by simpa using hrow' t x, hint⟩
  · have h1 := hLb t ht i x
    have h2 := (hclose t i x).trans (min_le_right _ _)
    linarith [norm_le_norm_add_norm_sub' (A n t i x) (L t i x)]

omit [ConnectedSpace M] in
include hD in
/-- **Isolation from convergence of all jets**, with uniform exponential decay of the jets of the
velocities. -/
theorem eventually_eq_of_jets (hK₂ : 0 ≤ K₂) (hL : H.IsFlowLine α β L)
    (hA : ∀ n, H.IsFlowLine α (γ n) (A n)) {κ : ℝ} (hκ : 0 < κ)
    (hκd : ∀ t (ψ : functionFields e), κ * ‖ψ‖ ≤ ‖frameGauge (H.frame t) (hL.1 t) ψ‖)
    (hadj : ∃ c, 0 ≤ c ∧ HasTestAdjoint hD hL.1 0 c)
    (hdec : ∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ, ∀ n j w t i x,
      ‖e.iteratedDeriv w (formVelocity^[j + 1] (A n) t i) x‖ ≤ C j w * Real.exp (-δ * |t|))
    (huni : ∀ j w i, TendstoUniformly
      (fun n (p : ℝ × M) => e.iteratedDeriv w (formVelocity^[j] (A n) p.1 i) p.2)
      (fun p => e.iteratedDeriv w (formVelocity^[j] L p.1 i) p.2) atTop) :
    ∀ᶠ n in atTop, A n = L := by
  obtain ⟨δ, hδ, C, hC⟩ := hdec
  have hvel : ∀ n t i x, ‖formVelocity (A n) t i x‖ ≤ C 0 [] * Real.exp (-δ * |t|) :=
    fun n t i x => by simpa [OrientedFrame.iteratedDeriv] using hC n 0 [] t i x
  refine eventually_eq_of_adjoint hD hK₂ hL hA hκ hκd hadj hδ
    (fun t i x => ⟨?_, fun n => hvel n t i x⟩) fun i => by
      simpa [OrientedFrame.iteratedDeriv] using huni 0 [] i
  refine le_of_tendsto ((?_ : Tendsto (fun n => formVelocity (A n) t i x) atTop
    (𝓝 (formVelocity L t i x))).norm) (Eventually.of_forall fun n => hvel n t i x)
  simpa [OrientedFrame.iteratedDeriv] using (huni 1 [] i).tendsto_at (t, x)

omit [ConnectedSpace M] in
include hD in
/-- **Isolation among the solutions of index zero between two classes.** -/
theorem eventually_eq_of_mem_indexZeroSolutions (hK₂ : 0 ≤ K₂) (d : OrientationData P π)
    (d' : OrientationData P' π') {a : IrreducibleCriticalClass P π}
    {b : IrreducibleCriticalClass P' π'} {g : M → ℍ[ℝ]}
    (hL : H.IsFlowLine (d.rep a) (gaugeTransform e' g (d'.rep b)) L) {κ : ℝ} (hκ : 0 < κ)
    (hκd : ∀ t (ψ : functionFields e), κ * ‖ψ‖ ≤ ‖frameGauge (H.frame t) (hL.1 t) ψ‖)
    (hadj : ∃ c, 0 ≤ c ∧ HasTestAdjoint hD hL.1 0 c)
    (hA : ∀ n, A n ∈ Prod.fst '' H.indexZeroSolutions d d' a b)
    (hdec : ∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ, ∀ n j w t i x,
      ‖e.iteratedDeriv w (formVelocity^[j + 1] (A n) t i) x‖ ≤ C j w * Real.exp (-δ * |t|))
    (huni : ∀ j w i, TendstoUniformly
      (fun n (p : ℝ × M) => e.iteratedDeriv w (formVelocity^[j] (A n) p.1 i) p.2)
      (fun p => e.iteratedDeriv w (formVelocity^[j] L p.1 i) p.2) atTop) :
    ∀ᶠ n in atTop, A n = L := by
  choose p hp hpA using hA
  exact eventually_eq_of_jets hD hK₂ hL (γ := fun n => gaugeTransform e' (p n).2 (d'.rep b))
    (fun n => hpA n ▸ (hp n).2.1) hκ hκd hadj hdec huni

end FarTopology.InstantonClosed
