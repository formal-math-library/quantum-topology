/-
The perturbations whose critical points are all non-degenerate are open and dense among the small
ones.
-/
import Canon.InstantonFloer.Closed.Proofs.Compact.CoulombSlice
import Canon.InstantonFloer.Closed.Proofs.Compact.CriticalOrbit
import Canon.InstantonFloer.Closed.Proofs.Generic.LocalNull
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.Embedding
import Canon.Lemmas.TopologicalTheories.InstantonClosed.SmallReducible
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Span.Slice
import Canon.Lemmas.TopologicalTheories.InstantonFloer.FlowGauge
import Canon.Lemmas.TopologicalTheories.InstantonFloer.TrajectoryQuantum
import Canon.Lemmas.InstantonFloer.Closed.GradientCovariance
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Non-degenerate critical points are generic

A sequence of degenerate critical points has, after gauge transformations and along a subsequence,
a limit with a unit element of the kernel of its Hessian.  So the perturbations whose critical
points are all non-degenerate form an open set.  Near a small perturbation finitely many of the
given cylinder functions pair non-degenerately with all the kernels, and then the parameters with
a degenerate critical point are null, so the set is dense among the small perturbations.

The compactness of the critical sets is a hypothesis here.

## Main results

* `FarTopology.InstantonClosed.exists_kernel_limit`: limits of unit elements of kernels.
* `FarTopology.InstantonClosed.isOpen_nondegenerate`: openness.
* `FarTopology.InstantonClosed.exists_finite_span`: finitely many functions span every kernel.
* `FarTopology.InstantonClosed.exists_norm_sub_lt_nondegenerate`: density.
* `FarTopology.InstantonClosed.exists_isOpen_nondegenerate`: both, as wanted for admissibility.
-/

open Set Module MeasureTheory Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

section Family

omit [T2Space M] in
/-- The square norm of a field of a form. -/
theorem norm_formField_sq {b : Form M} (hb : IsConnection b) :
    ‖formField e b hb‖ ^ 2 = l2Inner e b b := by
  rw [← real_inner_self_eq_norm_sq, inner_formField_formField hb hb]

variable (P : PerturbationFamily e)

omit [T2Space M] in
/-- A form killed by the Hessian gives an element of the kernel. -/
theorem hessianEnd_formField_eq_zero_iff (π : P.Element) {A b : Form M} (hA : IsConnection A)
    (hb : IsConnection b) :
    hessianEnd P π hA (formField e b hb) = 0 ↔ hessian P π A (0, b) = 0 := by
  rw [← toPair_injective.eq_iff, toPair_hessianEnd, map_zero, toPair_formField]

omit [T2Space M] in
/-- A unit multiple of a non-zero form in a kernel. -/
theorem exists_unit_kernel (π : P.Element) {A b : Form M} (hA : IsConnection A)
    (hb : IsConnection b) (hb0 : b ≠ 0) (hker : hessian P π A (0, b) = 0) :
    ∃ c, IsConnection c ∧ hessian P π A (0, c) = 0 ∧ l2Inner e c c = 1 ∧
      ∀ ν : Form M, IsConnection ν → l2Inner e ν b = 0 → l2Inner e ν c = 0 := by
  set z := formField e b hb
  have hz0 : z ≠ 0 := fun h => hb0 <|
    eq_zero_of_l2Inner_self_eq_zero (fun a => (hb a).1.continuous) (by
      rw [← norm_formField_sq hb, show formField e b hb = 0 from h, norm_zero,
        zero_pow two_ne_zero])
  set s : ℝ := ‖z‖⁻¹
  have hc : IsConnection (s • b) := hb.smul s
  have hsz : formField e (s • b) hc = s • z := toPair_injective <| by
    rw [map_smul, toPair_formField, toPair_formField, Prod.smul_mk, smul_zero]
  refine ⟨s • b, hc, ?_, ?_, fun ν hν h => ?_⟩
  · rw [← hessianEnd_formField_eq_zero_iff P π hA hc, hsz, map_smul,
      (hessianEnd_formField_eq_zero_iff P π hA hb).2 hker, smul_zero]
  · rw [← norm_formField_sq hc, hsz, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hz0), one_pow]
  · rw [← inner_formField_formField hν hc, hsz, real_inner_smul_right,
      inner_formField_formField hν hb, h, mul_zero]

/-- A degenerate critical point has a unit form in the kernel of its Hessian. -/
theorem exists_unit_kernel_of_degenerate (π : P.Element) {A : Form M}
    (hA : A ∈ criticalSet P π) (hdeg : ¬ IsNondegenerate P π A) :
    ∃ c, IsConnection c ∧ hessian P π A (0, c) = 0 ∧ l2Inner e c c = 1 := by
  simp only [IsNondegenerate, not_forall] at hdeg
  obtain ⟨u, hu, hker, hne⟩ := hdeg
  have hne2 : u.2 ≠ 0 := fun h => hne ⟨h, by
    have h1 : hessian P π A (u.1, 0) = 0 := by rw [← h]; exact hker
    rw [hessian_function_pair hA.1] at h1
    exact congrArg Prod.snd h1⟩
  obtain ⟨c, hc, hck, hc1, -⟩ := exists_unit_kernel P π hA.1 hu.2.2 hne2
    (hessian_snd_eq_zero P π hA hu hker)
  exact ⟨c, hc, hck, hc1⟩

omit [T2Space M] [CompactSpace M] in
/-- A unit form in the kernel makes a connection degenerate. -/
theorem not_isNondegenerate_of_kernel (π : P.Element) {A c : Form M} (hc : IsConnection c)
    (hker : hessian P π A (0, c) = 0) (h1 : l2Inner e c c = 1) : ¬ IsNondegenerate P π A :=
  fun h => by
    have hz : c = 0 := (h (0, c) ⟨contMDiff_const, fun _ => by simp, hc⟩ hker).1
    simp [hz, l2Inner] at h1

omit [T2Space M] in
/-- **Kernels move with the gauge**, with their pairings with the gradients. -/
theorem exists_conj_kernel (π : P.Element) {A b : Form M} {g : M → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup M) (hA : IsConnection A) (hb : IsConnection b)
    (hker : hessian P π A (0, b) = 0) :
    ∃ c, IsConnection c ∧ hessian P π (gaugeTransform e g A) (0, c) = 0 ∧
      l2Inner e c c = l2Inner e b b ∧
      ∀ i, l2Inner e (P.grad i (gaugeTransform e g A)) c = l2Inner e (P.grad i A) b := by
  have hu : IsSmoothPair ((0, b) : Pair M) := ⟨contMDiff_const, fun _ => by simp, hb⟩
  have hinner : ∀ (ν ν' : Form M), l2Inner e (fun a x => star (g x) * ν a x * g x)
      (fun a x => star (g x) * ν' a x * g x) = l2Inner e ν ν' := fun ν ν' => by
    simp only [l2Inner, inner_star_mul_mul (mul_star_of_mem_gaugeGroup hg _)
      (star_mul_of_mem_gaugeGroup hg _)]
  refine ⟨fun a x => star (g x) * b a x * g x, (hu.gaugeConj hg).2.2, ?_, hinner b b, fun i => ?_⟩
  · have h := hessian_gaugeTransform P π hg hA hu
    rw [hker] at h
    simpa [Pi.zero_def, Prod.zero_eq_mk] using h
  · rw [P.grad_gaugeTransform hg hA i]
    exact hinner _ _

/-- Degeneracy is kept by gauge transformations. -/
theorem not_isNondegenerate_gaugeTransform (π : P.Element) {A : Form M} {g : M → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup M) (hA : A ∈ criticalSet P π) (hdeg : ¬ IsNondegenerate P π A) :
    ¬ IsNondegenerate P π (gaugeTransform e g A) := by
  obtain ⟨b, hb, hker, h1⟩ := exists_unit_kernel_of_degenerate P π hA hdeg
  obtain ⟨c, hc, hck, hc1, -⟩ := exists_conj_kernel P π hg hA.1 hb hker
  exact not_isNondegenerate_of_kernel P π hc hck (hc1.trans h1)

omit [T2Space M] in
/-- A form bounded in the supremum is small in square mean. -/
theorem exists_norm_formField_le_sup : ∃ K : ℝ, 0 ≤ K ∧ ∀ {b : Form M} (hb : IsConnection b)
    (ρ : ℝ), 0 ≤ ρ → (∀ a x, ‖b a x‖ ≤ ρ) → ‖formField e b hb‖ ≤ K * ρ := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  set V := (Manifold.frameVolume e.toFun).real univ
  refine ⟨Real.sqrt (3 * V), Real.sqrt_nonneg _, fun {b} hb ρ hρ h => ?_⟩
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [norm_formField_sq hb, mul_pow, Real.sq_sqrt (by positivity)]
  have h2 : ∀ x, ∑ a, ⟪b a x, b a x⟫ ≤ 3 * ρ ^ 2 := fun x => by
    simp only [real_inner_self_eq_norm_sq, Fin.sum_univ_three]
    linarith [pow_le_pow_left₀ (norm_nonneg _) (h 0 x) 2,
      pow_le_pow_left₀ (norm_nonneg _) (h 1 x) 2, pow_le_pow_left₀ (norm_nonneg _) (h 2 x) 2]
  calc l2Inner e b b
      ≤ ∫ _ : M, 3 * ρ ^ 2 ∂Manifold.frameVolume e.toFun :=
        integral_mono ((continuous_finsetSum _ fun a _ =>
          (hb a).1.continuous.inner (hb a).1.continuous).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)) (integrable_const _) h2
    _ = 3 * V * ρ ^ 2 := by rw [integral_const, smul_eq_mul]; ring

/-- **A limit of unit forms in kernels.**  If the perturbations and, uniformly, the connections
converge, a subsequence of unit forms in the kernels converges in square mean to a unit form in
the kernel at the limit. -/
theorem exists_kernel_limit (π₀ : P.Element) {α : Form M} (hα : IsConnection α)
    {π : ℕ → P.Element} (hπ : Tendsto π atTop (𝓝 π₀)) {A : ℕ → Form M}
    (hA : ∀ n, IsConnection (A n))
    (hlim : ∀ ρ > 0, ∀ᶠ n in atTop, ∀ a x, ‖A n a x - α a x‖ ≤ ρ)
    {b : ℕ → Form M} (hb : ∀ n, IsConnection (b n))
    (hker : ∀ n, hessian P (π n) (A n) (0, b n) = 0) (hnorm : ∀ n, l2Inner e (b n) (b n) = 1) :
    ∃ (φ : ℕ → ℕ) (c : Form M) (hc : IsConnection c), StrictMono φ ∧
      hessian P π₀ α (0, c) = 0 ∧ l2Inner e c c = 1 ∧
      Tendsto (fun n => formField e (b (φ n)) (hb (φ n))) atTop (𝓝 (formField e c hc)) := by
  set H := hessianEnd P π₀ hα
  have hS := solvableOperator_hessianEnd P π₀ hα
  obtain ⟨K, hK0, hK⟩ := exists_norm_gradientDerivEnd_le_norm P
  obtain ⟨C, hC0, hC⟩ := exists_norm_hessianEnd_sub_le P π₀
  set z := fun n => formField e (b n) (hb n)
  have hz1 : ∀ n, ‖z n‖ = 1 := fun n => by
    rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, one_pow,
      norm_formField_sq (hb n), hnorm n]
  have hHz : Tendsto (fun n => H (z n)) atTop (𝓝 0) := by
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    have hρ : 0 < ε / (2 * (C + 1)) := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((hlim _ hρ).and
      ((Metric.tendsto_nhds.1 hπ) (ε / (2 * (K + 1))) (by positivity)))
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨hn1, hn2⟩ := hN n hn
    rw [dist_eq_norm] at hn2
    rw [dist_zero_right]
    have h0 : hessianEnd P (π n) (hA n) (z n) = 0 :=
      (hessianEnd_formField_eq_zero_iff P (π n) (hA n) (hb n)).2 (hker n)
    have h1 : ‖hessianEnd P π₀ (hA n) (z n)‖ ≤ K * (ε / (2 * (K + 1))) := by
      have h2 := hessianEnd_sub_element P π₀ (π n) (hA n) (z n)
      rw [h0, sub_zero] at h2
      rw [h2]
      refine (hK _ _ _).trans ?_
      rw [hz1 n, mul_one, norm_sub_rev]
      exact mul_le_mul_of_nonneg_left hn2.le hK0
    have h3 : ‖hessianEnd P π₀ (hA n) (z n) - H (z n)‖ ≤ C * (ε / (2 * (C + 1))) := by
      simpa [hz1 n] using hC hα (hA n) _ hρ hn1 (z n)
    have h4 : K * (ε / (2 * (K + 1))) < ε / 2 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]
      nlinarith
    have h5 : C * (ε / (2 * (C + 1))) ≤ ε / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    have h6 := norm_sub_le (hessianEnd P π₀ (hA n) (z n))
      (hessianEnd P π₀ (hA n) (z n) - H (z n))
    rw [sub_sub_cancel] at h6
    linarith
  obtain ⟨B, hB⟩ := hHz.norm.bddAbove_range
  obtain ⟨φ, hφ, hcau⟩ := hS.exists_cauchySeq_subseq (max 1 B) z
    (fun n => (hz1 n).trans_le (le_max_left _ _))
    (fun n => (hB ⟨n, rfl⟩).trans (le_max_right _ _))
  have hweak : ∀ v, Tendsto (fun n => ⟪z (φ n), H v⟫) atTop (𝓝 0) := fun v => by
    have h := (hHz.comp hφ.tendsto_atTop).inner (𝕜 := ℝ) (tendsto_const_nhds (x := v))
    simp only [inner_zero_left] at h
    exact h.congr fun n => hS.isSymmetric (z (φ n)) v
  obtain ⟨w, hw⟩ := hS.exists_tendsto 0 (z ∘ φ) hcau fun v => by simpa using hweak v
  have hc : IsConnection (toPair w).2 := (isSmoothPair_toPair w).2.2
  set y := formField e (toPair w).2 hc
  have hwy : w = y := by
    set r := w - y
    have hr2 : (toPair r).2 = 0 := by simp [r, y, toPair_formField]
    have hn : ∀ (d : Form M) (hd : IsConnection d), ⟪formField e d hd, r⟫ = 0 := fun d hd => by
      rw [inner_formField, hr2]
      simp [l2Inner]
    have h1 : ⟪w, r⟫ = 0 :=
      tendsto_nhds_unique (hw.inner tendsto_const_nhds) (by simp [z, hn])
    have h2 : ⟪r, r⟫ = 0 := by
      rw [inner_sub_left, h1, hn _ hc, sub_zero]
    exact sub_eq_zero.1 (inner_self_eq_zero.1 h2)
  have hHw : H w = 0 := inner_self_eq_zero (𝕜 := ℝ) |>.1 <| by
    rw [hS.isSymmetric w (H w)]
    exact tendsto_nhds_unique (hw.inner tendsto_const_nhds) (hweak (H w))
  rw [hwy] at hw hHw
  refine ⟨φ, _, hc, hφ, (hessianEnd_formField_eq_zero_iff P π₀ hα hc).1 hHw, ?_, hw⟩
  rw [← norm_formField_sq hc]
  have h := tendsto_nhds_unique hw.norm (tendsto_const_nhds.congr fun n => (hz1 (φ n)).symm)
  rw [h, one_pow]

/-- Jets that tend to zero make connections converge uniformly. -/
theorem eventually_sup_le_of_jets [ConnectedSpace M] {A : ℕ → Form M} {α : Form M}
    (hA : ∀ n, IsConnection (A n)) (hα : IsConnection α)
    (h : ∀ m a, Tendsto (fun n => jetNorm e.toFun m (A n a - α a)) atTop (𝓝 0)) {ρ : ℝ}
    (hρ : 0 < ρ) : ∀ᶠ n in atTop, ∀ a x, ‖A n a x - α a x‖ ≤ ρ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_jetNorm (V := ℍ[ℝ]) e.isFrame finrank_euclideanSpace_fin
  refine eventually_all.2 fun a => ?_
  filter_upwards [(h 2 a).eventually (Iic_mem_nhds (show (0 : ℝ) < ρ / (C + 1) by positivity))]
    with n hn x
  refine (hC _ ((hA n a).1.sub (hα a).1) x).trans
    ((mul_le_mul_of_nonneg_left (mem_Iic.1 hn) hC0).trans ?_)
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

variable
  (hcpt : ∀ (π : ℕ → P.Element) (π₀ : P.Element) (A : ℕ → Form M), Tendsto π atTop (𝓝 π₀) →
    (∀ n, A n ∈ criticalSet P (π n)) → ∃ (φ : ℕ → ℕ) (g : ℕ → M → ℍ[ℝ]) (α : Form M),
      StrictMono φ ∧ (∀ n, g n ∈ gaugeGroup M) ∧ α ∈ criticalSet P π₀ ∧
        ∀ m a, Tendsto
          (fun n => jetNorm e.toFun m (gaugeTransform e (g n) (A (φ n)) a - α a)) atTop (𝓝 0))

include hcpt in
/-- **Non-degeneracy of all critical points is open.** -/
theorem isOpen_nondegenerate [ConnectedSpace M] :
    IsOpen {π : P.Element | ∀ A ∈ criticalSet P π, IsNondegenerate P π A} := by
  rw [← isClosed_compl_iff, ← isSeqClosed_iff_isClosed]
  intro π π₀ hmem hlim
  simp only [mem_compl_iff, mem_ofPred_eq, not_forall] at hmem ⊢
  choose A hA hdeg using hmem
  obtain ⟨φ, g, α, hφ, hg, hα, hjets⟩ := hcpt π π₀ A hlim hA
  have hB : ∀ n, gaugeTransform e (g n) (A (φ n)) ∈ criticalSet P (π (φ n)) := fun n =>
    gaugeTransform_mem_criticalSet P _ (hg n) (hA (φ n))
  choose b hb hbk hb1 using fun n => exists_unit_kernel_of_degenerate P _ (hB n)
    (not_isNondegenerate_gaugeTransform P _ (hg n) (hA (φ n)) (hdeg (φ n)))
  obtain ⟨-, c, hc, -, hck, hc1, -⟩ := exists_kernel_limit P π₀ hα.1
    (hlim.comp hφ.tendsto_atTop) (fun n => (hB n).1)
    (fun ρ hρ => eventually_sup_le_of_jets (fun n => (hB n).1) hα.1 hjets hρ) hb hbk hb1
  exact ⟨α, hα, not_isNondegenerate_of_kernel P π₀ hc hck hc1⟩

/-- The perturbation with one coefficient, equal to one. -/
def unitElement (i : ℕ) : P.Element :=
  ⟨Pi.single i 1, summable_of_ne_finset_zero (s := {i}) fun j hj => by
    simp [Finset.notMem_singleton.1 hj]⟩

omit [T2Space M] [CompactSpace M] in
/-- Its gradient is that of the cylinder function. -/
theorem gradient_unitElement (i : ℕ) (A : Form M) :
    P.gradient (unitElement P i) A = P.grad i A := by
  funext a x
  show ∑' j, (Pi.single i (1 : ℝ) : ℕ → ℝ) j • P.grad j A a x = _
  rw [tsum_eq_single i fun j hj => by simp [hj]]
  simp

include hcpt in
/-- **Finitely many cylinder functions span the kernels** at all critical points, if all do. -/
theorem exists_finite_span [ConnectedSpace M] (π₀ : P.Element)
    (hspan : ∀ α ∈ criticalSet P π₀, ∀ b, IsConnection b → hessian P π₀ α (0, b) = 0 →
      (∀ i, l2Inner e (P.grad i α) b = 0) → b = 0) :
    ∃ N : ℕ, ∀ α ∈ criticalSet P π₀, ∀ b, IsConnection b → hessian P π₀ α (0, b) = 0 →
      (∀ i < N, l2Inner e (P.grad i α) b = 0) → b = 0 := by
  by_contra hcon
  push Not at hcon
  choose A hA b hb hbk hborth hb0 using hcon
  choose c hc hck hc1 hcorth using fun N => exists_unit_kernel P π₀ (hA N).1 (hb N) (hb0 N) (hbk N)
  obtain ⟨φ, g, α, hφ, hg, hα, hjets⟩ := hcpt (fun _ => π₀) π₀ A tendsto_const_nhds hA
  set B := fun n => gaugeTransform e (g n) (A (φ n))
  have hB : ∀ n, IsConnection (B n) := fun n => isConnection_gaugeTransform e (hg n) (hA _).1
  choose d hd hdk hd1 hdgrad using fun n =>
    exists_conj_kernel P π₀ (hg n) (hA (φ n)).1 (hc (φ n)) (hck (φ n))
  have hsup := fun ρ (hρ : 0 < ρ) => eventually_sup_le_of_jets hB hα.1 hjets hρ
  obtain ⟨ψ, w, hw, hψ, hwk, hw1, hwlim⟩ := exists_kernel_limit P π₀ hα.1
    (π := fun _ => π₀) tendsto_const_nhds hB hsup hd hdk fun n => (hd1 n).trans (hc1 (φ n))
  obtain ⟨K, hK0, hK⟩ := exists_norm_gradientField_sub_le P
  obtain ⟨K', hK'0, hK'⟩ := exists_norm_formField_le_sup (e := e)
  have horth : ∀ i, l2Inner e (P.grad i α) w = 0 := fun i => by
    set η := unitElement P i
    have hgrad : Tendsto (fun n => gradientField P (hB (ψ n)) η) atTop
        (𝓝 (gradientField P hα.1 η)) := by
      refine Metric.tendsto_atTop.2 fun ε hε => ?_
      set ρ := ε / (K * ‖η‖ * K' + 1)
      have hρ : 0 < ρ := by positivity
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hψ.tendsto_atTop.eventually (hsup ρ hρ))
      refine ⟨N, fun n hn => ?_⟩
      rw [dist_eq_norm]
      refine ((hK η (hB (ψ n)) hα.1 (isConnection_sub (hB _) hα.1)).trans
        (mul_le_mul_of_nonneg_left (hK' _ ρ hρ.le (hN n hn)) (by positivity))).trans_lt ?_
      rw [← mul_assoc, mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [mul_nonneg (mul_nonneg hK0 (norm_nonneg η)) hK'0]
    have hval : ∀ {A' b' : Form M} (hA' : IsConnection A') (hb' : IsConnection b'),
        ⟪gradientField P hA' η, formField e b' hb'⟫ = l2Inner e (P.grad i A') b' :=
      fun {A' b'} hA' hb' => by
        rw [← gradient_unitElement]
        exact inner_formField_formField (P.isConnection_gradient η hA') hb'
    have hlim := hgrad.inner (𝕜 := ℝ) hwlim
    simp only [hval] at hlim
    refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
    filter_upwards [(hφ.comp hψ).tendsto_atTop.eventually (eventually_gt_atTop i)] with n hn
    rw [hdgrad (ψ n) i]
    exact (hcorth _ _ (P.isGradient i _ (hA _).1).1 (hborth _ i hn)).symm
  have hwz := hspan α hα w hw hwk horth
  simp [hwz, l2Inner] at hw1

omit [T2Space M] in
/-- The derivatives in the supremum bound the jet norms. -/
theorem exists_jetNorm_le_of_sup (m : ℕ) : ∃ V : ℝ, 0 ≤ V ∧ ∀ (f : M → ℍ[ℝ]) (δ : ℝ), 0 ≤ δ →
    (∀ w : List (Fin 3), w.length ≤ m → ∀ x, ‖e.iteratedDeriv w f x‖ ≤ δ) →
      jetNorm e.toFun m f ≤ V * δ := by
  refine ⟨4 ^ m * meanNorm e.toFun (fun _ : M => (1 : ℝ)),
    mul_nonneg (by positivity) ENNReal.toReal_nonneg, fun f δ hδ h => ?_⟩
  rw [mul_assoc]
  refine jetNorm_le_of_forall_word fun w hw => ?_
  rw [mul_comm]
  exact meanNorm_le_mul e.isFrame continuous_const hδ fun x => by simpa using h w hw x

/-- **A countable cover of a set of connections** by neighbourhoods in the jets. -/
theorem exists_countable_cover {S : Set (Form M)} (hS : ∀ A ∈ S, IsConnection A) (m : S → ℕ)
    {ρ : S → ℝ} (hρ : ∀ α, 0 < ρ α) :
    ∃ T : Set S, T.Countable ∧ ∀ β : S, ∃ α ∈ T, ∀ a,
      jetNorm e.toFun (m α) (β.1 a - α.1 a) ≤ ρ α := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  set Φ : S → List (Fin 3) × Fin 3 → C(M, ℍ[ℝ]) := fun α p =>
    ⟨e.iteratedDeriv p.1 (α.1 p.2), (e.contMDiff_iteratedDeriv p.1 (hS _ α.2 p.2).1).continuous⟩
  choose V hV0 hV using fun α : S => exists_jetNorm_le_of_sup (e := e) (m α)
  set δ : S → ℝ := fun α => ρ α / (V α + 1)
  have hδ : ∀ α, 0 < δ α := fun α => div_pos (hρ α) (by linarith [hV0 α])
  set U : S → Set (List (Fin 3) × Fin 3 → C(M, ℍ[ℝ])) := fun α =>
    ⋂ p ∈ (List.finite_length_le (Fin 3) (m α)).prod (finite_univ (α := Fin 3)) |>.toFinset,
      {y | dist (y p) (Φ α p) < δ α}
  have hU : ∀ α, IsOpen (U α) := fun α => isOpen_biInter_finset fun p _ =>
    isOpen_lt ((continuous_apply p).dist continuous_const) continuous_const
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable U hU
  refine ⟨T, hT, fun β => ?_⟩
  have hmem : Φ β ∈ ⋃ α, U α :=
    mem_iUnion.2 ⟨β, mem_iInter₂.2 fun p _ => by simpa using hδ β⟩
  rw [← hTU] at hmem
  obtain ⟨α, hα, hβ⟩ := mem_iUnion₂.1 hmem
  refine ⟨α, hα, fun a => (hV α _ _ (hδ α).le fun w hw x => ?_).trans ?_⟩
  · have h := mem_iInter₂.1 hβ (w, a) (by simp [hw])
    have hd := congrFun (iteratedDeriv_add e w (f := β.1 a - α.1 a)
      ((hS _ β.2 a).1.sub (hS _ α.2 a).1) (hS _ α.2 a).1) x
    simp only [Pi.sub_apply, sub_add_cancel] at hd
    rw [eq_sub_of_add_eq hd.symm]
    refine le_trans ?_ (le_of_lt h)
    rw [← dist_eq_norm]
    exact ContinuousMap.dist_apply_le_dist (f := Φ β (w, a)) (g := Φ α (w, a)) x
  · simp only [δ]
    rw [mul_div_assoc', div_le_iff₀ (by linarith [hV0 α])]
    nlinarith [hρ α]

variable [ConnectedSpace M]
  (hslice : ∀ (π : P.Element), ∀ α ∈ criticalSet P π, ∀ ε > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ m : ℕ,
    ∀ A : Form M, IsConnection A → (∀ a, jetNorm e.toFun m (A a - α a) ≤ ρ) →
      ∃ g ∈ gaugeGroup M, covAdjoint e α (gaugeTransform e g A - α) = 0 ∧
        HasCBound e 1 ε (gaugeTransform e g A - α))

include hcpt hslice in
/-- **Non-degeneracy is dense** where the gradients span the kernels. -/
theorem exists_norm_sub_lt_nondegenerate (π₀ : P.Element)
    (hspan : ∀ α ∈ criticalSet P π₀, ∀ b, IsConnection b → hessian P π₀ α (0, b) = 0 →
      (∀ i, l2Inner e (P.grad i α) b = 0) → b = 0) {r : ℝ} (hr : 0 < r) :
    ∃ π : P.Element, ‖π - π₀‖ < r ∧ ∀ A ∈ criticalSet P π, IsNondegenerate P π A := by
  obtain ⟨N, hN⟩ := exists_finite_span P hcpt π₀ hspan
  set η : Fin N → P.Element := fun i => unitElement P i
  set Θ := parameterMap P η
  choose ε hε hnull using fun α : criticalSet P π₀ => exists_null_degenerate P π₀ α.2 η
    fun b hb hk ho => hN α α.2 b hb hk fun i hi => by
      simpa [η, gradient_unitElement] using ho ⟨i, hi⟩
  choose ρ hρ m hgauge using fun α : criticalSet P π₀ => hslice π₀ α α.2 (ε α) (hε α)
  obtain ⟨T, hT, hcover⟩ := exists_countable_cover (fun A (hA : A ∈ criticalSet P π₀) => hA.1) m
    (ρ := fun α => ρ α / 2) fun α => half_pos (hρ α)
  have hΘ : Continuous Θ := Θ.continuous_of_finiteDimensional
  obtain ⟨t, ht, hnear⟩ : ∃ t > 0, ∀ s : EuclideanSpace ℝ (Fin N), ‖s‖ < t →
      ∀ A ∈ criticalSet P (π₀ + Θ s), ∃ α ∈ T, ‖s‖ < ε α ∧ ∃ g ∈ gaugeGroup M,
        ∀ a, jetNorm e.toFun (m α) (gaugeTransform e g A a - α.1 a) ≤ ρ α := by
    by_contra hcon
    push Not at hcon
    choose s hs A hA hfar using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity)
    have hs0 : Tendsto s atTop (𝓝 0) := squeeze_zero_norm (fun n => (hs n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨φ, g, α₀, hφ, hg, hα₀, hjets⟩ := hcpt (fun n => π₀ + Θ (s n)) π₀ A
      (by simpa using tendsto_const_nhds.add ((hΘ.tendsto 0).comp hs0)) hA
    obtain ⟨α, hαT, hαd⟩ := hcover ⟨α₀, hα₀⟩
    have h1 : ∀ᶠ n in atTop, ‖s (φ n)‖ < ε α := (hφ.tendsto_atTop.eventually
      (hs0.norm.eventually (gt_mem_nhds (by simpa using hε α))))
    have h2 : ∀ᶠ n in atTop, ∀ a,
        jetNorm e.toFun (m α) (gaugeTransform e (g n) (A (φ n)) a - α₀ a) ≤ ρ α / 2 :=
      eventually_all.2 fun a => (hjets (m α) a).eventually (Iic_mem_nhds (half_pos (hρ α)))
    obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
    obtain ⟨a, ha⟩ := hfar (φ n) α hαT hn1 (g n) (hg n)
    refine ha.not_ge ?_
    have hc := fun a => (isConnection_gaugeTransform e (hg n) (hA (φ n)).1 a).1
    rw [← sub_add_sub_cancel _ (α₀ a) (α.1 a)]
    refine (jetNorm_add_le e.isFrame _ ((hc a).sub (hα₀.1 a).1)
      ((hα₀.1 a).1.sub (α.2.1 a).1)).trans ?_
    exact (add_le_add (hn2 a) (hαd a)).trans_eq (add_halves _)
  set bad : Set (EuclideanSpace ℝ (Fin N)) := ⋃ α ∈ T,
    {s | ∃ A, IsNearCritical P α.1 η π₀ (ε α) A s ∧ ¬ IsNondegenerate P (π₀ + Θ s) A}
  have hbad : volume bad = 0 :=
    (measure_biUnion_null_iff hT).2 fun α _ => hnull α π₀ (by simpa using hε α)
  obtain ⟨t', ht', hball⟩ := Metric.tendsto_nhds_nhds.1 (hΘ.tendsto 0) r hr
  obtain ⟨s, hs, hsb⟩ : ∃ s ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (min t t'), s ∉ bad := by
    by_contra hcon
    push Not at hcon
    exact (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin N)) (lt_min ht ht')).ne'
      (measure_mono_null hcon hbad)
  rw [mem_ball_zero_iff, lt_min_iff] at hs
  refine ⟨π₀ + Θ s, by simpa using hball (by simpa using hs.2), fun A hA => ?_⟩
  by_contra hdeg
  obtain ⟨α, hα, hsε, g, hg, hj⟩ := hnear s hs.1 A hA
  have hA' := gaugeTransform_mem_criticalSet P _ hg hA
  obtain ⟨g', hg', hco, hbd⟩ := hgauge α _ hA'.1 hj
  exact hsb (mem_iUnion₂.2 ⟨α, hα, _, ⟨gaugeTransform_mem_criticalSet P _ hg' hA', hsε, hco, hbd⟩,
    not_isNondegenerate_gaugeTransform P _ hg' hA'
      (not_isNondegenerate_gaugeTransform P _ hg hA hdeg)⟩)

end Family

variable (P : PerturbationSpace e)

/-- **The gradients span the kernels** at the critical points of a small perturbation. -/
theorem eq_zero_of_orthogonal_kernel [ConnectedSpace M] {π : P.Element}
    (hsmall : HasOnlyTrivialReducible P.toPerturbationFamily π) {α : Form M}
    (hα : α ∈ criticalSet P.toPerturbationFamily π) {b : Form M} (hb : IsConnection b)
    (hker : hessian P.toPerturbationFamily π α (0, b) = 0)
    (h0 : ∀ i, l2Inner e (P.grad i α) b = 0) : b = 0 := by
  by_cases hirr : IsIrreducible e α
  · obtain ⟨ξ, hξ, hξre, hξb⟩ := exists_covDeriv_eq_of_orthogonal_gradients e P hα.1 hirr hb h0
    have hu : IsSmoothPair ((ξ, 0) : Pair M) := ⟨hξ, hξre, isConnection_trivial⟩
    have hu' : hessianEnd P.toPerturbationFamily π hα.1 (ofPair e (ξ, 0) hu) =
        formField e b hb := toPair_injective <| by
      rw [toPair_hessianEnd, toPair_ofPair, toPair_formField, hessian_function_pair hα.1, hξb]
    refine eq_zero_of_l2Inner_self_eq_zero (e := e) (fun a => (hb a).1.continuous) ?_
    rw [← inner_formField_formField hb hb]
    nth_rewrite 1 [← hu']
    rw [(solvableOperator_hessianEnd P.toPerturbationFamily π hα.1).isSymmetric,
      (hessianEnd_formField_eq_zero_iff P.toPerturbationFamily π hα.1 hb).2 hker, inner_zero_right]
  · obtain ⟨g, hg, rfl⟩ := hsmall.2.2 α hα hirr
    by_contra hb0
    obtain ⟨c, hc, hck, hc1, -⟩ := exists_unit_kernel P.toPerturbationFamily π hα.1 hb hb0 hker
    have hdeg := not_isNondegenerate_gaugeTransform P.toPerturbationFamily π
      (star_mem_gaugeGroup hg) hα
      (not_isNondegenerate_of_kernel P.toPerturbationFamily π hc hck hc1)
    rw [← gaugeTransform_mul e hg (star_mem_gaugeGroup hg),
      funext fun x => mul_star_of_mem_gaugeGroup hg x] at hdeg
    have h00 : gaugeTransform e (fun _ => (1 : ℍ[ℝ])) 0 = (0 : Form M) := by
      funext a x
      simp [gaugeTransform, OrientedFrame.deriv, Manifold.frameDeriv, mfderiv_const]
      exact mul_zero _
    rw [h00] at hdeg
    exact hdeg hsmall.2.1

/-- **Non-degeneracy is open and dense near zero** on an integral homology three-sphere: an open
set of perturbations with zero in its closure, with all critical points non-degenerate. -/
theorem exists_isOpen_nondegenerate (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hcpt : ∀ (π : ℕ → P.Element) (π₀ : P.Element) (A : ℕ → Form M), Tendsto π atTop (𝓝 π₀) →
      (∀ n, A n ∈ criticalSet P.toPerturbationFamily (π n)) →
      ∃ (φ : ℕ → ℕ) (g : ℕ → M → ℍ[ℝ]) (α : Form M),
        StrictMono φ ∧ (∀ n, g n ∈ gaugeGroup M) ∧ α ∈ criticalSet P.toPerturbationFamily π₀ ∧
          ∀ m a, Tendsto
            (fun n => jetNorm e.toFun m (gaugeTransform e (g n) (A (φ n)) a - α a)) atTop (𝓝 0)) :
    ∃ G : Set P.Element, IsOpen G ∧ (0 : P.Element) ∈ closure G ∧
      ∀ π ∈ G, ∀ A ∈ criticalSet P.toPerturbationFamily π,
        IsNondegenerate P.toPerturbationFamily π A := by
  have : ConnectedSpace M := hM.2.2.2.2.1
  obtain ⟨r, hr, hsmall⟩ := exists_pos_isSmall hM (P := P.toPerturbationFamily)
  obtain ⟨r₀, h0r, h0⟩ := hsmall 0 (by
    rw [PerturbationFamily.norm, P.toPerturbationFamily.tsum_weight_zero]
    exact hr)
  refine ⟨_, isOpen_nondegenerate P.toPerturbationFamily hcpt,
    Metric.mem_closure_iff.2 fun δ hδ => ?_,
    fun π hπ => hπ⟩
  obtain ⟨π, hπ, hnd⟩ := exists_norm_sub_lt_nondegenerate P.toPerturbationFamily hcpt
    (fun π α hα ε hε => by
      obtain ⟨ρ, hρ, h⟩ := exists_coulombGauge hα hε
      exact ⟨ρ, hρ, 3, h⟩)
    0 (fun α hα b hb hk ho => eq_zero_of_orthogonal_kernel P (h0 0 h0r) hα hb hk ho) hδ
  exact ⟨π, hnd, by simpa [dist_eq_norm, norm_sub_rev] using hπ⟩

end FarTopology.InstantonClosed
