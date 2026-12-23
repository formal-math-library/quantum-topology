/-
The gradients of perturbations read in a frame of the manifold.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.GradientPath
import Canon.InstantonFloer.Closed.Proofs.Gluing.KernelOrbit
import Canon.InstantonFloer.Closed.Proofs.Gluing.ReadingForm
import Canon.InstantonFloer.Closed.Proofs.Gluing.RegularAdjoint
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.AbelianBounds
import Canon.Lemmas.TopologicalTheories.InstantonFloer.EnergyIdentity

/-!
# Readings by perturbations

A perturbation of the frame `e` is a function on the connections seen in any frame `f`, by the
components in `e`.  Its derivative in the square mean of `e` pairs with the variations in `f` by
the transposed components of its gradient.  That form is orthogonal to the orbits, the function
does not change under gauge transformations, the first order is uniform on all connections, and
at an irreducible connection every variation outside the orbit is paired positively by one
perturbation of a dense space.

## Main definitions

* `FarTopology.InstantonClosed.gradientReading`: the form.

## Main results

* `FarTopology.InstantonClosed.l2Inner_covDeriv_gradientReading`: orthogonality to the orbits.
* `FarTopology.InstantonClosed.exists_bound_gradientReading`: the uniform first order.
* `FarTopology.InstantonClosed.exists_gradientReading_pos`: the positive pairing.
* `FarTopology.InstantonClosed.isSmoothPath_smul_gradientReading`: along moving frames.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Module MeasureTheory Filter InstantonFloer.Closed

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- The gradient of a perturbation at the components of a connection, brought to the frame of the
connection by the transposed transition. -/
def gradientReading (P : PerturbationFamily e) (f : OrientedFrame o) (ρ : P.Element) (B : Form M) :
    Form M :=
  matForm (fun x => (f.transition e x).transpose) (P.gradient ρ (matForm (f.transition e) B))

variable (e) in
/-- A field of matrices moves across the pairing as its transpose. -/
theorem l2Inner_matForm_transpose (T : M → Matrix (Fin 3) (Fin 3) ℝ) (v b : Form M) :
    l2Inner e v (matForm (fun x => (T x).transpose) b) = l2Inner e (matForm T v) b := by
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [matForm, Matrix.transpose_apply, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right]
  exact Finset.sum_comm

variable [CompactSpace M] [T2Space M]

/-- A smooth path of connections has smooth gradients. -/
theorem isSmoothPath_gradient [ConnectedSpace M] (P : PerturbationFamily e) (ρ : P.Element)
    {A : ℝ → Form M}
    (hA : IsSmoothPath A) (hc : ∀ t, IsConnection (A t)) :
    IsSmoothPath fun t => P.gradient ρ (A t) := by
  rintro a ⟨t₀, x₀⟩
  let φ : ContDiffBump t₀ := ⟨1, 2, one_pos, one_lt_two⟩
  have hA' : ∀ t, IsConnection (φ t • A t) := fun t => (hc t).smul (φ t)
  have hp : IsBddPairPath e fun t => ((0 : M → ℍ[ℝ]), φ t • A t - 0) := by
    have h := isBddPairPath_of_mem_sections (e := e) (mem_sections_of_eq_zero
      (R := |t₀| + 2) (u := fun t => φ t • ((0 : M → ℍ[ℝ]), A t))
      ⟨isSmoothPairPath_smul (u := fun t => ((0 : M → ℍ[ℝ]), A t)) ⟨contMDiff_const, hA⟩
        φ.contDiff, fun t x => ⟨by simp, fun i => by simp [((hc t) i).2 x]⟩⟩
      fun t ht => by
        rw [φ.zero_of_le_dist (by
          rw [Real.dist_eq]
          show (2 : ℝ) ≤ |t - t₀|
          linarith [abs_sub_abs_le_abs_sub t t₀]), zero_smul])
    simpa [Prod.smul_mk] using h
  have hg := isBddPairPath_toPair isConnection_trivial
    (isBddFieldPath_gradient P isConnection_trivial hA' hp ρ).1
  refine ((hg.smooth_snd a) (t₀, x₀)).congr_of_eventuallyEq ?_
  have hφ : ∀ᶠ p in 𝓝 (t₀, x₀), (p : ℝ × M).1 ∈ Metric.closedBall t₀ φ.rIn :=
    continuousAt_fst.eventually_mem (Metric.closedBall_mem_nhds _ φ.rIn_pos)
  filter_upwards [hφ] with p hp'
  rw [toPair_formField, φ.one_of_mem_closedBall hp', one_smul]

/-- A gradient is orthogonal to all covariant derivatives. -/
theorem covAdjoint_gradient_eq_zero (P : PerturbationFamily e) (ρ : P.Element) {A : Form M}
    (hA : IsConnection A) : covAdjoint e A (P.gradient ρ A) = 0 := by
  have hg := P.isConnection_gradient ρ hA
  refine covAdjoint_eq_zero_of_forall_l2Inner hA hg fun ξ hξ hre => ?_
  have h0 : P.gradient P.zero A = 0 := funext fun a => funext fun x => by
    simp [PerturbationFamily.gradient, PerturbationFamily.zero]
  have heq : P.gradient ρ A =
      (1 : ℝ) • vectorField P ρ A + (-1 : ℝ) • vectorField P P.zero A := by
    simp [vectorField, h0]
  rw [heq, l2Inner_add_smul_left e
    (fun a => (isConnection_vectorField P ρ hA a).1.continuous)
    (fun a => (isConnection_vectorField P P.zero hA a).1.continuous)
    (fun a => (contMDiff_covDeriv e hA hξ a).continuous),
    l2Inner_vectorField_covDeriv P ρ hA hξ hre, l2Inner_vectorField_covDeriv P P.zero hA hξ hre]
  ring

variable (P : PerturbationFamily e) (f : OrientedFrame o) (ρ : P.Element)

omit [CompactSpace M] [T2Space M] in
/-- The form is smooth and imaginary. -/
theorem isConnection_gradientReading {B : Form M} (hB : IsConnection B) :
    IsConnection (gradientReading P f ρ B) := fun a => by
  have hg := P.isConnection_gradient ρ (isConnection_matForm f e hB)
  refine ⟨?_, fun x => by
    simp [gradientReading, matForm, Fin.sum_univ_three, (hg 0).2 x, (hg 1).2 x, (hg 2).2 x]⟩
  exact contMDiff_finsetSum (t := Finset.univ) fun c _ =>
    (contMDiff_transition f e c a).smul (hg c).1

/-- **The form is orthogonal to the orbit.** -/
theorem l2Inner_covDeriv_gradientReading {B : Form M} (hB : IsConnection B) {ψ : M → ℍ[ℝ]}
    (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) :
    l2Inner e (covDeriv f B ψ) (gradientReading P f ρ B) = 0 := by
  have hBe := isConnection_matForm f e hB
  rw [gradientReading, l2Inner_matForm_transpose, ← covDeriv_matForm]
  exact l2Inner_covDeriv_eq_zero e hBe (P.isConnection_gradient ρ hBe)
    (covAdjoint_gradient_eq_zero P ρ hBe) hψ

omit [CompactSpace M] [T2Space M] in
/-- **The function is invariant under the gauge transformations seen in the frame.** -/
theorem eval_matForm_gaugeTransform {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) {B : Form M}
    (hB : IsConnection B) :
    P.eval ρ (matForm (f.transition e) (gaugeTransform f g B)) =
      P.eval ρ (matForm (f.transition e) B) := by
  rw [← gaugeTransform_matForm,
    perturbation_eval_gaugeTransform P ρ hg (isConnection_matForm f e hB)]

omit [T2Space M] in
/-- **The first order is uniform**: over the frames with bounded components the form is bounded
and Lipschitz for the supremum, and it is the derivative of the function up to a square. -/
theorem exists_bound_gradientReading (Λ : ℝ) : ∃ C, 0 ≤ C ∧ ∀ g : OrientedFrame o,
    (∀ x a b, |g.transition e x a b| ≤ Λ) → ∀ B, IsConnection B →
      (∀ a x, ‖gradientReading P g ρ B a x‖ ≤ C) ∧
      ∀ b (R : ℝ), IsConnection b → 0 ≤ R → (∀ a x, ‖b a x‖ ≤ R) →
        (∀ a x, ‖gradientReading P g ρ (B + b) a x - gradientReading P g ρ B a x‖ ≤ C * R) ∧
        |P.eval ρ (matForm (g.transition e) (B + b)) - P.eval ρ (matForm (g.transition e) B) -
          l2Inner e b (gradientReading P g ρ B)| ≤ C * R ^ 2 := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (Manifold.frameVolume e.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  obtain ⟨K₀, hK₀⟩ := P.exists_norm_gradient_le
  obtain ⟨K, hK0, hK⟩ := exists_norm_gradient_sub_le_sup P
  have hn : 0 ≤ P.norm ρ := tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
  set vol := (Manifold.frameVolume e.toFun).real univ
  set c := 3 * |Λ|
  refine ⟨c * |K₀ * P.norm ρ| + (K * P.norm ρ) * c * c * (1 + 3 * vol), by positivity,
    fun g hg B hB => ?_⟩
  have hvol : 0 ≤ vol := measureReal_nonneg
  have hmat : ∀ (T : M → Matrix (Fin 3) (Fin 3) ℝ) (V : Form M) (S : ℝ),
      (∀ x a b, |T x a b| ≤ |Λ|) → (∀ a x, ‖V a x‖ ≤ S) → ∀ a x, ‖matForm T V a x‖ ≤ c * S :=
    fun T V S hT hV a x => ((norm_matForm_le (hT x) V a).trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun b _ => hV b x) (abs_nonneg Λ))).trans_eq (by simp [c]; ring)
  have hT : ∀ x a b, |g.transition e x a b| ≤ |Λ| := fun x a b =>
    (hg x a b).trans (le_abs_self Λ)
  have hT' : ∀ x a b, |(g.transition e x).transpose a b| ≤ |Λ| := fun x a b => hT x b a
  have hBe := isConnection_matForm g e hB
  refine ⟨fun a x => ?_, fun b R hb hR0 hbR => ?_⟩
  · refine (hmat _ _ _ hT' (fun a x => (hK₀ ρ _ hBe a x).trans (le_abs_self _)) a x).trans ?_
    exact le_add_of_nonneg_right (by positivity)
  set be := matForm (g.transition e) b
  have hbe : IsConnection be := isConnection_matForm g e hb
  have hbeR : ∀ a x, ‖be a x‖ ≤ c * R := hmat _ _ _ hT hbR
  have hlip : ∀ r : ℝ, |r| ≤ 1 → ∀ a x,
      ‖P.gradient ρ (matForm (g.transition e) B + r • be) a x -
        P.gradient ρ (matForm (g.transition e) B) a x‖ ≤ K * P.norm ρ * (c * R) := by
    intro r hr a x
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hε' : 0 < ε / (K * P.norm ρ + 1) := by positivity
    refine (hK ρ _ (r • be) (c * R + ε / (K * P.norm ρ + 1)) hBe (hbe.smul r) (by positivity)
      (fun a x => ?_) a x).trans ?_
    · rw [Pi.smul_apply, Pi.smul_apply, norm_smul, Real.norm_eq_abs]
      exact ((mul_le_of_le_one_left (norm_nonneg _) hr).trans (hbeR a x)).trans
        (le_add_of_nonneg_right hε'.le)
    · rw [mul_add]
      refine add_le_add le_rfl ?_
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
  refine ⟨fun a x => ?_, ?_⟩
  · simp only [gradientReading, matForm_add]
    rw [show ∀ p q : Form M, p a x - q a x = (p - q) a x from fun _ _ => rfl, ← matForm_sub]
    have h1 := hlip 1 (by simp)
    simp only [one_smul] at h1
    refine (hmat _ _ _ hT' h1 a x).trans ?_
    rw [show c * (K * P.norm ρ * (c * R)) = K * P.norm ρ * c * c * R by ring]
    refine mul_le_mul_of_nonneg_right ?_ hR0
    exact le_add_of_nonneg_of_le (by positivity)
      (le_mul_of_one_le_right (by positivity) (by linarith))
  set Be := matForm (g.transition e) B
  set G := P.gradient ρ Be
  rw [gradientReading, l2Inner_matForm_transpose, matForm_add]
  have hd : ∀ r : ℝ, HasDerivAt (fun r : ℝ => P.eval ρ (Be + r • be) - r * l2Inner e be G)
      (l2Inner e (P.gradient ρ (Be + r • be)) be - l2Inner e be G) r := fun r =>
    ((hasDerivAt_eval_line P ρ hBe hbe r).sub
      ((hasDerivAt_id r).mul_const (l2Inner e be G))).congr_deriv (by simp)
  have hbd : ∀ r ∈ Icc (0 : ℝ) 1,
      ‖l2Inner e (P.gradient ρ (Be + r • be)) be - l2Inner e be G‖ ≤
        3 * (K * P.norm ρ * (c * R)) * (c * R) * vol := fun r hr => by
    have hG₁ := P.isConnection_gradient ρ (hBe.add (hbe.smul r))
    have hG := P.isConnection_gradient ρ hBe
    rw [l2Inner_comm e be G, Real.norm_eq_abs]
    refine le_of_eq_of_le (congrArg abs ?_) (abs_l2Inner_le (by positivity)
      (fun a x => hlip r (abs_le.2 ⟨by linarith [hr.1], hr.2⟩) a x) hbeR)
    have h := l2Inner_add_smul_left e (fun a => (hG₁ a).1.continuous)
      (fun a => (hG a).1.continuous) (fun a => (hbe a).1.continuous) 1 (-1)
    rw [one_mul, neg_one_mul, ← sub_eq_add_neg] at h
    rw [← h]
    refine congrArg (fun z => l2Inner e z be) (funext fun a => funext fun x => ?_)
    simp [sub_eq_add_neg, G]
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ => (hd r).hasDerivWithinAt) hbd (convex_Icc 0 1) (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one)
  simp only [one_smul, zero_smul, add_zero, one_mul, zero_mul, sub_zero, norm_one, mul_one,
    Real.norm_eq_abs] at hm
  rw [show P.eval ρ (Be + be) - P.eval ρ Be - l2Inner e be G =
    P.eval ρ (Be + be) - l2Inner e be G - P.eval ρ Be by ring]
  refine hm.trans ?_
  rw [show 3 * (K * P.norm ρ * (c * R)) * (c * R) * vol =
    K * P.norm ρ * c * c * (3 * vol) * R ^ 2 by ring]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg R)
  exact le_add_of_nonneg_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity))

omit ρ in
/-- **A variation outside the orbit at an irreducible connection is paired positively** by a
perturbation of a dense space. -/
theorem exists_gradientReading_pos [ConnectedSpace M] (Q : PerturbationSpace e) {B w : Form M}
    (hB : IsConnection B) (hirr : IsIrreducible f B) (hw : IsConnection w)
    (hpure : ¬∃ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ ∧ (∀ x, (ψ x).re = 0) ∧
      w = covDeriv f B ψ) :
    ∃ ρ : Q.toPerturbationFamily.Element,
      0 < l2Inner e w (gradientReading Q.toPerturbationFamily f ρ B) := by
  classical
  have hBe := isConnection_matForm f e hB
  set we := matForm (f.transition e) w
  obtain ⟨i, hi⟩ : ∃ i, l2Inner e (Q.grad i (matForm (f.transition e) B)) we ≠ 0 := by
    by_contra! h
    obtain ⟨ξ, hξ, hre, hcov⟩ := exists_covDeriv_eq_of_orthogonal_gradients e Q hBe
      ((isIrreducible_matForm_iff f B).2 hirr) (isConnection_matForm f e hw) h
    refine hpure ⟨ξ, hξ, hre, ?_⟩
    rw [← matForm_transition_symm f e w, ← hcov, ← covDeriv_matForm, matForm_transition_symm]
  set c := l2Inner e (Q.grad i (matForm (f.transition e) B)) we with hc
  set σ : Q.toPerturbationFamily.Element := ⟨Pi.single i c,
    summable_of_ne_finset_zero (s := {i}) fun j hj => by
      simp [Pi.single_eq_of_ne (Finset.notMem_singleton.1 hj)]⟩
  have hgrad : Q.toPerturbationFamily.gradient σ (matForm (f.transition e) B) =
      c • Q.grad i (matForm (f.transition e) B) := funext fun a => funext fun x => by
    show ∑' j, (Pi.single i c : ℕ → ℝ) j • Q.grad j (matForm (f.transition e) B) a x = _
    rw [tsum_eq_single i fun j hj => by simp [Pi.single_eq_of_ne hj]]
    simp
  refine ⟨σ, ?_⟩
  rw [gradientReading, l2Inner_matForm_transpose, hgrad, l2Inner_comm e]
  simp only [l2Inner, Pi.smul_apply, real_inner_smul_left, ← Finset.mul_sum, integral_const_mul]
  exact mul_self_pos.2 hi

/-- **Along a smooth path of frames and connections** the form times a cut-off is a smooth
path. -/
theorem isSmoothPath_smul_gradientReading [ConnectedSpace M] {F : ℝ → OrientedFrame o}
    (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b) {A : ℝ → Form M}
    (hA : IsSmoothPath A) (hc : ∀ t, IsConnection (A t)) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    IsSmoothPath fun t => χ t • gradientReading P (F t) ρ (A t) := fun a => by
  have hT := contMDiff_transition_path_inv hF
  have hg := isSmoothPath_gradient P ρ
    (A := fun t => matForm ((F t).transition e) (A t))
    (fun i => contMDiff_finsetSum fun b _ => (hT i b).smul (hA b))
    fun t => isConnection_matForm (F t) e (hc t)
  exact (hχ.contMDiff.comp contMDiff_fst).smul
    (contMDiff_finsetSum (t := Finset.univ) fun b _ => (hT b a).smul (hg b))

end FarTopology.InstantonClosed

end
