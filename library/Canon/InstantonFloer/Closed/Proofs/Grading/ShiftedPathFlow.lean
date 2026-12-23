/-
The index of the operator of a constant rate as the flow along a path of shifted Hessians.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.RegularOpen
import Canon.InstantonFloer.Closed.Proofs.Grading.ScaledFlow
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.IndexCompletion

/-!
# Index and flow for a constant rate

Along a trajectory take the linearised operator less a constant `s` times the function.  Its index
is minus the spectral flow along every continuous path of shifted Hessians from one end of the
trajectory to the other which the shifts at the two ends reach without a kernel.

## Main results

* `FarTopology.InstantonClosed.exists_injective_shifted`: small shifts have no kernel.
* `FarTopology.InstantonClosed.isSpectralFlow_neg_index_path`: the index as a flow.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  (P : PerturbationFamily e) (π : P.Element)

omit [T2Space M] in
/-- The Hessian shifted by `δ` is the end shifted by `-δ` in both parts. -/
theorem shiftedEnd_eq_shiftedHessianEnd {c : Form M} (hc : IsConnection c) (δ : ℝ) :
    shiftedEnd P π δ hc = shiftedHessianEnd P π hc (-δ) (-δ) := by
  refine LinearMap.ext fun u => toPair_injective ?_
  simp only [shiftedEnd, shiftedHessianEnd, functionEnd, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.id_apply, End.one_apply, map_sub, map_add, map_smul]
  module

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] [IsManifold (𝓡 3) ∞ M] in
/-- A constant rate approaches itself. -/
theorem exists_rate_const (s : ℝ) : ∃ κ > 0, ∃ C, 0 ≤ C ∧
    (∀ t : ℝ, 0 ≤ t → |(fun _ : ℝ => s) t - s| ≤ C * Real.exp (-κ * t)) ∧
    ∀ t : ℝ, t ≤ 0 → |(fun _ : ℝ => s) t - s| ≤ C * Real.exp (κ * t) :=
  ⟨1, one_pos, 0, le_rfl, fun t _ => by simp, fun t _ => by simp⟩

/-- **Small shifts have no kernel** at a non-degenerate point unless they vanish in the
functions. -/
theorem exists_injective_shifted {c : Form M} (hc : IsConnection c)
    (hnd : IsNondegenerate P π c) : ∃ δ₀ > 0, ∀ p q : ℝ, p ≠ 0 → |p| ≤ δ₀ → |q| ≤ δ₀ →
      Function.Injective (shiftedHessianEnd P π hc p q) := by
  obtain ⟨μ, hμ, hbasis⟩ := exists_shiftedEndBasis P π hc hnd
  refine ⟨μ / 2, half_pos hμ, fun p q hp0 hp hq => (injective_iff_map_eq_zero _).2 fun v hv => ?_⟩
  obtain ⟨ι, b, ev, lam, hb, heig, hlam, -⟩ := hbasis p q (μ / 2) hp hq
  have hne : ∀ k, lam k ≠ 0 := fun k h0 => by
    rcases hlam k with h | h
    · exact hp0 (h.symm.trans h0)
    · rw [h0, abs_zero] at h
      linarith
  refine Completion.coe_injective _ ?_
  rw [Completion.coe_zero]
  refine b.repr.map_eq_zero_iff.1 (lp.ext (funext fun k => ?_))
  have h := (solvableOperator_shiftedHessianEnd (π := π) hc p q).isSymmetric (ev k) v
  rw [heig, hv, inner_zero_right, real_inner_smul_left] at h
  rw [HilbertBasis.repr_apply_apply, ← hb, toCompletion_apply, Completion.inner_coe,
    (mul_eq_zero.1 h).resolve_left (hne k)]
  rfl

/-- An injective Hessian stays injective under all small shifts. -/
theorem exists_injective_shifted_of_injective {c : Form M} (hc : IsConnection c)
    (hinj : Function.Injective (hessianEnd P π hc)) : ∃ δ₀ > 0, ∀ p q : ℝ, |p| ≤ δ₀ → |q| ≤ δ₀ →
      Function.Injective (shiftedHessianEnd P π hc p q) := by
  have h00 : shiftedHessianEnd P π hc 0 0 = hessianEnd P π hc := by simp [shiftedHessianEnd]
  obtain ⟨μ, hμ, hle⟩ := exists_pos_le_norm_shifted hc (h00.symm ▸ hinj)
  obtain ⟨C₀, hC₀, hP₀⟩ : ∃ C, 0 ≤ C ∧ ∀ u : PairFields e, ‖functionEnd u‖ ≤ C * ‖u‖ := by
    obtain ⟨C, hC⟩ := (isJetBounded_functionEnd (e := e)).exists_norm_le
    exact ⟨|C|, abs_nonneg C, fun u => (hC u).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg u))⟩
  obtain ⟨C₁, hC₁, hP₁⟩ : ∃ C, 0 ≤ C ∧ ∀ u : PairFields e, ‖formPart u‖ ≤ C * ‖u‖ := by
    obtain ⟨C, hC⟩ := (isJetBounded_formPart (e := e)).exists_norm_le
    exact ⟨|C|, abs_nonneg C, fun u => (hC u).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg u))⟩
  refine ⟨μ / (2 * (C₀ + C₁ + 1)), by positivity, fun p q hp hq =>
    (injective_iff_map_eq_zero _).2 fun u hu => ?_⟩
  have h1 := hle u
  rw [h00] at h1
  rw [shiftedHessianEnd, LinearMap.add_apply] at hu
  rw [eq_neg_of_add_eq_zero_left hu, norm_neg, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply] at h1
  have h2 := h1.trans ((norm_add_le _ _).trans (add_le_add (norm_smul_le p _) (norm_smul_le q _)))
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h2
  have h3 := h2.trans (add_le_add (mul_le_mul hp (hP₀ u) (norm_nonneg _) (by positivity))
    (mul_le_mul hq (hP₁ u) (norm_nonneg _) (by positivity)))
  have h4 : μ / (2 * (C₀ + C₁ + 1)) * (C₀ + C₁) ≤ μ / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  refine norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right (a := μ / 2) ?_ (half_pos hμ))
  nlinarith [mul_le_mul_of_nonneg_right h4 (norm_nonneg u)]

/-- The shifted Hessians move continuously in square mean with the connection and the shifts. -/
theorem eventually_norm_shiftedHessianEnd_sub_le {X : Type*} [TopologicalSpace X] {a b : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) {G : X → Form M} (hG : ∀ x, IsConnection (G x))
    (hc : ∀ i, Continuous fun p : X × M => G p.1 i p.2) (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ v : PairFields e,
      ‖shiftedHessianEnd P π (hG y) (a y) (b y) v - shiftedHessianEnd P π (hG x) (a x) (b x) v‖ ≤
        ε * ‖v‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_hessianEnd_sub_le P π
  obtain ⟨C₀, hP₀⟩ := (isJetBounded_functionEnd (e := e)).exists_norm_le
  obtain ⟨C₁, hP₁⟩ := (isJetBounded_formPart (e := e)).exists_norm_le
  have hρ : 0 < ε / 2 / (C + 1) := by positivity
  have h1 : Tendsto (fun y => |a y - a x| * C₀ + |b y - b x| * C₁) (𝓝 x) (𝓝 0) := by
    have h : Continuous fun y => |a y - a x| * C₀ + |b y - b x| * C₁ := by fun_prop
    simpa using h.tendsto x
  filter_upwards [eventually_forall_norm_sub_le hc x hρ,
    h1.eventually (eventually_le_nhds (half_pos hε))] with y hy hy1 v
  have he : shiftedHessianEnd P π (hG y) (a y) (b y) v -
      shiftedHessianEnd P π (hG x) (a x) (b x) v =
      (hessianEnd P π (hG y) v - hessianEnd P π (hG x) v) +
        ((a y - a x) • functionEnd v + (b y - b x) • formPart v) := by
    simp only [shiftedHessianEnd, LinearMap.add_apply, LinearMap.smul_apply, sub_smul]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add (hC (hG x) (hG y) _ hρ hy v)
    ((norm_add_le _ _).trans (add_le_add ((norm_smul_le _ _).trans
      (mul_le_mul_of_nonneg_left (hP₀ v) (norm_nonneg _)))
      ((norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (hP₁ v) (norm_nonneg _)))))).trans ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  have h : C * (ε / 2 / (C + 1)) ≤ ε / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h (norm_nonneg v),
    mul_le_mul_of_nonneg_right hy1 (norm_nonneg v)]

/-- The differences from a shifted Hessian along a continuous family of shifted Hessians are
symmetric terms of order zero that move continuously, and the family has a flow. -/
theorem exists_shiftedPathTerms {c : Form M} (hc : IsConnection c) (s : ℝ) {G : ℝ → Form M}
    (hG : ∀ t, IsConnection (G t)) (hGc : ∀ i, Continuous fun p : ℝ × M => G p.1 i p.2)
    {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) :
    (∃ L : ℝ → Completion (PairFields e) →L[ℝ] Completion (PairFields e), Continuous L ∧
      (∀ t x y, ⟪L t x, y⟫ = ⟪x, L t y⟫) ∧ ∀ t (u : PairFields e),
        L t (u : Completion (PairFields e)) =
          (shiftedHessianEnd P π (hG t) (a t) (b t) u : Completion (PairFields e)) -
            (shiftedHessianEnd P π hc s 0 u : Completion (PairFields e))) ∧
      ∃ n : ℤ, SpectralFlow.IsSpectralFlow
        (fun t => (shiftedHessianEnd P π (hG t) (a t) (b t)).toPMap ⊤) 0 1 n := by
  set T : ℝ → End ℝ (PairFields e) := fun t => shiftedHessianEnd P π (hG t) (a t) (b t)
  have hreg : ∀ t, SpectralFlow.RegularOperator (T t) := fun t =>
    (solvableOperator_shiftedHessianEnd (π := π) (hG t) (a t) (b t)).toRegularOperator
  have hJ : ∀ t, IsJetBounded (T t - shiftedHessianEnd P π hc s 0) := fun t => by
    rw [show T t - shiftedHessianEnd P π hc s 0 = (hessianEnd P π (hG t) - hessianEnd P π hc) +
      ((a t - s) • (functionEnd : End ℝ (PairFields e)) +
        b t • (formPart : End ℝ (PairFields e))) by
      simp only [T, shiftedHessianEnd, sub_smul, zero_smul, add_zero]
      abel]
    exact (isJetBounded_hessianEnd_sub hc P π (hG t)).add
      ((isJetBounded_functionEnd.smul _).add (isJetBounded_formPart.smul _))
  have hcont : ∀ t, ∀ ε > (0 : ℝ), ∀ᶠ r in 𝓝 t, ∀ v : PairFields e,
      ‖T r v - T t v‖ ≤ ε * ‖v‖ := fun t ε hε =>
    eventually_norm_shiftedHessianEnd_sub_le P π ha hb hG hGc t hε
  refine ⟨⟨fun t => (hJ t).extension, continuous_extension_of_eventually_le hJ fun t ε hε =>
      (hcont t ε hε).mono fun r hr v => by simpa [LinearMap.sub_apply] using hr v,
    fun t => IsJetBounded.inner_extension _ ((hreg t).isSymmetric.sub
      (solvableOperator_shiftedHessianEnd (π := π) hc s 0).isSymmetric),
    fun t u => by rw [IsJetBounded.extension_coe, LinearMap.sub_apply, Completion.coe_sub]⟩, ?_⟩
  exact SpectralFlow.exists_isSpectralFlow_of_regularOperator
    (S := PairFields e) (V := PairFields e) (T := T) (D := fun t => (T t).toPMap ⊤) zero_le_one
    LinearMap.id Function.injective_id (fun t _ μ => (Submodule.map_id _).symm)
    (fun t _ => hreg t) fun t _ ε hε => ((hcont t ε hε).filter_mono nhdsWithin_le_nhds).mono
      fun r hr v => (hr v).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hε.le)

/-- The segment between two shifted Hessians at one connection. -/
theorem regular_and_injective_segment {c c' : Form M} (hc : IsConnection c)
    (hc' : IsConnection c') (hcc : c' = c) (s x y u : ℝ)
    (hinj : Function.Injective (shiftedHessianEnd P π hc ((1 - u) * s + u * x) (u * y))) :
    SpectralFlow.RegularOperator
      ((1 - u) • shiftedHessianEnd P π hc s 0 + u • shiftedHessianEnd P π hc' x y) ∧
      Function.Injective ((1 - u) • shiftedHessianEnd P π hc s 0 +
        u • shiftedHessianEnd P π hc' x y : End ℝ (PairFields e)) := by
  subst hcc
  rw [show (1 - u) • shiftedHessianEnd P π hc s 0 + u • shiftedHessianEnd P π hc' x y =
    shiftedHessianEnd P π hc ((1 - u) * s + u * x) (u * y) by
      simp only [shiftedHessianEnd]
      module]
  exact ⟨(solvableOperator_shiftedHessianEnd hc _ _).toRegularOperator, hinj⟩

variable [ConnectedSpace M] {α β : Form M} {A : ℝ → Form M} (h : IsFlowLine P π α β A)
  (hα : IsConnection α) (hβ : IsConnection β) (hαn : IsNondegenerate P π α)
  (hβn : IsNondegenerate P π β) {s : ℝ}
  {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  (hB : IsZeroOrderPath hα (velocityTerm P π hα h.1 (fun _ => s) 0) B)
  (hm : Function.Injective (shiftedHessianEnd P π hα s 0))
  (hp : Function.Injective (shiftedHessianEnd P π hβ s 0))

include h hβ hαn hβn hB hm hp in
/-- **The index is minus the flow** along a path of shifted Hessians between the ends, where the
segments from the ends of the operator to those of the path have no kernel. -/
theorem isSpectralFlow_neg_index_path {G : ℝ → Form M} (hG : ∀ t, IsConnection (G t))
    (hGc : ∀ i, Continuous fun p : ℝ × M => G p.1 i p.2) (h0 : G 0 = α) (h1 : G 1 = β)
    {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hsegα : ∀ u ∈ Icc (0 : ℝ) 1,
      Function.Injective (shiftedHessianEnd P π hα ((1 - u) * s + u * a 0) (u * b 0)))
    (hsegβ : ∀ u ∈ Icc (0 : ℝ) 1,
      Function.Injective (shiftedHessianEnd P π hβ ((1 - u) * s + u * a 1) (u * b 1))) :
    SpectralFlow.IsSpectralFlow
      (fun t => (shiftedHessianEnd P π (hG t) (a t) (b t)).toPMap ⊤) 0 1
      (-Cylinder.index toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hα)) B) := by
  obtain ⟨κ, hκ, C, hBp', hBm'⟩ := exists_velocityTerm_sub_le h hα hβ hB (exists_rate_const s)
  obtain ⟨Bp, hBp, -⟩ := exists_shiftedEnd P π hα hβ hβn s 0 hp
  obtain ⟨Bm, hBm, -⟩ := exists_shiftedEnd P π hα hα hαn s 0 hm
  obtain ⟨E, K, hEc, hEs, hEi, hET, hKs, hK, hflow⟩ := exists_index_eq_neg_segmentFlow
    (solvableOperator_shiftedHessianEnd hα s 0) hm
    (solvableOperator_shiftedHessianEnd hβ s 0) hp (isSymmetric_extendedHessianEnd hα)
    (i := toCompletion) (fun _ => rfl) hBm hBp
    (tendsto_atBot_of_norm_sub_le hκ (hBm' Bm hBm))
    (tendsto_atTop_of_norm_sub_le hκ (hBp' Bp hBp))
  rw [hflow, neg_neg]
  obtain ⟨⟨L, hLc, hLs, hLT⟩, n, hn⟩ := exists_shiftedPathTerms P π hα s hG hGc ha hb
  rw [segmentFlow_eq_of_regular_path (S := PairFields e) hEc hEs hEi hET hKs hLc hLs
    (T' := fun t => shiftedHessianEnd P π (hG t) (a t) (b t))
    (fun t => (solvableOperator_shiftedHessianEnd (hG t) (a t) (b t)).toRegularOperator) hLT hK
    (fun u hu => regular_and_injective_segment P π hα (hG 0) h0 _ _ _ u (hsegα u hu))
    (fun u hu => regular_and_injective_segment P π hβ (hG 1) h1 _ _ _ u (hsegβ u hu)) hn]
  exact hn

include h hβ hαn hβn hB hm hp in
/-- **The index is minus the flow** of the Hessians shifted by `δ`. -/
theorem isSpectralFlow_neg_index_shifted {δ : ℝ}
    (hsegα : ∀ u ∈ Icc (0 : ℝ) 1,
      Function.Injective (shiftedHessianEnd P π hα ((1 - u) * s + u * -δ) (u * -δ)))
    (hsegβ : ∀ u ∈ Icc (0 : ℝ) 1,
      Function.Injective (shiftedHessianEnd P π hβ ((1 - u) * s + u * -δ) (u * -δ)))
    {γ : ℝ → Form M} (hγ : IsPath α β γ) :
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (γ t)) 0 1
      (-Cylinder.index toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hα)) B) := by
  refine SpectralFlow.IsSpectralFlow.map_of_eigenspace_eq (S := PairFields e) (V := Pair M)
    (toPair (e := e)) (toPair_injective (e := e))
    (T := fun t => (shiftedHessianEnd P π (hγ.2.2.1 t) (-δ) (-δ)).toPMap ⊤) (fun t μ => ?_)
    (isSpectralFlow_neg_index_path P π h hα hβ hαn hβn hB hm hp hγ.2.2.1
      (continuous_of_isPath hγ) hγ.1 hγ.2.1 continuous_const continuous_const hsegα hsegβ)
  rw [← shiftedEnd_eq_shiftedHessianEnd]
  exact eigenspace_shiftedHessian P π δ (hγ.2.2.1 t) μ

end FarTopology.InstantonClosed

end
