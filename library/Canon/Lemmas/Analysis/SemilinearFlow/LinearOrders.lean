/-
The linearised equation along a flow line in higher orders.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.DetectedCokernel
import Canon.Lemmas.Analysis.SemilinearFlow.FlowVariation
import Canon.Lemmas.Analysis.SemilinearFlow.OrderZero
import Canon.Lemmas.Analysis.SemilinearFlow.SmoothSolutions

/-!
# Linearised equations in higher orders

Bounded solutions of linear equations gain orders on a scale of norms.  So the linearised equation
along a flow line can be solved in every order if it can be solved in order zero, and up to motions
along the circles it has the same solutions in all orders.

## Main results

* `SemilinearFlow.IsScaleField.exists_isLinearSolution_order`: the equation can be solved.
* `SemilinearFlow.IsScaleField.exists_isLinearSolution_zero`,
  `SemilinearFlow.IsScaleField.exists_isLinearSolution_lift`: its solutions in order zero and in
  order `n`.
-/

open Filter Set Topology UniformSpace
open FarTopology.InstantonClosed.Cylinder (IsBddSmooth IsSolution)
open SpectralFlow (SolvableOperator)
open scoped BoundedContinuousFunction RealInnerProductSpace ContDiff

noncomputable section

namespace SemilinearFlow.IsScaleField

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : Module.End ℝ S}
  {hT : SolvableOperator T} {ι : Type*} {b : HilbertBasis ι ℝ (Completion S)} {lam : ι → ℝ}
  {U : Set (Completion S)} {N : ℕ → Completion S → Completion S}
  (h : IsScaleField hT b lam U N) {m : ℕ} {p : ℝ → S} {x x' : Completion S}
  (hy : IsFlowLine b lam (N 0) x x' fun t => hT.embed m (p t)) (hyU : ∀ t, hT.embed m (p t) ∈ U)
  (hx : x ∈ U) (hx' : x' ∈ U) {J : Completion S →L[ℝ] Completion S}
  (hJR : ∀ x, J (hT.inclusion x) = hT.inclusion (J x))

include hJR in
private theorem apply_inclusion_pow (n : ℕ) (x : Completion S) :
    J ((hT.inclusion ^ n) x) = (hT.inclusion ^ n) (J x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, hJR, ih, mul_apply_eq_comp]

include h hy hyU hx hx' hJR

/-- The term of the linearised equation in an order, where the circles are made stable as in order
zero. -/
private theorem exists_orderTerm (n : ℕ) : ∃ L L' : ℝ →ᵇ (Completion S →L[ℝ] Completion S),
    (∀ t, L t = linearTerm J (N 0) (hT.embed m (p t))) ∧
    (∀ t x, (hT.inclusion ^ n) (L' t x) = L t ((hT.inclusion ^ n) x)) ∧
    ∀ t x, L' t x = fderiv ℝ (N n) (hT.embed (m + n) (p t)) x +
      ⟪J (hT.embed m (p t)), (hT.inclusion ^ n) x⟫ • J (hT.embed (m + n) (p t)) := by
  obtain ⟨L, hL, hLB⟩ := h.exists_linearTerm_lift hy hyU hx hx' hJR n
  obtain ⟨L₀, hL₀, hLB₀⟩ := h.exists_linearTerm_lift hy hyU hx hx' hJR 0
  obtain ⟨C, hC⟩ := (hL 0).exists_bound
  obtain ⟨C₀, hC₀⟩ := (hL₀ 0).exists_bound
  have h0 (t : ℝ) : L₀ t = linearTerm J (N 0) (hT.embed m (p t)) := by
    ext1 x
    exact hLB₀ t x
  refine ⟨.ofNormedAddCommGroup L₀ (hL₀ 0).continuous C₀ hC₀,
    .ofNormedAddCommGroup L (hL 0).continuous C hC, h0, fun t x => (hLB t x).trans ?_,
    fun t x => hT.injective_inclusion_pow n ((hLB t x).trans ?_)⟩
  · exact congrArg (fun A => A ((hT.inclusion ^ n) x)) (h0 t).symm
  · have h1 : hT.embed (m + n) (p t) ∈ U := (h.isFlowLine hy hyU hx hx' n).choose_spec.2
      |>.choose_spec.2.2.2.1 t
    rw [map_add, h.inclusion_pow_fderiv n h1, hT.inclusion_pow_embed, map_smul,
      ← apply_inclusion_pow hJR, hT.inclusion_pow_embed]
    rfl

variable (hJ : IsCircleAction b lam J) (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|)
  (hJU : ∀ x ∈ U, J x ≠ 0)
  (hNJ : ∀ n θ, ∀ x ∈ U, rotate J θ x ∈ U ∧ N n (rotate J θ x) = rotate J θ (N n x))

include hJ hfin hJU hNJ

/-- The circles may be made stable as in order zero or as in order `n`. -/
private theorem exists_add_smul (n : ℕ) (i j : Bool) {g : ℝ → Completion S}
    {v : ℝ →ᵇ Completion S} :
    let κ : Bool → ℝ → Completion S →L[ℝ] ℝ := fun i t =>
      if i then innerSL ℝ (J (hT.embed m (p t))) ∘L hT.inclusion ^ n
      else innerSL ℝ (J (hT.embed (m + n) (p t)))
    IsSolution b lam (fun t => g t - (fderiv ℝ (N n) (hT.embed (m + n) (p t)) (v t) +
      κ i t (v t) • J (hT.embed (m + n) (p t)))) v →
    ∃ (w : ℝ →ᵇ Completion S) (τ : ℝ → ℝ),
      (∀ t, w t = v t + τ t • J (hT.embed (m + n) (p t))) ∧
      IsSolution b lam (fun t => g t - (fderiv ℝ (N n) (hT.embed (m + n) (p t)) (w t) +
        κ j t (w t) • J (hT.embed (m + n) (p t)))) w := by
  intro κ hv
  obtain ⟨z, hz, z', hz', -, -, hU, hl, hb⟩ := h.isFlowLine hy hyU hx hx' n
  have hJn := apply_inclusion_pow hJR
  have hlow {k : ℕ} (hk : ∃ K ⊆ U, IsCompact K ∧ ∀ t, hT.embed (m + k) (p t) ∈ K) :
      ∃ a > 0, ∀ t, a ≤ ‖J (hT.embed (m + k) (p t))‖ := by
    obtain ⟨K, hKU, hK, hyK⟩ := hk
    obtain ⟨a, ha, haK⟩ := exists_le_norm_apply hK fun x hx => hJU x (hKU hx)
    exact ⟨a, ha, fun t => haK _ (hyK t)⟩
  obtain ⟨a₀, ha₀, h0⟩ := hlow (k := 0) (h.exists_isCompact hy hyU hx hx' 0)
  obtain ⟨a₁, ha₁, h1⟩ := hlow (h.exists_isCompact hy hyU hx hx' n)
  have hκ (i : Bool) : IsBddSmooth 0 (κ i) := by
    cases i
    · exact ((hb 0).map J).map (innerSL ℝ)
    · exact ((h.isBddFieldPath hy hyU hx hx' m 0).map J).map
        ((ContinuousLinearMap.compL ℝ (Completion S) (Completion S) ℝ).flip (hT.inclusion ^ n) ∘L
          innerSL ℝ)
  choose C hC using fun i => (hκ i).exists_bound
  obtain ⟨A, hA⟩ := ((hb 0).map J).exists_bound
  refine hJ.exists_isSolution_add_smul hfin h.isOpen ((h.contDiffOn n).differentiableOn (by simp))
    (hNJ n) hl.continuous hl.isSolution hU (hκ i).continuous (hκ j).continuous
    (a := min (a₀ ^ 2) (a₁ ^ 2)) (by positivity) hA (C := max (C i) (C j))
    (fun t => ⟨(hC i t).trans (le_max_left _ _), (hC j t).trans (le_max_right _ _)⟩)
    (fun t => ?_) hv
  cases j
  · refine (min_le_right _ _).trans ((pow_le_pow_left₀ ha₁.le (h1 t) 2).trans_eq ?_)
    exact (real_inner_self_eq_norm_sq _).symm
  · refine (min_le_left _ _).trans ((pow_le_pow_left₀ ha₀.le (h0 t) 2).trans_eq ?_)
    refine (real_inner_self_eq_norm_sq _).symm.trans ?_
    show _ = ⟪J (hT.embed m (p t)), (hT.inclusion ^ n) (J (hT.embed (m + n) (p t)))⟫
    rw [← hJn, hT.inclusion_pow_embed]
    rfl

/-- **The linearised equation in higher orders**: if it can be solved in order zero, then in every
order. -/
theorem exists_isLinearSolution_order (hs : ∀ g : ℝ →ᵇ Completion S, ∃ v : ℝ →ᵇ Completion S,
      IsLinearSolution b lam J (N 0) (fun t => hT.embed m (p t)) g v) (n : ℕ)
    (g : ℝ →ᵇ Completion S) : ∃ v : ℝ →ᵇ Completion S,
      IsLinearSolution b lam J (N n) (fun t => hT.embed (m + n) (p t)) g v := by
  obtain ⟨ρ, hρ⟩ := exists_inner_inclusion_pow (hT := hT) h.exists_eigenvector n
  obtain ⟨L, L', hL, hLL, hL'⟩ := h.exists_orderTerm hy hyU hx hx' hJR n
  obtain ⟨v, hv⟩ := hs ((hT.inclusion ^ n).compLeftContinuousBounded ℝ g)
  obtain ⟨v', -, hv'⟩ := exists_isSolution_order hfin (hT.injective_inclusion_pow n) hρ hLL
    (f := g) (v := v) (by
      simp only [hL]
      exact hv)
  simp only [hL'] at hv'
  obtain ⟨w, -, -, hw⟩ := h.exists_add_smul hy hyU hx hx' hJR hJ hfin hJU hNJ n true false hv'
  exact ⟨w, hw⟩

/-- **Solutions of a higher order** are solutions in order zero, up to motions along the circles. -/
theorem exists_isLinearSolution_zero {n : ℕ} {g : ℝ → Completion S} {w : ℝ →ᵇ Completion S}
    (hw : IsLinearSolution b lam J (N n) (fun t => hT.embed (m + n) (p t)) g w) :
    ∃ (v : ℝ →ᵇ Completion S) (τ : ℝ → ℝ), IsLinearSolution b lam J (N 0)
        (fun t => hT.embed m (p t)) (fun t => (hT.inclusion ^ n) (g t)) v ∧
      ∀ t, v t = (hT.inclusion ^ n) (w t) + τ t • J (hT.embed m (p t)) := by
  obtain ⟨ρ, hρ⟩ := exists_inner_inclusion_pow (hT := hT) h.exists_eigenvector n
  obtain ⟨L, L', hL, hLL, hL'⟩ := h.exists_orderTerm hy hyU hx hx' hJR n
  obtain ⟨v, τ, hv, h1⟩ := h.exists_add_smul hy hyU hx hx' hJR hJ hfin hJU hNJ n false true hw
  have h2 : IsSolution b lam (fun t => g t - L' t (v t)) v := by
    simp only [hL']
    exact h1
  refine ⟨(hT.inclusion ^ n).compLeftContinuousBounded ℝ v, τ, fun k t => ?_, fun t => ?_⟩
  · have h3 := (h2 k t).const_mul (ρ k)
    simp only [← hρ] at h3
    refine h3.congr_deriv ?_
    rw [mul_sub, mul_left_comm, ← hρ, ← hρ, map_sub, hLL, hL]
    rfl
  · rw [ContinuousLinearMap.compLeftContinuousBounded_apply, hv, map_add, map_smul,
      ← apply_inclusion_pow hJR, hT.inclusion_pow_embed]

/-- **Solutions in order zero** are solutions in every order, up to motions along the circles. -/
theorem exists_isLinearSolution_lift {v : ℝ →ᵇ Completion S}
    (hv : IsLinearSolution b lam J (N 0) (fun t => hT.embed m (p t)) (fun _ => 0) v) (n : ℕ) :
    ∃ (w : ℝ →ᵇ Completion S) (τ : ℝ → ℝ),
      IsLinearSolution b lam J (N n) (fun t => hT.embed (m + n) (p t)) (fun _ => 0) w ∧
      ∀ t, (hT.inclusion ^ n) (w t) = v t + τ t • J (hT.embed m (p t)) := by
  obtain ⟨ρ, hρ⟩ := exists_inner_inclusion_pow (hT := hT) h.exists_eigenvector n
  obtain ⟨L, L', hL, hLL, hL'⟩ := h.exists_orderTerm hy hyU hx hx' hJR n
  obtain ⟨z, hz, h1⟩ := exists_isSolution_order hfin (hT.injective_inclusion_pow n) hρ hLL
    (f := 0) (v := v) (by simpa [IsLinearSolution, hL] using hv)
  simp only [hL'] at h1
  obtain ⟨w, τ, hw, h2⟩ := h.exists_add_smul hy hyU hx hx' hJR hJ hfin hJU hNJ n true false h1
  refine ⟨w, τ, h2, fun t => ?_⟩
  rw [hw, map_add, map_smul, hz, ← apply_inclusion_pow hJR, hT.inclusion_pow_embed]

end SemilinearFlow.IsScaleField
