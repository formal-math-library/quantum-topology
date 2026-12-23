/-
The linearised equation at a rest point in higher orders.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.LinearOrders
import Canon.Lemmas.Analysis.SemilinearFlow.SinglesOut
import Canon.Lemmas.Analysis.SemilinearFlow.VelocitySolution

/-!
# Rest points in higher orders

At a non-degenerate rest point the linearised equation has exactly one bounded solution, in every
order of the scale of norms.

## Main results

* `SemilinearFlow.IsHyperbolicAt.isFlowLine`: the constant line.
* `SemilinearFlow.IsScaleField.singlesOut_const`: no conditions are needed near a rest point.
-/

open Filter Set UniformSpace
open SpectralFlow (SolvableOperator)
open scoped BoundedContinuousFunction

noncomputable section

namespace SemilinearFlow

/-- **The constant line** at a rest point. -/
theorem IsHyperbolicAt.isFlowLine {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {b : HilbertBasis ι ℝ H} {lam : ι → ℝ} {J : H →L[ℝ] H} {N : H → H} {x : H}
    (h : IsHyperbolicAt b lam J N x) : IsFlowLine b lam N x x fun _ => x where
  continuous := continuous_const
  isSolution k t := (hasDerivAt_const t _).congr_deriv (by rw [h.1 k, sub_self])
  tendsto_atBot := tendsto_const_nhds
  tendsto_atTop := tendsto_const_nhds

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : Module.End ℝ S}
  {hT : SolvableOperator T} {ι : Type*} {b : HilbertBasis ι ℝ (Completion S)} {lam : ι → ℝ}
  {U : Set (Completion S)} {N : ℕ → Completion S → Completion S}
  (h : IsScaleField hT b lam U N) {J : Completion S →L[ℝ] Completion S}
  (hJR : ∀ x, J (hT.inclusion x) = hT.inclusion (J x)) (hJ : IsCircleAction b lam J)
  (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|) (hJU : ∀ x ∈ U, J x ≠ 0)
  (hNJ : ∀ n θ, ∀ x ∈ U, rotate J θ x ∈ U ∧ N n (rotate J θ x) = rotate J θ (N n x)) {m : ℕ} {x : S}
  (hx : IsHyperbolicAt b lam J (N 0) (hT.embed m x)) (hxU : hT.embed m x ∈ U)

include h hJR hJ hfin hJU hNJ hx hxU

/-- **Near a non-degenerate rest point no conditions are needed**, in every order. -/
theorem IsScaleField.singlesOut_const (n : ℕ) {ι' : Type*} (l : Filter ι') :
    SinglesOut b lam J (N n) (.const ℝ (hT.embed (m + n) x)) l (fun _ _ => (0 : Fin 0 → ℝ)) 0 := by
  have hl := hx.isFlowLine
  have hon (g : ℝ →ᵇ Completion S) : ∃ v : ℝ →ᵇ Completion S,
      IsLinearSolution b lam J (N n) (fun _ => hT.embed (m + n) x) g v :=
    h.exists_isLinearSolution_order (p := fun _ => x) hl (fun _ => hxU) hxU hxU hJR hJ hfin hJU hNJ
      (fun g => (hx.existsUnique hfin g).exists) n g
  have hc : ⇑(.const ℝ (hT.embed (m + n) x) : ℝ →ᵇ Completion S) = fun _ => hT.embed (m + n) x :=
    rfl
  refine .of_existsUnique (fun g => ?_) (fun {w} hw => ?_) l
  · rw [hc]
    exact hon g
  rw [hc] at hw
  obtain ⟨z, τ, hz, hzw⟩ := h.exists_isLinearSolution_zero (p := fun _ => x) hl (fun _ => hxU) hxU
    hxU hJR hJ hfin hJU hNJ hw
  obtain ⟨z₀, -, z₁, -, -, -, hU, hl', -⟩ :=
    h.isFlowLine (v := fun _ => x) hl (fun _ => hxU) hxU hxU n
  simp only [map_zero] at hz
  have hz0 : z = 0 := (hx.existsUnique hfin 0).unique hz fun k t => by
    simpa using hasDerivAt_const t (0 : ℝ)
  have h2 (n : ℕ) (x : Completion S) : J ((hT.inclusion ^ n) x) = (hT.inclusion ^ n) (J x) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hJR, ih]
  refine hJ.eq_zero_of_smul (y := fun _ => hT.embed (m + n) x) hfin h.isOpen (h.contDiffOn n)
    (hNJ n) hl'.isSolution hU (norm_pos_iff.2 (hJU _ (hU 0))) (fun _ => le_rfl) hw
    (r := fun t => -τ t) fun t => hT.injective_inclusion_pow n ?_
  have h1 := hzw t
  rw [hz0, ← hT.inclusion_pow_embed m n, h2, BoundedContinuousFunction.coe_zero,
    Pi.zero_apply] at h1
  rw [map_smul, neg_smul]
  exact (neg_eq_of_add_eq_zero_left h1.symm).symm

end SemilinearFlow
