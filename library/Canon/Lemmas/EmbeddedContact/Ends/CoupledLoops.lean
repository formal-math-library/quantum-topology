/-
Coupled equations of loops in the plane.
-/
import Canon.Lemmas.EmbeddedContact.Ends.LoopModes
import Canon.Lemmas.EmbeddedContact.Ends.LoopSystem

/-!
# Coupled loops

The operators `l⁻¹ (i ∂ₜ + S)` of several loops, coupled by complex conjugations, are solvable. For
a large coupling they are injective, because `i ∂ₜ` anticommutes with the conjugation.

## Main definition

* `EmbeddedContact.Ends.coupledOperator`

## Main results

* `EmbeddedContact.Ends.solvableOperator_coupledOperator`
* `EmbeddedContact.Ends.exists_le_norm_coupledOperator`: the bound for large couplings.
-/

open Complex Module SpectralFlow
open scoped ComplexConjugate RealInnerProductSpace

noncomputable section

namespace EmbeddedContact.Ends

theorem loopConj_apply (f : loops) (t : ℝ) :
    (loopConj f : ℝ → ℂ) t = conj ((f : ℝ → ℂ) t) := rfl

theorem inner_loopConj (f g : loops) : ⟪loopConj f, g⟫ = ⟪f, loopConj g⟫ :=
  inner_loopProd _ _ _ _ (fun _ v w => by simp [Complex.inner, mul_comm]) f g

theorem norm_loopConj (f : loops) : ‖loopConj f‖ = ‖f‖ := by
  have h : loopConj (loopConj f) = f := Subtype.ext (funext fun _ => conj_conj _)
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq, inner_loopConj,
    h, real_inner_self_eq_norm_sq]

/-- Complex conjugation anticommutes with `i ∂ₜ`. -/
theorem inner_loopI_loopDeriv_loopConj (f g : loops) :
    ⟪loopI (loopDeriv f), loopConj g⟫ = -⟪loopI (loopDeriv g), loopConj f⟫ := by
  have h1 : loopDeriv (loopConj f) = loopConj (loopDeriv f) :=
    Subtype.ext (funext fun t => (hasDerivAt_loop (loopConj f) t).unique
      (conjCLE.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_loop f t)))
  have h2 (f) : loopConj (loopI f) = -loopI (loopConj f) := Subtype.ext (funext fun t => by
    rw [loopConj_apply, loopI_apply, map_mul, conj_I, neg_mul]
    rfl)
  rw [← inner_loopConj, h2, ← h1, inner_neg_left, inner_loopI, neg_neg, inner_loopDeriv,
    loopDeriv_loopI, real_inner_comm]

variable {σ : Type*} [Fintype σ] (l k : σ → ℝ) (τ : σ → σ) {S : σ → ℝ → ℂ →L[ℝ] ℂ}
  (hS : ∀ s, IsSymmetricLoop (S s))

/-- The operators `l⁻¹ (i ∂ₜ + S)` of loops, coupled by `r k` times the conjugation. -/
def coupledOperator (r : ℝ) : End ℝ (PiLp 2 fun _ : σ => loops) where
  toFun f := WithLp.toLp 2 fun s =>
    (r * k s) • loopConj (f (τ s)) - (l s)⁻¹ • loopOperator (hS s) (f s)
  map_add' f g := PiLp.ext fun s => by
    simp only [PiLp.add_apply, map_add, smul_add]
    abel
  map_smul' c f := PiLp.ext fun s => by
    simp only [PiLp.smul_apply, map_smul, RingHom.id_apply, smul_sub, smul_comm c]

omit [Fintype σ] in
theorem coupledOperator_apply (r : ℝ) (f : PiLp 2 fun _ : σ => loops) (s : σ) :
    coupledOperator l k τ hS r f s =
      (r * k s) • loopConj (f (τ s)) - (l s)⁻¹ • loopOperator (hS s) (f s) := rfl

variable {l k τ}

/-- The coupled operators are solvable. -/
theorem solvableOperator_coupledOperator (hl : ∀ s, l s ≠ 0) (hτ : Function.Involutive τ)
    (hk : ∀ s, k (τ s) = k s) (r : ℝ) : SolvableOperator (coupledOperator l k τ hS r) := by
  classical
  refine solvableOperator_system (c := fun s => (l s)⁻¹) (fun s => inv_ne_zero (hl s))
    (A := fun s s' t => (if s' = s then (l s)⁻¹ • S s t else 0) +
      if s' = τ s then (r * k s) • (conjCLE : ℂ →L[ℝ] ℂ) else 0)
    (fun s s' => ?_) (fun s s' t => ?_) (fun s s' t v w => ?_) fun f s t => ?_
  · refine ContDiff.add ?_ contDiff_const
    split_ifs
    · exact contDiff_const (c := (l s)⁻¹) |>.smul (hS s).contDiff
    · exact contDiff_const
  · simp only [(hS s).periodic t]
  · have h1 : ⟪conj v, w⟫ = ⟪v, conj w⟫ := by simp [Complex.inner, mul_comm]
    have h2 : s = τ s' ↔ s' = τ s := ⟨fun h => by rw [h, hτ], fun h => by rw [h, hτ]⟩
    simp only [_root_.add_apply, inner_add_left, inner_add_right, h2, eq_comm (a := s)]
    congr 1
    · split_ifs with h
      · subst h
        rw [_root_.smul_apply, _root_.smul_apply, real_inner_smul_left, real_inner_smul_right,
          (hS _).inner_apply]
      · simp
    · split_ifs with h
      · subst h
        rw [_root_.smul_apply, _root_.smul_apply, real_inner_smul_left, real_inner_smul_right, hk]
        exact congrArg _ h1
      · simp
  · simp only [_root_.add_apply, Finset.sum_add_distrib]
    rw [Finset.sum_eq_single s, Finset.sum_eq_single (τ s)]
    · rw [if_pos rfl, if_pos rfl, coupledOperator_apply, Submodule.coe_sub, Pi.sub_apply,
        Submodule.coe_smul, Submodule.coe_smul, Pi.smul_apply, Pi.smul_apply, loopOperator_apply,
        loopConj_apply, _root_.smul_apply, _root_.smul_apply, smul_sub, real_smul, real_smul,
        real_smul, real_smul]
      change _ = _ + (_ + _ * conj _)
      push_cast
      ring
    · intro s' _ h
      rw [if_neg h, _root_.zero_apply]
    · simp
    · intro s' _ h
      rw [if_neg h, _root_.zero_apply]
    · simp

omit [Fintype σ] in
/-- Without coupling the operators are injective if those of the loops are. -/
theorem eq_zero_of_coupledOperator_zero (hl : ∀ s, l s ≠ 0)
    (h0 : ∀ s f, loopOperator (hS s) f = 0 → f = 0) {f : PiLp 2 fun _ : σ => loops}
    (hf : coupledOperator l k τ hS 0 f = 0) : f = 0 := PiLp.ext fun s => h0 s _ <| by
  have h1 := congrArg (fun f : PiLp 2 fun _ : σ => loops => f s) hf
  simp only [coupledOperator_apply, zero_mul, zero_smul, zero_sub] at h1
  exact (smul_eq_zero.1 (neg_eq_zero.1 h1)).resolve_left (inv_ne_zero (hl s))

/-- The norm of a family of loops. -/
theorem norm_le_sum_loops (f : PiLp 2 fun _ : σ => loops) : ‖f‖ ≤ ∑ s, ‖f s‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _),
    PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _

/-- The coupled operators depend continuously on the coupling. -/
theorem exists_norm_coupledOperator_sub_le : ∃ K, 0 ≤ K ∧ ∀ r r' f,
    ‖coupledOperator l k τ hS r' f - coupledOperator l k τ hS r f‖ ≤ |r' - r| * K * ‖f‖ := by
  refine ⟨∑ s, |k s|, Finset.sum_nonneg fun s _ => abs_nonneg _, fun r r' f => ?_⟩
  refine (norm_le_sum_loops _).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun s _ => ?_
  have h : (coupledOperator l k τ hS r' f - coupledOperator l k τ hS r f) s =
      ((r' - r) * k s) • loopConj (f (τ s)) := by
    rw [PiLp.sub_apply, coupledOperator_apply, coupledOperator_apply]
    module
  rw [h, norm_smul, norm_mul, norm_loopConj, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le f _) (by positivity)

/-- **Large couplings are injective.** -/
theorem exists_le_norm_coupledOperator (hτ : Function.Involutive τ) (hl : ∀ s, l (τ s) = l s)
    (hk : ∀ s, k (τ s) = k s) (hk0 : ∀ s, 0 < k s) : ∃ k₀ M, 0 < k₀ ∧ ∀ r f, 0 ≤ r →
      (k₀ * r - M) * ‖f‖ ≤ ‖coupledOperator l k τ hS r f‖ := by
  choose C hC0 hC using fun s => exists_norm_loopProd_le (hS s).contDiff (hS s).periodic
  have hk1 : 0 ≤ ∑ s, (k s)⁻¹ := Finset.sum_nonneg fun s _ => (inv_pos.2 (hk0 s)).le
  refine ⟨(1 + ∑ s, (k s)⁻¹)⁻¹, ∑ s, |(l s)⁻¹| * C s, by positivity, fun r f hr => ?_⟩
  set A : PiLp 2 fun _ : σ => loops := WithLp.toLp 2 fun s => (l s)⁻¹ • loopI (loopDeriv (f s))
    with hA
  set B : PiLp 2 fun _ : σ => loops := WithLp.toLp 2 fun s => k s • loopConj (f (τ s)) with hB
  set D : PiLp 2 fun _ : σ => loops := WithLp.toLp 2 fun s =>
    (l s)⁻¹ • loopProd (hS s).contDiff (hS s).periodic (f s) with hD
  have h1 : coupledOperator l k τ hS r f = A + r • B + D := PiLp.ext fun s => by
    rw [coupledOperator_apply, loopOperator_eq, PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply]
    simp only [hA, hB, hD]
    module
  have h2 : ⟪A, B⟫ = 0 := by
    have e1 (s) : ⟪A (τ s), B (τ s)⟫ = -⟪A s, B s⟫ := by
      simp only [hA, hB, real_inner_smul_left, real_inner_smul_right, hl, hk, hτ s]
      rw [inner_loopI_loopDeriv_loopConj]
      ring
    have e2 := Equiv.sum_comp hτ.toPerm fun s => ⟪A s, B s⟫
    simp only [Function.Involutive.coe_toPerm, e1, Finset.sum_neg_distrib] at e2
    rw [PiLp.inner_apply]
    linarith
  have h3 : (1 + ∑ s, (k s)⁻¹)⁻¹ * ‖f‖ ≤ ‖B‖ := by
    rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), mul_pow, PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2, ← Equiv.sum_comp hτ.toPerm fun s => ‖f s‖ ^ 2, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [hB, PiLp.toLp_apply, norm_smul, norm_loopConj, mul_pow, Real.norm_of_nonneg (hk0 s).le]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (inv_nonneg.2 (add_nonneg zero_le_one hk1)) ?_ 2) (sq_nonneg _)
    refine (inv_le_comm₀ (add_pos_of_pos_of_nonneg one_pos hk1) (hk0 s)).2 ?_
    have := Finset.single_le_sum (f := fun s => (k s)⁻¹) (fun s _ => (inv_pos.2 (hk0 s)).le)
      (Finset.mem_univ s)
    linarith
  have h4 : ‖D‖ ≤ (∑ s, |(l s)⁻¹| * C s) * ‖f‖ := by
    refine (norm_le_sum_loops D).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [hD, PiLp.toLp_apply, norm_smul, Real.norm_eq_abs, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hC s _).trans ?_) (abs_nonneg _)
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le f s) (hC0 s)
  have h5 : r * ‖B‖ ≤ ‖A + r • B‖ := by
    rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), norm_add_sq_real, real_inner_smul_right, h2,
      norm_smul, Real.norm_of_nonneg hr]
    linarith [sq_nonneg ‖A‖]
  rw [h1]
  have h6 := norm_sub_le_norm_add (A + r • B) D
  have h7 := mul_le_mul_of_nonneg_left h3 hr
  linarith

end EmbeddedContact.Ends
