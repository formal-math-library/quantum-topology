/-
The smeared current of the free boson on the oscillators of one chirality.
-/
import Canon.Algebra.Vertex.FreeBoson.Basic
import Canon.Algebra.Vertex.FreeFermion.ChiralState
import Canon.Lemmas.ComplementaryLemmas.TorusState.Gaussian

/-!
# The smeared current of the free boson

The current `J(t) = ∑ a_n t^{-n-1}` of the free boson, smeared against a Laurent series
`f = ∑ f_n t^n`, is `-∑ f_n a_n`. On the neutral states without oscillators of the other chirality,
the polynomials in `x_k = a_{-k-1}`, it is minus the sum of the multiplication by
`∑ f_{-k-1} x_k` and of the derivation `∑ (k + 1) f_{k+1} ∂/∂x_k`.

## Main results

* `ComplementaryLemmas.TorusState.smear_apply`: the sum.
* `ComplementaryLemmas.TorusState.leftPart_smear`, `rightPart_smear`: the operator on polynomials.
-/

open MvPolynomial VertexOperator ComplementaryLemmas.Gaussian FreeBoson

noncomputable section

namespace ComplementaryLemmas.TorusState

/-- The smeared current as a finite sum over its modes. -/
theorem smear_apply {V : Type*} [AddCommGroup V] [Module ℂ V] (J : VertexOperator ℂ V)
    (f : LaurentSeries ℂ) (v : V) {N M : ℤ} (hf : ∀ i < N, f.coeff i = 0)
    (hv : ∀ i, M ≤ i → ncoeff J i v = 0) :
    smear J f v = -∑ i ∈ Finset.Ico N M, f.coeff i • ncoeff J i v := by
  rw [smear, LinearMap.neg_apply, HVertexOperator.coeff_apply_apply, LinearMap.smul_apply,
    HahnModule.coeff_smul]
  congr 1
  have key : ∀ i j : ℤ, i + j = -1 → ((HahnModule.of ℂ).symm (J v)).coeff j = ncoeff J i v := by
    intro i j hij
    rw [ncoeff_apply, HVertexOperator.coeff_apply_apply, show j = -i - 1 by omega]
  refine Finset.sum_bij_ne_zero (fun ij _ _ => ij.1) (fun ij hij h => ?_)
    (fun a ha h b hb h' hab => ?_) (fun i hi h => ?_) (fun ij hij h => ?_)
  · obtain ⟨h1, h2, h3⟩ := (Finset.mem_vaddAntidiagonal _ _).1 hij
    rw [vadd_eq_add] at h3
    rw [key _ _ h3] at h
    rw [Finset.mem_Ico]
    constructor
    · by_contra hlt
      exact h (by rw [hf _ (not_le.1 hlt), zero_smul])
    · by_contra hle
      exact h (by rw [hv _ (not_lt.1 hle), smul_zero])
  · have h1 := ((Finset.mem_vaddAntidiagonal _ _).1 ha).2.2
    have h2 := ((Finset.mem_vaddAntidiagonal _ _).1 hb).2.2
    rw [vadd_eq_add] at h1 h2
    exact Prod.ext hab (by omega)
  · have h1 : i + (-1 - i) = -1 := by omega
    have h2 := key _ _ h1
    refine ⟨(i, -1 - i), (Finset.mem_vaddAntidiagonal _ _).2 ⟨?_, ?_, h1⟩, ?_, rfl⟩
    · exact left_ne_zero_of_smul h
    · show ((HahnModule.of ℂ).symm (J v)).coeff (-1 - i) ≠ 0
      rw [h2]
      exact right_ne_zero_of_smul h
    · rwa [h2]
  · have h3 := ((Finset.mem_vaddAntidiagonal _ _).1 hij).2.2
    rw [vadd_eq_add] at h3
    rw [key _ _ h3]

/-- The neutral part of a state as a polynomial in the oscillators of one chirality: the others are
sent to `0` by `o`. -/
def part (o : ℕ ⊕ ℕ → MvPolynomial ℕ ℂ) : StateSpace →ₗ[ℂ] MvPolynomial ℕ ℂ :=
  (aeval o).toLinearMap ∘ₗ Finsupp.lapply 0

/-- The values of this map. -/
theorem part_apply (o : ℕ ⊕ ℕ → MvPolynomial ℕ ℂ) (v : StateSpace) :
    part o v = aeval o (v 0) := rfl

/-- The vacuum is the polynomial `1`. -/
theorem part_vertexState_zero (o : ℕ ⊕ ℕ → MvPolynomial ℕ ℂ) : part o (vertexState 0) = 1 := by
  simp [part_apply, vertexState]

variable {o : ℕ ⊕ ℕ → MvPolynomial ℕ ℂ} {osc : ℕ → ℕ ⊕ ℕ} {charge : ℤ × ℤ → ℝ}

/-- The creation operators on the neutral part. -/
theorem part_oscillatorMode_neg (ho : ∀ k, o (osc k) = X k) (k : ℕ) (v : StateSpace) :
    part o (oscillatorMode osc charge (-(k : ℤ) - 1) v) = X k * part o v := by
  rw [oscillatorMode, if_pos (by omega), part_apply, part_apply, Finsupp.mapRange.linearMap_apply,
    Finsupp.mapRange_apply, LinearMap.mulLeft_apply, map_mul, aeval_X, ho]
  congr 2
  omega

/-- The charge vanishes on the neutral part. -/
theorem part_oscillatorMode_zero (hc : charge 0 = 0) (v : StateSpace) :
    part o (oscillatorMode osc charge 0 v) = 0 := by
  rw [oscillatorMode, if_neg (by omega), if_pos rfl, part_apply]
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add, Finsupp.add_apply, map_add, hv, hw, add_zero]
  | single nm f =>
    by_cases h : nm = 0
    · subst h
      simp [hc]
    · simp [h]

/-- The annihilation operators on the neutral part. -/
theorem part_oscillatorMode_pos
    (ho : ∀ k i, aeval o (pderiv (osc k) (X i : Fock)) = pderiv k (o i)) (k : ℕ) (v : StateSpace) :
    part o (oscillatorMode osc charge (k + 1) v) = ((k : ℂ) + 1) • pderiv k (part o v) := by
  have h : ∀ f : Fock, aeval o (pderiv (osc k) f) = pderiv k (aeval o f) := fun f => by
    induction f using MvPolynomial.induction_on with
    | C c => simp
    | add f g hf hg => simp only [map_add, hf, hg]
    | mul_X f i hf =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hf, ho, map_mul,
        aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  rw [oscillatorMode, if_neg (by omega), if_neg (by omega), part_apply, part_apply,
    Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, LinearMap.smul_apply,
    Derivation.coeFn_coe, map_smul, show ((k : ℤ) + 1).toNat - 1 = k by omega, h]
  push_cast
  rfl

/-- A sum over an interval of integers around `0`. -/
theorem sum_Ico_neg {A : Type*} [AddCommGroup A] (g : ℤ → A) (N M : ℕ) :
    ∑ i ∈ Finset.Ico (-(N : ℤ)) (M + 1), g i =
      ∑ k ∈ Finset.range N, g (-(k : ℤ) - 1) + (g 0 + ∑ k ∈ Finset.range M, g (k + 1)) := by
  have h1 : ∑ i ∈ Finset.Ico (-(N : ℤ)) (M + 1), g i =
      ∑ j ∈ Finset.range (N + (M + 1)), g ((j : ℤ) - N) := by
    refine Finset.sum_nbij' (fun i => (i + N).toNat) (fun j => (j : ℤ) - N) ?_ ?_ ?_ ?_ ?_
    all_goals intro i hi
    all_goals simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢
    · omega
    · omega
    · omega
    · omega
    · congr 1
      omega
  rw [h1, Finset.sum_range_add, ← Finset.sum_range_reflect, Finset.sum_range_succ']
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    congr 1
    omega
  · rw [add_comm]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun k hk => ?_
      congr 1
      push_cast
      ring

/-- The coefficients of the derivation by which the regular part of a series acts. -/
def lowering (f : LaurentSeries ℂ) (k : ℕ) : ℂ := ((k : ℂ) + 1) * f.coeff (k + 1)

/-- A derivation with constant coefficients is a finite sum on each polynomial. -/
theorem constDer_eq_sum (e : ℕ → ℂ) (f : MvPolynomial ℕ ℂ) {M : ℕ} (hM : ∀ k ∈ f.vars, k < M) :
    constDer e f = ∑ k ∈ Finset.range M, e k • pderiv k f := by
  have hs : ∀ g : MvPolynomial ℕ ℂ, (∑ k ∈ Finset.range M, e k • pderiv k :
      Derivation ℂ (MvPolynomial ℕ ℂ) (MvPolynomial ℕ ℂ)) g =
        ∑ k ∈ Finset.range M, e k • pderiv k g := fun g => by
    rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
    rfl
  rw [← hs f]
  refine derivation_eq_of_forall_mem_vars fun k hk => ?_
  have h0 : ∀ j ∈ Finset.range M, j ≠ k → e j • pderiv j (X k : MvPolynomial ℕ ℂ) = 0 :=
    fun j _ hj => by rw [pderiv_X_of_ne hj.symm, smul_zero]
  rw [hs, constDer_X, Finset.sum_eq_single_of_mem k (Finset.mem_range.2 (hM k hk)) h0,
    pderiv_X_self, smul_eq_C_mul, mul_one]

/-- **The smeared current on polynomials**: for a field whose modes act as those of the free boson,
multiplication by the polar part and derivation by the regular part. -/
theorem part_smear {J : VertexOperator ℂ StateSpace} {o : ℕ ⊕ ℕ → MvPolynomial ℕ ℂ}
    (h1 : ∀ (k : ℕ) v, part o (ncoeff J (-(k : ℤ) - 1) v) = X k * part o v)
    (h2 : ∀ v, part o (ncoeff J 0 v) = 0)
    (h3 : ∀ (k : ℕ) v, part o (ncoeff J (k + 1) v) = ((k : ℂ) + 1) • pderiv k (part o v))
    (f : LaurentSeries ℂ) {N : ℕ} (hf : ∀ i < -(N : ℤ), f.coeff i = 0) (v : StateSpace) :
    part o (smear J f v) = -((∑ k ∈ Finset.range N, f.coeff (-(k : ℤ) - 1) • X k) * part o v +
      constDer (lowering f) (part o v)) := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, (∀ i, (M : ℤ) + 1 ≤ i → ncoeff J i v = 0) ∧
      ∀ k ∈ (part o v).vars, k < M := by
    refine ⟨(-((HahnModule.of ℂ).symm (J v)).order).toNat + (part o v).vars.sup id + 1,
      fun i hi => ncoeff_eq_zero_of_lt_order J i v ?_, fun k hk => ?_⟩
    · push_cast at hi
      omega
    · have := Finset.le_sup (f := id) hk
      simp only [id] at this
      omega
  rw [smear_apply J f v hf hM.1, sum_Ico_neg, map_neg, map_add, map_add, map_sum, map_sum, map_smul,
    h2, smul_zero, zero_add, constDer_eq_sum _ _ hM.2, Finset.sum_mul]
  congr 2
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, h1, smul_mul_assoc]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, h3, smul_smul, lowering, mul_comm]

/-- The oscillators `a_n` of a neutral state without the others. -/
def leftPart : StateSpace →ₗ[ℂ] MvPolynomial ℕ ℂ := part (Sum.elim X 0)

/-- The oscillators `ā_n` of a neutral state without the others. -/
def rightPart : StateSpace →ₗ[ℂ] MvPolynomial ℕ ℂ := part (Sum.elim 0 X)

/-- The smeared current on the oscillators `a_n`. -/
theorem leftPart_smear (R : ℝ) (f : LaurentSeries ℂ) {N : ℕ} (hf : ∀ i < -(N : ℤ), f.coeff i = 0)
    (v : StateSpace) : leftPart (smear (current R) f v) =
      -((∑ k ∈ Finset.range N, f.coeff (-(k : ℤ) - 1) • X k) * leftPart v +
        constDer (lowering f) (leftPart v)) := by
  have h : ∀ n, ncoeff (current R) n = mode R n := fun n => by
    rw [current, ncoeff_of_coeff]
    congr 1
    ring
  refine part_smear (fun k v => ?_) (fun v => ?_) (fun k v => ?_) f hf v <;> rw [h]
  · exact part_oscillatorMode_neg (fun _ => rfl) k v
  · exact part_oscillatorMode_zero (by simp) v
  · refine part_oscillatorMode_pos (fun k i => ?_) k v
    rcases i with i | i
    · by_cases hik : i = k
      · subst hik
        simp
      · rw [pderiv_X_of_ne fun h => hik (Sum.inl_injective h), Sum.elim_inl, pderiv_X_of_ne hik,
          map_zero]
    · rw [pderiv_X_of_ne Sum.inr_ne_inl]
      simp

/-- The smeared antiholomorphic current on the oscillators `ā_n`. -/
theorem rightPart_smear (R : ℝ) (f : LaurentSeries ℂ) {N : ℕ} (hf : ∀ i < -(N : ℤ), f.coeff i = 0)
    (v : StateSpace) : rightPart (smear (currentBar R) f v) =
      -((∑ k ∈ Finset.range N, f.coeff (-(k : ℤ) - 1) • X k) * rightPart v +
        constDer (lowering f) (rightPart v)) := by
  have h : ∀ n, ncoeff (currentBar R) n = modeBar R n := fun n => by
    rw [currentBar, ncoeff_of_coeff]
    congr 1
    ring
  refine part_smear (fun k v => ?_) (fun v => ?_) (fun k v => ?_) f hf v <;> rw [h]
  · exact part_oscillatorMode_neg (fun _ => rfl) k v
  · exact part_oscillatorMode_zero (by simp) v
  · refine part_oscillatorMode_pos (fun k i => ?_) k v
    rcases i with i | i
    · rw [pderiv_X_of_ne Sum.inl_ne_inr]
      simp
    · by_cases hik : i = k
      · subst hik
        simp
      · rw [pderiv_X_of_ne fun h => hik (Sum.inr_injective h), Sum.elim_inr, pderiv_X_of_ne hik,
          map_zero]

end ComplementaryLemmas.TorusState

end
