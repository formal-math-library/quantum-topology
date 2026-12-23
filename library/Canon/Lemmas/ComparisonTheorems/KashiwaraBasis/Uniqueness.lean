/-
Uniqueness of the elements of the upper global basis of the coordinate ring of `SL₂`.
-/
import Canon.Lemmas.ComparisonTheorems.KashiwaraBasis.Bar
import Canon.Lemmas.ComparisonTheorems.KashiwaraBasis.IntegralSpan
import Canon.Lemmas.ComparisonTheorems.KashiwaraBasis.Monomials

/-!
# The monomials are the upper global basis

Let `U` be the quantum group of `sl₂` over `ℚ(q)`, with its integral form `U_Z` over `ℤ[q, q⁻¹]`,
and let `L` be the upper crystal lattice of its coordinate ring, spanned over the ring of rational
functions regular at `q = 0` by the matrix coefficients `upperCoeff ⟨N, j, k⟩` of the simple modules
`V(N)`.  For every `⟨N, j, k⟩` there is exactly one linear form `φ` in the coordinate ring that
takes values in `ℤ[q, q⁻¹]` on `U_Z`, lies in `L` together with its image under the bar involution,
and is congruent to `upperCoeff ⟨N, j, k⟩` modulo `q L`: the linear form of a monomial
`c ^ l a ^ m b ^ n` or `c ^ l d ^ m b ^ n` of `O_{q⁻¹}(SL₂)`.

## Main definitions

* `ComparisonTheorems.KashiwaraBasis.upperCoeff`: the matrix coefficients spanning the lattice `L`.

## Main results

* `linearIndependent_mk_upperCoeff`: the classes of the `upperCoeff t` modulo `q L` are linearly
  independent over `ℚ`.
* `IsPairing.injective`: `O_{q⁻¹}(SL₂)` is embedded in the linear forms on `U`.
* `IsPairing.eq_monomial_iff`: the characterisation of the monomials.
-/

open scoped Pointwise TensorProduct

noncomputable section

namespace ComparisonTheorems.KashiwaraBasis

open QuantumGroup QuantumSlTwo OqSL2 Crystal

/-- The matrix coefficient of the simple module `V(N)` attached to the `j`-th coordinate form and
the vector `q ^ (k (N - k)) F^(k) u_N`, for the index `⟨N, j, k⟩`. -/
def upperCoeff (t : WeylIndex) :
    Module.Dual (RatFunc ℚ) (QuantumSlTwo (genericParameter ℚ)) :=
  (RatFunc.X : RatFunc ℚ) ^ ((t.2.2 : ℕ) * (t.1 - (t.2.2 : ℕ))) • weylCoeff t

/-- The classes of the matrix coefficients `upperCoeff t` modulo `q L` are linearly independent
over `ℚ`. -/
theorem linearIndependent_mk_upperCoeff :
    LinearIndependent ℚ (fun t => (Submodule.Quotient.mk (upperCoeff t) :
      Module.Dual (RatFunc ℚ) (QuantumSlTwo (genericParameter ℚ)) ⧸
        (RatFunc.X : RatFunc ℚ) • weylLattice)) := by
  rw [linearIndependent_iff']
  intro s g hg t ht
  have h1 : ∑ i ∈ s, algebraMap ℚ (RatFunc ℚ) (g i) • upperCoeff i ∈
      (RatFunc.X : RatFunc ℚ) • weylLattice := by
    rw [← Submodule.Quotient.mk_eq_zero, ← hg, ← Submodule.mkQ_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [algebraMap_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_smul]
  have h2 : ∑ i ∈ s, algebraMap ℚ (RatFunc ℚ) (g i) • upperCoeff i =
      Finsupp.linearCombination (RatFunc ℚ) weylCoeff (Finsupp.onFinset s
        (fun i => if i ∈ s then algebraMap ℚ (RatFunc ℚ) (g i) *
          RatFunc.X ^ ((i.2.2 : ℕ) * (i.1 - (i.2.2 : ℕ))) else 0)
        fun i hi => by
          by_contra h
          exact hi (if_neg h)) := by
    rw [Finsupp.linearCombination_onFinset]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [if_pos hi, mul_smul, upperCoeff]
  rw [h2] at h1
  obtain ⟨y, hy, e⟩ := coeff_of_linearCombination_mem_X_smul_weylLattice h1 t
  rw [Finsupp.onFinset_apply, if_pos ht] at e
  refine rat_eq_zero_of_eq_X_mul hy (mul_right_cancel₀ (b := (RatFunc.X : RatFunc ℚ) ^
    ((t.2.2 : ℕ) * (t.1 - (t.2.2 : ℕ)))) (pow_ne_zero _ RatFunc.X_ne_zero) ?_)
  rw [e]
  ring

namespace IsPairing

variable {D : QuantumSlTwo (genericParameter ℚ) →ₐ[RatFunc ℚ]
    QuantumSlTwo (genericParameter ℚ) ⊗[RatFunc ℚ] QuantumSlTwo (genericParameter ℚ)}
  {ρ : QuantumSlTwo (genericParameter ℚ) →ₐ[RatFunc ℚ] Matrix (Fin 2) (Fin 2) (RatFunc ℚ)}
  {Ψ : OqSL2 (RatFunc ℚ) (genericParameter ℚ)⁻¹ →ₗ[RatFunc ℚ]
    Module.Dual (RatFunc ℚ) (QuantumSlTwo (genericParameter ℚ))}
  (h : IsPairing D ρ Ψ)

include h

/-- The classes of the linear forms of the monomials modulo `q L` are linearly independent
over `ℚ`. -/
theorem linearIndependent_mk_monomial :
    LinearIndependent ℚ (fun s => (Submodule.Quotient.mk (Ψ (monomial _ _ s)) :
      Module.Dual (RatFunc ℚ) (QuantumSlTwo (genericParameter ℚ)) ⧸
        (RatFunc.X : RatFunc ℚ) • weylLattice)) := by
  have h1 : (fun s => (Submodule.Quotient.mk (Ψ (monomial _ _ s)) :
      Module.Dual (RatFunc ℚ) (QuantumSlTwo (genericParameter ℚ)) ⧸
        (RatFunc.X : RatFunc ℚ) • weylLattice)) =
      (fun t => Submodule.Quotient.mk (upperCoeff t)) ∘ weylIndex :=
    funext fun s => (Submodule.Quotient.eq _).mpr (h.monomial_sub_mem s)
  rw [h1]
  exact linearIndependent_mk_upperCoeff.comp _ weylIndex_injective

/-- The linear forms of the monomials are linearly independent over `ℚ(q)`. -/
theorem linearIndependent_apply_monomial :
    LinearIndependent (RatFunc ℚ) (fun s => Ψ (monomial _ _ s)) :=
  linearIndependent_of_linearIndependent_mk weylLattice _ h.monomial_mem_weylLattice
    h.linearIndependent_mk_monomial

/-- The map from `O_{q⁻¹}(SL₂)` to the linear forms on the quantum group is injective. -/
theorem injective : Function.Injective Ψ := by
  refine (injective_iff_map_eq_zero Ψ).mpr fun x hx => ?_
  rw [apply_eq_linearCombination] at hx
  exact (monomialBasis _ _).repr.map_eq_zero_iff.mp
    (linearIndependent_iff.mp h.linearIndependent_apply_monomial _ hx)

/-- **The monomials are the upper global basis.**  Let `s` be the index of a monomial, with the
corresponding matrix coefficient `upperCoeff ⟨N, j, k⟩`.  The monomial is the only element of
`O_{q⁻¹}(SL₂)` whose linear form takes values in `ℤ[q, q⁻¹]` on the integral form `U_Z`, lies in `L`
together with its image under the bar involution, and is congruent to `upperCoeff ⟨N, j, k⟩`
modulo `q L`. -/
theorem eq_monomial_iff (s : (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ))
    (x : OqSL2 (RatFunc ℚ) (genericParameter ℚ)⁻¹) :
    x = monomial _ _ s ↔ (∀ u ∈ integralForm, Ψ x u ∈ laurentSubalgebra ℤ ℚ) ∧
      Ψ x ∈ weylLattice ∧ barForm (Ψ x) ∈ weylLattice ∧
        Ψ x - upperCoeff (weylIndex s) ∈ (RatFunc.X : RatFunc ℚ) • weylLattice := by
  constructor
  · rintro rfl
    refine ⟨fun u hu => h.apply_monomial_mem s hu, h.monomial_mem_weylLattice s, ?_,
      h.monomial_sub_mem s⟩
    rw [h.barForm_monomial]
    exact h.monomial_mem_weylLattice s
  · rintro ⟨hint, -, hbar, hs⟩
    let bar : Module.Dual (RatFunc ℚ) (QuantumSlTwo (genericParameter ℚ)) →+
        Module.Dual (RatFunc ℚ) (QuantumSlTwo (genericParameter ℚ)) :=
      { toFun := barForm
        map_zero' := LinearMap.ext fun _ => map_zero ratFuncBar
        map_add' := fun _ _ => LinearMap.ext fun _ => map_add ratFuncBar _ _ }
    refine h.injective (sub_eq_zero.mp (eq_zero_of_mem_span weylLattice bar
      (fun c φ => LinearMap.ext fun _ => map_mul ratFuncBar _ _) (fun s => Ψ (monomial _ _ s))
      h.monomial_mem_weylLattice h.barForm_monomial h.linearIndependent_mk_monomial
      (sub_mem ?_ (Submodule.subset_span ⟨s, rfl⟩)) ?_ ?_))
    · rw [apply_eq_linearCombination, Finsupp.linearCombination_apply, Finsupp.sum]
      exact sum_mem fun i _ => Submodule.smul_mem _ (⟨_, mem_laurentSubalgebra_rat_of_mem_int
        (h.repr_mem_laurentSubalgebra hint i)⟩ : laurentSubalgebra ℚ ℚ)
        (Submodule.subset_span ⟨i, rfl⟩)
    · have h1 := sub_mem hs (h.monomial_sub_mem s)
      rwa [upperCoeff, sub_sub_sub_cancel_right] at h1
    · rw [map_sub]
      refine sub_mem hbar ?_
      change barForm (Ψ (monomial _ _ s)) ∈ weylLattice
      rw [h.barForm_monomial]
      exact h.monomial_mem_weylLattice s

end IsPairing

end ComparisonTheorems.KashiwaraBasis
