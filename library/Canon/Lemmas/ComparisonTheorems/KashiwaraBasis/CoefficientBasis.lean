/-
The matrix coefficients of the simple modules are a basis of the quantum coordinate ring of `SL₂`.
-/
import Canon.Lemmas.ComparisonTheorems.KashiwaraBasis.Monomials
import Canon.Lemmas.ComparisonTheorems.KashiwaraBasis.PeterWeyl

/-!
# The Peter–Weyl theorem for the quantum coordinate ring of `SL₂`

Let `Ψ` be the linear map from `O_q(SL₂)` over `ℚ(q)` to the linear forms on the quantum group of
`sl₂` that is given by Kashiwara's coproduct. Its image is spanned by the matrix coefficients of the
simple modules `V(n)` in the bases `F^(k) u_n`. These are linearly independent, so they are a basis
of every space `W` of linear forms with the same image.

## Main results

* `IsPairing.range_eq_span_weylCoeff`: the image of `Ψ` is the span of the matrix coefficients.
* `IsPairing.bijective_peterWeyl`: the maps from `V(n)^* ⊗ V(n)` to `W` that are given by the matrix
  coefficients form a bijection from the direct sum over all `n` onto `W`.
-/

open scoped TensorProduct

namespace ComparisonTheorems.KashiwaraBasis

open QuantumGroup QuantumSlTwo OqSL2

variable {D : QuantumSlTwo (genericParameter ℚ) →ₐ[RatFunc ℚ]
    QuantumSlTwo (genericParameter ℚ) ⊗[RatFunc ℚ] QuantumSlTwo (genericParameter ℚ)}
  {ρ : QuantumSlTwo (genericParameter ℚ) →ₐ[RatFunc ℚ] Matrix (Fin 2) (Fin 2) (RatFunc ℚ)}
  {Ψ : OqSL2 (RatFunc ℚ) (genericParameter ℚ)⁻¹ →ₗ[RatFunc ℚ]
    Module.Dual (RatFunc ℚ) (QuantumSlTwo (genericParameter ℚ))}

/-- Every element of the lattice of the matrix coefficients is a combination of matrix
coefficients. -/
theorem mem_span_weylCoeff_of_mem_weylLattice
    {φ : Module.Dual (RatFunc ℚ) (QuantumSlTwo (genericParameter ℚ))} (h : φ ∈ weylLattice) :
    φ ∈ Submodule.span (RatFunc ℚ) (Set.range weylCoeff) := by
  obtain ⟨g, -, rfl⟩ := exists_finsupp_of_mem_weylLattice h
  exact Finsupp.mem_span_range_iff_exists_finsupp.2 ⟨g, rfl⟩

/-- The matrix coefficients of the simple modules span the linear forms given by elements of
`O_q(SL₂)`. -/
theorem IsPairing.range_eq_span_weylCoeff (h : IsPairing D ρ Ψ) :
    LinearMap.range Ψ = Submodule.span (RatFunc ℚ) (Set.range weylCoeff) := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rw [LinearMap.range_eq_map, ← span_monomial, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
    exact mem_span_weylCoeff_of_mem_weylLattice (h.monomial_mem_weylLattice s)
  · rintro _ ⟨⟨N, p, k⟩, rfl⟩
    rcases le_total ((p : ℕ) + k) N with hpk | hpk
    · rw [h.weylCoeff_eq_sum_a hpk]
      exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (LinearMap.mem_range_self _ _)
    · rw [h.weylCoeff_eq_sum_d hpk]
      exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (LinearMap.mem_range_self _ _)

section

variable {W : Type*} [AddCommGroup W] [Module (RatFunc ℚ) W]
  {val : W →ₗ[RatFunc ℚ] Module.Dual (RatFunc ℚ) (QuantumSlTwo (genericParameter ℚ))}

/-- A space `W` of linear forms on the quantum group, with the same image as `O_q(SL₂)`, has a basis
of matrix coefficients of simple modules. -/
theorem IsPairing.exists_basis_val_eq_weylCoeff (h : IsPairing D ρ Ψ)
    (hval : Function.Injective val) (hrange : LinearMap.range val = LinearMap.range Ψ) :
    ∃ B : Module.Basis WeylIndex (RatFunc ℚ) W, ∀ t, val (B t) = weylCoeff t := by
  let e := LinearEquiv.ofInjective val hval
  have hr : LinearMap.range val = Submodule.span (RatFunc ℚ) (Set.range weylCoeff) :=
    hrange.trans h.range_eq_span_weylCoeff
  refine ⟨((Module.Basis.span linearIndependent_weylCoeff).map
    (LinearEquiv.ofEq _ _ hr.symm)).map e.symm, fun t => ?_⟩
  have h1 : ∀ y : LinearMap.range val, val (e.symm y) = y := fun y =>
    congrArg Subtype.val (e.apply_symm_apply y)
  rw [Module.Basis.map_apply, h1, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    Module.Basis.span_apply]

variable {Φ : ∀ n : ℕ, Module.Dual (RatFunc ℚ) (Fin (n + 1) → RatFunc ℚ) ⊗[RatFunc ℚ]
  (Fin (n + 1) → RatFunc ℚ) →ₗ[RatFunc ℚ] W}

/-- **The Peter–Weyl theorem**: let `W` be a space of linear forms on the quantum group with the
same image as `O_q(SL₂)`. The maps `Φ n` from `V(n)^* ⊗ V(n)` to `W` that send `f ⊗ w` to the matrix
coefficient `x ↦ f (x w)` form a bijection from the direct sum over all `n` onto `W`. -/
theorem IsPairing.bijective_peterWeyl (h : IsPairing D ρ Ψ) (hval : Function.Injective val)
    (hrange : LinearMap.range val = LinearMap.range Ψ)
    (hΦ : ∀ n f w x, val (Φ n (f ⊗ₜ w)) x = f ((genericWeylRep n x).mulVec w)) :
    Function.Bijective (DirectSum.toModule (RatFunc ℚ) ℕ W Φ) := by
  obtain ⟨B, hB⟩ := h.exists_basis_val_eq_weylCoeff hval hrange
  refine bijective_toModule B Φ fun n k l => hval (LinearMap.ext fun x => ?_)
  rw [hΦ, hB, weylCoeff_apply, Matrix.mulVec_single_one]
  rfl

end

end ComparisonTheorems.KashiwaraBasis
