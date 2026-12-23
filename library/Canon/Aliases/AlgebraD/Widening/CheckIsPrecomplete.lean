import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Coeff

namespace Aliases.AlgebraD

open PowerSeries

/-- A `ℂ⟦h⟧`-module `V` is Mathlib-precomplete for the ideal `(h)` exactly when every family
`x k ∈ V ⧸ hᵏV` that is compatible under the projections `V ⧸ hⁿV → V ⧸ hᵐV` (`m ≤ n`) is the
family of classes of one `v ∈ V`: the natural map `V → V̂` to the `h`-adic completion is onto.
Catalogue: qt-def-complete-module-for-the-adic-topology. -/
theorem isPrecomplete_iff_compat (V : Type*) [AddCommGroup V] [Module ℂ⟦X⟧ V] :
    IsPrecomplete (Ideal.span {(PowerSeries.X : ℂ⟦X⟧)}) V ↔
      ∀ x : (k : ℕ) → V ⧸ ((Ideal.span {PowerSeries.X}) ^ k • ⊤ : Submodule ℂ⟦X⟧ V),
        (∀ {m n} (h : m ≤ n), Submodule.mapQ _ _ LinearMap.id
          (Submodule.smul_mono_left (Ideal.pow_le_pow_right h)) (x n) = x m) →
        ∃ v : V, ∀ k, Submodule.Quotient.mk v = x k := by
  rw [← AdicCompletion.of_surjective_iff]
  constructor
  · intro hs x hx
    obtain ⟨v, hv⟩ := hs ⟨x, hx⟩
    exact ⟨v, fun k => congrArg (fun y => y.1 k) hv⟩
  · intro h y
    obtain ⟨v, hv⟩ := h y.1 y.2
    exact ⟨v, Subtype.ext (funext hv)⟩

/-- The ring `ℂ⟦h⟧` is complete over itself for the `h`-adic topology.
Catalogue: qt-def-complete-module-for-the-adic-topology. -/
example : IsPrecomplete (Ideal.span {(PowerSeries.X : ℂ⟦X⟧)}) ℂ⟦X⟧ := inferInstance

/-- The polynomial module `ℂ⟦h⟧[Y]` is not complete for the `h`-adic topology: the partial
sums `∑_{i<n} hⁱ Yⁱ` form a compatible family, and a limit would have the coefficient `hⁱ`
modulo `hⁱ⁺¹` at every degree `i`, so infinitely many nonzero coefficients.
Catalogue: qt-def-complete-module-for-the-adic-topology. -/
example : ¬ IsPrecomplete (Ideal.span {(PowerSeries.X : ℂ⟦X⟧)}) (Polynomial ℂ⟦X⟧) := by
  intro hP
  have hmem : ∀ (n : ℕ) (q : Polynomial ℂ⟦X⟧),
      q ∈ ((Ideal.span {(PowerSeries.X : ℂ⟦X⟧)}) ^ n • ⊤ : Submodule ℂ⟦X⟧ (Polynomial ℂ⟦X⟧)) ↔
        ∃ p : Polynomial ℂ⟦X⟧, (PowerSeries.X : ℂ⟦X⟧) ^ n • p = q := by
    intro n q
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists]
    simp
  let f : ℕ → Polynomial ℂ⟦X⟧ := fun n =>
    ∑ i ∈ Finset.range n, Polynomial.monomial i ((PowerSeries.X : ℂ⟦X⟧) ^ i)
  have hf : ∀ {m n : ℕ}, m ≤ n → f m ≡ f n [SMOD
      ((Ideal.span {(PowerSeries.X : ℂ⟦X⟧)}) ^ m • ⊤ : Submodule ℂ⟦X⟧ (Polynomial ℂ⟦X⟧))] := by
    intro m n hmn
    rw [SModEq.comm, SModEq.sub_mem, hmem]
    refine ⟨∑ i ∈ Finset.Ico m n, Polynomial.monomial i ((PowerSeries.X : ℂ⟦X⟧) ^ (i - m)), ?_⟩
    rw [Finset.smul_sum, ← Finset.sum_Ico_eq_sub _ hmn]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_Ico] at hi
    rw [Polynomial.smul_monomial, smul_eq_mul, ← pow_add, Nat.add_sub_cancel' hi.1]
  obtain ⟨L, hL⟩ := hP.prec hf
  have hc : ∀ i, L.coeff i ≠ 0 := by
    intro i h0
    have h := hL (i + 1)
    rw [SModEq.sub_mem, hmem] at h
    obtain ⟨p, hp⟩ := h
    have h1 := congrArg (fun q => PowerSeries.coeff i (Polynomial.coeff q i)) hp
    simp [f, h0, Polynomial.coeff_monomial, PowerSeries.coeff_X_pow_mul'] at h1
  exact hc (L.natDegree + 1) (Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _))

end Aliases.AlgebraD
