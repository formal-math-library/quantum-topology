import Canon.Lemmas.ClassicalLanglands.Exponential.Action

/-!
# The functions on the line as a quotient of the Weyl algebra

The polynomials in one variable, on which `∂` acts by the derivative, are the Weyl algebra modulo the
left ideal of `∂`.

## Main results

* `DerivedGeometry.DGExamples.nonempty_structureSheaf_iso`.
-/

universe u

open CategoryTheory

namespace DerivedGeometry.DGExamples

variable (k : Type u) [CommRing k]

/-- The Weyl algebra of the line modulo the left ideal of `∂`. -/
noncomputable abbrev weylQuotient : ModuleCat.{u} (WeylAlgebra k (Fin 1)) :=
  ModuleCat.of _ (WeylAlgebra k (Fin 1) ⧸ Ideal.span {(WeylAlgebra.D 0 : WeylAlgebra k (Fin 1))})

/-- Modulo that ideal every differential operator is a polynomial. -/
theorem exists_sub_ofPolynomial_mem (w : WeylAlgebra k (Fin 1)) : ∃ p : MvPolynomial (Fin 1) k,
    w - WeylAlgebra.ofPolynomial p ∈ Ideal.span {(WeylAlgebra.D 0 : WeylAlgebra k (Fin 1))} := by
  suffices h : ∀ (a b : WeylAlgebra k (Fin 1)) (p : MvPolynomial (Fin 1) k),
      b - WeylAlgebra.ofPolynomial p ∈ Ideal.span {(WeylAlgebra.D 0 : WeylAlgebra k (Fin 1))} →
        ∃ q : MvPolynomial (Fin 1) k, a * b - WeylAlgebra.ofPolynomial q ∈
          Ideal.span {(WeylAlgebra.D 0 : WeylAlgebra k (Fin 1))} by
    simpa using h w 1 1 (by simp)
  intro a
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective k (WeylAlgebra.Rel k (Fin 1)) a
  induction a using FreeAlgebra.induction with
  | grade0 c =>
    intro b p h
    refine ⟨MvPolynomial.C c * p, ?_⟩
    rw [AlgHom.commutes, ← MvPolynomial.algebraMap_eq, map_mul, AlgHom.commutes, ← mul_sub]
    exact Ideal.mul_mem_left _ _ h
  | grade1 g =>
    intro b p h
    cases g with
    | inl i =>
      refine ⟨MvPolynomial.X i * p, ?_⟩
      rw [map_mul, WeylAlgebra.ofPolynomial_X]
      change WeylAlgebra.X i * b - _ ∈ _
      rw [← mul_sub]
      exact Ideal.mul_mem_left _ _ h
    | inr i =>
      obtain rfl : i = 0 := Subsingleton.elim _ _
      refine ⟨MvPolynomial.pderiv 0 p, ?_⟩
      change WeylAlgebra.D 0 * b - _ ∈ _
      have h1 := WeylAlgebra.D_mul_ofPolynomial 0 p
      rw [← sub_eq_iff_eq_add'] at h1
      rw [← h1, ← sub_add, ← mul_sub]
      exact add_mem (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
  | mul a b ha hb =>
    intro c p h
    obtain ⟨q, hq⟩ := hb c p h
    obtain ⟨r, hr⟩ := ha _ q hq
    exact ⟨r, by rwa [map_mul, mul_assoc]⟩
  | add a b ha hb =>
    intro c p h
    obtain ⟨q, hq⟩ := ha c p h
    obtain ⟨r, hr⟩ := hb c p h
    refine ⟨q + r, ?_⟩
    rw [map_add, map_add, add_mul, add_sub_add_comm]
    exact add_mem hq hr

/-- The functions on the line are the Weyl algebra modulo `∂`. -/
theorem nonempty_structureSheaf_iso :
    Nonempty (AffineDModule.structureSheaf k (Fin 1) ≅ weylQuotient k) := by
  let ψ : WeylAlgebra k (Fin 1) →ₗ[WeylAlgebra k (Fin 1)] AffineDModule.structureSheaf k (Fin 1) :=
    LinearMap.toSpanSingleton _ _ (AffineDModule.functionSection 1)
  have h1 : ∀ p : MvPolynomial (Fin 1) k, ψ (WeylAlgebra.ofPolynomial p) =
      AffineDModule.functionSection p := fun p =>
    (AffineDModule.Connection.ofPolynomial_smul_section
      (N := ModuleCat.of (MvPolynomial (Fin 1) k) (MvPolynomial (Fin 1) k)) _ p 1).trans
        (congrArg _ (mul_one p))
  have h2 : ψ (WeylAlgebra.D 0) = 0 :=
    (AffineDModule.D_smul_functionSection 0 1).trans (congrArg _ MvPolynomial.pderiv_one)
  have hle : Ideal.span {(WeylAlgebra.D 0 : WeylAlgebra k (Fin 1))} ≤ LinearMap.ker ψ :=
    Ideal.span_le.2 (Set.singleton_subset_iff.2 h2)
  have hker : Ideal.span {(WeylAlgebra.D 0 : WeylAlgebra k (Fin 1))} = LinearMap.ker ψ := by
    refine le_antisymm hle fun w hw => ?_
    obtain ⟨p, hp⟩ := exists_sub_ofPolynomial_mem k w
    have h3 : AffineDModule.functionSection p = 0 := by
      rw [← h1, ← sub_eq_zero.1 ((map_sub ψ w _).symm.trans (hle hp))]
      exact hw
    have h4 : p = 0 := h3
    rwa [h4, map_zero, sub_zero] at hp
  exact ⟨((Submodule.quotEquivOfEq _ _ hker).trans
    (ψ.quotKerEquivOfSurjective fun p => ⟨_, h1 p⟩)).symm.toModuleIso⟩

end DerivedGeometry.DGExamples
