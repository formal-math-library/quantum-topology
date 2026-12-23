/-
Kashiwara's upper global basis of the quantized coordinate ring of `SL₂` over every ring: proof.
-/
import Canon.FurtherNotions.BigonKashiwara.Statements
import Canon.Lemmas.ComparisonTheorems.KashiwaraBasis.FormBasis
import Canon.Lemmas.ComparisonTheorems.KashiwaraBasis.Global
import Canon.Lemmas.ComparisonTheorems.KashiwaraBasis.RingPeterWeyl

/-!
# Kashiwara's upper global basis of `A_v(sl₂)` and its base changes: proof

The proof reads everything off the values of the monomials `c ^ l a ^ m b ^ n` and
`c ^ l d ^ m b ^ n` of `O_p(SL₂)`, `p = v⁻¹`, on the ordered monomials in the generators of the
quantum group.

* *The coordinate ring* (`exists_algEquiv_kashiwaraRing`).  The matrix coefficients of the
  two-dimensional module satisfy the relations of `O_p(SL₂)`, and every matrix coefficient of a
  finite-dimensional module of type 1 is a combination of the monomials.
* *The global basis* (`isUpperGlobal_iff`).  The monomials are integral, fixed by the bar involution
  and congruent modulo `v L` to the elements of the crystal.  They are the only such elements,
  because the integral elements are the combinations of the monomials over `ℤ[v, v⁻¹]`.
* *The integral form* (`exists_algEquiv_form`) is therefore `O_p(SL₂)` over `ℤ[v, v⁻¹]`, and its
  base changes are `O_r(SL₂)`, with the monomials as bases.
-/

open QuantumGroup TensorProduct

universe u

namespace ComparisonTheorems.KashiwaraBasis

/-- **Kashiwara's upper global basis of the quantized coordinate ring of `SL₂` over `ℤ[v, v⁻¹]` and
over every commutative ring**: proof of
`ComparisonTheorems.KashiwaraBasis.range_upperGlobal_eq_kashiwaraBasis`.

Route: the Peter–Weyl theorem is `bijective_toModule_matrixCoefficient`, with the actions of the
quantum group in `exists_matrixCoefficient_apply`; the presentation of the coordinate ring by the
matrix coefficients of the two-dimensional module is `exists_algEquiv_kashiwaraRing`, and that of
its integral form is `exists_algEquiv_form`; the equality of the global basis with the set of
monomials is `isUpperGlobal_iff`. Departures: the source obtains the global basis from its general
theorem on balanced triples; here the monomials are shown to be integral
(`IsPairing.forall_apply_mem_iff`), fixed by the bar involution (`IsPairing.barForm_monomial`) and
congruent to the elements of the crystal (`IsPairing.monomial_sub_mem`), from their values on the
ordered monomials of the quantum group (`IsPairing.monomial_a_wordFE`,
`IsPairing.monomial_d_wordEF`), and the uniqueness (`IsPairing.eq_monomial_iff`) follows because
they span the integral form over `ℤ[v, v⁻¹]`. -/
theorem range_upperGlobal_eq_kashiwaraBasis_proved :
    (∀ n : ℕ, ∃ ρ : kashiwaraSlTwo →ₐ[RatFunc ℚ] Module.End (RatFunc ℚ) (Fin n.succ → RatFunc ℚ),
      IsIntegrable ρ ∧ ∀ ξ w (x : kashiwaraSlTwo), matrixCoefficient n (ξ ⊗ₜ w) x = ξ (ρ x w) ∧
        ∀ y z, matrixCoefficient n ((ξ ∘ₗ ρ y) ⊗ₜ ρ z w) x =
          matrixCoefficient n (ξ ⊗ₜ w) (y * x * z)) ∧
    Function.Bijective (DirectSum.toModule (RatFunc ℚ) ℕ kashiwaraRing matrixCoefficient) ∧
    ∃ (G : Module.Basis (Σ n : ℕ, Fin n.succ × Fin n.succ) (laurentSubalgebra ℤ ℚ) kashiwaraForm)
      (p : (laurentSubalgebra ℤ ℚ)ˣ)
      (Ψ : OqSL2 (laurentSubalgebra ℤ ℚ) p ≃ₐ[laurentSubalgebra ℤ ℚ] kashiwaraForm),
      (∀ n k l φ, IsUpperGlobal n k l φ ↔ φ = G ⟨n, k, l⟩) ∧
      (∃ H : Module.Basis (Σ n : ℕ, Fin n.succ × Fin n.succ) (RatFunc ℚ) kashiwaraRing,
        ∀ β, H β = G β) ∧
      ((p : laurentSubalgebra ℤ ℚ) : RatFunc ℚ) = RatFunc.X⁻¹ ∧
      Ψ OqSL2.a = matrixCoefficient 1 (LinearMap.proj 0 ⊗ₜ Pi.single 0 1) ∧
      Ψ OqSL2.b = matrixCoefficient 1 (LinearMap.proj 0 ⊗ₜ Pi.single 1 1) ∧
      Ψ OqSL2.c = matrixCoefficient 1 (LinearMap.proj 1 ⊗ₜ Pi.single 0 1) ∧
      Ψ OqSL2.d = matrixCoefficient 1 (LinearMap.proj 1 ⊗ₜ Pi.single 1 1) ∧
      Set.range G = Ψ '' OqSL2.kashiwaraBasis (laurentSubalgebra ℤ ℚ) p ∧
      ∀ (R : Type u) [CommRing R] (r : Rˣ),
        (∃! f : laurentSubalgebra ℤ ℚ →+* R, f p = r) ∧
        ∀ [Algebra (laurentSubalgebra ℤ ℚ) R], algebraMap (laurentSubalgebra ℤ ℚ) R p = r →
          ∃ Θ : R ⊗[laurentSubalgebra ℤ ℚ] kashiwaraForm ≃ₐ[R] OqSL2 R r,
            Θ (1 ⊗ₜ Ψ OqSL2.a) = OqSL2.a ∧ Θ (1 ⊗ₜ Ψ OqSL2.b) = OqSL2.b ∧
            Θ (1 ⊗ₜ Ψ OqSL2.c) = OqSL2.c ∧ Θ (1 ⊗ₜ Ψ OqSL2.d) = OqSL2.d ∧
            Set.range (fun β => Θ (1 ⊗ₜ G β)) = OqSL2.kashiwaraBasis R r := by
  obtain ⟨e, h⟩ := exists_algEquiv_kashiwaraRing
  obtain ⟨Ψ, ha, hb, hc, hd⟩ := exists_algEquiv_form h (I := kashiwaraForm) fun φ => Iff.rfl
  refine ⟨exists_matrixCoefficient_apply, bijective_toModule_matrixCoefficient e h,
    monomialBasisOf Ψ, laurentInvUnit, Ψ, fun n k l φ => ?_,
    ⟨monomialBasisOf e, fun β => (coe_monomialBasisOf ha hb hc hd β).symm⟩, rfl,
    ha.trans h.eq_matrixCoefficient.1, hb.trans h.eq_matrixCoefficient.2.1,
    hc.trans h.eq_matrixCoefficient.2.2.1, hd.trans h.eq_matrixCoefficient.2.2.2,
    range_monomialBasisOf Ψ, fun R _ r => ⟨?_, fun {_} hr => ?_⟩⟩
  · obtain ⟨s, hs⟩ := weylIndex_bijective.surjective ⟨n, k, l⟩
    have h1 := isUpperGlobal_iff h s φ
    rw [hs, ← monomialBasisOf_weylIndex e, hs, ← coe_monomialBasisOf ha hb hc hd] at h1
    exact h1
  · obtain ⟨f, hf⟩ := exists_ringHom_laurentInvUnit R r
    exact ⟨f, hf, fun g hg => ringHom_ext_laurentInvUnit (hg.trans hf.symm)⟩
  · obtain ⟨Θ, ⟨h₁, h₂, h₃, h₄⟩, -⟩ := existsUnique_baseChange_algEquiv laurentInvUnit r hr Ψ
    exact ⟨Θ, h₁, h₂, h₃, h₄, range_one_tmul_monomialBasisOf Ψ Θ h₁ h₂ h₃ h₄⟩

end ComparisonTheorems.KashiwaraBasis
