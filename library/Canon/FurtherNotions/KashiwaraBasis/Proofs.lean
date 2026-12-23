/-
Kashiwara's upper global basis of the quantized coordinate ring of `SL₂`: proof.
-/
import Canon.FurtherNotions.KashiwaraBasis.Statements
import Canon.Lemmas.ComparisonTheorems.KashiwaraBasis.Form
import Canon.Lemmas.ComparisonTheorems.KashiwaraBasis.Global
import Canon.Lemmas.ComparisonTheorems.KashiwaraBasis.RingPeterWeyl

/-!
# Kashiwara's upper global basis of `A_v(sl₂)` consists of monomials: proof

The isomorphism `Φ` from `O_q(SL₂)`, `q = v⁻¹`, onto the quantized coordinate ring sends the four
generators to the matrix coefficients `a`, `b`, `c`, `d` of the two-dimensional module
(`exists_algEquiv_kashiwaraRing`). The image of each monomial has the properties that define the
element `G^up(b' ⊗ b)` for one element `b' ⊗ b` of the crystal, every element of the crystal occurs
once, and nothing else has these properties (`isUpperGlobal_iff`). The `ℤ[v, v⁻¹]`-form is
`O_q(SL₂)` over `ℤ[v, v⁻¹]` (`exists_algEquiv_form`), and the presentation by generators and
relations is compatible with base change.
-/

open QuantumGroup TensorProduct

universe u

namespace ComparisonTheorems.KashiwaraBasis

/-- **The upper global basis of Kashiwara's quantized coordinate ring of `SL₂`**: proof of
`ComparisonTheorems.KashiwaraBasis.bijOn_kashiwaraBasis_upperGlobal`.

Route: the presentation of the coordinate ring by `a`, `b`, `c`, `d` is
`exists_algEquiv_kashiwaraRing`, the Peter–Weyl theorem is `bijective_toModule_matrixCoefficient`,
the existence and uniqueness of the elements `G^up(b' ⊗ b)` is `existsUnique_isUpperGlobal`, and the
equality of the upper global basis with the set of monomials is `bijOn_kashiwaraBasis`. Departures:
the source has existence and uniqueness from its general theorem on balanced triples; here both
follow from the values of the monomials on the ordered monomials of the quantum group
(`IsPairing.monomial_a_wordFE`, `IsPairing.monomial_d_wordEF`), which show that the monomials have
the required properties and span the form over `ℤ[v, v⁻¹]` (`IsPairing.eq_monomial_iff`,
`IsPairing.forall_apply_mem_iff`). The base change to other rings, which the source does not treat,
is `existsUnique_baseChange_form` with `image_baseChange_form`. -/
theorem bijOn_kashiwaraBasis_upperGlobal_proved :
    ∃ a b c d : kashiwaraForm,
      (a : kashiwaraRing) = matrixCoefficient 1 (LinearMap.proj 0 ⊗ₜ Pi.single 0 1) ∧
      (b : kashiwaraRing) = matrixCoefficient 1 (LinearMap.proj 0 ⊗ₜ Pi.single 1 1) ∧
      (c : kashiwaraRing) = matrixCoefficient 1 (LinearMap.proj 1 ⊗ₜ Pi.single 0 1) ∧
      (d : kashiwaraRing) = matrixCoefficient 1 (LinearMap.proj 1 ⊗ₜ Pi.single 1 1) ∧
      Algebra.adjoin (RatFunc ℚ) {(a : kashiwaraRing), ↑b, ↑c, ↑d} = ⊤ ∧
      Function.Bijective (DirectSum.toModule (RatFunc ℚ) ℕ kashiwaraRing matrixCoefficient) ∧
      (∀ (n : ℕ) (k l : Fin n.succ), ∃! φ, IsUpperGlobal n k l φ) ∧
      (∃ Φ : OqSL2 (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹ ≃ₐ[RatFunc ℚ]
          kashiwaraRing,
        Φ OqSL2.a = a ∧ Φ OqSL2.b = b ∧ Φ OqSL2.c = c ∧ Φ OqSL2.d = d ∧
          Set.BijOn Φ (OqSL2.kashiwaraBasis _ _) {φ | ∃ n k l, IsUpperGlobal n k l φ}) ∧
      ∀ (R : Type u) [CommRing R] (q : Rˣ), ∃ f : laurentSubalgebra ℤ ℚ →+* R,
        (∃ x : laurentSubalgebra ℤ ℚ, (x : RatFunc ℚ) = RatFunc.X⁻¹ ∧ f x = q) ∧
          letI := f.toAlgebra
          ∃ Ψ : R ⊗[laurentSubalgebra ℤ ℚ] kashiwaraForm ≃ₐ[R] OqSL2 R q,
            Ψ (1 ⊗ₜ a) = OqSL2.a ∧ Ψ (1 ⊗ₜ b) = OqSL2.b ∧ Ψ (1 ⊗ₜ c) = OqSL2.c ∧
              Ψ (1 ⊗ₜ d) = OqSL2.d ∧
              (fun φ : kashiwaraForm => Ψ (1 ⊗ₜ φ)) '' {φ | ∃ n k l, IsUpperGlobal n k l φ} =
                OqSL2.kashiwaraBasis R q := by
  obtain ⟨Φ, h⟩ := exists_algEquiv_kashiwaraRing
  obtain ⟨e, ha, hb, hc, hd⟩ := exists_algEquiv_form h (I := kashiwaraForm) fun φ => Iff.rfl
  refine ⟨e OqSL2.a, e OqSL2.b, e OqSL2.c, e OqSL2.d, ha.trans h.eq_matrixCoefficient.1,
    hb.trans h.eq_matrixCoefficient.2.1, hc.trans h.eq_matrixCoefficient.2.2.1,
    hd.trans h.eq_matrixCoefficient.2.2.2, ?_, bijective_toModule_matrixCoefficient Φ h,
    existsUnique_isUpperGlobal h,
    ⟨Φ, ha.symm, hb.symm, hc.symm, hd.symm, bijOn_kashiwaraBasis h⟩, fun R _ q => ?_⟩
  · rw [ha, hb, hc, hd]
    refine Algebra.eq_top_iff.2 fun φ => ?_
    obtain ⟨x, rfl⟩ := Φ.surjective φ
    induction x using OqSL2.Presented.induction_on with
    | algebraMap r => exact Φ.commutes r ▸ Subalgebra.algebraMap_mem _ r
    | a => exact Algebra.subset_adjoin (.inl rfl)
    | b => exact Algebra.subset_adjoin (.inr (.inl rfl))
    | c => exact Algebra.subset_adjoin (.inr (.inr (.inl rfl)))
    | d => exact Algebra.subset_adjoin (.inr (.inr (.inr rfl)))
    | add x y hx hy => exact map_add Φ x y ▸ add_mem hx hy
    | mul x y hx hy => exact map_mul Φ x y ▸ mul_mem hx hy
  · obtain ⟨f, hf⟩ := exists_ringHom_laurentInvUnit R q
    refine ⟨f, ⟨laurentInvUnit, Units.val_inv_eq_inv_val _, hf⟩, ?_⟩
    let _ := f.toAlgebra
    obtain ⟨Ξ, hΞ, -⟩ := existsUnique_baseChange_form h (fun _ => Iff.rfl) R q hf ha hb hc hd
    refine ⟨Ξ, hΞ.1, hΞ.2.1, hΞ.2.2.1, hΞ.2.2.2, ?_⟩
    rw [← image_baseChange_form ha hb hc hd hΞ, (bijOn_kashiwaraBasis h).image_eq]
    rfl

end ComparisonTheorems.KashiwaraBasis
