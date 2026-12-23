import Canon.Bridge.Proofs.KZ.DrinfeldKohnoComplex
import Canon.Bridge.Proofs.KZ.FormalClause
import Canon.Bridge.Proofs.Lie.DefiningForm
import Canon.KZ.DrinfeldKohno.Statements

/-!
# The Drinfeld–Kohno theorem: proof

The theorem is put together from the existence of a defining form, the comparison at a complex
parameter and the comparison for formal `ℏ`.
-/

open scoped TensorProduct

open PowerSeries ModuleCat

-- the instances that the statement finds, ahead of those that the lemmas import
attribute [local instance 1100] instIsTorsionFreeOfIsDomainOfNoZeroSMulDivisors
  LieAlgebra.IsSimple.instIsSemisimple

namespace KZ

/-- **Drinfeld–Kohno theorem.**

Route: the argument of the source for formal `ℏ`, for the facts that it cites. The triviality of
`U_ℏ` as an algebra is `Canon.FormalQuantumGroup.nonempty_envelopingTrivialisation`, by Whitehead's
second lemma, `Canon.Whitehead.exists_d₁₂_eq_of_locallyFinite`; that the quantum group has the form
of the Drinfeld category of the associator of the Knizhnik–Zamolodchikov equation is
`Canon.FiniteType.IsStandardCasimir.exists_twistData`, a twist that gauges the associator to `1`
and `exp (ℏt / 2)` to the R-matrix; that the monodromy is the braid representation of this
category is `Canon.FiniteType.KZ.exists_intertwiner`; together they give
`Canon.FiniteType.KZ.exists_intertwiner_formal`. Departures: for complex `ℏ` the source refers to
the literature on the integral formulas and on affine Lie algebras; here each sector of a tensor
power is compared through traces of words, which follow from the formal case
(`Canon.FiniteType.KZ.exists_intertwiner_complex`). The existence of the defining form, which the
statement adds, is `Bridge.SimpleLie.exists_isDefiningForm`. The two clauses are carried from
Serre's Lie algebra of the Cartan datum to `𝔤` along `Bridge.SimpleLie.serreHom`, with
`Bridge.SimpleLie.exists_isStandardCasimir_map_eq` for the Casimir tensor:
`Bridge.KZ.exists_formal_equivalence` and `Bridge.KZ.exists_monodromy_equiv_rMatrix`. -/
theorem drinfeld_kohno_proved {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [LieAlgebra.IsSimple ℂ g] {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule g V]
    [LieModule ℂ g V] [FiniteDimensional ℂ V] (n : ℕ) (hn : 1 ≤ n) :
    (∃ (r : ℕ) (H : LieSubalgebra ℂ g) (b : LieAlgebra.Basis (Fin r) H)
        (C : QuantumGroup.CartanDatum (Fin r)) (B : LinearMap.BilinForm ℂ g),
        QuantumGroup.IsDefiningForm b C B) ∧
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {H : LieSubalgebra ℂ g}
      (b : LieAlgebra.Basis ι H) (C : QuantumGroup.CartanDatum ι)
      (B : LinearMap.BilinForm ℂ g) (hB : QuantumGroup.IsDefiningForm b C B),
      (∀ (ħ : ℂ) (s : ℂˣ), (∀ r : ℚ, ħ ≠ Real.pi * Complex.I * r) →
        (s : ℂ) = Complex.exp (ħ / (2 * C.index)) →
        ∃ (hq : ∀ m : ℕ, m ≠ 0 → (s ^ C.index) ^ m ≠ 1)
          (c : Module.End ℂ
            (QuantumGroup.deformation b V C hB.1 hB.2.2.2.2.2.2 (s ^ C.index) hq ⊗[ℂ]
              QuantumGroup.deformation b V C hB.1 hB.2.2.2.2.2.2 (s ^ C.index) hq)),
          QuantumGroup.IsRMatrixBraiding C s c ∧
          ∃ (ρ : Braid.BraidGroup n →* (Module.End ℂ (⨂[ℂ]^n V))ˣ)
            (ρq : Braid.BraidGroup n →* (Module.End ℂ (⨂[ℂ]^n
              (QuantumGroup.deformation b V C hB.1 hB.2.2.2.2.2.2 (s ^ C.index) hq)))ˣ)
            (φ : (⨂[ℂ]^n V) ≃ₗ[ℂ]
              ⨂[ℂ]^n (QuantumGroup.deformation b V C hB.1 hB.2.2.2.2.2.2 (s ^ C.index) hq)),
            IsMonodromyRep V ħ (LieAlgebra.casimirTensor B) n ρ ∧
            (∀ i, (ρq (Braid.BraidGroup.σ i)).val = TensorPower.adjacentOperator ℂ _ n i c) ∧
            ∀ β, φ.toLinearMap ∘ₗ (ρ β).val = (ρq β).val ∘ₗ φ.toLinearMap) ∧
      ∃ (_ : QuantumGroup.IsCartanForm ((1 / 2 : ℂ) • H.dualForm B) b.baseSupp),
        (∃ (M : QuantumGroup.HadicWeightRep ⊤ ((1 / 2 : ℂ) • H.dualForm B) b.baseSupp)
          (π : M.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V), M.IsDeformation b V π) ∧
        ∀ (M : QuantumGroup.HadicWeightRep ⊤ ((1 / 2 : ℂ) • H.dualForm B) b.baseSupp)
          (π : M.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V), M.IsDeformation b V π →
          ∃ c : QuantumGroup.HadicWeightRep.Hom (M.tensorObj M) (M.tensorObj M),
            QuantumGroup.HadicWeightRep.IsRMatrixBraiding c ∧
            ∃ (ρ : Braid.BraidGroup n →* (PowerSeries (Module.End ℂ (⨂[ℂ]^n V)))ˣ)
              (ρq : Braid.BraidGroup n →* (Module.End ℂ⟦X⟧ (⨂[ℂ⟦X⟧]^n M.M))ˣ)
              (m : ℕ) (e : Module.Basis (Fin m) ℂ (⨂[ℂ]^n V))
              (u : Module.Basis (Fin m) ℂ⟦X⟧ (⨂[ℂ⟦X⟧]^n M.M)),
              IsFormalMonodromyRep V (LieAlgebra.casimirTensor B) n ρ ∧
              (∀ i, (ρq (Braid.BraidGroup.σ i)).val =
                TensorPower.adjacentOperator ℂ⟦X⟧ M.M n i c.hom) ∧
              ∀ β x y, LinearMap.toMatrix u u (ρq β).val x y =
                PowerSeries.mk fun j =>
                  LinearMap.toMatrix e e (PowerSeries.coeff j (ρ β).val) x y := by
  exact ⟨Bridge.SimpleLie.exists_isDefiningForm, fun b C B hB =>
    have hCF := Bridge.SimpleLie.isCartanForm_half_dualForm hB
    ⟨fun ħ s hħ hs => Bridge.KZ.exists_monodromy_equiv_rMatrix hn b C B hB ħ s hħ hs,
      hCF, Bridge.KZ.exists_isDeformation hB V,
      fun M π hπ => Bridge.KZ.exists_formal_equivalence hB V n M π hπ⟩⟩

end KZ
