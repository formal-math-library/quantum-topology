import Canon.DrinfeldCategory.Associator.Statements
import Canon.Lemmas.DrinfeldCategory.AssociatorBridge
import Canon.Lemmas.DrinfeldCategory.AssociatorDescent
import Canon.Lemmas.DrinfeldCategory.AssociatorTwistBetween
import Canon.Lemmas.Lie.PolynomialTerms
import Canon.Lemmas.Lie.TensorCoboundary

/-!
# Drinfeld's quantization of quasitriangular Lie quasi-bialgebras: proof
-/

universe u

open scoped TensorProduct

open UniversalEnvelopingAlgebra LieAlgebra

/-- **Drinfeld's quantization theorem.**  Over a field of characteristic zero, a Lie algebra
with a symmetric invariant tensor has a Drinfeld associator; any two of its Drinfeld
associators are related by twisting by an invertible invariant series with constant
term `1`; there is a universal formula for an associator, and two universal formulas for
associators are related by twisting by a universal formula.

Route: the source states the theorem without proof and refers to Drinfeld, who gets an associator
over the complex numbers from the Knizhnik–Zamolodchikov equations, and existence over a field of
characteristic zero and uniqueness up to twisting from an induction on the degree whose obstructions
are cohomology classes that vanish. The categorical definition is first compared with identities in
the tensor powers of `U(g)`, a step the source leaves implicit:
`LieAlgebra.IsAlgAssociator.isDrinfeldAssociator` (pentagon, triangle and hexagon identities of the
constraints from the relations for the series) and `LieAlgebra.IsDrinfeldAssociator.isAlgAssociator`
(the relations from the identities on the regular module `U(g)[[ℏ]]`, free since `k` is a field,
whose tensor powers are faithful; `Φ⁻¹ = Φ^{321}` from the two hexagons by
`LieAlgebra.eq_map_swap_of_hexagons`). Existence is `LieAlgebra.isAlgAssociator_ratAssociator` with
`LieAlgebra.coeff_one_ratAssociator` and `LieAlgebra.coeff_two_ratAssociator`: the
Knizhnik–Zamolodchikov series of the Lie algebra extended to `k ⊗ ℂ` is an associator
(`LieAlgebra.isAlgAssociator_kzSeries`, from the pentagon and hexagon identities of the
Knizhnik–Zamolodchikov associator) and is brought back to `k` degree by degree, by a `k`-linear
retraction of `k ⊗ ℂ` after twists that make the terms of lower degree rational; this descent is a
departure from Drinfeld's argument, and uses the same vanishing of cohomology. Uniqueness is
`LieAlgebra.twistBetween_spec`: by induction on the degree the first difference of two associators
is an invariant cocycle (`LieAlgebra.IsAlgAssociatorBelow.linearised`) and is the coboundary of a
symmetric invariant element by `UniversalEnvelopingAlgebra.isPrimitiveOperator_symPrimitive`, where
the cohomology of the tensor powers of `U(g)` is computed with the eigenspaces of the Adams
operations instead of a Koszul resolution, and twisting by that element removes the difference
(`LieAlgebra.IsAlgAssociator.twistedAssociator`); this argument relates any two associators of any
Lie algebra, with no condition of reductivity or of universality, because the operator
`UniversalEnvelopingAlgebra.symPrimitive` is defined for every Lie algebra and sends invariant
elements to invariant elements. The universal formulas are the families `LieAlgebra.ratAssociator`
and `LieAlgebra.twistBetween`, which commute with homomorphisms of Lie algebras by
`LieAlgebra.map_ratAssociator`, `LieAlgebra.map_twistBetween` and
`UniversalEnvelopingAlgebra.mapTensorPower_symPrimitive`; a family that commutes with homomorphisms
is a natural formula by `LieAlgebra.NaturalFormula.ofNatural`, its expression being its value at the
free Lie algebra on the symbols and the sum of the `x i ⊗ y i`.  The degrees of its coefficients in
the symbols are bounded, which makes it a universal formula, because the steps of both constructions
commute with the doubling of the symbols (`LieAlgebra.FormulaDegree.exists_value_eq_ratAssociator`,
`LieAlgebra.FormulaDegree.exists_value_eq_twistBetween`).  -/
theorem LieAlgebra.exists_isDrinfeldAssociator_unique_up_to_twist_proved
    (k : Type u) [Field k] [CharZero k] (g : Type u) [LieRing g] [LieAlgebra k g]
    (t : g ⊗[k] g) (ht : LieAlgebra.IsSymmInvariantTensor k t) :
    (∃ Φ, LieAlgebra.IsDrinfeldAssociator k g t Φ) ∧
    (∀ Φ Φ', LieAlgebra.IsDrinfeldAssociator k g t Φ →
      LieAlgebra.IsDrinfeldAssociator k g t Φ' →
      ∃ F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ,
        (∀ n,
          PowerSeries.coeff n (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) ∈
          UniversalEnvelopingAlgebra.invariants k g 2) ∧
        PowerSeries.coeff 0 (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) =
          1 ∧
        Φ' = UniversalEnvelopingAlgebra.twistedAssociator k g F⁻¹ Φ) ∧
    (∃ Ψ : LieAlgebra.UniversalFormula k 3,
      ∀ (g' : Type u) [LieRing g'] [LieAlgebra k g'] (t' : g' ⊗[k] g'),
        LieAlgebra.IsSymmInvariantTensor k t' →
        LieAlgebra.IsDrinfeldAssociator k g' t' (Ψ.value g' t')) ∧
    (∀ Ψ Ψ' : LieAlgebra.UniversalFormula k 3,
      (∀ (g' : Type u) [LieRing g'] [LieAlgebra k g'] (t' : g' ⊗[k] g'),
        LieAlgebra.IsSymmInvariantTensor k t' →
        LieAlgebra.IsDrinfeldAssociator k g' t' (Ψ.value g' t') ∧
          LieAlgebra.IsDrinfeldAssociator k g' t' (Ψ'.value g' t')) →
      ∃ Ξ : LieAlgebra.UniversalFormula k 2,
        ∀ (g' : Type u) [LieRing g'] [LieAlgebra k g'] (t' : g' ⊗[k] g'),
          LieAlgebra.IsSymmInvariantTensor k t' →
          ∃ F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g'))ˣ,
            (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g')) = Ξ.value g' t' ∧
            (∀ n, PowerSeries.coeff n (Ξ.value g' t') ∈
              UniversalEnvelopingAlgebra.invariants k g' 2) ∧
            PowerSeries.coeff 0 (Ξ.value g' t') = 1 ∧
            Ψ'.value g' t' =
              UniversalEnvelopingAlgebra.twistedAssociator k g' F⁻¹ (Ψ.value g' t')) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨ratAssociator k g t, (isAlgAssociator_ratAssociator k g ht).isDrinfeldAssociator ht
      (coeff_one_ratAssociator k g t) (coeff_two_ratAssociator k g t)⟩
  · intro Φ Φ' hΦ hΦ'
    have h := twistBetween_spec ht (isPrimitiveOperator_symPrimitive k g)
      (hΦ.isAlgAssociator ht)
      (hΦ'.isAlgAssociator ht)
    exact ⟨twistBetween k g (symPrimitive k g) Φ Φ', h.1, h.2.1, h.2.2.2.2⟩
  · obtain ⟨Ψ, hΨ⟩ := FormulaDegree.exists_value_eq_ratAssociator k
    refine ⟨Ψ, fun g' _ _ t' ht' => ?_⟩
    rw [hΨ]
    exact (isAlgAssociator_ratAssociator k g' ht').isDrinfeldAssociator ht'
      (coeff_one_ratAssociator k g' t') (coeff_two_ratAssociator k g' t')
  · intro Ψ Ψ' h
    obtain ⟨Ξ, hΞ⟩ := FormulaDegree.exists_value_eq_twistBetween Ψ Ψ'
    refine ⟨Ξ, fun g' _ _ t' ht' => ?_⟩
    have hs := twistBetween_spec ht' (isPrimitiveOperator_symPrimitive k g')
      ((h g' t' ht').1.isAlgAssociator ht')
      ((h g' t' ht').2.isAlgAssociator ht')
    rw [hΞ]
    exact ⟨twistBetween k g' (symPrimitive k g') (Ψ.value g' t') (Ψ'.value g' t'), rfl,
      hs.1, hs.2.1, hs.2.2.2.2⟩
