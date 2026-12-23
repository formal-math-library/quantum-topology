import Canon.KLR.GrothendieckRing
import Canon.KLR.DividedModule
import Canon.KLR.GraphCartanDatum
import Canon.Algebra.TwistedBialgebra
import Canon.QuantumGroup.IntegralForm
import Canon.QuantumGroup.LusztigIntegralForm
import Canon.QuantumGroup.LusztigComul

/-!
# The categorification of Lusztig's integral form by the algebras `R(ν)`: statements

For a graph `Γ` with vertex set `I` and a field `k`, Khovanov and Lauda define a homomorphism
`γ` from Lusztig's integral form `A_f` of the algebra `f` of the graph to the Grothendieck ring
`K₀(R) = ⨁_ν K₀(R(ν))` of the algebras `R(ν)` of the graph over `k`. It sends a product of
divided powers to the class of the projective module of the sequence, it is injective, and it
respects the comultiplications, the bilinear forms and the bar involutions (Proposition 3.4).
It is an isomorphism of `ℕ[I]`-graded twisted bialgebras (Theorem 1.1).

The comultiplication `[Res]` and the pairing of `K₀(R)` enter through the properties
`KLRAlgebra.K0.IsComul` and `KLRAlgebra.K0.IsGdimPairing`, which determine them: the statements
say that there are maps with these properties for which the claims hold.
-/

universe u v

open scoped TensorProduct DirectSum

namespace KLRAlgebra

open QuantumGroup

open scoped RatFunc in
/-- Khovanov–Lauda, Proposition 3.4. Let `G` be a graph on `I` and `k` a field; let `f` be
Lusztig's algebra of the Cartan datum of the graph, `A_f` its integral form over
`ℤ[q, q⁻¹] ⊆ ℚ(q)`, and `q` the variable of `ℚ(q)`. The Grothendieck ring
`K₀(R) = ⨁_ν K₀(R(ν))` has a comultiplication `Δ = [Res]` induced by restriction and a pairing
`B` given by graded dimensions, and there is a ring homomorphism `γ` from `A_f` to `K₀(R)` that
is linear over `ℤ[q, q⁻¹]` (it sends `q x` to `q γ(x)`), sends each product
`θ_{i₁}^(a₁) ⋯ θ_{i_r}^(a_r)` of divided powers to the class `[P_i]` of the sequence
`i = i₁^(a₁) ⋯ i_r^(a_r)`, and is injective. It converts the comultiplication `r` into `[Res]`,
`[Res] ∘ γ = (γ ⊗ γ) ∘ r`: `r(x)` is a sum of tensors `y ⊗ z` of elements of `A_f`, and for every
such expression of `r(x)`, `[Res](γ(x))` is the sum of the `γ(y) ⊗ γ(z)`. It takes Lusztig's
form to the pairing of `K₀(R)`: the Laurent expansion of `(x, y)` in `q` has the coefficients of
`(γ(x), γ(y))`. It takes the bar involution of `A_f` to that of `K₀(R)`.

Catalogue: qt-prop-categorification-homomorphism-from-the-quantum-group-to-the
First proved or stated (we believe): Khovanov–Lauda (2009), A diagrammatic approach to categorification of quantum groups I. -/
theorem exists_ringHom_integralForm_k0 {I : Type u} [DecidableEq I] (G : SimpleGraph I)
    (k : Type v) [Field k] :
    ∃ (γ : LusztigAlgebraB.integralForm (graphCartanDatum G) →+*
        ⨁ ν, KTheory.GradedK0 (grading (graphForm G) (graphDatum (k := k) G) ν))
      (Δ : (⨁ ν, KTheory.GradedK0 (grading (graphForm G) (graphDatum (k := k) G) ν))
        →ₗ[LaurentPolynomial ℤ]
        (⨁ ν, KTheory.GradedK0 (grading (graphForm G) (graphDatum (k := k) G) ν))
          ⊗[LaurentPolynomial ℤ]
          (⨁ ν, KTheory.GradedK0 (grading (graphForm G) (graphDatum (k := k) G) ν)))
      (B : (⨁ ν, KTheory.GradedK0 (grading (graphForm G) (graphDatum (k := k) G) ν)) →+
        (⨁ ν, KTheory.GradedK0 (grading (graphForm G) (graphDatum (k := k) G) ν)) →+
          LaurentSeries ℤ),
      K0.IsComul (graphForm G) (graphDatum G) Δ ∧
      K0.IsGdimPairing (graphForm G) (graphDatum G) B ∧
      (∀ x y : LusztigAlgebraB.integralForm (graphCartanDatum G),
        (y : LusztigAlgebraB (graphCartanDatum G)) =
          (RatFunc.X : RatFunc ℚ) • (x : LusztigAlgebraB (graphCartanDatum G)) →
        γ y = (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • γ x) ∧
      (∀ (w : List (I × ℕ)) (x : LusztigAlgebraB.integralForm (graphCartanDatum G)),
        (x : LusztigAlgebraB (graphCartanDatum G)) = (w.map fun p => dividedPowerB
          (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (LusztigAlgebraB.theta (graphCartanDatum G) p.1) p.2).prod →
        γ x = DirectSum.of
          (fun ν => KTheory.GradedK0 (grading (graphForm G) (graphDatum (k := k) G) ν))
          (divModule (graphForm G) (graphDatum (k := k) G) w).1
          (KTheory.SplitK0.of (divModule (graphForm G) (graphDatum (k := k) G) w).2)) ∧
      Function.Injective γ ∧
      (∀ x : LusztigAlgebraB.integralForm (graphCartanDatum G),
        (∃ l : List (LusztigAlgebraB.integralForm (graphCartanDatum G) ×
            LusztigAlgebraB.integralForm (graphCartanDatum G)),
          LusztigAlgebraB.comul (graphCartanDatum G) (x : LusztigAlgebraB (graphCartanDatum G)) =
            (l.map fun p => (p.1 : LusztigAlgebraB (graphCartanDatum G)) ⊗ₜ[RatFunc ℚ]
              (p.2 : LusztigAlgebraB (graphCartanDatum G))).sum) ∧
        ∀ l : List (LusztigAlgebraB.integralForm (graphCartanDatum G) ×
            LusztigAlgebraB.integralForm (graphCartanDatum G)),
          LusztigAlgebraB.comul (graphCartanDatum G) (x : LusztigAlgebraB (graphCartanDatum G)) =
            (l.map fun p => (p.1 : LusztigAlgebraB (graphCartanDatum G)) ⊗ₜ[RatFunc ℚ]
              (p.2 : LusztigAlgebraB (graphCartanDatum G))).sum →
          Δ (γ x) = (l.map fun p => γ p.1 ⊗ₜ[LaurentPolynomial ℤ] γ p.2).sum) ∧
      (∀ (x y : LusztigAlgebraB.integralForm (graphCartanDatum G)) (N : ℤ),
        (algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (LusztigAlgebraB.form (graphCartanDatum G)
            (x : LusztigAlgebraB (graphCartanDatum G))
            (y : LusztigAlgebraB (graphCartanDatum G)))).coeff N =
          ((B (γ x) (γ y)).coeff N : ℚ)) ∧
      ∀ x : LusztigAlgebraB.integralForm (graphCartanDatum G),
        ∃ y : LusztigAlgebraB.integralForm (graphCartanDatum G),
          (y : LusztigAlgebraB (graphCartanDatum G)) =
            LusztigAlgebraB.bar (graphCartanDatum G) (x : LusztigAlgebraB (graphCartanDatum G)) ∧
          γ y = K0.bar (graphForm G) (graphDatum G) (γ x) := sorry

/-- Khovanov–Lauda, Theorem 1.1. Let `G` be a graph on `I` and `k` a field; let `f` be Lusztig's
algebra of the Cartan datum of the graph, `A_f` its integral form over `ℤ[q, q⁻¹] ⊆ ℚ(q)`, and
`q` the variable. The Grothendieck ring `K₀(R) = ⨁_ν K₀(R(ν))` has a comultiplication
`Δ = [Res]` induced by restriction, and the comultiplication `r` of `f` restricts to a map `Δ'`
from `A_f` to its tensor square over `ℤ[q, q⁻¹]`, the comultiplication of `A_f`. There is a
unique ring homomorphism `γ` from `A_f` to `K₀(R)` that is linear over `ℤ[q, q⁻¹]` and sends each
product `θ_{i₁}^(a₁) ⋯ θ_{i_r}^(a_r)` of divided powers to the class `[P_i]` of the sequence
`i = i₁^(a₁) ⋯ i_r^(a_r)`. It is bijective, it sends the part of `A_f` of weight `ν` into
`K₀(R(ν))`, and it carries the comultiplication of `A_f` to `[Res]`,
`[Res] ∘ γ = (γ ⊗ γ) ∘ Δ'`: whenever `Δ'(x)` is a sum of tensors `y ⊗ z`, `[Res](γ(x))` is the
sum of the `γ(y) ⊗ γ(z)`. The summands `K₀(R(ν))`, for `ν` in `ℕ[I]`, make `K₀(R)` a
graded algebra, and with `[Res]` a twisted bialgebra: `[Res]` is multiplicative for the product
`(x₁ ⊗ x₂)(x₁' ⊗ x₂') = q^(-|x₂|·|x₁'|) x₁ x₁' ⊗ x₂ x₂'` on the tensor square, where `ν · ν'`
is the bilinear form on `ℕ[I]` with the values `i · j` of the graph on the vertices. Likewise
the weight spaces make `A_f` a graded algebra over `ℤ[q, q⁻¹]`, and with `Δ'` a twisted
bialgebra, for the same form and the unit `q` of `ℤ[q, q⁻¹]`.

Catalogue: qt-thm-khovanov-lauda-rouquier-categorification-theorem
First proved or stated (we believe): Khovanov–Lauda (2009), A diagrammatic approach to categorification of quantum groups I. -/
theorem existsUnique_ringHom_integralForm_k0_bijective {I : Type u} [DecidableEq I]
    (G : SimpleGraph I) (k : Type v) [Field k] :
    ∃ (Δ : (⨁ ν, KTheory.GradedK0 (grading (graphForm G) (graphDatum (k := k) G) ν))
        →ₗ[LaurentPolynomial ℤ]
        (⨁ ν, KTheory.GradedK0 (grading (graphForm G) (graphDatum (k := k) G) ν))
          ⊗[LaurentPolynomial ℤ]
          (⨁ ν, KTheory.GradedK0 (grading (graphForm G) (graphDatum (k := k) G) ν)))
      (qS : (laurentSubalgebra ℤ ℚ)ˣ)
      (Δ' : LusztigAlgebraB.integralForm (graphCartanDatum G) →ₗ[laurentSubalgebra ℤ ℚ]
        LusztigAlgebraB.integralForm (graphCartanDatum G) ⊗[laurentSubalgebra ℤ ℚ]
          LusztigAlgebraB.integralForm (graphCartanDatum G)),
      K0.IsComul (graphForm G) (graphDatum G) Δ ∧
      ((qS : laurentSubalgebra ℤ ℚ) : RatFunc ℚ) = RatFunc.X ∧
      (∀ x : LusztigAlgebraB.integralForm (graphCartanDatum G),
        ∃ l : List (LusztigAlgebraB.integralForm (graphCartanDatum G) ×
            LusztigAlgebraB.integralForm (graphCartanDatum G)),
          Δ' x = (l.map fun p => p.1 ⊗ₜ[laurentSubalgebra ℤ ℚ] p.2).sum ∧
          LusztigAlgebraB.comul (graphCartanDatum G) (x : LusztigAlgebraB (graphCartanDatum G)) =
            (l.map fun p => (p.1 : LusztigAlgebraB (graphCartanDatum G)) ⊗ₜ[RatFunc ℚ]
              (p.2 : LusztigAlgebraB (graphCartanDatum G))).sum) ∧
      (∃ γ : LusztigAlgebraB.integralForm (graphCartanDatum G) →+*
          ⨁ ν, KTheory.GradedK0 (grading (graphForm G) (graphDatum (k := k) G) ν),
        ((∀ x y : LusztigAlgebraB.integralForm (graphCartanDatum G),
            (y : LusztigAlgebraB (graphCartanDatum G)) =
              (RatFunc.X : RatFunc ℚ) • (x : LusztigAlgebraB (graphCartanDatum G)) →
            γ y = (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • γ x) ∧
          ∀ (w : List (I × ℕ)) (x : LusztigAlgebraB.integralForm (graphCartanDatum G)),
            (x : LusztigAlgebraB (graphCartanDatum G)) = (w.map fun p => dividedPowerB
              (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
              (LusztigAlgebraB.theta (graphCartanDatum G) p.1) p.2).prod →
            γ x = DirectSum.of
              (fun ν => KTheory.GradedK0 (grading (graphForm G) (graphDatum (k := k) G) ν))
              (divModule (graphForm G) (graphDatum (k := k) G) w).1
              (KTheory.SplitK0.of (divModule (graphForm G) (graphDatum (k := k) G) w).2)) ∧
        (∀ γ' : LusztigAlgebraB.integralForm (graphCartanDatum G) →+*
            ⨁ ν, KTheory.GradedK0 (grading (graphForm G) (graphDatum (k := k) G) ν),
          (∀ x y : LusztigAlgebraB.integralForm (graphCartanDatum G),
            (y : LusztigAlgebraB (graphCartanDatum G)) =
              (RatFunc.X : RatFunc ℚ) • (x : LusztigAlgebraB (graphCartanDatum G)) →
            γ' y = (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • γ' x) →
          (∀ (w : List (I × ℕ)) (x : LusztigAlgebraB.integralForm (graphCartanDatum G)),
            (x : LusztigAlgebraB (graphCartanDatum G)) = (w.map fun p => dividedPowerB
              (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
              (LusztigAlgebraB.theta (graphCartanDatum G) p.1) p.2).prod →
            γ' x = DirectSum.of
              (fun ν => KTheory.GradedK0 (grading (graphForm G) (graphDatum (k := k) G) ν))
              (divModule (graphForm G) (graphDatum (k := k) G) w).1
              (KTheory.SplitK0.of (divModule (graphForm G) (graphDatum (k := k) G) w).2)) →
          γ' = γ) ∧
        Function.Bijective γ ∧
        (∀ (ν : I →₀ ℕ) (x : LusztigAlgebraB.integralForm (graphCartanDatum G)),
          (x : LusztigAlgebraB (graphCartanDatum G)) ∈
            LusztigAlgebraB.weightSpace (graphCartanDatum G) ν →
          γ x ∈ LinearMap.range (DirectSum.lof (LaurentPolynomial ℤ) (Multiset I)
            (fun ν => KTheory.GradedK0 (grading (graphForm G) (graphDatum (k := k) G) ν))
            (Finsupp.toMultiset ν))) ∧
        ∀ (x : LusztigAlgebraB.integralForm (graphCartanDatum G))
          (l : List (LusztigAlgebraB.integralForm (graphCartanDatum G) ×
            LusztigAlgebraB.integralForm (graphCartanDatum G))),
          Δ' x = (l.map fun p => p.1 ⊗ₜ[laurentSubalgebra ℤ ℚ] p.2).sum →
          Δ (γ x) = (l.map fun p => γ p.1 ⊗ₜ[LaurentPolynomial ℤ] γ p.2).sum) ∧
      (∃ _ : GradedAlgebra fun ν : I →₀ ℕ => LinearMap.range (DirectSum.lof
          (LaurentPolynomial ℤ) (Multiset I)
          (fun ν => KTheory.GradedK0 (grading (graphForm G) (graphDatum (k := k) G) ν))
          (Finsupp.toMultiset ν)),
        IsTwistedBialgebra (LaurentPolynomial.isUnit_T 1).unit
          (Finsupp.liftAddHom fun i : I => multiplesHom ((I →₀ ℕ) →+ ℤ)
            (Finsupp.liftAddHom fun j : I => multiplesHom ℤ (graphForm G i j)))
          (fun ν : I →₀ ℕ => LinearMap.range (DirectSum.lof (LaurentPolynomial ℤ) (Multiset I)
            (fun ν => KTheory.GradedK0 (grading (graphForm G) (graphDatum (k := k) G) ν))
            (Finsupp.toMultiset ν))) Δ) ∧
      ∃ _ : GradedAlgebra fun ν : I →₀ ℕ => Submodule.comap
          (LusztigAlgebraB.integralForm (graphCartanDatum G)).val.toLinearMap
          ((LusztigAlgebraB.weightSpace (graphCartanDatum G) ν).restrictScalars
            (laurentSubalgebra ℤ ℚ)),
        IsTwistedBialgebra qS
          (Finsupp.liftAddHom fun i : I => multiplesHom ((I →₀ ℕ) →+ ℤ)
            (Finsupp.liftAddHom fun j : I => multiplesHom ℤ (graphForm G i j)))
          (fun ν : I →₀ ℕ => Submodule.comap
            (LusztigAlgebraB.integralForm (graphCartanDatum G)).val.toLinearMap
            ((LusztigAlgebraB.weightSpace (graphCartanDatum G) ν).restrictScalars
              (laurentSubalgebra ℤ ℚ))) Δ' := sorry

end KLRAlgebra
