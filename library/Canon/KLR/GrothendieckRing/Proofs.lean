/-
Proofs of the theorems of Khovanov and Lauda on the homomorphism `γ` from Lusztig's integral form
to the Grothendieck ring of the algebras `R(ν)` of a graph.
-/
import Canon.KLR.GrothendieckRing.Statements
import Canon.Lemmas.KLR.Gamma.Bar
import Canon.Lemmas.KLR.Gamma.TwistedBialgebra
import Canon.Lemmas.KLR.K0.Pairing
import Canon.Lemmas.KLR.RestrictionExists

/-!
# The categorification of Lusztig's integral form by the algebras `R(ν)`: proofs

For a graph `G` and a field `k`, the Grothendieck ring `K₀(R) = ⨁_ν K₀(R(ν))` of the algebras
`R(ν)` of the graph is free over `ℤ[q, q⁻¹]`, the classes `[P_i]` of the vertices satisfy the
quantum Serre relations, and `[a]! [P_{i^(a)}] = [P_i]^a`. As Lusztig's algebra `f` is presented by
the quantum Serre relations, there is a ring homomorphism `γ` from the integral form `A_f` to
`K₀(R)` with the property `KLRAlgebra.IsGamma`: it is linear over `ℤ[q, q⁻¹]` and sends a product
of divided powers to the class of the sequence (`KLRAlgebra.exists_isGamma`).

Every other claim is proved for an arbitrary homomorphism with this property. Such a `γ` is
unique, since the products of divided powers span `A_f`. The comultiplication `[Res]` and the
pairing of `K₀(R)` are computed on the classes of sequences `i₁ ⋯ iₘ` from the basis theorem for
the algebras `R(ν)`; the values are those of Lusztig's `r` and of his form on the monomials
`θ_{i₁} ⋯ θ_{iₘ}`, and every element of `f` has a nonzero multiple in the span of the monomials
over `ℤ[q, q⁻¹]`, so `γ` converts `r` into `[Res]` and the form into the pairing. The form of `f`
is nondegenerate, so `γ` is injective. The classes of the divided power sequences span `K₀(R)`,
so `γ` is surjective, and the structure of a twisted bialgebra of `A_f` is carried to `K₀(R)`.

## Main results

* `KLRAlgebra.exists_ringHom_integralForm_k0_proved`: Proposition 3.4 of Khovanov and Lauda.
* `KLRAlgebra.existsUnique_ringHom_integralForm_k0_bijective_proved`: their Theorem 1.1.
-/

universe u v

open scoped TensorProduct DirectSum

namespace KLRAlgebra

open QuantumGroup

open scoped RatFunc in
/-- **The homomorphism `γ`** from the integral form `A_f` of Lusztig's algebra to `K₀(R)`.

Route: the published proof, with the homomorphism built on `A_f` at once and the form and
the comultiplication compared on monomials. The results that it cites, and the lemmas that stand
for them here:
the equalities `[P_{ij}] = [P_{ji}]` for `i · j = 0` and
`[P_{iji}] = [P_{i^(2)j}] + [P_{ji^(2)}]` for `i · j = -1`, which the published proof takes from
Proposition 2.13, are `KLRAlgebra.K0.divClass_single_mul_comm_graph` and
`KLRAlgebra.K0.divClass_single_mul_single_mul_single_graph`, and with
`KLRAlgebra.K0.qFactorial_smul_divClass_graph` (passing to the divided powers) they give the
quantum Serre relations `KLRAlgebra.K0.qSerre_divClass_graph`;
that the quantum Serre elements generate the ideal of relations of `f` (Lusztig, Theorem 33.1.3)
is `QuantumGroup.LusztigAlgebraB.existsUnique_algHom_of_qSerre`, proved here for every Cartan
datum, so the homomorphism of `f` to a `ℚ(q)`-algebra containing `K₀(R)` exists, and its
restriction to `A_f` has its image in `K₀(R)`:
`KLRAlgebra.exists_ringHom_integralForm_of_qSerre`, which needs that `K₀(R)` has no torsion,
`KLRAlgebra.K0.free_graph`; this gives `KLRAlgebra.exists_isGamma`;
the nondegeneracy of the form of `f` is `QuantumGroup.LusztigAlgebraB.eq_zero_of_form_eq_zero`,
and injectivity follows as published, `KLRAlgebra.IsGamma.injective`;
the bar involutions are compared on products of divided powers as published,
`KLRAlgebra.IsGamma.bar_eq`, from `KLRAlgebra.K0.bar_divClass_graph` and
`KLRAlgebra.bar_prod_dividedPower`;
the existence of `[Res]`, for which the published text cites Proposition 2.19 and the
Krull–Schmidt property, is `KLRAlgebra.K0.exists_isRestriction_graph`; Proposition 2.19 itself,
the restriction of the module of a sequence, is
`KLRAlgebra.exists_isRestrictionDecomposition_idem_graph`; the pairing exists by
`KLRAlgebra.K0.exists_isGdimPairing_graph`.
Departures: the published proof obtains the compatibility with the forms from Proposition 3.3
and the fact that its properties determine the form of `f`, and the compatibility with the
comultiplications from Proposition 3.2; here both are proved by evaluating on monomials. The
pairing of the classes of two sequences is
`KLRAlgebra.K0.IsGdimPairing.apply_divClass_simpleWord_of_symm`
and the restriction of the class of a sequence is `KLRAlgebra.K0.IsComul.map_divClass_simpleWord`,
both from the basis theorem for `R(ν)`; they agree with Lusztig's form and comultiplication on
monomials, `QuantumGroup.LusztigFree.form_word_ofFn` and
`QuantumGroup.LusztigAlgebraB.comul_mk_word_ofFn`; every element of `f` has a nonzero multiple in
the span of the monomials over `ℤ[q, q⁻¹]`, `KLRAlgebra.exists_smul_mem_span_word`, which gives
`KLRAlgebra.IsGamma.form_eq` and `KLRAlgebra.IsGamma.comul_eq`. -/
theorem exists_ringHom_integralForm_k0_proved {I : Type u} [DecidableEq I] (G : SimpleGraph I)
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
          γ y = K0.bar (graphForm G) (graphDatum G) (γ x) := by
  obtain ⟨Δ, hΔ⟩ := K0.exists_isComul_graph G k
  obtain ⟨B, hB⟩ := K0.exists_isGdimPairing_graph G k
  obtain ⟨γ, hγ⟩ := exists_isGamma G k
  exact ⟨γ, Δ, B, hΔ, hB, hγ.1, hγ.2, hγ.injective G k, fun x => hγ.comul_eq hΔ x,
    fun x y N => hγ.form_eq G k hB x y N, fun x => hγ.bar_eq G k x⟩

/-- **The categorification theorem** of Khovanov and Lauda: `γ` is an isomorphism of `A_f` and
`K₀(R)`.

Route: the published proof is that of Proposition 3.4 followed by the surjectivity of `γ`;
existence and injectivity of `γ` are proved as for that proposition, `KLRAlgebra.exists_isGamma`
and `KLRAlgebra.IsGamma.injective`. The results that it cites, and the lemmas that stand for them
here:
Proposition 2.13 gives the Serre relations among the classes, `KLRAlgebra.K0.qSerre_divClass_graph`;
the quantum Gabber–Kac theorem is `QuantumGroup.LusztigAlgebraB.existsUnique_algHom_of_qSerre`;
Proposition 3.3, the form of `K₀(R)`, is `KLRAlgebra.K0.exists_isGdimPairing_graph`, and `γ`
respects the forms by `KLRAlgebra.IsGamma.form_eq`;
surjectivity is `KLRAlgebra.IsGamma.surjective`, from the fact that the classes of the divided
power sequences span `K₀(R)`, `KLRAlgebra.K0.span_divClass_graph`, which the published proof
draws from Proposition 3.20; Corollary 3.19, the absolute irreducibility of the graded simple
modules, is `KLRAlgebra.isSplit`; the reciprocity between induction and the functors
`Δ_{i^n}` is `KLRAlgebra.finrank_induce_tailHom_hom`; the facts on `Δ_{i^n}` of a simple module
taken there from Kleshchev's book (Lemmas 3.6 to 3.9) are `KLRAlgebra.isSimple_tailObj` and
`KLRAlgebra.nonempty_iso_of_tailObj_iso`, where the Shuffle Lemma 2.20 is replaced by
`KLRAlgebra.exists_tailHom_smul_eq` and Kato's theorem on the nilHecke ring (Proposition 3.11) by
`KLRAlgebra.exists_sum_mul_psi_nilIdem_mul_eq_one`; the triangularity of Proposition 3.20 is
`KLRAlgebra.K0.exists_mem_span_repr_eq`;
the existence of `[Res]` (Proposition 2.19 and the Krull–Schmidt property) is
`KLRAlgebra.K0.exists_isRestriction_graph`, and the freeness of `K₀(R(ν))` that Krull–Schmidt
gives is `KLRAlgebra.K0.free_graph`;
the comultiplication of `A_f` is the restriction of Lusztig's `r`, `KLRAlgebra.exists_isComulInt`,
and `A_f` with its weight spaces is a twisted bialgebra because `f` is one,
`KLRAlgebra.exists_gradedAlgebra_isTwistedBialgebra_integralForm`;
uniqueness of `γ` holds because the products of divided powers span `A_f`,
`KLRAlgebra.IsGamma.unique`, and `γ` respects the weights by `KLRAlgebra.IsGamma.map_weightSpace`.
Departures: the socles of Proposition 3.10 and the operators on simple modules of Corollaries 3.12
and 3.16 and Lemmas 3.13 to 3.15 are not used; nor are Theorem 3.17 (injectivity of the character
map) and Proposition 3.18:
absolute irreducibility is proved directly, by induction on the number of strands, and the order
on the simple modules of Proposition 3.20 is replaced by a descending induction on the number of
equal colours at the end of a sequence. That `K₀(R)` is a twisted bialgebra is obtained in the
published text from Propositions 3.1 and 3.2, the second through the Mackey filtration of
Proposition 2.18; here it is carried from `A_f` along the bijection `γ` by
`IsTwistedBialgebra.of_bijective`, using that `γ` converts the comultiplication of `A_f` into
`[Res]` (`KLRAlgebra.IsGamma.comulInt_eq`, proved on monomials from
`KLRAlgebra.K0.IsComul.map_divClass_simpleWord`), which gives
`KLRAlgebra.K0.exists_gradedAlgebra_isTwistedBialgebra`. The published proof treats finite graphs
and passes to the direct limit for an infinite graph; here every step is proved for an arbitrary
vertex set, so no limit is taken. -/
theorem existsUnique_ringHom_integralForm_k0_bijective_proved {I : Type u} [DecidableEq I]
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
              (laurentSubalgebra ℤ ℚ))) Δ' := by
  obtain ⟨Δ, hΔ⟩ := K0.exists_isComul_graph G k
  obtain ⟨qS, hq⟩ := exists_unit_laurentSubalgebra_eq_X
  obtain ⟨Δ', hΔ'⟩ := exists_isComulInt G
  obtain ⟨γ, hγ⟩ := exists_isGamma G k
  refine ⟨Δ, qS, Δ', hΔ, hq, hΔ', ⟨γ, ⟨hγ.1, hγ.2⟩, ?_, ⟨hγ.injective G k, hγ.surjective G k⟩,
    fun ν x hx => hγ.map_weightSpace G k ν x hx,
    fun x l hl => hγ.comulInt_eq hΔ hΔ' x l hl⟩,
    K0.exists_gradedAlgebra_isTwistedBialgebra G k hΔ,
    exists_gradedAlgebra_isTwistedBialgebra_integralForm G hq hΔ'⟩
  intro γ' h₁ h₂
  exact hγ.unique G k ⟨h₁, h₂⟩

end KLRAlgebra
