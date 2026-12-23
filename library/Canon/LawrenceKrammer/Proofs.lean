import Canon.LawrenceKrammer.Statements
import Canon.Lemmas.LawrenceKrammer.Faithful
import Canon.Lemmas.LawrenceKrammer.Parameters

/-!
# Braid groups are linear: proof

The Lawrence–Krammer representation in matrix form is faithful whenever its two parameters
satisfy no polynomial relation with integer coefficients, that is, whenever they are
algebraically independent over `ℤ` (`LawrenceKrammer.rep_injective_of_eval₂Hom_injective` and
`LawrenceKrammer.rep_injective`, proved in `Canon.Lemmas.LawrenceKrammer.Faithful` by Krammer's
method of positive braids). This file specialises that statement to the rings of the theorem and
derives linearity.
-/

namespace LawrenceKrammer

/-- A faithful Lawrence–Krammer representation over a field gives an embedding of the braid
group in a group of invertible matrices of size `n (n - 1) / 2`, and an isomorphism of the braid
group with a subgroup of it. -/
theorem exists_injective_hom_of_rep_injective {K : Type} [Field K] (q t : Kˣ) (n : ℕ)
    (h : Function.Injective (rep q t n)) :
    ∃ f : Braid.BraidGroup n →* GL (Fin (n * (n - 1) / 2)) K,
      Function.Injective f ∧
      (∃ H : Subgroup (GL (Fin (n * (n - 1) / 2)) K), Nonempty (Braid.BraidGroup n ≃* H)) ∧
      ∃ (q t : Kˣ) (e : {p : Fin n × Fin n // p.1 < p.2} ≃ Fin (n * (n - 1) / 2)),
        ∀ b : Braid.BraidGroup n,
          (f b : Matrix (Fin (n * (n - 1) / 2)) (Fin (n * (n - 1) / 2)) K) =
            Matrix.reindex e e (rep q t n b : Matrix _ _ K) := by
  have hφ : Function.Injective (Units.mapEquiv (Matrix.reindexAlgEquiv K K
      (Fintype.equivFinOfCardEq (card_pair n))).toMulEquiv) := MulEquiv.injective _
  have hf : Function.Injective ((Units.mapEquiv (Matrix.reindexAlgEquiv K K
      (Fintype.equivFinOfCardEq (card_pair n))).toMulEquiv).toMonoidHom.comp (rep q t n)) :=
    hφ.comp h
  exact ⟨_, hf, ⟨_, ⟨MonoidHom.ofInjective hf⟩⟩, q, t, Fintype.equivFinOfCardEq (card_pair n),
    fun b => rfl⟩

/- The statement is elaborated here as in `Canon.LawrenceKrammer.Statements`, where the
characteristic zero of the real numbers comes from their order. -/
attribute [local instance 100000] IsStrictOrderedRing.toCharZero

/-- **Braid groups are linear** (Bigelow, Krammer).

Route: the published proof (Bigelow, Section 3.3) is topological and concerns the representation on
H_2 of a covering of the space of pairs of points of the punctured disc; it cites Lemma 2.1 (the
Basic Lemma: the pairing of noodles with forks is well defined and unchanged by braids in the
kernel), Lemma 3.1 (the Key Lemma: the pairing vanishes exactly when the tine of the fork can be
isotoped off the noodle), Lemma 3.6 (digons) and the action of the full twist by q^{2n} t^2.
Departure: this proof is about the matrix form of Theorem 4.1 on the braid group given by Artin's
presentation and uses none of these; it is algebraic, after Krammer (Braid groups are linear, Ann.
of Math. 155, 2002): every braid is a quotient of positive braids
(`Braid.exists_garside_pow_mul_mem`); in suitable coordinates the matrices at t = 0 have
non-negative entries whose vanishing rows detect the generators that divide a positive braid on the
left (`LawrenceKrammer.exists_wordBraid_eq_σ_mul`); hence positive braids with equal matrices over
ℤ[q, t] are equal (`LawrenceKrammer.wordBraid_eq_of_wordMatrix_X_eq`), which gives
`LawrenceKrammer.rep_injective_of_eval₂Hom_injective` and, for parameters that are algebraically
independent over ℤ, `LawrenceKrammer.rep_injective`; the ring of Laurent polynomials and the field
of rational functions are covered by `LawrenceKrammer.eval₂Hom_single_injective` and
`LawrenceKrammer.eval₂Hom_algebraMap_X_injective`, and the real parameters, which
`LawrenceKrammer.exists_algebraicIndependent_real` provides, by restricting their algebraic
independence from ℚ to ℤ. -/
theorem braidGroup_linear_proved (n : ℕ) (_hn : 1 ≤ n) :
    (∃ (K : Type) (_ : Field K) (f : Braid.BraidGroup n →* GL (Fin (n * (n - 1) / 2)) K),
        Function.Injective f ∧
        (∃ H : Subgroup (GL (Fin (n * (n - 1) / 2)) K), Nonempty (Braid.BraidGroup n ≃* H)) ∧
        ∃ (q t : Kˣ) (e : {p : Fin n × Fin n // p.1 < p.2} ≃ Fin (n * (n - 1) / 2)),
          ∀ b : Braid.BraidGroup n,
            (f b : Matrix (Fin (n * (n - 1) / 2)) (Fin (n * (n - 1) / 2)) K) =
              Matrix.reindex e e (rep q t n b : Matrix _ _ K)) ∧
    (∃ q t : (AddMonoidAlgebra ℤ (ℤ × ℤ))ˣ,
        (q : AddMonoidAlgebra ℤ (ℤ × ℤ)) = AddMonoidAlgebra.single (1, 0) 1 ∧
        (t : AddMonoidAlgebra ℤ (ℤ × ℤ)) = AddMonoidAlgebra.single (0, 1) 1 ∧
        Function.Injective (rep q t n)) ∧
    (∃ q t : (FractionRing (MvPolynomial (Fin 2) ℝ))ˣ,
        (q : FractionRing (MvPolynomial (Fin 2) ℝ)) =
          algebraMap (MvPolynomial (Fin 2) ℝ) (FractionRing (MvPolynomial (Fin 2) ℝ))
            (MvPolynomial.X 0) ∧
        (t : FractionRing (MvPolynomial (Fin 2) ℝ)) =
          algebraMap (MvPolynomial (Fin 2) ℝ) (FractionRing (MvPolynomial (Fin 2) ℝ))
            (MvPolynomial.X 1) ∧
        Function.Injective (rep q t n)) ∧
    (∃ q t : ℝˣ, AlgebraicIndependent ℚ ![(q : ℝ), (t : ℝ)]) ∧
    ∀ q t : ℝˣ, AlgebraicIndependent ℚ ![(q : ℝ), (t : ℝ)] → Function.Injective (rep q t n) := by
  -- the two variables as units of the field of rational functions
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin 2) ℝ)
      (FractionRing (MvPolynomial (Fin 2) ℝ))) := IsFractionRing.injective _ _
  have h0 : algebraMap (MvPolynomial (Fin 2) ℝ) (FractionRing (MvPolynomial (Fin 2) ℝ))
      (MvPolynomial.X 0) ≠ 0 := fun h0 =>
    MvPolynomial.X_ne_zero (R := ℝ) (0 : Fin 2) (hinj (h0.trans (map_zero _).symm))
  have h1 : algebraMap (MvPolynomial (Fin 2) ℝ) (FractionRing (MvPolynomial (Fin 2) ℝ))
      (MvPolynomial.X 1) ≠ 0 := fun h1 =>
    MvPolynomial.X_ne_zero (R := ℝ) (1 : Fin 2) (hinj (h1.trans (map_zero _).symm))
  have hK : Function.Injective (rep (Units.mk0 _ h0) (Units.mk0 _ h1) n) := by
    apply rep_injective_of_eval₂Hom_injective
    rw [Units.val_mk0, Units.val_mk0]
    exact eval₂Hom_algebraMap_X_injective hinj
  -- the two monomials as units of the ring of Laurent polynomials
  have hq : (AddMonoidAlgebra.single (1, 0) 1 : AddMonoidAlgebra ℤ (ℤ × ℤ)) *
      AddMonoidAlgebra.single (-1, 0) 1 = 1 := by
    rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]
    rfl
  have ht : (AddMonoidAlgebra.single (0, 1) 1 : AddMonoidAlgebra ℤ (ℤ × ℤ)) *
      AddMonoidAlgebra.single (0, -1) 1 = 1 := by
    rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]
    rfl
  have hΛ : Function.Injective
      (rep (Units.mkOfMulEqOne _ _ hq) (Units.mkOfMulEqOne _ _ ht) n) := by
    apply rep_injective_of_eval₂Hom_injective
    rw [Units.val_mkOfMulEqOne, Units.val_mkOfMulEqOne]
    exact eval₂Hom_single_injective
  refine ⟨⟨FractionRing (MvPolynomial (Fin 2) ℝ), inferInstance,
    exists_injective_hom_of_rep_injective _ _ n hK⟩, ?_, ?_, exists_algebraicIndependent_real, ?_⟩
  · exact ⟨_, _, Units.val_mkOfMulEqOne hq, Units.val_mkOfMulEqOne ht, hΛ⟩
  · exact ⟨_, _, Units.val_mk0 h0, Units.val_mk0 h1, hK⟩
  · intro q t h
    exact rep_injective q t (h.restrictScalars (algebraMap ℤ ℚ).injective_int) n

end LawrenceKrammer
