import Canon.LawrenceKrammer.BMWSummand.Statements
import Canon.Lemmas.LawrenceKrammer.SummandRep

/-!
# The Lawrence–Krammer representation is a summand of the Birman–Murakami–Wenzl algebra: proof

Zinno's theorem is deduced from its two halves over a field with a suitable valuation:
irreducibility (`LawrenceKrammer.isIrreducible_fractionRing`) and the direct summand
(`LawrenceKrammer.exists_isCompl_equiv_of_valuation`). This file checks the hypotheses of the
latter in the field `ℚ(κ, t)`, and that the units of the statement exist.
-/

namespace LawrenceKrammer

/-- A polynomial in `κ` and `t` that does not vanish at some rational point is not zero in the
field of fractions of `ℚ[κ, t]`. -/
theorem algebraMap_ne_zero_of_eval_ne_zero {F : Type*} [Field F]
    [Algebra (MvPolynomial (Fin 2) ℚ) F] [IsFractionRing (MvPolynomial (Fin 2) ℚ) F]
    (p : MvPolynomial (Fin 2) ℚ) (x : Fin 2 → ℚ) (h : MvPolynomial.eval x p ≠ 0) :
    algebraMap (MvPolynomial (Fin 2) ℚ) F p ≠ 0 := by
  intro h0
  have h1 : p = 0 := IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) F (by rw [h0, map_zero])
  rw [h1, map_zero] at h
  exact h rfl

/-- In the field of fractions of `ℚ[κ, t]`, no sum `1 - κ² + κ⁴ - ⋯ ± κ^{2k}` vanishes. -/
theorem sum_neg_sq_pow_ne_zero {F : Type*} [Field F] [Algebra (MvPolynomial (Fin 2) ℚ) F]
    [IsFractionRing (MvPolynomial (Fin 2) ℚ) F] (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1),
      (-(algebraMap (MvPolynomial (Fin 2) ℚ) F (MvPolynomial.X 0) ^ 2)) ^ j ≠ 0 := by
  have h1 : ∑ j ∈ Finset.range (k + 1),
      (-(algebraMap (MvPolynomial (Fin 2) ℚ) F (MvPolynomial.X 0) ^ 2)) ^ j =
      algebraMap (MvPolynomial (Fin 2) ℚ) F
        (∑ j ∈ Finset.range (k + 1), (-(MvPolynomial.X 0 ^ 2)) ^ j) := by
    simp only [map_sum, map_pow, map_neg]
  rw [h1]
  refine algebraMap_ne_zero_of_eval_ne_zero _ 0 ?_
  rw [Finset.sum_range_succ']
  simp

/-- In the field of fractions of `ℚ[κ, t]`, the elements `κ`, `t` and `κ + κ⁻¹` are units. -/
theorem exists_units_fractionRing {F : Type*} [Field F] [Algebra (MvPolynomial (Fin 2) ℚ) F]
    [IsFractionRing (MvPolynomial (Fin 2) ℚ) F] :
    ∃ κ t m : Fˣ, (κ : F) = algebraMap (MvPolynomial (Fin 2) ℚ) F (MvPolynomial.X 0) ∧
      (t : F) = algebraMap (MvPolynomial (Fin 2) ℚ) F (MvPolynomial.X 1) ∧
      (m : F) = (κ : F) + (κ⁻¹ : Fˣ) := by
  obtain ⟨κ, hκ⟩ : ∃ κ : Fˣ, (κ : F) = algebraMap (MvPolynomial (Fin 2) ℚ) F (MvPolynomial.X 0) :=
    ⟨Units.mk0 _ (algebraMap_ne_zero_of_eval_ne_zero _ 1 (by simp)), rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : Fˣ, (t : F) = algebraMap (MvPolynomial (Fin 2) ℚ) F (MvPolynomial.X 1) :=
    ⟨Units.mk0 _ (algebraMap_ne_zero_of_eval_ne_zero _ 1 (by simp)), rfl⟩
  have hm : (κ : F) + (κ⁻¹ : Fˣ) ≠ 0 := by
    intro h
    have h1 : algebraMap (MvPolynomial (Fin 2) ℚ) F (MvPolynomial.X 0 ^ 2 + 1) ≠ 0 :=
      algebraMap_ne_zero_of_eval_ne_zero _ 0 (by simp)
    apply h1
    rw [map_add, map_pow, map_one, ← hκ, sq, ← Units.inv_mul κ, ← add_mul, h, zero_mul]
  exact ⟨κ, t, Units.mk0 _ hm, hκ, ht, rfl⟩

/-- **Zinno's theorem.**

Route: the published proof (Zinno, Sections 3 to 5) cites the structure theory of the
Birman–Murakami–Wenzl algebra: Wenzl's theorem that it is semisimple with the Bratteli diagram of
the Brauer algebra, the dimension count of Theorem 1, the one-dimensional representation `v` of the
algebra on `n - 2` strands, Lemmas 1 and 2 and the formulas A to D for the vectors `T_{ij}`, and
Theorem 2 (after a proposition of Wenzl on minimal idempotents) to locate their span among the
simple summands; irreducibility is read off from there. Departure: none of the structure theory is
used. Irreducibility is proved directly, `LawrenceKrammer.eq_bot_or_eq_top_of_mulVec_mem`: the
cup–cap matrix of `(σ_i - 1)(σ_i + q)` has rank one, and a stable subspace on which it vanishes is
zero by reduction to `t = 0`, for a valuation with `κ ↦ 1`, `t ↦ 0`
(`LawrenceKrammer.exists_valuationSubring_fractionRing`). For the summand, the relations of the
algebra are verified on the Lawrence–Krammer matrices (`BMWAlgebraB.krammerAction`), in place of
Theorem 3; the formulas A to D become the universal property `BMWAlgebraB.krammerLift_g`, which
gives a map from the module to the algebra with `v_{0,1} ↦ e 0 * shift p`; here `p` plays the role
of `v`, and is constructed by induction on the number of strands together with the summand
(`BMWAlgebraB.exists_symmetrizer`, `BMWAlgebraB.exists_intertwining_isCompl`); the complement of the
image is the kernel of an orbit map, by Schur's lemma
(`AlgHom.injective_and_isCompl_of_irreducible`); the passage from the generators to all braids is
`LawrenceKrammer.exists_isCompl_equiv_of_intertwining`. The units `κ`, `t`, `m` exist because `κ`,
`t` and `κ² + 1` are non-zero polynomials (`LawrenceKrammer.exists_units_fractionRing`); the two
representations exist by `LawrenceKrammer.exists_representation_mulVec` and
`LawrenceKrammer.exists_representation_smul_g`. -/
theorem isIrreducible_and_summand_bmw_proved (n : ℕ) (hn : 2 ≤ n) :
    ∃ κ t m : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ,
      (κ : FractionRing (MvPolynomial (Fin 2) ℚ)) =
        algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ))
          (MvPolynomial.X 0) ∧
      (t : FractionRing (MvPolynomial (Fin 2) ℚ)) =
        algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ))
          (MvPolynomial.X 1) ∧
      (m : FractionRing (MvPolynomial (Fin 2) ℚ)) =
        (κ : FractionRing (MvPolynomial (Fin 2) ℚ)) +
          (κ⁻¹ : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ) ∧
      ∃ (ρL : Representation (FractionRing (MvPolynomial (Fin 2) ℚ)) (Braid.BraidGroup n)
          ({p : Fin n × Fin n // p.1 < p.2} → FractionRing (MvPolynomial (Fin 2) ℚ)))
        (ρC : Representation (FractionRing (MvPolynomial (Fin 2) ℚ)) (Braid.BraidGroup n)
          (BMWAlgebraB (FractionRing (MvPolynomial (Fin 2) ℚ)) (-(κ ^ 3 / t)) m n)),
        (∀ b v, ρL b v =
          (rep (-(κ ^ 2)⁻¹) t n b : Matrix _ _ (FractionRing (MvPolynomial (Fin 2) ℚ))).mulVec
            v) ∧
        (∀ i x, ρC (Braid.BraidGroup.σ i) x =
          ((κ⁻¹ : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ) :
              FractionRing (MvPolynomial (Fin 2) ℚ)) •
            ((BMWAlgebraB.g (-(κ ^ 3 / t)) m i : BMWAlgebraB _ (-(κ ^ 3 / t)) m n) * x)) ∧
        ρL.IsIrreducible ∧
        ∃ W W' : Subrepresentation ρC,
          IsCompl W W' ∧ Nonempty (ρL.Equiv W.toRepresentation) := by
  obtain ⟨κ, t, m, hκ, ht, hm⟩ :=
    exists_units_fractionRing (F := FractionRing (MvPolynomial (Fin 2) ℚ))
  obtain ⟨ρL, hρL⟩ := exists_representation_mulVec (-(κ ^ 2)⁻¹) t n
  obtain ⟨ρC, hρC⟩ := exists_representation_smul_g (-(κ ^ 3 / t)) m κ⁻¹ n
  refine ⟨κ, t, m, hκ, ht, hm, ρL, ρC, hρL, hρC,
    isIrreducible_fractionRing κ t hκ ht hn ρL hρL, ?_⟩
  obtain ⟨A, h1, h2⟩ :=
    exists_valuationSubring_fractionRing (F := FractionRing (MvPolynomial (Fin 2) ℚ))
  have hpar : BMWAlgebraB.KrammerParams κ t (-(κ ^ 2)⁻¹) (-(κ ^ 3 / t)) m := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Units.val_neg, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, neg_mul,
        inv_mul_cancel₀ (pow_ne_zero 2 κ.ne_zero)]
    · rw [Units.val_neg, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, neg_mul,
        div_mul_cancel₀ _ t.ne_zero]
    · rw [hm, add_mul, Units.inv_mul, sq]
  refine exists_isCompl_equiv_of_valuation A hpar (by rwa [hκ]) (by rwa [ht]) (fun k => ?_) hn
    ρL hρL ρC hρC
  rw [hκ]
  exact sum_neg_sq_pow_ne_zero k

end LawrenceKrammer
