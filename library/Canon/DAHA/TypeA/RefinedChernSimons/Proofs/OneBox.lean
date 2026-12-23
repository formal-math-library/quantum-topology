/-
The DAHA-Jones values of torus knots coloured by one box are normalised in every rank.
-/
import Canon.DAHA.TypeA.JonesPolynomial
import Canon.DAHA.TypeA.Superpolynomial
import Canon.Lemmas.DAHA.TypeA.BoxMacdonald
import Canon.Lemmas.DAHA.TypeA.RationalParameters
import Canon.Lemmas.DAHA.TypeA.SigmaWord
import Canon.Lemmas.DAHA.TypeA.TorusWord
import Canon.Lemmas.Supplements.DAHA.SuperpolynomialValues

/-!
# The superpolynomial of one box in every rank

For one box the stable polynomial of a torus knot has no negative powers of `t`, so the
DAHA-Jones values have tilde-normalisations from `N = 2` on and not only from some rank on.

## Main results

* `StatementNotions.RefinedChernSimons.exists_polynomial_jonesValue_box`: one polynomial in `q`, `t`,
  `t^N` for all ranks.
* `StatementNotions.RefinedChernSimons.superpolynomial_box`: the superpolynomial holds from `N = 2`
  on.
-/

noncomputable section

open DAHA.TypeA MvPolynomial

namespace StatementNotions.RefinedChernSimons

/-- The Macdonald polynomial of one box is the sum of the variables. -/
theorem isMacdonaldPolynomial_iff_of_card_eq_one {K : Type*} [Field K] {n : ℕ} (q v : Kˣ)
    {μ : YoungDiagram} (hμ : μ.card = 1) (P : Laurent K n) :
    IsMacdonaldPolynomial q v μ P ↔ P = variableSum K n := by
  obtain ⟨⟨i, j⟩, hc⟩ := Finset.card_eq_one.1 hμ
  have hmem : (i, j) ∈ μ := (YoungDiagram.mem_cells _).1 (hc ▸ Finset.mem_singleton_self _)
  have h0 : (0, 0) ∈ μ := μ.up_left_mem (Nat.zero_le i) (Nat.zero_le j) hmem
  have hcell : ∀ a b, (a, b) ∈ μ ↔ a = 0 ∧ b = 0 := fun a b => by
    have h1 : ((0, 0) : ℕ × ℕ) = (i, j) :=
      Finset.mem_singleton.1 (hc ▸ (YoungDiagram.mem_cells _).2 h0)
    rw [← YoungDiagram.mem_cells, hc, Finset.mem_singleton, ← h1, Prod.mk.injEq]
  refine isMacdonaldPolynomial_box_iff q v μ ?_ ?_ (fun k hk => ?_) P
  · refine le_antisymm (not_lt.1 fun h => ?_) ?_
    · exact one_ne_zero ((hcell 1 0).1 (YoungDiagram.mem_iff_lt_colLen.2 h)).1
    · exact YoungDiagram.mem_iff_lt_colLen.1 h0
  · refine le_antisymm (not_lt.1 fun h => ?_) ?_
    · exact one_ne_zero ((hcell 0 1).1 (YoungDiagram.mem_iff_lt_rowLen.2 h)).2
    · exact YoungDiagram.mem_iff_lt_rowLen.1 h0
  · by_contra h
    exact hk.ne' ((hcell k 0).1 (YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h))).1

/-- The value of a word at the sum of the variables is `v^n` times its value at `X_1`. -/
theorem jonesValue_variableSum {K : Type*} [Field K] {n : ℕ} {r v : Kˣ} (hv : (v : K) ^ 2 ≠ 1)
    (hs : evalRho v (variableSum K n) ≠ 0) (g : FreeGroup (Fin 2)) :
    evaluation n (r ^ 2) v (tauWord n r v g (ofLaurent (variableSum K n))) /
        evalRho v (variableSum K n) =
      ((v ^ n : Kˣ) : K) * scaledEvaluation n (r ^ 2) 1 v
        (scalarTauWord n (r ^ 2) 1 v r g
          ((xUnit : (ScaledAlgebra n (r ^ 2) 1 v)ˣ) : ScaledAlgebra n (r ^ 2) 1 v)) := by
  show scaledEvaluation n (r ^ 2) 1 v (scalarTauWord n (r ^ 2) 1 v r g
    (scaledOfLaurent (variableSum K n))) / _ = _
  rw [div_eq_iff hs, variableSum, map_sum, map_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ofLaurent_mon_eps, evaluation_word_x hv (Nat.le_of_lt_succ j.2), mul_right_comm,
    show evalRho v (mon (eps j) : Laurent K n) = ((v ^ (2 * (j : ℤ) - n) : Kˣ) : K) by
      simp [evalRho, mon, rhoScalar, eps, Pi.single_apply], ← Units.val_mul,
    ← zpow_natCast v n, ← zpow_add, ← zpow_natCast]
  congr 3
  push_cast
  ring

/-- **One polynomial for one box**: the DAHA-Jones values of `T(m, l)` for one box are monomials
times one polynomial in `q`, `t` and `t^N` with constant term `1`. -/
theorem exists_polynomial_jonesValue_box {m l : ℕ} (hm : 0 < m) (hml : m.Coprime l)
    {μ : YoungDiagram} (hμ : μ.card = 1) :
    ∃ P : MvPolynomial (Fin 3) ℤ, constantCoeff P = 1 ∧
      ∀ {K : Type*} [Field K] (n : ℕ) (r v : Kˣ), (v : K) ^ 2 ≠ 1 → ∀ F : K,
        IsJonesPolynomial n r v m l μ F → ∃ c d : ℤ, F = ((r ^ c * v ^ d : Kˣ) : K) *
          eval₂ (Int.castRingHom K) ![(r : K) ^ 2, (v : K) ^ 2]
            (aeval ![X 0, X 1, (X 1 : MvPolynomial (Fin 2) ℤ) ^ (n + 1)] P) := by
  obtain ⟨P, hP0, hP⟩ := exists_polynomial_evaluation_word m l hm hml
  refine ⟨P, hP0, fun {K} _ n r v hv F => ?_⟩
  rintro ⟨G, g, hG, hne, ⟨h0, h1⟩, rfl⟩
  obtain rfl := (isMacdonaldPolynomial_iff_of_card_eq_one _ _ hμ G).1 hG
  refine ⟨-((m : ℤ) * l), n + -((n : ℤ) * (m + l)), ?_⟩
  rw [jonesValue_variableSum hv hne, hP n (r ^ 2) 1 v r hv (by rw [mul_one, pow_two]) g
    (Or.inl (Prod.ext h0 h1)), ← mul_assoc, ← Units.val_mul, mul_left_comm, ← zpow_natCast v n,
    ← zpow_add, Units.val_pow_eq_pow_val]
  refine congrArg _ (RingHom.congr_fun (f := eval₂Hom _ _)
    (g := (eval₂Hom (Int.castRingHom K) ![(r : K) ^ 2, (v : K) ^ 2]).comp
      (aeval ![X 0, X 1, (X 1 : MvPolynomial (Fin 2) ℤ) ^ (n + 1)]).toRingHom) ?_ P)
  exact MvPolynomial.ringHom_ext (fun r => by simp) fun i => by fin_cases i <;> simp

/-- **One box needs no large rank**: a superpolynomial of the values of `T(m, l)` for one box that
holds from some rank on holds from `N = 2` on. -/
theorem superpolynomial_box {R V : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ}
    (hR : (R : FractionRing (MvPolynomial (Fin 2) ℚ)) = algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 0))
    (hV : (V : FractionRing (MvPolynomial (Fin 2) ℚ)) = algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 1))
    {m l : ℕ} (hm : 0 < m) (hml : m.Coprime l) {μ : YoungDiagram} (hμ : μ.card = 1)
    {x : ℕ → FractionRing (MvPolynomial (Fin 2) ℚ)}
    (hx : ∀ n, 1 ≤ n → IsJonesPolynomial n R V m l μ (x n)) {n₀ : ℕ} (h₀ : 1 ≤ n₀)
    {J : ℕ → MvPolynomial (Fin 2) ℤ} (hJ : ∀ n, n₀ ≤ n → IsTildeNormalization R V 2 (x n) (J n))
    {HD : Polynomial (LaurentPolynomial (Polynomial ℤ))} (hHD : IsSuperpolynomial n₀ J HD) :
    ∃ J' : ℕ → MvPolynomial (Fin 2) ℤ,
      (∀ n, 1 ≤ n → ∀ p, IsTildeNormalization R V 2 (x n) p ↔ p = J' n) ∧
      ∀ HD', IsSuperpolynomial 1 J' HD' ↔ HD' = HD := by
  obtain ⟨P, hP0, hP⟩ := exists_polynomial_jonesValue_box hm hml hμ
  set J' : ℕ → MvPolynomial (Fin 2) ℤ := fun n =>
    aeval ![X 0, X 1, (X 1 : MvPolynomial (Fin 2) ℤ) ^ (n + 1)] P
  have hcoeff : ∀ n, coeff 0 (J' n) = 1 := fun n => by
    rw [← constantCoeff_eq]
    refine Eq.trans (RingHom.congr_fun (f := constantCoeff.comp (aeval _).toRingHom)
      (g := constantCoeff) ?_ P) hP0
    exact MvPolynomial.ringHom_ext (fun r => by simp) fun i => by fin_cases i <;> simp
  have hT : ∀ n, 1 ≤ n → IsTildeNormalization R V 2 (x n) (J' n) := fun n hn => by
    obtain ⟨c, d, h⟩ := hP n R V (sq_ne_one hV) _ (hx n hn)
    exact ⟨two_pos, algebraicIndependent_of_injective (eval₂Hom_variables_injective hR hV),
      (hcoeff n).trans_ne one_ne_zero, c, d, h.trans (by rw [Units.val_pow_eq_pow_val])⟩
  have huniq : ∀ {n p p'}, IsTildeNormalization R V 2 (x n) p →
      IsTildeNormalization R V 2 (x n) p' → p = p' := by
    rintro n p p' ⟨-, -, hp, a, b, he⟩ ⟨-, -, hp', a', b', he'⟩
    exact (monomial_factor_unique_of_ne_zero hR hV two_pos hp hp' (he.symm.trans he')).2.2
  set Ψ : MvPolynomial (Fin 3) ℤ →+* Polynomial (LaurentPolynomial (Polynomial ℤ)) :=
    eval₂Hom (S₁ := Polynomial (LaurentPolynomial (Polynomial ℤ)))
      (Int.castRingHom (Polynomial (LaurentPolynomial (Polynomial ℤ))))
      ![Polynomial.C (LaurentPolynomial.C Polynomial.X),
      Polynomial.C (LaurentPolynomial.T 1), -Polynomial.X]
  have hΨ : ∀ n : ℕ, (Ψ P).eval (-LaurentPolynomial.T ((n : ℤ) + 1)) = qtToLaurent (J' n) :=
    fun n => by
    refine RingHom.congr_fun (f := (Polynomial.evalRingHom _).comp Ψ)
      (g := qtToLaurent.comp
        (aeval ![X 0, X 1, (X 1 : MvPolynomial (Fin 2) ℤ) ^ (n + 1)]).toRingHom) ?_ P
    exact MvPolynomial.ringHom_ext (fun r => by simp [Ψ, qtToLaurent]) fun i => by
      fin_cases i <;> simp [Ψ, qtToLaurent, LaurentPolynomial.T_pow]
  have hHD' : HD = Ψ P := eq_of_eval_rank_ge n₀ fun n hn => by
    obtain ⟨_, _, _, h⟩ := hHD
    rw [(h n hn).1, hΨ, huniq (hJ n hn) (hT n (h₀.trans hn))]
  exact ⟨J', fun n hn p => ⟨fun h => huniq h (hT n hn), fun h => h ▸ hT n hn⟩,
    Supplements.isSuperpolynomial_iff_eq (fun n hn =>
      Supplements.isTildeJonesPolynomial_of_isJonesPolynomial hR hV (hx n hn) (hT n hn))
        fun n _ => hHD' ▸ hΨ n⟩

end StatementNotions.RefinedChernSimons

end
