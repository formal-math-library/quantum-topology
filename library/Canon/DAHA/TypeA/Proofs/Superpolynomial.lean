/-
Proof of the rank stabilisation of the DAHA-Jones polynomials of torus knots.
-/
import Canon.DAHA.TypeA.Statements
import Canon.Lemmas.DAHA.TypeA.JonesPolynomialUnique
import Canon.Lemmas.DAHA.TypeA.ModularColumn
import Canon.Lemmas.DAHA.TypeA.TauKernel
import Canon.Lemmas.DAHA.TypeA.Stable.Faithful
import Canon.Lemmas.FurtherTheory.DAHA.SuperpolynomialRanks

/-!
# Superpolynomials of torus knots

The proof of `DAHA.TypeA.exists_superpolynomial_jonesValue`.
-/

noncomputable section

open MvPolynomial Matrix

namespace DAHA.TypeA

/-- Proof of `DAHA.TypeA.exists_superpolynomial_jonesValue`.

Route: the stabilisation argument of Gorsky and Neguț (sources p. 10–12), with these lemmas for
what they cite.  The action of words in `τ₊`, `τ₋` (`modularImage_surjective`,
`modularImage_eq_one_of_scalarTauWord_eq_one`) makes the image of `P_λ(X)` depend on the first
column alone (`scalarTauWord_ofLaurent_eq`); the stabilisation of the operators of `SH_N` is
`exists_stable_torusOperator`, and that of the Macdonald polynomials with their evaluations at
`t^(-ρ)` is `TypeA.exists_integralForm` and `exists_macdonaldData`, whence the values are one
polynomial in `a = t^N` (`MacdonaldData.jonesValue_eq`).  Departures: the elliptic Hall algebra and
the evaluation vector are not used; Knop's recursion gives the integral forms, and the pairing of a
torus word with two Macdonald polynomials is symmetric (`MacdonaldData.torusPairing_swap`) and
changes under `τ₋` by twist scalars (`MacdonaldData.IsTorusExpansion.twist`).  The sources only
assert the normalisation: it is proved by induction on the column, from the bounds of the values at
`q = 0` and at `t = 0` (`FurtherTheory.exists_jonesQuotient`), with integrality from
`coeff_mem_of_mul_boxValue_eq`; that it holds in every rank with room for `λ`, not only in large
ones, is `FurtherTheory.hasOrderGE_torusPairing_eval`.  Faithfulness is
`TypeA.polynomialRep_injective`. -/
theorem exists_superpolynomial_jonesValue_proved :
    ∀ (r v : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ),
    (r : FractionRing (MvPolynomial (Fin 2) ℚ)) = algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 0) →
    (v : FractionRing (MvPolynomial (Fin 2) ℚ)) = algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 1) →
    let K := FractionRing (MvPolynomial (Fin 2) ℚ)
    (∀ n, Function.Injective (polynomialRep n (r ^ 2) v)) ∧
    Function.Surjective modularImage ∧
    (∀ n g, tauWord n r v g = 1 → modularImage g = 1) ∧
    ∀ m k : ℕ, 0 < m → 0 < k → m.Coprime k → ∀ μ : YoungDiagram,
      ∃ HD : Polynomial (LaurentPolynomial (Polynomial ℤ)),
        (∃ HD₀ : Polynomial (Polynomial ℤ),
          HD.eval 0 = HD₀.toLaurent ∧ (HD₀.coeff 0).coeff 0 = 1) ∧
        ∀ n, μ.colLen 0 ≤ n + 1 →
          (∃! P, IsMacdonaldPolynomial (n := n) (r ^ 2) v μ P) ∧
          ∃ c d : ℤ, ∀ F, IsJonesPolynomial n r v m k μ F ↔
            F = ((r ^ c * v ^ d : Kˣ) : K) * HD.eval₂
              (LaurentPolynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom K) ((r : K) ^ 2))
                (v ^ 2)) (-((v : K) ^ 2) ^ (n + 1)) := by
  intro r v hr hv K
  have hgen := independentParameters_sq_variables hr hv
  refine ⟨fun n => polynomialRep_injective hr hv n, modularImage_surjective,
    fun n g hg => modularImage_eq_one_of_scalarTauWord_eq_one hg (r := r ^ 2) fun i hi =>
      (hgen.eq_zero (a := i) (b := 0) (by rw [hi, zpow_zero, one_mul])).1,
    fun m k hm hk hcop μ => ?_⟩
  obtain ⟨HD, J, ⟨h0, hneg⟩, h⟩ :=
    FurtherTheory.exists_superpolynomial_every_rank hr hv hm hk hcop μ
  refine ⟨HD, ?_, fun n hn => ?_⟩
  · obtain ⟨p, hp⟩ := exists_qtToLaurent_eq hneg
    obtain ⟨f, rfl⟩ := nestedToPair_surjective p
    rw [qtToLaurent_nestedToPair] at hp
    refine ⟨f, by rw [← Polynomial.coeff_zero_eq_eval_zero, hp], ?_⟩
    rwa [← hp, LaurentPolynomial.coeff_toLaurent,
      show (0 : ℤ) = (Nat.castEmbedding : ℕ ↪ ℤ) 0 from rfl,
      Finsupp.mapDomain_apply Nat.castEmbedding.injective] at h0
  obtain ⟨-, hHD, ⟨P, hP, hPu⟩, hval⟩ := h n hn
  obtain ⟨hne, c, d, hcd⟩ := hval P hP
  refine ⟨⟨P, hP, hPu⟩, c, d, fun F => ?_⟩
  rw [← Units.val_pow_eq_pow_val v, eval₂_neg_pow, hHD, eval₂_qtToLaurent]
  exact isJonesPolynomial_iff_of_forall ⟨P, hP, hPu⟩ (Nat.isCoprime_iff_coprime.2 hcop)
    (fun Q hQ => hPu Q hQ ▸ hne) (fun Q hQ => hPu Q hQ ▸ hcd) F

end DAHA.TypeA
