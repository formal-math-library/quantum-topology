/-
Proof that the refined Chern–Simons invariants of torus knots are DAHA-Jones polynomials.
-/
import Canon.DAHA.TypeA.RefinedChernSimons.Proofs.OneBox
import Canon.DAHA.TypeA.RefinedChernSimons.Statements
import Canon.Lemmas.DAHA.TypeA.JonesPolynomialUnique
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.Clauses
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.RefinedInvariant
import Canon.Lemmas.DAHA.TypeA.Stable.JonesValue

/-!
# Refined Chern–Simons theory and the double affine Hecke algebra

The proof of `DAHA.TypeA.refinedChernSimons_eq_jonesValue`.
-/

noncomputable section

open MvPolynomial

namespace DAHA.TypeA

/-- Proof of `DAHA.TypeA.refinedChernSimons_eq_jonesValue`.

Route: the proof of Gorsky and Neguț, whose cited facts are proved here. Their Lemma, that
conjugation by `S` and `T⁻¹` is `σ` and `τ₋`, and the covector of `S` at `1`, which is the
evaluation, are `exists_refined_operators`, and the values of words in them are
`refined_word_value`; the action of `f(Y)` on Macdonald polynomials is
`polynomialRep_sigma_macdonald`, the kernel of the pairing at a root of unity is
`mem_evaluationKernel_iff`, the norms are `setWeight_div_evalRho`, and the stabilisation is
`exists_stable_jonesValue`, for one box in every rank by `superpolynomial_box`. Departures: the
space of the torus is identified with the functions on the admissible sets of residues
(`TypeA.exists_torusEquiv`), `S` with a multiple of the Fourier transform and `T` with the conjugate
of the Gaussian by it; the matrices for `SU(N)` are compared with the operators of `GL_N` degree by
degree (`refinedMatrix_value`); and the rational function is fixed by its values at the levels
(`eq_of_isRationalValue_levels`). -/
theorem refinedChernSimons_eq_jonesValue_proved :
    let K := FractionRing (MvPolynomial (Fin 2) ℚ)
    ∀ (R V : Kˣ),
    (R : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (X 0) →
    (V : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (X 1) →
    let σ : FreeGroup (Fin 2) := FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0
    let word : FreeGroup (Fin 2) →* FreeGroup (Fin 2) := FreeGroup.lift ![σ, FreeGroup.of 1]
    (∀ n, 1 ≤ n →
      (∀ g : FreeGroup (Fin 2), ∃ h, modularImage (word h) = modularImage g ∧
        tauWord n R V (word h) = tauWord n R V g) ∧
      (∀ (μ : YoungDiagram) (G : Laurent K n), IsMacdonaldPolynomial (R ^ 2) V μ G →
        ∀ f g : symmetricLaurent K n,
          (∀ a, (g : Laurent K n).coeff a =
            (((V ^ n) ^ ∑ j, a j : Kˣ) : K) * (f : Laurent K n).coeff a) →
          polynomialRep n (R ^ 2) V (tauWord n R V σ (ofLaurent (g : Laurent K n))) G =
            evalSpectrum n (R ^ 2) (V ^ 2) μ f • G) ∧
      ∀ (k β : ℕ) (r v : ℂˣ), IsRefinedLevel n k β r v →
        r ^ ((k + β * (n + 1)) * (k + β)) = 1 →
        ∃ (B : Finset YoungDiagram) (M : B → symmetricLaurent ℂ n)
          (hM : ∀ i : B, IsMacdonaldSpecialization r v i (M i : Laurent ℂ n))
          (b : Module.Basis B ℂ (TorusSpace n r v)) (o : B)
          (S T : (Module.End ℂ (TorusSpace n r v))ˣ),
          (∀ i : YoungDiagram, i ∈ B ↔
            i.colLen 0 ≤ n + 1 ∧ i.rowLen 0 ≤ i.rowLen n + k ∧ i.rowLen 0 < k + β) ∧
          (∀ i, b i = Submodule.Quotient.mk (M i)) ∧ o.1 = ⊥ ∧
          (∀ j, S.val (b j) = ∑ i, (refinedSMatrix hM (z := 1) (Or.inl rfl) 1 i j /
            macdonaldNormRatio n β (r ^ 2) i.1) • b i) ∧
          (∀ j, T.val (b j) = refinedTMatrix hM (z := 1) (Or.inl rfl) 1 j j • b j) ∧
          (∀ H : Algebra n (r ^ 2) v,
            (H ∈ sphericalAlgebra n r v ∨ ∃ (f : symmetricLaurent ℂ n) (g : FreeGroup (Fin 2)),
              H = tauWord n r v g (ofLaurent (f : Laurent ℂ n))) →
            ∃ A, ActsOnTorusSpace H A ∧
              ActsOnTorusSpace (tauWord n r v σ H) (S.val * A * (S⁻¹).val) ∧
              ActsOnTorusSpace (tauWord n r v (FreeGroup.of 1) H) ((T⁻¹).val * A * T.val)) ∧
          b.coord o (S.val (b o)) ≠ 0 ∧ (∀ f : symmetricLaurent ℂ n,
            b.coord o (S.val (Submodule.Quotient.mk f)) / b.coord o (S.val (b o)) =
              evalRho v (f : Laurent ℂ n)) ∧
          ∀ μ : YoungDiagram, μ.colLen 0 ≤ n + 1 → μ.rowLen 0 ≤ μ.rowLen n + k →
            (∃ Q, IsMacdonaldSpecialization (n := n) r v μ Q) ∧
            ∀ (G : Laurent K n) (Q : Laurent ℂ n), IsMacdonaldPolynomial (R ^ 2) V μ G →
              IsMacdonaldSpecialization r v μ Q →
              evalRho v Q ≠ 0 ∧ ∃ A, ActsOnTorusSpace (ofLaurent Q) A ∧
                ∀ (h : FreeGroup (Fin 2)) (U : (Module.End ℂ (TorusSpace n r v))ˣ) (x : ℂ),
                  U = FreeGroup.lift ![S, T⁻¹] h →
                  x = b.coord o ((S * U).val (A ((U⁻¹).val (b o)))) / b.coord o (S.val (b o)) →
                  ActsOnTorusSpace (tauWord n r v (word h) (ofLaurent Q))
                    (U.val * A * (U⁻¹).val) ∧
                  IsRationalValue ![(r : ℂ), (v : ℂ)]
                    (evaluation n (R ^ 2) V (tauWord n R V (word h) (ofLaurent G))) x ∧
                  ∀ (m l : ℤ) (z : ℂˣ), (∀ a, (modularImage (word h)).1 a 0 = ![m, l] a) →
                    z ^ (n + 1) = r → IsPrimitiveRoot (z ^ 2) ((n + 1) * (k + β * (n + 1))) →
                    IsRefinedKnotInvariant n k β z μ m l
                      ((z ^ (m * l * μ.card ^ 2) : ℂˣ) * x)) ∧
    ∀ m l : ℕ, 0 < m → 0 < l → m.Coprime l → ∀ μ : YoungDiagram, ∃ x : ℕ → K,
      (∀ n, 1 ≤ n → μ.colLen 0 ≤ n + 1 →
        (∀ y, IsRefinedInvariant n μ m l y ↔ y = x n) ∧
        (∃! G : Laurent K n, IsMacdonaldPolynomial (R ^ 2) V μ G) ∧
        ∀ y, IsJonesPolynomial n R V m l μ y ↔ y = x n) ∧
      ∃ (n₀ : ℕ) (J : ℕ → MvPolynomial (Fin 2) ℤ)
        (HD : Polynomial (LaurentPolynomial (Polynomial ℤ))),
        1 ≤ n₀ ∧ μ.colLen 0 ≤ n₀ + 1 ∧ (μ.card = 1 → n₀ = 1) ∧
        (∀ n, n₀ ≤ n → ∀ p, IsTildeNormalization R V 2 (x n) p ↔ p = J n) ∧
        (∀ HD', IsSuperpolynomial n₀ J HD' ↔ HD' = HD) ∧
        ∀ n, 1 ≤ n → μ.colLen 0 ≤ n + 1 → ∃ c d : ℤ,
          x n = ((R ^ c * V ^ d : Kˣ) : K) * HD.eval₂ (LaurentPolynomial.eval₂
            (Polynomial.eval₂RingHom (Int.castRingHom K) (R ^ 2)) (V ^ 2))
              (-(V ^ 2) ^ (n + 1)) := by
  intro K R V hR hV σ word
  refine ⟨fun n hn => ⟨fun g => ?_, fun μ G hG f g hfg => degreeScale_inv_of_coeff hfg ▸
    polynomialRep_sigma_macdonald (independentParameters_sq_variables hR hV) hG g,
    fun k β r v hL hroot => ?_⟩, fun m l hm hl hml μ => ?_⟩
  · obtain ⟨h, h1, h2⟩ := exists_sigma_minus_word.{0} g
    exact ⟨h, h1, h2 K n R V⟩
  · have : NeZero (k + β * (n + 1)) := ⟨by have := hL.level_pos; omega⟩
    obtain ⟨E, hE⟩ := hL.exists_pointEigenvectors
    obtain ⟨B, P, b, hb⟩ := exists_isTorusBasis hL
    obtain ⟨S, T, hS, hT, hact, hrow⟩ := exists_refined_operators hb hL hroot
    choose M hMP hbM using hb.class_eq
    have hM : ∀ i : B, IsMacdonaldSpecialization r v i (M i : Laurent ℂ n) := fun i =>
      (hMP i).symm ▸ hb.specialization i
    have hbo : b ⟨⊥, hb.bot_mem⟩ = Submodule.Quotient.mk 1 := by
      rw [hbM]
      exact congrArg _ (Subtype.ext ((hMP _).trans (hb.apply_bot hL)))
    have h1 : b.coord ⟨⊥, hb.bot_mem⟩ (S.val (Submodule.Quotient.mk 1)) = 1 := by
      rw [hrow, Subalgebra.coe_one, map_one]
    rw [← hbo] at h1
    refine ⟨B, M, hM, b, ⟨⊥, hb.bot_mem⟩, S, T, hb.mem_iff hL, hbM, rfl,
      fun j => hS ▸ refinedS_apply hL hb hMP hM j, fun j => hT ▸ refinedT_apply hL hb hM j,
      fun H hH' => ?_, h1.trans_ne one_ne_zero,
      fun f => (congrArg₂ (· / ·) (hrow f) h1).trans (div_one _),
      fun μ hμ hgap => ⟨?_, fun G Q hG hQ => ?_⟩⟩
    · have hH : H ∈ finiteHeckeCentralizer n r v := by
        rcases hH' with hH | ⟨f, g, rfl⟩
        · exact mem_finiteHeckeCentralizer_of_spherical hH
        · exact tauWord_mem_finiteHeckeCentralizer g (ofLaurent_mem_finiteHeckeCentralizer f.2)
      obtain ⟨A, hA⟩ := exists_actsOnTorusSpace hL.beta_pos hL.lt_order hL.isPrimitiveRoot_sq
        hL.sq_root hE hH
      exact ⟨A, hA, (hact H hH A hA).1, (hact H hH A hA).2⟩
    · obtain ⟨Q, hQ, -⟩ := exists_isMacdonaldSpecialization hL hμ hgap
      exact ⟨Q, hQ⟩
    · obtain ⟨hne, A, hA, hval⟩ := refined_word_value hL hb hS hact hrow hR hV hG hQ hμ hgap
      refine ⟨hne, A, hA, fun h U x hU hx => ?_⟩
      rw [hbo, Units.val_mul, hS] at hx
      subst hU hx
      refine ⟨(hval h).1, (hval h).2, fun m l z hml hz hζ => ?_⟩
      have hword := (hval h).2.unique (isRationalValue_evaluation_tauWord
        (hR ▸ isRationalValue_X ![(r : ℂ), (v : ℂ)] 0)
        (hV ▸ isRationalValue_X ![(r : ℂ), (v : ℂ)] 1)
        (hQ.isRationalValue_coeff hR hV hG) (word h))
      have hcop : IsCoprime m l := by
        have h1 := Matrix.SpecialLinearGroup.isCoprime_col (modularImage (word h)) 0
        rwa [hml, hml] at h1
      exact (isRefinedKnotInvariant_iff hL hz hζ hn hQ hgap hcop
        (Or.inl ⟨hml 0, hml 1⟩)).2 (congrArg _ hword)
  · obtain ⟨HD₀, HD₁, e, h₀, hst⟩ :=
      StatementNotions.RefinedChernSimons.exists_stable_jonesValue hR hV hm hl hml μ
    refine (exists_refinedInvariant_stable hR hV hml μ HD₀ HD₁ e h₀ hst).imp fun x hx => ?_
    have hJ : ∀ n, 1 ≤ n → μ.colLen 0 ≤ n + 1 →
        ∀ y, IsJonesPolynomial n R V m l μ y ↔ y = x n := fun n hn hμ =>
      isJonesPolynomial_iff_of_forall (hx.1 n hn hμ).2.1 (Nat.isCoprime_iff_coprime.2 hml)
        (fun P hP => ((hst n hμ).2 P hP).1) (hx.1 n hn hμ).2.2
    refine ⟨fun n hn hμ => ⟨(hx.1 n hn hμ).1, (hx.1 n hn hμ).2.1, hJ n hn hμ⟩, ?_⟩
    obtain ⟨n₀, J, HD, h1, h2, h3, h4, -, -, h5⟩ := hx.2
    by_cases hc : μ.card = 1
    · have hcol : ∀ n, μ.colLen 0 ≤ n + 1 := fun n => by
        rw [YoungDiagram.colLen_eq_card]
        exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (hc.le.trans (by omega))
      obtain ⟨J', h3', h4'⟩ :=
        StatementNotions.RefinedChernSimons.superpolynomial_box hR hV hm hml hc
          (fun n hn => (hJ n hn (hcol n) _).2 rfl) h1 (fun n hn => (h3 n hn _).2 rfl)
          ((h4 HD).2 rfl)
      exact ⟨1, J', HD, le_rfl, hcol 1, fun _ => rfl, h3', h4', h5⟩
    · exact ⟨n₀, J, HD, h1, h2, fun h => absurd h hc, h3, h4, h5⟩

end DAHA.TypeA

end
