/-
Proof of the agreement of the refined invariants of torus knots with the Hilbert scheme.
-/
import Canon.DAHA.TypeA.RefinedChernSimons.Proofs
import Canon.EllipticHall.HilbertInvariant.Statements
import Canon.Lemmas.EllipticHall.HilbertInvariant.Assembly
import Canon.Lemmas.EllipticHall.HilbertInvariant.Isomorphism
import Canon.Lemmas.EllipticHall.HilbertInvariant.Normalisation
import Canon.Lemmas.FurtherTheory.EllipticHall.FixedPointBasis

/-!
# Refined invariants of torus knots and the Hilbert scheme of the plane

The proof of `EllipticHall.HallAlgebra.superpolynomial_eq_hilbertSchemeInvariant`.
-/

noncomputable section

namespace EllipticHall.HallAlgebra

open MvPolynomial SymmetricFunction DAHA.TypeA EllipticHall.FixedPoint

/-- Route: the argument of Gorsky and Neguț.  The agreement of refined Chern–Simons theory with
the DAHA is `DAHA.TypeA.refinedChernSimons_eq_jonesValue_proved`; the stable values are
`DAHA.TypeA.exists_polynomial_evaluation_word`.  The action of the elliptic Hall algebra on
symmetric functions, which they take from Feigin and Tsymbaliuk and from Schiffmann and Vasserot, is
`existsUnique_isMacdonaldRepresentation_inv`.  Haiman's basis of fixed points is
`exists_modifiedFamily`; that the class `Λ(u)` pairs with a symmetric function by a principal
specialisation is Macdonald's evaluation formula, here
`EllipticHall.FixedPoint.principalSpecialization_macdonald` and `apply_modifiedMacdonald`.
Departures: the evaluation vector and the geometric pairing are not used, as the localisation sum is
compared term by term; the cabling of one box is evaluated by the comparison of ranks
(`cableValue_box_eq`). -/
theorem superpolynomial_eq_hilbertSchemeInvariant_proved :
    ∀ (r v : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ),
    (r : FractionRing (MvPolynomial (Fin 2) ℚ)) = algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 0) →
    (v : FractionRing (MvPolynomial (Fin 2) ℚ)) = algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 1) →
    let K := FractionRing (MvPolynomial (Fin 2) ℚ)
    let q : K := (r : K) ^ 2
    let t : K := (v : K) ^ 2
    let box := YoungDiagram.ofRowLens [1]
      (List.sortedGE_iff_pairwise.mpr (List.pairwise_singleton _ _))
    (∀ μ, ∃! H, IsModifiedMacdonald q t μ H) ∧
    (∃! Φ : (YoungDiagram →₀ K) ≃ₗ[K] SymmetricFunctionRing K,
      ∀ f c, IsFixedPointExpansion q t f c ↔ Φ c = SymmetricFunctionRing.ofComplete K f) ∧
    (∀ μ f, IsFixedPointExpansion q t f (Finsupp.single μ 1) ↔ IsModifiedMacdonald q t μ f) ∧
    (∃! ρ, IsMacdonaldRepresentation q⁻¹ t ρ) ∧
    ∀ (m n : ℕ) (_ : 0 < m) (hn : 0 < n), m.Coprime n →
      ∃ (x : ℕ → K) (J : ℕ → MvPolynomial (Fin 2) ℤ) (D : MvPolynomial (Fin 3) ℤ) (s : ℤˣ)
        (α β γ : ℤ),
        (∀ l, 1 ≤ l → (∀ y, IsRefinedInvariant l box m n y ↔ y = x l) ∧
          (∃! P, IsMacdonaldPolynomial (n := l) (r ^ 2) v box P) ∧
          ∀ y, IsJonesPolynomial l r v m n box y ↔ y = x l) ∧
        (∀ l, 1 ≤ l → ∀ p, IsTildeNormalization r v 2 (x l) p ↔ p = J l) ∧
        coeff 0 D = 1 ∧
        (∀ HD, IsSuperpolynomial 1 J HD ↔ HD = aeval (R := ℤ)
          (![Polynomial.C (LaurentPolynomial.C Polynomial.X),
              Polynomial.C (LaurentPolynomial.T 1), Polynomial.X] :
            Fin 3 → Polynomial (LaurentPolynomial (Polynomial ℤ))) D) ∧
        (∀ R : Polynomial K, (∀ l : ℕ, 1 ≤ l →
            R.eval (t ^ (l + 1)) = (((r * v ^ l) ^ (m * n) : Kˣ) : K) * x l) ↔
          R = (Polynomial.C t⁻¹ * Polynomial.X) ^ ((m - 1) * (n - 1) / 2) *
            eval₂ (Int.castRingHom (Polynomial K))
              ![Polynomial.C q, Polynomial.C t, -Polynomial.X] D) ∧
        ∀ ρ, IsMacdonaldRepresentation q⁻¹ t ρ →
          ∃ HS, (∀ HS', IsHilbertSchemeInvariant q t ρ n m hn HS' ↔ HS' = HS) ∧
            RatFunc.C (1 - t⁻¹) * algebraMap (Polynomial K) (RatFunc K) HS =
              RatFunc.C ((s : ℤ) * q ^ α * t ^ β) * RatFunc.X ^ γ * (1 - RatFunc.X) *
                eval₂ (Int.castRingHom (RatFunc K))
                  ![RatFunc.C q⁻¹, RatFunc.C t, -RatFunc.X⁻¹] D := by
  intro r v hr hv K q t box
  have hgen := independentParameters_sq_variables hr hv
  have hqt : AlgebraicIndependent ℚ ![q, t] := by
    have h := FurtherTheory.algebraicIndependent_zpow
      (FurtherTheory.algebraicIndependent_variables (RingHom.id K)) two_ne_zero two_ne_zero
    rwa [RingHom.id_apply, RingHom.id_apply, ← hr, ← hv, zpow_ofNat, zpow_ofNat] at h
  have hbox : box.cells = {(0, 0)} := by
    ext ⟨i, j⟩
    simp [box, YoungDiagram.mem_cells, YoungDiagram.mem_ofRowLens]
  refine ⟨existsUnique_isModifiedMacdonald hgen rfl rfl,
    existsUnique_linearEquiv_symmetricFunctionRing hqt,
    fun _ _ => (FurtherTheory.isModifiedMacdonald_iff hqt).symm,
    existsUnique_isMacdonaldRepresentation_inv hr hv, fun m n hm hn hco => ?_⟩
  obtain ⟨x, hx, -⟩ := (refinedChernSimons_eq_jonesValue_proved r v hr hv).2 m n hm hn hco box
  have hcol : ∀ l, box.colLen 0 ≤ l + 1 := fun l => by
    rw [YoungDiagram.colLen_eq_card, YoungDiagram.col, hbox]
    exact le_trans (Finset.card_filter_le _ _) (by simp)
  obtain ⟨y, D, s, α, β, γ, hy, hD, hmon, hHS⟩ :=
    superpolynomial_hilbertScheme_of_refined hr hv hbox hm hn hco
      ⟨x, fun l hl => ⟨(hx l hl (hcol l)).1, fun P hP =>
        (value_eq_of_isJonesPolynomial_iff (hx l hl (hcol l)).2.1 (hx l hl (hcol l)).2.2 hP).2⟩⟩
  obtain ⟨hD1, hDval⟩ := (hD D).2 rfl
  have hJ : ∀ l, 1 ≤ l → ∀ z, IsJonesPolynomial l r v m n box z ↔ z = y l := fun l hl =>
    isJonesPolynomial_iff_of_forall (hy l hl).2.1 (Nat.isCoprime_iff_coprime.2 hco)
      (fun P hP => (value_eq_of_isJonesPolynomial_iff (hx l hl (hcol l)).2.1
        (hx l hl (hcol l)).2.2 hP).1) (hy l hl).2.2
  have hT : ∀ l, 1 ≤ l → ∀ p, IsTildeNormalization r v 2 (y l) p ↔ p = rankSubst l D :=
    fun l hl p => by
      obtain ⟨c, d, hcd⟩ := hDval l hl
      exact isTildeNormalization_iff_rankSubst hr hv hD1 hcd p
  refine ⟨y, fun l => rankSubst l D, D, s, α, β, γ,
    fun l hl => ⟨(hy l hl).1, (hy l hl).2.1, hJ l hl⟩, hT, hD1,
    isSuperpolynomial_rankSubst_iff hr hv (fun l hl => (hJ l hl _).2 rfl)
      fun l hl => (hT l hl _).2 rfl, eval_eq_iff_eq_superpolynomial hv hm hn hco hmon,
    fun ρ h => ?_⟩
  obtain ⟨HS, hiff, hform⟩ := hHS ρ h
  exact ⟨HS, fun HS' => (FurtherTheory.isHilbertSchemeInvariant_iff_formula hqt h hn
      (Nat.isCoprime_iff_coprime.2 hco).symm HS').trans (hiff HS'), hform⟩

end EllipticHall.HallAlgebra

end
