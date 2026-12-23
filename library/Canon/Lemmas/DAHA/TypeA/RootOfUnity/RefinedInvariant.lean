/-
The rational function with the refined values of a torus knot and its stable form.
-/
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.KnotMatrix
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.Levels
import Canon.Lemmas.DAHA.TypeA.StableNormalised
import Canon.Lemmas.Supplements.DAHA.SuperpolynomialValues

/-!
# The refined invariant as a rational function

The normalised invariant of `T(m, l)` for `SU(N)` at all levels is one rational function, the
DAHA-Jones value, and its stable form in `a = -t^N` is unique.

## Main results

* `DAHA.TypeA.exists_isReducedKnotInvariant_iff`: the normalised invariant at a level.
* `DAHA.TypeA.isRefinedInvariant_iff`: the refined invariant is the DAHA-Jones value.
* `DAHA.TypeA.exists_refinedInvariant_stable`: all ranks at once, with their superpolynomial.
-/

noncomputable section

open MvPolynomial

namespace DAHA.TypeA

/-- The invariant of the unknot for `SU(N)` is the value of the Macdonald polynomial at `t^ρ`. -/
theorem isRefinedKnotInvariant_unknot_iff {n k β : ℕ} {r v z : ℂˣ} (hL : IsRefinedLevel n k β r v)
    (hz : z ^ (n + 1) = r) (hζ : IsPrimitiveRoot (z ^ 2) ((n + 1) * (k + β * (n + 1)))) (hn : 1 ≤ n)
    {μ : YoungDiagram} {P : Laurent ℂ n} (hP : IsMacdonaldSpecialization r v μ P)
    (hgap : μ.rowLen 0 ≤ μ.rowLen n + k) {x : ℂ} :
    IsRefinedKnotInvariant n k β z μ 0 1 x ↔ x = evalRho v P := by
  have hone : IsTorusKnotWord 1 0 (1 : FreeGroup (Fin 2)) := Or.inl (by simp)
  obtain ⟨g, hg0, hg1⟩ := exists_sigma_minus_word_column (isCoprime_zero_left.2 isUnit_one)
  rw [isRefinedKnotInvariant_iff hL hz hζ hn hP hgap (isCoprime_zero_left.2 isUnit_one)
    (Or.inl ⟨hg0, hg1⟩), zero_mul, zero_mul, zpow_zero, Units.val_one, one_mul]
  have h := FurtherTheory.TorusWordValue.evaluation_word_swap (n := n) (q := r ^ 2) (e := 1)
    (v := v)
    (c := r) (by rw [mul_one, sq]) (hP.isPointEigenvector hL hP.length_le hgap).1 hone
    (Or.inl ⟨hg0, hg1⟩)
  rw [map_one, AlgEquiv.one_apply] at h
  have h1 : scaledEvaluation n (r ^ 2) 1 v (scaledOfLaurent P) = evalRho v P := by
    simp [scaledEvaluation, polynomialRep_ofLaurent]
  exact (h1.symm.trans h) ▸ Iff.rfl

variable {R V : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ}
  (hR : (R : FractionRing (MvPolynomial (Fin 2) ℚ)) =
    algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 0))
  (hV : (V : FractionRing (MvPolynomial (Fin 2) ℚ)) =
    algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 1))
include hR hV

/-- **`IsReducedKnotInvariant` has one solution at every level**: the value there of the DAHA-Jones
value of the torus knot, times `q^(ml|μ|²/(2N))`. -/
theorem exists_isReducedKnotInvariant_iff {n k β : ℕ} {r v z : ℂˣ} (hL : IsRefinedLevel n k β r v)
    (hz : z ^ (n + 1) = r) (hζ : IsPrimitiveRoot (z ^ 2) ((n + 1) * (k + β * (n + 1)))) (hn : 1 ≤ n)
    {μ : YoungDiagram} {G : Laurent (FractionRing (MvPolynomial (Fin 2) ℚ)) n}
    (hG : IsMacdonaldPolynomial (R ^ 2) V μ G) (hgap : μ.rowLen 0 ≤ μ.rowLen n + k) {m l : ℤ}
    (hml : IsCoprime m l) {g : FreeGroup (Fin 2)} (hm : (modularImage g).1 0 0 = m)
    (hl : (modularImage g).1 1 0 = l) :
    ∃ c : ℂ, (∀ c', IsReducedKnotInvariant n k β z μ m l c' ↔ c' = c) ∧
      IsRationalValue ![(r : ℂ), (v : ℂ)]
        (evaluation n (R ^ 2) V (tauWord n R V g (ofLaurent G)) / evalRho V G)
        (c / (z ^ (m * l * μ.card ^ 2) : ℂˣ)) := by
  have : NeZero (k + β * (n + 1)) := ⟨by have := hL.level_pos; omega⟩
  obtain ⟨Q, hQ, -⟩ := exists_isMacdonaldSpecialization hL hG.length_le hgap
  have hne := (hQ.isPointEigenvector hL hG.length_le hgap).2.1
  have h1 (c) := isRefinedKnotInvariant_iff hL hz hζ hn hQ hgap hml (Or.inl ⟨hm, hl⟩) (x := c)
  have h2 (c) := isRefinedKnotInvariant_unknot_iff hL hz hζ hn hQ hgap (x := c)
  refine ⟨_, fun c' => ⟨fun ⟨c, c₀, hc, hc₀, _, h⟩ => ?_, fun h => ⟨_, _, (h1 _).2 rfl,
    (h2 _).2 rfl, hne, h⟩⟩, ?_⟩
  · rw [h, (h1 c).1 hc, (h2 c₀).1 hc₀]
  · rw [mul_div_assoc, mul_div_cancel_left₀ _ (Units.ne_zero _)]
    exact isRationalValue_jonesValue (hR ▸ isRationalValue_X ![(r : ℂ), (v : ℂ)] 0)
      (hV ▸ isRationalValue_X ![(r : ℂ), (v : ℂ)] 1) (hQ.isRationalValue_coeff hR hV hG) hne g

/-- **The normalised invariant of a torus knot is the DAHA-Jones value**: the one rational function
with its values at all levels. -/
theorem isRefinedInvariant_iff {n : ℕ} (hn : 1 ≤ n) {μ : YoungDiagram}
    {G : Laurent (FractionRing (MvPolynomial (Fin 2) ℚ)) n}
    (hG : IsMacdonaldPolynomial (R ^ 2) V μ G) {m l : ℤ} (hml : IsCoprime m l)
    {x : FractionRing (MvPolynomial (Fin 2) ℚ)}
    (hx : ∀ g : FreeGroup (Fin 2), (modularImage g).1 0 0 = m → (modularImage g).1 1 0 = l →
      evaluation n (R ^ 2) V (tauWord n R V g (ofLaurent G)) / evalRho V G = x)
    (y : FractionRing (MvPolynomial (Fin 2) ℚ)) : IsRefinedInvariant n μ m l y ↔ y = x := by
  obtain ⟨g, hm, hl⟩ := exists_sigma_minus_word_column hml
  have key : ∀ (k β : ℕ) (r v z : ℂˣ), IsRefinedLevel n k β r v → z ^ (n + 1) = r →
      IsPrimitiveRoot (z ^ 2) ((n + 1) * (k + β * (n + 1))) → μ.rowLen 0 ≤ μ.rowLen n + k →
      ∃ c : ℂ, (∀ c', IsReducedKnotInvariant n k β z μ m l c' ↔ c' = c) ∧
        IsRationalValue ![(r : ℂ), (v : ℂ)] x (c / (z ^ (m * l * μ.card ^ 2) : ℂˣ)) :=
    fun k β r v z hL hz hζ hgap => hx _ hm hl ▸
      exists_isReducedKnotInvariant_iff hR hV hL hz hζ hn hG hgap hml hm hl
  have hrv {k β : ℕ} {r v z : ℂˣ} (hL : IsRefinedLevel n k β r v) (hz : z ^ (n + 1) = r) :
      ![(z : ℂ) ^ (n + 1), ((z : ℂ) ^ (n + 1)) ^ β] = ![(r : ℂ), (v : ℂ)] := by
    rw [← Units.val_pow_eq_pow_val, hz, ← Units.val_pow_eq_pow_val, ← hL.root_eq]
  refine ⟨fun hy => eq_of_isRationalValue_levels n (μ.rowLen 0) fun k β r v z hL _ hz hζ hk => ?_,
    fun h => ⟨hG.length_le, hml, fun k β z c hc => ?_⟩⟩
  · obtain ⟨c, hc, hv⟩ := key k β r v z hL hz hζ (le_add_left hk)
    exact ⟨_, hrv hL hz ▸ hy.2.2 k β z c ((hc c).2 rfl), hv⟩
  · obtain ⟨-, -, ⟨hζ, -, hgap, r, v, hz, -, -, -, -, -, -, -, -, hL, -⟩, -⟩ := id hc
    obtain ⟨c', hc', hv⟩ := key k β r v z hL hz hζ hgap
    exact (hc' c).1 hc ▸ h ▸ hrv hL hz ▸ hv

/-- **One rational function in each rank and one stable polynomial**: the refined invariant of
`T(m, l)` is the DAHA-Jones value in every rank, and from some rank on the values have
tilde-normalisations with exactly one superpolynomial, which gives all ranks up to monomials. -/
theorem exists_refinedInvariant_stable {m l : ℕ} (hml : m.Coprime l) (μ : YoungDiagram)
    (HD₀ : MvPolynomial (Fin 2) ℤ) (HD₁ : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (h₀ : coeff 0 HD₀ = 1)
    (hst : let K := FractionRing (MvPolynomial (Fin 2) ℚ)
      ∀ n, μ.colLen 0 ≤ n + 1 →
        (∃! P, IsMacdonaldPolynomial (n := n) (R ^ 2) V μ P) ∧
        ∀ P, IsMacdonaldPolynomial (n := n) (R ^ 2) V μ P →
          evalRho V P ≠ 0 ∧ ∃ c d : ℤ, ∀ g : FreeGroup (Fin 2),
            (modularImage g).1 0 0 = (m : ℤ) → (modularImage g).1 1 0 = (l : ℤ) →
              (evaluation n (R ^ 2) V (tauWord n R V g (ofLaurent P)) /
        evalRho V P) = ((R ^ c * V ^ d : Kˣ) : K) *
                (eval₂ (Int.castRingHom K) ![(R : K) ^ 2, (V : K) ^ 2] HD₀ +
                  -((V : K) ^ 2) ^ (n + 1) * (((V : K) ^ 2) ^ e)⁻¹ *
                    eval₂ (Int.castRingHom K)
                      ![(R : K) ^ 2, (V : K) ^ 2, -((V : K) ^ 2) ^ (n + 1)] HD₁)) :
    let K := FractionRing (MvPolynomial (Fin 2) ℚ)
    let φ : LaurentPolynomial (Polynomial ℤ) →+* K :=
      LaurentPolynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom K) ((R : K) ^ 2)) (V ^ 2)
    ∃ x : ℕ → K,
      (∀ n, 1 ≤ n → μ.colLen 0 ≤ n + 1 →
        (∀ y, IsRefinedInvariant n μ m l y ↔ y = x n) ∧
        (∃! G, IsMacdonaldPolynomial (n := n) (R ^ 2) V μ G) ∧
        ∀ G, IsMacdonaldPolynomial (n := n) (R ^ 2) V μ G → ∀ g : FreeGroup (Fin 2),
          (modularImage g).1 0 0 = (m : ℤ) → (modularImage g).1 1 0 = (l : ℤ) →
            (evaluation n (R ^ 2) V (tauWord n R V g (ofLaurent G)) /
        evalRho V G) = x n) ∧
      ∃ (n₀ : ℕ) (J : ℕ → MvPolynomial (Fin 2) ℤ)
        (HD : Polynomial (LaurentPolynomial (Polynomial ℤ))),
        1 ≤ n₀ ∧ μ.colLen 0 ≤ n₀ + 1 ∧
        (∀ n, n₀ ≤ n → ∀ p, IsTildeNormalization R V 2 (x n) p ↔ p = J n) ∧
        (∀ HD', IsSuperpolynomial n₀ J HD' ↔ HD' = HD) ∧
        ((HD.coeff 0).coeff 0).coeff 0 = 1 ∧ (∀ j : ℤ, j < 0 → (HD.coeff 0).coeff j = 0) ∧
        ∀ n, 1 ≤ n → μ.colLen 0 ≤ n + 1 → ∃ c d : ℤ,
          x n = ((R ^ c * V ^ d : Kˣ) : K) * HD.eval₂ φ (-((V : K) ^ 2) ^ (n + 1)) := by
  intro K φ
  obtain ⟨HD, hHD, hval⟩ := exists_normalised_stable HD₀ HD₁ e h₀
  have key : ∀ n, ∃ x : K, μ.colLen 0 ≤ n + 1 →
      (∃ c d : ℤ, x = ((R ^ c * V ^ d : Kˣ) : K) * HD.eval₂ φ (-((V : K) ^ 2) ^ (n + 1))) ∧
      ∀ G, IsMacdonaldPolynomial (n := n) (R ^ 2) V μ G → ∀ g : FreeGroup (Fin 2),
        (modularImage g).1 0 0 = (m : ℤ) → (modularImage g).1 1 0 = (l : ℤ) →
          (evaluation n (R ^ 2) V (tauWord n R V g (ofLaurent G)) /
        evalRho V G) = x := by
    intro n
    by_cases hn : μ.colLen 0 ≤ n + 1
    · obtain ⟨⟨G₀, hG₀, huniq⟩, h⟩ := hst n hn
      obtain ⟨-, c, d, hcd⟩ := h G₀ hG₀
      refine ⟨_, fun _ => ⟨⟨c, d, rfl⟩, fun G hG g hm hl => ?_⟩⟩
      rw [huniq G hG, hcd g hm hl]
      congr 1
      have h2 := hval K ((R : K) ^ 2) (V ^ 2) n
      rw [Units.val_pow_eq_pow_val] at h2
      exact h2.symm
    · exact ⟨0, fun h => absurd h hn⟩
  choose x hx using key
  obtain ⟨N₀, hN₀⟩ := exists_qt_eval_rank hHD.1 hHD.2
  choose J hJ1 hJ using hN₀
  set n₀ := max N₀ (max 1 (μ.colLen 0))
  set J' : ℕ → MvPolynomial (Fin 2) ℤ := fun n => if h : N₀ ≤ n then J n h else 0
  have hev : ∀ n, n₀ ≤ n → HD.eval (-LaurentPolynomial.T ((n : ℤ) + 1)) = qtToLaurent (J' n) :=
    fun n hn => by
      simp only [J', dif_pos ((le_max_left _ _).trans hn)]
      exact hJ n _
  have hT : ∀ n, n₀ ≤ n → IsTildeNormalization R V 2 (x n) (J' n) := fun n hn => by
    obtain ⟨⟨c, d, hcd⟩, -⟩ := hx n (by omega)
    refine ⟨two_pos, algebraicIndependent_of_injective (eval₂Hom_variables_injective hR hV), ?_,
      c, d, hcd.trans (congrArg _ ?_)⟩
    · simp only [J', dif_pos ((le_max_left _ _).trans hn), hJ1]
      exact one_ne_zero
    · have h := eval₂_neg_pow ((R : K) ^ 2) (V ^ 2) HD n
      rw [hev n hn, eval₂_qtToLaurent, Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val R] at h
      exact h
  have hcop := Nat.isCoprime_iff_coprime.2 hml
  have hJx : ∀ n, n₀ ≤ n → IsJonesPolynomial n R V m l μ (x n) := fun n hn => by
    obtain ⟨⟨G, hG, -⟩, h⟩ := hst n (by omega)
    obtain ⟨g, hm, hl⟩ := exists_sigma_minus_word_column hcop
    exact ⟨G, _, hG, (h G hG).1, ⟨hm, hl⟩, (hx n (by omega)).2 G hG _ hm hl⟩
  refine ⟨x, fun n hn hμ => ?_, n₀, J', HD, le_trans (le_max_left _ _) (le_max_right _ _),
    (le_max_right _ _).trans ((le_max_right _ _).trans n₀.le_succ), fun n hn p => ⟨fun h => ?_,
      fun h => h ▸ hT n hn⟩, Supplements.isSuperpolynomial_iff_eq (fun n hn =>
      Supplements.isTildeJonesPolynomial_of_isJonesPolynomial hR hV (hJx n hn) (hT n hn)) hev,
    hHD.1, hHD.2, fun n _ hμ => (hx n hμ).1⟩
  · obtain ⟨G, hG, -⟩ := (hst n hμ).1
    exact ⟨isRefinedInvariant_iff hR hV hn hG hcop
      ((hx n hμ).2 G hG), (hst n hμ).1, (hx n hμ).2⟩
  · obtain ⟨-, -, hp, a, b, he⟩ := h
    obtain ⟨-, -, hp', a', b', he'⟩ := hT n hn
    exact (monomial_factor_unique_of_ne_zero hR hV two_pos hp hp' (he.symm.trans he')).2.2

end DAHA.TypeA

end
