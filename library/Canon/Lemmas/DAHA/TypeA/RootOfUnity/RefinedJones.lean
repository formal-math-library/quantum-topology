/-
The refined invariants of torus knots are their DAHA-Jones polynomials.
-/
import Canon.DAHA.TypeA.JonesPolynomial
import Canon.Lemmas.DAHA.TypeA.ModularColumn
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.RefinedInvariant
import Canon.Lemmas.DAHA.TypeA.Stable.IntegralData
import Canon.Lemmas.FurtherTheory.TorusWordValue

/-!
# Refined invariants and DAHA-Jones polynomials

Every torus knot has exactly one DAHA-Jones polynomial in every colour with at most `N` rows,
whatever the word of the knot.  It is the rational function of the refined Chern–Simons invariants
of the knot at all levels.

## Main results

* `DAHA.TypeA.existsUnique_isJonesPolynomial`: the word does not matter.
* `DAHA.TypeA.isRefinedInvariant_iff_isJonesPolynomial`: the comparison.
* `DAHA.TypeA.existsUnique_isRefinedInvariant`: a torus knot has exactly one refined invariant.
-/

noncomputable section

open MvPolynomial

namespace DAHA.TypeA

/-- **Every torus knot has exactly one DAHA-Jones polynomial** in every colour with at most `N`
rows, for parameters without relations: all its words give the same. -/
theorem existsUnique_isJonesPolynomial {K : Type*} [Field K] {n : ℕ} {r v : Kˣ}
    (h : IndependentParameters (r ^ 2) v) {a b : ℤ} (hab : IsCoprime a b) {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n + 1) : ∃! F, IsJonesPolynomial n r v a b μ F := by
  obtain ⟨D, -, hval⟩ := exists_integral_macdonaldData h
  have hP := D.isMacdonald μ n hμ
  have hne : evalRho v (D.poly μ n) ≠ 0 := by
    rw [D.evalRho_poly hμ, hval, Polynomial.eval_mul, Polynomial.eval_C]
    exact mul_ne_zero (Units.ne_zero _) (mul_ne_zero (inv_ne_zero (boxNorm_ne_zero h μ))
      (boxValue_eval_ne_zero h μ hμ))
  obtain ⟨M, ha, hb⟩ := hab.exists_SL2_col 0
  obtain ⟨g, rfl⟩ := modularImage_surjective M
  refine ⟨_, ⟨_, g, hP, hne, ⟨ha, hb⟩, rfl⟩, ?_⟩
  rintro _ ⟨Q, g', hQ, -, hg', rfl⟩
  obtain rfl := hQ.unique h hP
  exact congrArg (· / evalRho v (D.poly μ n)) (FurtherTheory.TorusWordValue.evaluation_word_eq
    (by rw [mul_one, sq]) hP.symmetric (Or.inl hg') (Or.inl ⟨ha, hb⟩))

/-- **The refined invariants of a torus knot are its DAHA-Jones polynomial**: for `N ≥ 2` this is
the one rational function with their values at all levels. -/
theorem isRefinedInvariant_iff_isJonesPolynomial
    {R V : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ}
    (hR : (R : FractionRing (MvPolynomial (Fin 2) ℚ)) = algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 0))
    (hV : (V : FractionRing (MvPolynomial (Fin 2) ℚ)) = algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 1))
    {n : ℕ} (hn : 1 ≤ n) {μ : YoungDiagram} {m l : ℤ} {x : FractionRing (MvPolynomial (Fin 2) ℚ)} :
    IsRefinedInvariant n μ m l x ↔ IsJonesPolynomial n R V m l μ x := by
  have key {F : FractionRing (MvPolynomial (Fin 2) ℚ)} (hml : IsCoprime m l)
      (hF : IsJonesPolynomial n R V m l μ F) : IsRefinedInvariant n μ m l x ↔ x = F := by
    obtain ⟨P, g, hP, -, hg, rfl⟩ := hF
    exact isRefinedInvariant_iff hR hV hn hP hml (fun g' h₀ h₁ =>
      congrArg (· / evalRho V P) (FurtherTheory.TorusWordValue.evaluation_word_eq
        (by rw [mul_one, sq]) hP.symmetric (Or.inl ⟨h₀, h₁⟩) (Or.inl hg))) x
  constructor
  · intro hx
    obtain ⟨F, hF, -⟩ := existsUnique_isJonesPolynomial (independentParameters_sq_variables hR hV)
      hx.2.1 hx.1
    exact (key hx.2.1 hF).1 hx ▸ hF
  · intro hx
    obtain ⟨P, g, -, -, ⟨h₀, h₁⟩, -⟩ := id hx
    have hd := (modularImage g).2
    rw [Matrix.det_fin_two, h₀, h₁] at hd
    exact (key ⟨(modularImage g).1 1 1, -(modularImage g).1 0 1, by linear_combination hd⟩ hx).2 rfl

/-- **Every torus knot has exactly one refined invariant** for `SU(N)`, `N ≥ 2`, in every colour
with at most `N` rows: one rational function takes the values of the normalised expectation values
of the knot at all levels and for all `β`. -/
theorem existsUnique_isRefinedInvariant {n : ℕ} (hn : 1 ≤ n) {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n + 1) {m l : ℤ} (hml : IsCoprime m l) :
    ∃! x, IsRefinedInvariant n μ m l x := by
  have h (i : Fin 2) :
      algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ)) (X i) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero i)
  have hR := Units.val_mk0 (h 0)
  have hV := Units.val_mk0 (h 1)
  exact (existsUnique_congr fun x => isRefinedInvariant_iff_isJonesPolynomial hR hV hn).2
    (existsUnique_isJonesPolynomial (independentParameters_sq_variables hR hV) hml hμ)

end DAHA.TypeA

end
