/-
Refined Chern–Simons invariants of torus knots and DAHA-Jones polynomials: the statement.
-/
import Canon.DAHA.TypeA.RefinedChernSimons
import Canon.DAHA.TypeA.Superpolynomial
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Refined Chern–Simons theory and the double affine Hecke algebra

The statement that the invariants of torus knots of Aganagic and Shakirov are the DAHA-Jones
polynomials of type A.
-/

noncomputable section

open MvPolynomial

namespace DAHA.TypeA

/-- The refined Chern–Simons invariants of torus knots are Cherednik's DAHA-Jones polynomials of
type `A_(N-1)`, for `N = n + 1 ≥ 2`, every colour `λ` with at most `N` parts, `q = r²`, `t = v²`.

* Over `ℚ(r, v)` let `Y_j = t^((N-1)/2) σ(X_j)`.  For symmetric `f` the operator `f(Y)`, which is
  `σ(g(X))` for `g(x) = f(t^((N-1)/2) x)`, multiplies `P_μ` by `f(q^(μ_1) t^(N-1), …, q^(μ_N))`.
  Every word in `τ₊`, `τ₋` is one in `σ`, `τ₋`.
* At every level whose root `r` of `q` is compatible with the weights of `GL_N`, that is
  `r^((k + βN)(k + β)) = 1`, the space of the torus has a finite basis of Macdonald polynomials, on
  which `S` and `T` act by the matrices of Aganagic and Shakirov for these weights.  They are
  invertible; conjugation by `S` is `σ = τ₊ τ₋⁻¹ τ₊` and conjugation by `T⁻¹` is `τ₋` on the
  spherical algebra and on every image of a symmetric `f(X)`; and `⟨1|S|f⟩ / ⟨1|S|1⟩` is `f(t^ρ)`.
  Hence for a word in `σ`, `τ₋` the same word `U` in `S`, `T⁻¹` carries `P_λ(X)` to the element `W`
  of the word: `U P_λ(X) U⁻¹` acts as `W`, and the quotient `x` of `⟨1|S U P_λ(X) U⁻¹|1⟩` and
  `⟨1|S|1⟩` is the specialisation of `ε(W 1)`.  If the word's matrix has the first column `(m, l)`,
  then `q^(ml|λ|²/(2N)) x` is the invariant of `T(m, l)` for `SU(N)`.
* For coprime `m, l ≥ 1` the invariant of `T(m, l)`, divided by that of the unknot and by
  `q^(ml|λ|²/(2N))`, is at all these levels the value of one rational function, and that is the
  DAHA-Jones value of every word whose matrix has first column `(m, l)`.
* From some rank on, for one box from `N = 2` on, these functions have tilde-normalisations, and
  these have one superpolynomial `HD(q, t, a)`, the common superpolynomial of both families; in
  every rank the function is a monomial times `HD(q, t, -t^N)`.

Catalogue: qt-thm-w-daha-jones-polynomials-of-torus-knots-agree-with
First proved or stated (we believe): Gorsky, Neguț (2013), Refined knot invariants and Hilbert schemes [comparison]; Aganagic, Shakirov (2011), Knot homology and refined Chern-Simons index [invariants]; Kirillov (1996), On an inner product in modular tensor categories [action by S and T].
See more: gorsky-negut-refined-knot-invariants p.10
Convention: centred t^ρ, as T needs: ε is t^(-(N-1)|λ|/2) times that at (t^(N-1),…,1), and Y_j = t^((N-1)/2) σ(X_j). S's index is raised by g. GL_N weights: γ̃ needs no monomial; A_(N-1)'s JD is q^(ml|λ|²/(2N)) times x, so J̃D is the same. All λ, as p.10; k ≥ λ_1-λ_N. HD: t of either sign. -/
theorem refinedChernSimons_eq_jonesValue :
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
  sorry

end DAHA.TypeA

end
