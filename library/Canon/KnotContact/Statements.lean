/-
The augmentation polynomial against the Q-deformed A-polynomial: statements.
-/
import Canon.Braid.Closure
import Canon.Homfly.QDeformedAPolynomial
import Canon.Homfly.SymmetricColoured
import Canon.Knot.FigureEight
import Canon.Knot.Standard
import Canon.KnotContact.Augmentation
import Canon.KnotContact.FactorRemoval
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Augmentation polynomials and Q-deformed A-polynomials: statements

* `KnotContact.aenv_unknot`: the unknot.
* `KnotContact.aenv_rightTrefoil`: the right-handed trefoil.
* `KnotContact.aenv_figureEight`: the figure-eight knot.
* `KnotContact.aenv_conjecture`: the conjecture for every knot.
-/

noncomputable section

namespace KnotContact

open Polynomial
open scoped LaurentPolynomial Manifold

/-- **The unknot.** The Q-deformed A-polynomial `A` of the sequence of coloured invariants of the
unknot, `∏_{i ≤ n} (a q ^ (i-1) - a⁻¹ q ^ (1-i)) / (q ^ i - q ^ (-i))`, exists; for every braid
word that closes to the unknot the augmentation polynomial `Aug` exists and is
`± (U - λ - μ + λ μ V)`; and `Aug` at `U = 1`, `V = a²`, `μ = x`, `λ = a⁻¹ y⁻¹` is `A` times a
unit of `ℤ[a^±1, x^±1, y^±1]`.

Catalogue: qt-thm-w-aenv-conjecture-for-the-unknot-augmentation-poly
Convention: the outer variable of the Laurent ring is `y`, then `x`, then `a`; the knot contact homology is that of any braid word with closure the unknot.
First proved or stated (we believe): Aganagic, Vafa (2012), Large N Duality, Mirror Symmetry, and a Q-deformed A-polynomial for Knots [recurrence and curve, general proposal]; Ng (2012), A topological introduction to knot contact homology [augmentation polynomial of the unknot]. -/
theorem aenv_unknot :
    (∃ A, Homfly.IsQDeformedAPolynomial Homfly.symmetricUnknotValue A) ∧
      ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
        Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) Knot.unknot →
        (∃ Aug, IsAugmentationPolynomial n w Aug) ∧
        ∀ Aug, IsAugmentationPolynomial n w Aug →
          let P : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 2 - MvPolynomial.X 0 - MvPolynomial.X 1 +
            MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 3
          (Aug = P ∨ Aug = -P) ∧
          ∀ A, Homfly.IsQDeformedAPolynomial Homfly.symmetricUnknotValue A →
            let a : ℤ[T;T⁻¹][T;T⁻¹][T;T⁻¹] := LaurentPolynomial.C (LaurentPolynomial.C
              (LaurentPolynomial.T 1))
            let a' : ℤ[T;T⁻¹][T;T⁻¹][T;T⁻¹] := LaurentPolynomial.C (LaurentPolynomial.C
              (LaurentPolynomial.T (-1)))
            let x : ℤ[T;T⁻¹][T;T⁻¹][T;T⁻¹] := LaurentPolynomial.C (LaurentPolynomial.T 1)
            ∃ u : (ℤ[T;T⁻¹][T;T⁻¹][T;T⁻¹])ˣ,
              MvPolynomial.aeval ![a' * LaurentPolynomial.T (-1), x, 1, a ^ 2] Aug =
                u * toLaurent (A.map (toLaurent (R := ℤ[T;T⁻¹]))) := sorry

/-- **The right-handed trefoil.** Let `P` be the unreduced coloured invariants of the right-handed
trefoil and `K = ℚ(μ, t)`. The Q-deformed A-polynomial `A` of `P` and the augmentation polynomial
`Aug` of every braid word that closes to the trefoil exist, and there are signs `ε₁`, `ε₂`, `s`,
integers `b₁`, `b₂` and an integer matrix of determinant `±1` such that `Aug` at `U = 1`,
`V = t²`, `λ ↦ ε₁ t ^ b₁ λ ^ m₁₁ μ ^ m₁₂`, `μ ↦ ε₂ t ^ b₂ λ ^ m₂₁ μ ^ m₂₂` and `A` at `y = λ`,
`x = μ`, `a = t ^ s` differ by `c λ ^ k` in `K[λ^±1]`, `c ≠ 0`.

Catalogue: qt-thm-w-aenv-correspondence-for-the-trefoil-augmentation
Convention: the `Q` of the theorem is the fourth variable `V`, at `U = 1`; the unit `t` is a square root of `Q`; the knot contact homology is that of any braid word with closure the trefoil.
First proved or stated (we believe): Aganagic, Vafa (2012), Large N Duality, Mirror Symmetry, and a Q-deformed A-polynomial for Knots [curve, agreement checked]; Ng (2011), Combinatorial knot contact homology and transverse knots [augmentation polynomial]; Garoufalidis, Lauda, Lê (2018), The colored HOMFLYPT function is q-holonomic [proof of the recursion]. -/
theorem aenv_rightTrefoil (K : Type*) [Field K] [Algebra (MvPolynomial (Fin 2) ℚ) K]
    [IsFractionRing (MvPolynomial (Fin 2) ℚ) K] (μ t : Kˣ)
    (hμ : (μ : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 0))
    (ht : (t : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 1)) :
    (∃! P, Homfly.IsSymmetricColouredHomfly Knot.rightTrefoil P) ∧
      ∀ P, Homfly.IsSymmetricColouredHomfly Knot.rightTrefoil P →
      (∃ A, Homfly.IsQDeformedAPolynomial P A) ∧
      ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
        Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) Knot.rightTrefoil →
        (∃ Aug, IsAugmentationPolynomial n w Aug) ∧
        ∀ Aug, IsAugmentationPolynomial n w Aug →
        ∀ A, Homfly.IsQDeformedAPolynomial P A →
          ∃ (ε₁ ε₂ s : ℤˣ) (b₁ b₂ : ℤ) (m : Matrix (Fin 2) (Fin 2) ℤ),
            (m.det = 1 ∨ m.det = -1) ∧ ∃ c : K, c ≠ 0 ∧ ∃ k : ℤ,
              let left : K[T;T⁻¹] := MvPolynomial.aeval
                ![LaurentPolynomial.C (((ε₁ : ℤ) : K) * ((t ^ b₁ * μ ^ m 0 1 : Kˣ) : K)) *
                    LaurentPolynomial.T (m 0 0),
                  LaurentPolynomial.C (((ε₂ : ℤ) : K) * ((t ^ b₂ * μ ^ m 1 1 : Kˣ) : K)) *
                    LaurentPolynomial.T (m 1 0),
                  1, LaurentPolynomial.C ((t : K) ^ 2)] Aug
              let right : K[T;T⁻¹] := toLaurent ((A.map (mapRingHom
                (LaurentPolynomial.eval₂ (Int.castRingHom K) (t ^ (s : ℤ))))).map
                  (evalRingHom (μ : K)))
              left = LaurentPolynomial.C c * LaurentPolynomial.T k * right := sorry

/-- **The figure-eight knot.** Let `P` be the unreduced coloured invariants of the figure-eight
knot, `Aug` the augmentation polynomial of the slice `U = 1` for any braid word closing to it, `A₀`
the Q-deformed A-polynomial of `P`, and `Aug'`, `A` their non-trivial parts, keeping the factors
that involve both of the first two variables. All exist, and for some `λ`, `μ` that are
signed monomials in `L`, `M` and `α = a^(1/2)`, with non-degenerate exponents in `(L, M)`, and for
`Q = α²`, `Aug'(λ, μ, Q)` is `A(L, M, α)` times a unit of `ℤ[L^±1, M^±1, α^±1]`.

Catalogue: qt-thm-w-aenv-correspondence-for-the-figure-eight-knot
Convention: `a` of `Homfly.AQField` is `a^(1/2)` of the source, so `L`, `M`, `α` are `y`, `x`, `a` of `Homfly.IsQDeformedAPolynomial`; the knot contact homology is that of any braid word with closure the knot.
First proved or stated (we believe): Aganagic, Vafa (2012), Large N Duality, Mirror Symmetry, and a Q-deformed A-polynomial for Knots. -/
theorem aenv_figureEight :
    (∃! P, Homfly.IsSymmetricColouredHomfly Knot.figureEight P) ∧
      ∀ P, Homfly.IsSymmetricColouredHomfly Knot.figureEight P →
      let Both : ℤ[T;T⁻¹][X][X] → Prop := fun p => 0 < p.natDegree ∧ ∃ j, 0 < (p.coeff j).natDegree
      let BothAug : MvPolynomial (Fin 3) ℤ → Prop := fun p => 0 < p.degreeOf 0 ∧ 0 < p.degreeOf 1
      (∃ A₀ A, Homfly.IsQDeformedAPolynomial P A₀ ∧ IsNontrivialPart Both A₀ A) ∧
      ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
        Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) Knot.figureEight →
        (∃ B₀ B, IsSlicedAugmentationPolynomial n w B₀ ∧ IsNontrivialPart BothAug B₀ B) ∧
        ∀ A₀ A B₀ B, Homfly.IsQDeformedAPolynomial P A₀ → IsNontrivialPart Both A₀ A →
          IsSlicedAugmentationPolynomial n w B₀ → IsNontrivialPart BothAug B₀ B →
          ∃ (ε₁ ε₂ : ℤˣ) (m : Matrix (Fin 2) (Fin 2) ℤ) (e₁ e₂ : ℤ), m.det ≠ 0 ∧
            let α : ℤ → ℤ[T;T⁻¹][T;T⁻¹][T;T⁻¹] := fun k =>
              LaurentPolynomial.C (LaurentPolynomial.C (LaurentPolynomial.T k))
            let M : ℤ → ℤ[T;T⁻¹][T;T⁻¹][T;T⁻¹] := fun k =>
              LaurentPolynomial.C (LaurentPolynomial.T k)
            ∃ u : (ℤ[T;T⁻¹][T;T⁻¹][T;T⁻¹])ˣ,
              MvPolynomial.aeval
                ![((ε₁ : ℤ) : ℤ[T;T⁻¹][T;T⁻¹][T;T⁻¹]) *
                    LaurentPolynomial.T (m 0 0) * M (m 0 1) * α e₁,
                  ((ε₂ : ℤ) : ℤ[T;T⁻¹][T;T⁻¹][T;T⁻¹]) *
                    LaurentPolynomial.T (m 1 0) * M (m 1 1) * α e₂,
                  α 2] B =
                u * toLaurent (A.map (toLaurent (R := ℤ[T;T⁻¹]))) := sorry

/-- **The AENV conjecture.** For a knot `K` the unreduced coloured invariants `P` exist and, times
`a ^ (c n) q ^ (d n)` for some integers `c`, `d`, are functions of `a²` and `q²`; then their
sequence has a Q-deformed A-polynomial `A`. For a braid word with closure `K` whose augmentation
variety has a hypersurface as its part of top dimension, the augmentation polynomial `Aug` exists.
Write `B` for `Aug(λ, μ, 1, Q)` and `B'`, `A'` for the parts of `B`, `A` involving the first
variable. There are an integer matrix of determinant `±1`, signs and integers such that `A'` at
`y = s Q^e λ^m₁₁ μ^m₁₂`, `x = t Q^f λ^m₂₁ μ^m₂₂`, `a² = Q^ε` and `B'` have the same zeros in
`(ℂˣ)³`.

Catalogue: qt-thm-w-aenv-conjecture-augmentation-polynomial-equals-t
Convention: `H_n(a², q²) = a^(c n) q^(d n) P n` has integer exponents; the other chirality is the inversion of `a`, which `ε` absorbs; `τ` is a square root of `Q`; the DGA is that of a braid word with closure `K`.
First proved or stated (we believe): Aganagic, Vafa (2012), Large N Duality, Mirror Symmetry, and a Q-deformed A-polynomial for Knots. -/
theorem aenv_conjecture (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    (∃! P, Homfly.IsSymmetricColouredHomfly K P) ∧
      ∀ P, Homfly.IsSymmetricColouredHomfly K P →
      let H : ℤ → ℤ → ℕ → Homfly.AQField := fun c d n =>
        ((Homfly.AQField.a ^ (c * n) * Homfly.AQField.q ^ (d * n) : Homfly.AQFieldˣ) :
          Homfly.AQField) * P n
      let Integral : ℤ → ℤ → Prop := fun c d => ∀ n, H c d n ∈ Subfield.closure
        ({(Homfly.AQField.a : Homfly.AQField) ^ 2, (Homfly.AQField.q : Homfly.AQField) ^ 2} :
          Set Homfly.AQField)
      (∃ c d, Integral c d) ∧
      ∀ c d, Integral c d → (∃ A, Homfly.IsQDeformedAPolynomial (H c d) A) ∧
      ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
        Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K →
        MvPolynomial.vanishingIdeal ℂ (augmentationSet n w) ≠ ⊥ →
        (MvPolynomial.purePart ℂ 3 (augmentationSet n w)).Nonempty →
        (∃ Aug, IsAugmentationPolynomial n w Aug) ∧
        ∀ Aug, IsAugmentationPolynomial n w Aug →
        ∀ A, Homfly.IsQDeformedAPolynomial (H c d) A →
        ∀ A' : ℤ[T;T⁻¹][X][X], IsPartInvolvingVariable A A' →
        ∀ B' : ℤ[X][X][X],
          IsPartInvolvingVariable (MvPolynomial.aeval ![(X : ℤ[X][X][X]), C X, 1, C (C X)] Aug) B' →
          ∃ (m : Matrix (Fin 2) (Fin 2) ℤ) (s₁ s₂ ε : ℤˣ) (e f : ℤ),
            (m.det = 1 ∨ m.det = -1) ∧ ∀ lam μ τ : ℂˣ,
              let atA : ℤ[T;T⁻¹] →+* ℂ :=
                LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (τ ^ (ε : ℤ))
              let y : ℂ := ((s₁ : ℤ) : ℂ) * ((τ ^ (2 * e) * lam ^ m 0 0 * μ ^ m 0 1 : ℂˣ) : ℂ)
              let x : ℂ := ((s₂ : ℤ) : ℂ) * ((τ ^ (2 * f) * lam ^ m 1 0 * μ ^ m 1 1 : ℂˣ) : ℂ)
              (A'.map (mapRingHom atA)).evalEval x y = 0 ↔
                ((B'.map (mapRingHom (eval₂RingHom (Int.castRingHom ℂ) ((τ : ℂ) ^ 2)))).evalEval
                  (μ : ℂ) (lam : ℂ)) = 0 := sorry

end KnotContact
