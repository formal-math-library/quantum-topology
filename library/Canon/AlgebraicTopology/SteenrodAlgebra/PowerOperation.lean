import Mathlib.Algebra.GradedMonoid
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.RingTheory.Binomial
import Canon.AlgebraicTopology.CohomologyOperation.Basic
import Canon.AlgebraicTopology.SteenrodAlgebra.Basic

universe u

open CategoryTheory Opposite

/-- The generalized binomial coefficient `binom(r, m)` for `r` in a binomial ring and `m ∈ ℤ`:
`r(r - 1)⋯(r - m + 1)/m!` (`Ring.choose r m`) for `m ≥ 1`, `1` for `m = 0` and `0` for `m < 0`.
At `R = ℤ` it is `binom(n, m)` for integers `n`, `m`, possibly negative.
See more: Schwede, Symmetric spectra, §10.8, unnumbered (p. 318 prose).
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity,
p. 12, prose.
Catalogue: ht-not-generalized-binomial-coefficient. -/
def Ring.chooseInt {R : Type*} [AddCommGroupWithOne R] [Pow R ℕ] [BinomialRing R] (r : R) :
    ℤ → R
  | .ofNat m => Ring.choose r m
  | .negSucc _ => 0

namespace PointedSSet

namespace StableCohomologyOperation

/-- The identity operation `1 ∈ StOp(A, A, 0)`: `τₙ` is the identity of `H̃ⁿ(−; A)`, read in
degree `0 + n`.
See more: Schwede, Symmetric spectra, §10, unnumbered, prose (p. 317).
See more: Barthel–Beaudry, Chromatic structures in stable homotopy theory, §2.2, unnumbered, prose.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 10.23.
See more: Cohen, Bundles, Manifolds, and Homotopy (draft), Definition 10.30 and the paragraph after
(Chapter 10, §9.1); May, A Concise Course in Algebraic Topology; Rognes, Spectral Sequences,
Definition 7.6.1.
Catalogue: ht-def-steenrod-algebra. -/
noncomputable def id (A : Type u) [AddCommGroup A] : StableCohomologyOperation A A 0 where
  τ n := eqToHom (congrArg (reducedCohomology A) (Nat.zero_add n).symm)
  comm n X x := by
    have key : ∀ k (h : n = k), cohomologySuspension A k X
        ((eqToHom (congrArg (reducedCohomology A) h)).app (op X) x) =
        (eqToHom (congrArg (reducedCohomology A) (congrArg (· + 1) h))).app (op X.smashCircle)
          (cohomologySuspension A n X x) := by
      rintro k rfl; rfl
    exact (key _ (Nat.zero_add n).symm).symm

/-- The composite `s ∘ t ∈ StOp(A, C, j + i)` of `t ∈ StOp(A, B, i)` and `s ∈ StOp(B, C, j)`:
`(s ∘ t)ₙ = s_{i+n} ∘ tₙ`, read in degree `(j + i) + n`.
See more: Schwede, Symmetric spectra, §10, unnumbered, prose (p. 317).
See more: Barthel–Beaudry, Chromatic structures in stable homotopy theory, §2.2, unnumbered, prose.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 10.23.
See more: Cohen, Bundles, Manifolds, and Homotopy (draft), Definition 10.30 and the paragraph after
(Chapter 10, §9.1); May, A Concise Course in Algebraic Topology; Rognes, Spectral Sequences,
Definition 7.6.1.
Catalogue: ht-def-steenrod-algebra. -/
noncomputable def comp {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {i j : ℕ} (s : StableCohomologyOperation B C j) (t : StableCohomologyOperation A B i) :
    StableCohomologyOperation A C (j + i) where
  τ n := t.τ n ≫ s.τ (i + n) ≫ eqToHom (congrArg (reducedCohomology C) (Nat.add_assoc j i n).symm)
  comm n X x := by
    have key : ∀ k (h : j + (i + n) = k) (y : (reducedCohomology C (j + (i + n))).obj (op X)),
        cohomologySuspension C k X ((eqToHom (congrArg (reducedCohomology C) h)).app (op X) y) =
        (eqToHom (congrArg (reducedCohomology C) (congrArg (· + 1) h))).app (op X.smashCircle)
          (cohomologySuspension C (j + (i + n)) X y) := by
      rintro k rfl y; rfl
    have h1 := t.comm n X x
    have h2 := s.comm (i + n) X ((t.τ n).app (op X) x)
    show (eqToHom (congrArg (reducedCohomology C) (Nat.add_assoc j i (n + 1)).symm)).app
        (op X.smashCircle) ((s.τ (i + n + 1)).app (op X.smashCircle)
          ((t.τ (n + 1)).app (op X.smashCircle) (cohomologySuspension A n X x))) =
      cohomologySuspension C (j + i + n) X
        ((eqToHom (congrArg (reducedCohomology C) (Nat.add_assoc j i n).symm)).app (op X)
          ((s.τ (i + n)).app (op X) ((t.τ n).app (op X) x)))
    rw [h1, h2]
    exact (key _ (Nat.add_assoc j i n).symm _).symm

end StableCohomologyOperation

end PointedSSet

/-- The mod `p` Steenrod algebra of stable operations, `p` prime: `(A_p)_n = StOp(𝔽_p, 𝔽_p, n)`,
the stable mod `p` cohomology operations of degree `n`. The product is composition (`gMul`) and
the unit is the identity (`gOne`).
See more: Schwede, Symmetric spectra, §10, unnumbered, prose (p. 317).
See more: Barthel–Beaudry, Chromatic structures in stable homotopy theory, §2.2, unnumbered, prose.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 10.23.
See more: Cohen, Bundles, Manifolds, and Homotopy (draft), Definition 10.30 and the paragraph after
(Chapter 10, §9.1); May, A Concise Course in Algebraic Topology; Rognes, Spectral Sequences,
Definition 7.6.1.
Catalogue: ht-def-steenrod-algebra. -/
abbrev StableSteenrodAlgebra (p : ℕ) [Fact p.Prime] (n : ℕ) : Type 1 :=
  PointedSSet.StableCohomologyOperation.{0} (ZMod p) (ZMod p) n

namespace StableSteenrodAlgebra

variable (p : ℕ) [Fact p.Prime]

/-- The product of `A_p` is composition, `θ · φ = θ ∘ φ` (apply `φ` first), mapping
`(A_p)_i × (A_p)_j → (A_p)_{i+j}`.
See more: Schwede, Symmetric spectra, §10, unnumbered, prose (p. 317).
See more: Barthel–Beaudry, Chromatic structures in stable homotopy theory, §2.2, unnumbered, prose.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 10.23.
See more: Cohen, Bundles, Manifolds, and Homotopy (draft), Definition 10.30 and the paragraph after
(Chapter 10, §9.1); May, A Concise Course in Algebraic Topology; Rognes, Spectral Sequences,
Definition 7.6.1.
Catalogue: ht-def-steenrod-algebra. -/
noncomputable instance gMul : GradedMonoid.GMul (StableSteenrodAlgebra p) where
  mul θ φ := θ.comp φ

/-- The unit of `A_p`: the identity operation `1 ∈ (A_p)_0` (`Sq⁰` at `p = 2`, `P⁰` at odd `p`).
See more: Schwede, Symmetric spectra, §10, unnumbered, prose (p. 317).
See more: Barthel–…, Chromatic structures in stable homotopy theory, §2.2, unnumbered, prose.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 10.23.
See more: Cohen, Bundles, Manifolds, and Homotopy (draft), Definition 10.30 and the paragraph after
(Chapter 10, §9.1); May, A Concise Course in Algebraic Topology; Rognes, Spectral Sequences,
Definition 7.6.1.
Catalogue: ht-def-steenrod-algebra. -/
noncomputable instance gOne : GradedMonoid.GOne (StableSteenrodAlgebra p) where
  one := PointedSSet.StableCohomologyOperation.id (ZMod p)

end StableSteenrodAlgebra
