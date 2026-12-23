/-
Ng's framed knot differential graded algebra of a braid, in the form of his first paper on it.
-/
import Canon.KnotContact.DGA

/-!
# The framed knot differential graded algebra

Ng's framed knot DGA of a braid on `n` strands is free on the cords `a i j` with `i ≠ j` in degree
`0`, on `b i j` and `c i j` in degree `1` and on `d i j` and `e i` in degree `2`. Its differential
is given by the matrices `Φ^L` and `Φ^R` of the braid and by two invertible coefficients `λ` and
`μ`. A later form of the algebra, with variables `U` and `V`, more generators and other signs, is
`KnotContact.differential`.

## Main definitions

* `FurtherTheorems.FramedKnotDGA.FramedGenerator ι`: the generators, with their degrees
  `FurtherTheorems.FramedKnotDGA.FramedGenerator.degree`.
* `FurtherTheorems.FramedKnotDGA.ngLeftMatrix R n w`, `FurtherTheorems.FramedKnotDGA.ngRightMatrix R n w`:
  the matrices `Φ^L` and `Φ^R` of the braid word `w`.
* `FurtherTheorems.FramedKnotDGA.framedDifferential n lam μ w`: the differential of the framed knot DGA
  of the braid word `w`.
-/

noncomputable section

namespace FurtherTheorems.FramedKnotDGA

open KnotContact

/-- The generators of the framed knot DGA of a braid with the strands `ι`: `a i j` for `i ≠ j`, and
`b i j`, `c i j`, `d i j` and `e i` for all `i` and `j`.

See more: ng-framed-knot-contact p.8 -/
inductive FramedGenerator (ι : Type*) where
  /-- A cord `a i j`. -/
  | a (p : {p : ι × ι // p.1 ≠ p.2})
  /-- A generator `b i j`. -/
  | b (i j : ι)
  /-- A generator `c i j`. -/
  | c (i j : ι)
  /-- A generator `d i j`. -/
  | d (i j : ι)
  /-- A generator `e i`. -/
  | e (i : ι)

/-- The degree of a generator of the framed knot DGA: `0` for `a`, `1` for `b` and `c`, `2` for `d`
and `e`.

See more: ng-framed-knot-contact p.8 -/
def FramedGenerator.degree {ι : Type*} : FramedGenerator ι → ℕ
  | .a _ => 0
  | .b _ _ => 1
  | .c _ _ => 1
  | .d _ _ => 2
  | .e _ => 2

variable {R : Type*} [CommRing R]

section Matrices

variable (R) {n : ℕ}

/-- The image of the cord from `i` to `j` under the generator that crosses the neighbours `k` and
`l = k + 1`.  With `k` and `l` exchanged it is that under the inverse. -/
def ngCrossingImage (k l i j : Fin n) : CordAlgebra R (Fin n) :=
  if i = k ∧ j = l then cord R l k
  else if i = l ∧ j = k then cord R k l
  else if j = l then cord R i k
  else if i = l then cord R k j
  else if j = k then -cord R i l - cord R i k * cord R k l
  else if i = k then -cord R l j - cord R l k * cord R k j
  else cord R i j

variable (n)

/-- The action of a letter of a braid word on the cords. -/
def ngLetterAction :
    Fin (n - 1) × Bool → (CordAlgebra R (Fin n) →ₐ[R] CordAlgebra R (Fin n))
  | (k, true) =>
    FreeAlgebra.lift R fun p => ngCrossingImage R (letterFst k) (letterSnd k) p.1.1 p.1.2
  | (k, false) =>
    FreeAlgebra.lift R fun p => ngCrossingImage R (letterSnd k) (letterFst k) p.1.1 p.1.2

/-- The coefficients of the action of a letter on the cords that end at an extra strand. -/
def ngLetterLeft : Fin (n - 1) × Bool → Matrix (Fin n) (Fin n) (CordAlgebra R (Fin n))
  | (k, true) =>
    blockMatrix (letterFst k) (letterSnd k) (-cord R (letterSnd k) (letterFst k)) (-1) 1 0
  | (k, false) =>
    blockMatrix (letterFst k) (letterSnd k) 0 1 (-1) (-cord R (letterFst k) (letterSnd k))

/-- The coefficients of the action of a letter on the cords that start at an extra strand. -/
def ngLetterRight : Fin (n - 1) × Bool → Matrix (Fin n) (Fin n) (CordAlgebra R (Fin n))
  | (k, true) =>
    blockMatrix (letterFst k) (letterSnd k) (-cord R (letterFst k) (letterSnd k)) 1 (-1) 0
  | (k, false) =>
    blockMatrix (letterFst k) (letterSnd k) 0 (-1) 1 (-cord R (letterSnd k) (letterFst k))

/-- The matrix `Φ^L` of a braid word, in the signs of Ng's framed knot DGA: the square matrix of
elements of the cord algebra with `φ (a i *) = ∑ j, Φ^L i j * a j *` for an extra strand `*` that
the braid leaves alone. Here `φ` is the representation of the braid group on the cords in which,
with `l = k + 1`, the generator `σ_k` exchanges `a k l` and `a l k` and, for every other strand `i`,
sends `a k i` to `-a l i - a l k * a k i`, `a i k` to `-a i l - a i k * a k l`, `a l i` to `a k i`
and `a i l` to `a i k`. By `FurtherTheorems.FramedKnotDGA.ngLeftMatrix_eq_iff` no other matrix has this
property.

See more: ng-framed-knot-contact p.7
Convention: over any commutative ring; strands and generators are numbered from 0; a braid is given by a word, `(k, true)` being `σ_k` and `(k, false)` its inverse; computed by the chain rule along the word, the first letter acting last. -/
def ngLeftMatrix : List (Fin (n - 1) × Bool) → Matrix (Fin n) (Fin n) (CordAlgebra R (Fin n))
  | [] => 1
  | g :: w => (ngLeftMatrix w).map (ngLetterAction R n g) * ngLetterLeft R n g

/-- The matrix `Φ^R` of a braid word, in the signs of Ng's framed knot DGA: the square matrix of
elements of the cord algebra with `φ (a * j) = ∑ i, a * i * Φ^R i j` for an extra strand `*` that
the braid leaves alone, `φ` being the representation described at `ngLeftMatrix`. By
`FurtherTheorems.FramedKnotDGA.ngRightMatrix_eq_iff` no other matrix has this property.

See more: ng-framed-knot-contact p.7
Convention: over any commutative ring; strands and generators are numbered from 0; a braid is given by a word, `(k, true)` being `σ_k` and `(k, false)` its inverse; computed by the chain rule along the word, the first letter acting last. -/
def ngRightMatrix : List (Fin (n - 1) × Bool) → Matrix (Fin n) (Fin n) (CordAlgebra R (Fin n))
  | [] => 1
  | g :: w => ngLetterRight R n g * (ngRightMatrix w).map (ngLetterAction R n g)

end Matrices

/-- The inclusion of the cords as the generators `a`. -/
def ofFramedCord {ι : Type*} : CordAlgebra R ι →ₐ[R] FreeAlgebra R (FramedGenerator ι) :=
  FreeAlgebra.lift R fun p => FreeAlgebra.ι R (.a p)

/-- The values of the differential on the generators. -/
def framedDifferentialGen (n : ℕ) (lam μ : Rˣ) (w : List (Fin (n - 1) × Bool)) :
    FramedGenerator (Fin n) → FreeAlgebra R (FramedGenerator (Fin n)) :=
  let S := FreeAlgebra R (FramedGenerator (Fin n))
  let A : Matrix (Fin n) (Fin n) S :=
    triangleMatrix (μ : R) 1 (-1 - μ) fun p => FreeAlgebra.ι R (.a p)
  let B : Matrix (Fin n) (Fin n) S := fun i j => FreeAlgebra.ι R (.b i j)
  let C : Matrix (Fin n) (Fin n) S := fun i j => FreeAlgebra.ι R (.c i j)
  let Λ : Matrix (Fin n) (Fin n) S :=
    Matrix.diagonal fun i => algebraMap R S (if (i : ℕ) = 0 then lam else 1 : Rˣ)
  let Λ' : Matrix (Fin n) (Fin n) S :=
    Matrix.diagonal fun i => algebraMap R S (if (i : ℕ) = 0 then lam⁻¹ else 1 : Rˣ)
  let L : Matrix (Fin n) (Fin n) S := Λ * (ngLeftMatrix R n w).map ofFramedCord
  let L' : Matrix (Fin n) (Fin n) S := (ngRightMatrix R n w).map ofFramedCord * Λ'
  fun
  | .a _ => 0
  | .b i j => ((1 - L) * A : Matrix (Fin n) (Fin n) S) i j
  | .c i j => (A * (1 - L') : Matrix (Fin n) (Fin n) S) i j
  | .d i j => (B * (1 - L') - (1 - L) * C : Matrix (Fin n) (Fin n) S) i j
  | .e i => (B + L * C : Matrix (Fin n) (Fin n) S) i i

/-- The differential of Ng's framed knot DGA of the braid word `w` on `n` strands, with the units
`λ` and `μ` of the coefficients: the signed derivation of the free algebra on the generators with,
in matrices, `∂A = 0`, `∂B = (1 - Λ Φ^L) A`, `∂C = A (1 - Φ^R Λ⁻¹)`,
`∂D = B (1 - Φ^R Λ⁻¹) - (1 - Λ Φ^L) C` and `∂(e i) = (B + Λ Φ^L C) i i`. Here `A` has the entries
`μ a i j` above and `a i j` below the diagonal and `-1 - μ` on it, and `Λ` is the diagonal matrix
`λ, 1, …, 1`.

See more: ng-framed-knot-contact p.8
Convention: over any commutative ring with units `λ` and `μ`, the source's being `ℤ[λ^±1, μ^±1]`; strands and generators are numbered from 0; a braid is given by a word, `(k, true)` being `σ_k` and `(k, false)` its inverse. -/
def framedDifferential (n : ℕ) (lam μ : Rˣ) (w : List (Fin (n - 1) × Bool)) :
    FreeAlgebra R (FramedGenerator (Fin n)) →ₗ[R] FreeAlgebra R (FramedGenerator (Fin n)) :=
  NgDGA.signedDer FramedGenerator.degree (framedDifferentialGen n lam μ w)

end FurtherTheorems.FramedKnotDGA
