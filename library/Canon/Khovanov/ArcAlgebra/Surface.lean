/-
The maps that Khovanov's two-dimensional TQFT gives to surfaces, in the basis of labellings.
-/
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Khovanov's TQFT on surfaces

Khovanov's Frobenius algebra is `A = ℤ[X]/(X²)` with the trace `ε 1 = 0`, `ε X = 1`.  Its TQFT `F`
sends a closed one-manifold with the circles `C` to `A` to the tensor power `C`, which has as basis
the labellings of the circles by `1` and `X`, `C → Bool` with `true` for `X`.  A surface from the
circles `C` to the circles `C'` is given by its connected components `K`, the component of each
boundary circle and the genus of each component; `F` sends it to the map whose matrix is the
product over the components of the trace of `X` to the number of `X` going in and `1` coming out,
times the handle element `2 X` to the genus.

## Main definitions

* `KhovanovArc.surfaceMap ι ο g`: the map of the surface with components `K`, boundary circles
  attached by `ι` and `ο`, and genus `g`.
* `KhovanovArc.genusOfSaddles ι ο s`: the genus of components of Euler characteristic `-s`.
-/

namespace KhovanovArc

variable {C C' K : Type*} [Fintype C] [Fintype C'] [DecidableEq C] [DecidableEq C'] [Fintype K]
  [DecidableEq K]

/-- The trace `ε ((2 X) ^ g * X ^ t)`: it is `2 ^ g` when `g + t = 1` and zero otherwise. -/
def pieceValue (g t : ℕ) : ℤ :=
  if g + t = 1 then 2 ^ g else 0

/-- The coefficient of the labelling `ℓ'` in the image of the labelling `ℓ` under a surface: the
product over its components of `pieceValue` of the genus and of the number of boundary circles
that carry `X` going in or `1` coming out. -/
def surfaceCoeff (ι : C → K) (ο : C' → K) (g : K → ℕ) (ℓ : C → Bool) (ℓ' : C' → Bool) : ℤ :=
  ∏ k, pieceValue (g k)
    ((Finset.univ.filter fun x => ι x = k ∧ ℓ x = true).card +
      (Finset.univ.filter fun y => ο y = k ∧ ℓ' y = false).card)

/-- The map `F(S)` that the two-dimensional TQFT of Khovanov's algebra `A = ℤ[X]/(X²)` gives to a
compact oriented surface `S` from the circles `C` to the circles `C'`.  The surface is given up to
diffeomorphism by its components `K`, the component `ι x` or `ο y` of each boundary circle and the
genus `g k` of each component.  The vectors `1` and `X` of `A` are the labels `false` and `true`;
`A` tensored over the circles is the space of integer functions on the labellings.

See more: khovanov-functor-valued-tangles p.8
Convention: the trace form is `ε 1 = 0`, `ε X = 1`, so a labelled output circle is paired with the dual label; the matrix acts on rows, the coefficient of `ℓ'` in the image of `ℓ` being `KhovanovArc.surfaceCoeff ι ο g ℓ ℓ'`. -/
def surfaceMap (ι : C → K) (ο : C' → K) (g : K → ℕ) :
    ((C → Bool) → ℤ) →ₗ[ℤ] ((C' → Bool) → ℤ) :=
  Matrix.vecMulLinear (Matrix.of (surfaceCoeff ι ο g))

/-- The genus of each component of an orientable surface from the circles `C` to the circles `C'`
in which the component `k` has Euler characteristic `-s k`: the Euler characteristic is two minus
twice the genus minus the number of boundary circles. -/
def genusOfSaddles (ι : C → K) (ο : C' → K) (s : K → ℕ) (k : K) : ℕ :=
  (2 + s k - ((Finset.univ.filter fun x => ι x = k).card +
    (Finset.univ.filter fun y => ο y = k).card)) / 2

end KhovanovArc
