/-
The signature of an oriented link.
-/
import Canon.Knot.SeifertMatrix
import Canon.LinearAlgebra.Matrix.Inertia

/-!
# The signature of a link

The signature of an oriented link is read off a Seifert matrix `A` of the link: it is the
signature of the symmetrised matrix `A + Aᵀ`, the number of its positive eigenvalues minus the
number of its negative eigenvalues.

## Main definitions

* `Knot.IsSignature L s`: the integer `s` is the signature of the link `L`, the number that
  every Seifert matrix of `L` gives.

The auxiliary `Knot.IsSignature.seifertMatrixSignature A` is the signature of `A + Aᵀ` for a
square integer matrix `A`.
-/

open scoped Manifold

namespace Knot

/-- The signature of a square integer matrix `A`, read as a Seifert matrix: the signature of the
real symmetric matrix `A + Aᵀ`. -/
noncomputable def IsSignature.seifertMatrixSignature {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) : ℤ :=
  ((A + A.transpose).map (Int.cast : ℤ → ℝ)).signature

/-- The integer `s` is the **signature** of the oriented link `L` in `ℝ³`: the link has a
Seifert matrix, and for every Seifert matrix `A` of `L` the symmetric matrix `A + Aᵀ` has `s`
more positive than negative eigenvalues, multiplicities counted.  A Seifert matrix is the matrix,
in a basis of the first homology, of the linking form of a connected Seifert surface with its
positive push-off, and its size may be `0`, when the value is `0`.  With this sign the Hopf link
with linking number `+1` has signature `-1`, and positive links such as the right-handed trefoil
have negative signatures.

See more: manolescu-ozsvath-khovanov-knot-floer p.5
Convention: only the case `ω = -1` of the signature, the plain signature of `A + Aᵀ`, never averaged over nearby `ω`, also where it is singular (determinant `0`); positive links have negative signature (right-handed trefoil `-2`); the link lies in `ℝ³`, the 3-sphere minus a point; no Seifert surface is chosen. -/
def IsSignature {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (s : ℤ) : Prop :=
  (∃ (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ), IsSeifertMatrix L A) ∧
    ∀ (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ), IsSeifertMatrix L A →
      IsSignature.seifertMatrixSignature A = s

end Knot
