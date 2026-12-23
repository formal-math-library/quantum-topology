/-
The vector representation of the quantum group of a classical series.
-/
import Canon.Hopf.FRT.Classical.Datum
import Canon.QuantumGroup.Basic
import Mathlib.Data.Matrix.Basis

/-!
# The vector representation

The vector representation of the quantised enveloping algebra of a classical series, given by the
matrices of the generators in a weight basis whose last vector has the highest weight. With this
order and the coproduct `Δ E = E ⊗ K + 1 ⊗ E`, `Δ F = F ⊗ 1 + K⁻¹ ⊗ F` it goes with the standard
R-matrix that has its terms below the diagonal.
-/

noncomputable section

open QuantumGroup

universe u

namespace ClassicalSeries

variable {k : Type u} [Field k]

/-- The matrix unit at a row and a column given by numbers. -/
def unitAt (N a b : ℕ) : Matrix (Fin N) (Fin N) k :=
  Matrix.of fun x y => if (x : ℕ) = a ∧ (y : ℕ) = b then 1 else 0

/-- The matrix of `E i`, for `i` counted from zero and `N` the dimension. -/
def vectorE (S : ClassicalSeries) (n : ℕ) (t : kˣ) (i : Fin (S.rank n)) :
    Matrix (Fin (S.dim n)) (Fin (S.dim n)) k :=
  let N := S.dim n
  if (i : ℕ) + 1 < n then
    if S = A then unitAt N (N - 1 - i) (N - 2 - i)
    else unitAt N (i + 1) i - unitAt N (N - 1 - i) (N - 2 - i)
  else match S with
    | A => 0
    | B => unitAt (B.dim n) n (n - 1) - (t : k) • unitAt (B.dim n) (n + 1) n
    | C => unitAt (C.dim n) n (n - 1)
    | D => unitAt (D.dim n) n (n - 2) - unitAt (D.dim n) (n + 1) (n - 1)

/-- The matrix of `F i`: the transpose of that of `E i`, except at the short root of type `B`,
where it is `(t + t⁻¹) (E_{n-1,n} - t⁻¹ E_{n,n+1})`. -/
def vectorF (S : ClassicalSeries) (n : ℕ) (t : kˣ) (i : Fin (S.rank n)) :
    Matrix (Fin (S.dim n)) (Fin (S.dim n)) k :=
  if S = B ∧ (i : ℕ) + 1 = n then
    ((t : k) + ↑t⁻¹) • (unitAt (S.dim n) (n - 1) n - (↑t⁻¹ : k) • unitAt (S.dim n) n (n + 1))
  else (S.vectorE n t i).transpose

/-- `π` is the vector representation of the quantised enveloping algebra of the series: `K i`
acts on each basis vector by `t` to the pairing of the simple root with its weight, and `E i`,
`F i` act by `vectorE` and `vectorF`. The generators generate, so at most one `π` qualifies.

Original citation: Klimyk, Schmüdgen, Quantum Groups and Their Representations.
See more: standard notion (Noumi, Macdonald's symmetric polynomials as zonal spherical functions on some
quantum homogeneous spaces, arXiv:math/9503224, 2.1: the vector representations)
Convention: in a weight basis with the highest weight vector last, the normalisation that goes with the R-matrix of rMatrix and the coproduct of Uq.hopfAlgebra; t is the short-root parameter in type B. -/
def IsVectorRepresentation (S : ClassicalSeries) (n : ℕ) (t : kˣ)
    (π : Uq k t (RootDatum.rootLattice (S.cartanDatum n)) →ₐ[k]
      Matrix (Fin (S.dim n)) (Fin (S.dim n)) k) : Prop :=
  ∀ i : Fin (S.rank n),
    π (Uq.K k t (RootDatum.rootLattice (S.cartanDatum n))
        ((RootDatum.rootLattice (S.cartanDatum n)).root i)) =
      Matrix.diagonal (fun a => ((t ^ S.rootWeightPairing n i a : kˣ) : k)) ∧
    π (Uq.E k t (RootDatum.rootLattice (S.cartanDatum n)) i) = S.vectorE n t i ∧
    π (Uq.F k t (RootDatum.rootLattice (S.cartanDatum n)) i) = S.vectorF n t i

end ClassicalSeries
