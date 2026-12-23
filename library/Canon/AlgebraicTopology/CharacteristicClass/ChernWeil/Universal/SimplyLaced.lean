import Canon.AlgebraicTopology.CharacteristicClass.ChernWeil.Universal
import Mathlib.LinearAlgebra.Matrix.Cartan

noncomputable section

namespace CartanMatrix

/-- `A` is, up to reindexing, one of Mathlib's simply-laced Cartan matrices of finite type:
`CartanMatrix.A n` (`n ≥ 1`), `CartanMatrix.D n` (`n ≥ 4`), `E₆`, `E₇` or `E₈`. These are the
Cartan matrices of the connected, simply connected, simple compact groups whose roots all have
one length.

See more: Dijkgraaf, A geometrical approach to two-dimensional conformal field theory, §8.3.4,
Eq. (8.49) (auxiliary; the printed notion is `torusClassOfGeneratorADE`).
Catalogue: qt-con-image-of-the-generator-of-h-4-bg-in-h-4-bt-via-the-maximal-t. -/
def IsSimplyLacedFiniteType {ι : Type*} (A : Matrix ι ι ℤ) : Prop :=
  (∃ (n : ℕ) (e : ι ≃ Fin (n + 1)), A = (CartanMatrix.A (n + 1)).submatrix e e) ∨
  (∃ (n : ℕ) (e : ι ≃ Fin (n + 4)), A = (CartanMatrix.D (n + 4)).submatrix e e) ∨
  (∃ e : ι ≃ Fin 6, A = E₆.submatrix e e) ∨
  (∃ e : ι ≃ Fin 7, A = E₇.submatrix e e) ∨
  (∃ e : ι ≃ Fin 8, A = E₈.submatrix e e)

/-- The image `Σᵢⱼ ½ Aᵢⱼ xᵢ ∪ xⱼ ∈ H⁴(BT; ℚ)` of the generator of `H⁴(BG̃; ℤ)` under the maximal
torus `T ≅ U(1)^r` of a connected, simply connected, simple compact group `G̃`, for `A` the
Cartan matrix of `G̃`; `H^*(BT; ℚ) = ℚ[x₁, …, x_r]`, in degree 2, where `xᵢ` is the image of
the fundamental weight `μᵢ` under transgression `H¹(T) ≅ H²(BT)`. The hypothesis on `A` ties it
to such a group: up to reindexing `A` is `A n` (`n ≥ 1`), `D n` (`n ≥ 4`), `E₆`, `E₇` or `E₈`.

Ours: the restriction to simply-laced `G̃`. The source states (8.49) for every simple `G̃`; for a
non-simply-laced Cartan matrix the unweighted sum, read literally, is not integral (`B₂`) or is degenerate (`G₂`),
and `torusClassOfGenerator` weights its terms by the lengths of the coroots.
Not claimed: that the value is the restriction of the generator; the library has no `H^*(BG̃)`.

See more: Dijkgraaf, A geometrical approach to two-dimensional conformal field theory, §8.3.4,
Eq. (8.49).
Catalogue: qt-con-image-of-the-generator-of-h-4-bg-in-h-4-bt-via-the-maximal-t. -/
def torusClassOfGeneratorADE {ι : Type*} [Fintype ι] (A : Matrix ι ι ℤ)
    (_hA : IsSimplyLacedFiniteType A) : MvPolynomial ι ℚ :=
  torusClassOfGenerator A

end CartanMatrix
