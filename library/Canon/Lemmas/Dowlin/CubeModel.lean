/-
Models of a cube of circle algebras as a filtered complex of free modules over a polynomial ring.
-/
import Canon.Khovanov.Basic
import Canon.Lemmas.Dowlin.CircleAlgebra
import Canon.Lemmas.Dowlin.PairFactorisation
import Canon.Lemmas.Dowlin.PolyOp
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Models of the cube of circle algebras

A `Dowlin.CubeModel` of a diagram code `D` is a square-zero matrix of polynomials on finitely many
generators, each lying over a state of `D`, that never lowers a state and lowers an integer
grading by one, the variables having degree minus one.  Over every state its homology is cyclic,
the polynomial ring in the arcs modulo the relations of the circles of that state, with generator
of grading half of the number of circles less the height, up to a shift; and an edge whose later
crossings take prescribed values sends generator to a class that is not zero.  Such a model
bounds the homology of its reduction at one variable by reduced Khovanov homology, in every
grading.

## Main declarations

* `Dowlin.CubeModel`, `Dowlin.CubeModel.pieceDegree`.
-/

open MvPolynomial Finset Function

namespace Dowlin

/-- A model of the cube of circle algebras of `D` with variables `ι` and generators `σ`. -/
structure CubeModel (D : Diagram.PD) (ι σ : Type) [Fintype ι] [Fintype σ] where
  /-- The arc, with a factor, on which each variable lives. -/
  arcs : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial D.Edge ℚ
  /-- Every variable goes to a nonzero multiple of an arc. -/
  arcs_X : ∀ i, ∃ (u : ℚ) (e : D.Edge), u ≠ 0 ∧ arcs (X i) = C u * X e
  /-- Every arc carries a variable. -/
  arcs_surjective : Surjective arcs
  /-- The state over which a generator lies. -/
  vertex : σ → D.State
  /-- The grading of a generator. -/
  degree : σ → ℤ
  /-- The differential, rows indexed by the source. -/
  matrix : Matrix σ σ (MvPolynomial ι ℚ)
  /-- The differential squares to zero. -/
  matrix_mul_self : matrix * matrix = 0
  /-- The differential lowers the grading by one. -/
  isShift : IsShift degree degree (-1) matrix
  /-- The differential never lowers a state. -/
  vertex_le : ∀ x y, matrix x y ≠ 0 → ∀ c, vertex x c = true → vertex y c = true
  /-- The generator of the homology over a state. -/
  gen : ∀ s, {x // vertex x = s} → MvPolynomial ι ℚ
  /-- The homology over a state is the algebra of its circles. -/
  cyclic : ∀ s, LinearMap.IsCyclicHomology
    (Matrix.vecMulLinear (matrix.submatrix (Subtype.val : {x // vertex x = s} → σ) Subtype.val))
    ⊥ ((squareIdeal ℚ (D.Circle s)).comap ((rename (D.circleOf s)).comp arcs)) (gen s)
  /-- The shift of the gradings. -/
  shift : ℤ
  /-- The grading of the generators: half of the circles less the height, up to the shift. -/
  gen_degree : ∀ (s : D.State) (x : {x // vertex x = s}) (e : ι →₀ ℕ), coeff e (gen s x) ≠ 0 →
    2 * (degree x.1 - ∑ i, (e i : ℤ)) + (univ.filter fun c => s c = true).card =
      Fintype.card (D.Circle s) + shift
  /-- The prescribed values. -/
  base : D.State
  /-- Edges whose later crossings take the prescribed values are not zero on homology. -/
  edge_ne_zero : ∀ (s : D.State) (c : D.Crossing), s c = false →
    (∀ j, c < j → s j = base j) →
    Matrix.vecMul (gen s) (matrix.submatrix (Subtype.val : {x // vertex x = s} → σ)
        (Subtype.val : {x // vertex x = update s c true} → σ)) ∉
      LinearMap.range (Matrix.vecMulLinear (matrix.submatrix
        (Subtype.val : {x // vertex x = update s c true} → σ) Subtype.val))

namespace CubeModel

variable {D : Diagram.PD} {ι σ : Type} [Fintype ι] [Fintype σ] (M : CubeModel D ι σ)

/-- The grading of the generator `U^m x`. -/
def pieceDegree (p : σ × (ι → ℕ)) : ℤ := M.degree p.1 - ∑ i, (p.2 i : ℤ)

end CubeModel

end Dowlin
