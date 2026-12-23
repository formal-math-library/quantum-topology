/-
Quantum seeds in the quantum torus of a matrix, and the quantum seed of a square.
-/
import Canon.Cluster.QuantumSeed
import Canon.Surface.IdealTriangulation.ExchangeMatrix
import Canon.Lemmas.Cluster.TorusModel
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.Lemmas.Surface.IdealVertex
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The quantum seed of a compatible pair, and the seed of a square

A compatible pair of an exchange matrix and a compatibility matrix is the pair of matrices of a
quantum seed in the skew field of fractions of the quantum torus of the compatibility matrix.
The example worked out here is the square cut by a diagonal into two triangles: its orientation
matrix, its exchange matrix, their compatibility, and the quantum seed that they form.

## Main definitions and results

* `Surface.orientationMatrix_eq_of_rank`: a rule to compute the orientation matrix of a
  labelling of the sides of triangles from a ranking of the corners at each vertex.
* `Cluster.TorusModel.seed`: the quantum seed of a compatible pair in the skew field of fractions
  of the quantum torus of its compatibility matrix.
* `Cluster.SquareSeed.square`: the square cut by the diagonal `0`, as an ideal triangulation.
* `Cluster.SquareSeed.orientationMatrix_side`, `Cluster.SquareSeed.exchangeMatrix_square`: its
  orientation matrix and its exchange matrix.
* `Cluster.SquareSeed.seed`: the quantum seed of the square.
* `Cluster.SquareSeed.flipSquare`, `Cluster.SquareSeed.orientationMatrix_flipSide`,
  `Cluster.SquareSeed.exchangeMatrix_flipSquare`: the square cut by its other diagonal and its
  two matrices.
-/

namespace Surface

/-- A rule to compute the orientation matrix.  Suppose every corner has a label `v`, its vertex,
and a rank `rk`, its place in the chain of the corners at that vertex, counted counterclockwise
from the boundary: the next corner counterclockwise has the same label and the next rank, every
corner of nonzero rank is the next one of some corner, and a corner is determined by its label
and its rank.  Then the entry at `i`, `j` is the sum, over the pairs of corners `c`, `c'` at one
vertex with `c` not after `c'`, of the signed count of `i`, `j` as the side that starts at `c`
and the side that ends at `c'`. -/
theorem orientationMatrix_eq_of_rank {F E : Type*} [Fintype F] [DecidableEq E] {β : Type*}
    [DecidableEq β] (side : F → Fin 3 → E) (v : F × Fin 3 → β) (rk : F × Fin 3 → ℕ)
    (h1 : ∀ a b, CornerGlued side b a → v a = v b ∧ rk b = rk a + 1)
    (h2 : ∀ b, rk b ≠ 0 → ∃ a, CornerGlued side b a)
    (h3 : ∀ a b, v a = v b → rk a = rk b → a = b) :
    orientationMatrix side = Matrix.of fun i j => ∑ c : F × Fin 3, ∑ c' : F × Fin 3,
      if v c = v c' ∧ rk c ≤ rk c' then
        ((if side c.1 c.2 = i ∧ side c'.1 (c'.2 + 2) = j then 1 else 0) -
          (if side c.1 c.2 = j ∧ side c'.1 (c'.2 + 2) = i then 1 else 0))
      else 0 := by
  classical
  ext i j
  simp only [orientationMatrix, Matrix.of_apply]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
  have key := reflTransGen_iff_of_rank (r := fun p q => CornerGlued side q p) v rk h1 h2 h3 c c'
  by_cases h : v c = v c' ∧ rk c ≤ rk c'
  · rw [if_pos (key.2 h), if_pos h]
    congr
  · rw [if_neg (fun h' => h (key.1 h')), if_neg h]

end Surface

namespace Cluster

open Matrix

namespace TorusModel

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}
  {k : Type*} [CommRing k] [IsDomain k]

/-- The quantum seed of a compatible pair `(B, Λ)` over a commutative domain `k` with a unit
`v`: its skew field is the skew field of fractions of the quantum torus of `Λ`, and its toric
frame sends a lattice vector to the monomial of that vector. -/
noncomputable def seed (v : kˣ) (B : Matrix ι ex ℤ) (Λ : Matrix ι ι ℤ)
    (hB : ∀ i j : ex, B i j = -B j i) (hΛ : ∀ i j, Λ i j = -Λ j i)
    (hc : ∃ D : ι → ℤ, (∀ i, 0 < D i) ∧
      Λ * B = Matrix.diagonal D * Matrix.of fun (i : ι) (j : ex) => if i = j then (1 : ℤ) else 0) :
    QuantumSeed v (Skein.QuantumTorus.FractionField k v (form Λ)) ex where
  B := B
  Λ := Λ
  M := monomial v Λ
  principal_skew := hB
  Λ_skew := hΛ
  compatible := hc
  M_mul := monomial_mul v Λ
  M_linearIndependent := linearIndependent_monomial v Λ
  M_fractions := exists_fraction v Λ

end TorusModel

namespace SquareSeed

open Surface Surface.IdealTriangulation

/-- The labelling of the square cut by the diagonal `0`, with sides `1, 2` on one triangle and
`3, 4` on the other, each triangle read counterclockwise. -/
def side : Fin 2 → Fin 3 → Fin 5 := ![![1, 2, 0], ![0, 3, 4]]

/-- The square obtained by gluing two ideal triangles along one side of each. -/
def square : IdealTriangulation (IdealRealization side) (Fin 2) (Fin 5) :=
  ofSide side (by decide) (by unfold SideLeTwo; decide)

/-- The boundary edges of the square are its four sides. -/
theorem square_isBoundaryEdge_iff (e : Fin 5) : square.IsBoundaryEdge e ↔ e ≠ 0 := by
  have key : ∀ e : Fin 5, (∃! p : Fin 2 × Fin 3, side p.1 p.2 = e) ↔ e ≠ 0 := by
    unfold ExistsUnique
    decide
  exact key e

/-- The diagonal is the only edge of the square that is not a boundary edge. -/
theorem square_column_eq (j : {e : Fin 5 // ¬ square.IsBoundaryEdge e}) : (j : Fin 5) = 0 := by
  by_contra h
  exact j.2 ((square_isBoundaryEdge_iff _).2 h)

/-- The column of the diagonal in the exchange matrix of the square: the four sides of the
square are its neighbours, with alternating signs around the square. -/
def column : Fin 5 → ℤ := ![0, -1, 1, -1, 1]

/-- The exchange matrix of the square has the single column `column`. -/
theorem exchangeMatrix_square (i : Fin 5) (j : {e : Fin 5 // ¬ square.IsBoundaryEdge e}) :
    square.exchangeMatrix i j = column i := by
  have key : ∀ i, square.skewAdjacency i 0 = column i := by decide
  rw [← key]
  change square.skewAdjacency i j = square.skewAdjacency i 0
  rw [square_column_eq j]

/-- The orientation matrix of the square. -/
def Λ : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, -1, 1, -1, 1; 1, 0, -1, 0, 1; -1, 1, 0, -1, 0; 1, 0, 1, 0, -1; -1, -1, 0, 1, 0]

/-- The orientation matrix of the square.  At one end of the diagonal `0` the ends are, in
counterclockwise order, those of the sides `1`, `0`, `4`; at the other end, those of `3`, `0`,
`2`; at the two other corners of the square, those of `2`, `1` and of `4`, `3`. -/
theorem orientationMatrix_side : orientationMatrix side = Λ := by
  rw [orientationMatrix_eq_of_rank side
    (fun c => (![![0, 1, 2], ![0, 2, 3]] : Fin 2 → Fin 3 → Fin 4) c.1 c.2)
    (fun c => (![![0, 0, 1], ![1, 0, 0]] : Fin 2 → Fin 3 → ℕ) c.1 c.2)
    (by unfold CornerGlued; decide) (by unfold CornerGlued; decide) (by decide)]
  decide

/-- The orientation matrix of the square is skew-symmetric. -/
theorem Λ_skew (i j : Fin 5) : Λ i j = -Λ j i := by
  have h : ∀ i j : Fin 5, Λ i j + Λ j i = 0 := by decide
  have := h i j
  omega

/-- The exchange matrix of the square as a matrix with its column indexed by the finite set of
the diagonal. -/
def B : Matrix (Fin 5) (({0} : Finset (Fin 5))) ℤ := Matrix.of fun i _ => column i

variable {k : Type*} [CommRing k] [IsDomain k]

/-- The quantum seed of the square over a commutative domain `k` with a unit `v`, in the skew
field of fractions of the quantum torus of the orientation matrix: the diagonal is exchangeable,
the four sides are frozen, and the product of the orientation matrix with the exchange matrix is
four times the inclusion of the diagonal. -/
noncomputable def seed (v : kˣ) :
    QuantumSeed v (Skein.QuantumTorus.FractionField k v (TorusModel.form Λ))
      ({0} : Finset (Fin 5)) :=
  TorusModel.seed v B Λ (by decide) Λ_skew ⟨fun _ => 4, by decide, by decide⟩

/-! ### The flipped square -/

/-- The labelling of the square cut by its other diagonal: the flip of the square at its
diagonal `0`.  The new diagonal, again labelled `0`, joins the two corners of the square that the
old one separated; the triangles have the sides `1, 0, 4` and `2, 3, 0`. -/
def flipSide : Fin 2 → Fin 3 → Fin 5 := ![![1, 0, 4], ![2, 3, 0]]

/-- The flipped square, glued from two ideal triangles along the new diagonal. -/
def flipSquare : IdealTriangulation (IdealRealization flipSide) (Fin 2) (Fin 5) :=
  ofSide flipSide (by decide) (by unfold SideLeTwo; decide)

/-- The boundary edges of the flipped square are its four sides. -/
theorem flipSquare_isBoundaryEdge_iff (e : Fin 5) : flipSquare.IsBoundaryEdge e ↔ e ≠ 0 := by
  have key : ∀ e : Fin 5, (∃! p : Fin 2 × Fin 3, flipSide p.1 p.2 = e) ↔ e ≠ 0 := by
    unfold ExistsUnique
    decide
  exact key e

/-- The exchange matrix of the flipped square has the single column `-column`: the flip
reverses the arrows at the diagonal. -/
theorem exchangeMatrix_flipSquare (i : Fin 5)
    (j : {e : Fin 5 // ¬ flipSquare.IsBoundaryEdge e}) :
    flipSquare.exchangeMatrix i j = -column i := by
  have key : ∀ i, flipSquare.skewAdjacency i 0 = -column i := by decide
  have hj : (j : Fin 5) = 0 := by
    by_contra h
    exact j.2 ((flipSquare_isBoundaryEdge_iff _).2 h)
  rw [← key]
  change flipSquare.skewAdjacency i j = flipSquare.skewAdjacency i 0
  rw [hj]

/-- The orientation matrix of the flipped square. -/
def flipΛ : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, 1, -1, 1, -1; -1, 0, -1, 0, 1; 1, 1, 0, -1, 0; -1, 0, 1, 0, -1; 1, -1, 0, 1, 0]

/-- The orientation matrix of the flipped square.  At one end of the new diagonal `0` the ends
are, in counterclockwise order, those of `2`, `0`, `1`; at the other end, those of `4`, `0`,
`3`. -/
theorem orientationMatrix_flipSide : orientationMatrix flipSide = flipΛ := by
  rw [orientationMatrix_eq_of_rank flipSide
    (fun c => (![![0, 1, 3], ![1, 2, 3]] : Fin 2 → Fin 3 → Fin 4) c.1 c.2)
    (fun c => (![![0, 1, 0], ![0, 0, 1]] : Fin 2 → Fin 3 → ℕ) c.1 c.2)
    (by unfold CornerGlued; decide) (by unfold CornerGlued; decide) (by decide)]
  decide

end SquareSeed

end Cluster
