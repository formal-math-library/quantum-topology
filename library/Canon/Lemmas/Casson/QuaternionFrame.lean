/-
The integer matrices of frames at quaternion representations of the free group on three
generators and of the group of the surface of genus two, and their determinants.
-/
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The frame matrices at the quaternion representation

The free group on `a`, `b`, `c` has the representation `a ↦ i`, `b ↦ j`, `c ↦ k` in the unit
quaternions.  Its crossed homomorphisms are the triples of elements of `su(2)`, with nine
coordinates.  The three orbit directions of conjugation and the six crossed homomorphisms

`a ↦ i`, `b ↦ j`, `c ↦ k`, `a ↦ k`, `b ↦ i`, `c ↦ j`

(the other generators going to `0`) form a frame; `Casson.quaternionFrameThree` is its matrix.
When the group is presented by four generators `a`, `b`, `c`, `d` and the relator `d`, the frame
is completed by three directions normal to the relator, `d ↦ i`, `d ↦ j`, `d ↦ k`;
`Casson.quaternionFrame` is the matrix of the twelve vectors.

The group of the closed surface of genus two is presented by four generators `a`, `b`, `c`, `d`
and the relator `⁅a, b⁆ ⁅c, d⁆`.  At its representation `a ↦ i`, `b ↦ j`, `c ↦ j`, `d ↦ i` a
crossed homomorphism `f` of the free group has `f (⁅a, b⁆ ⁅c, d⁆)` with coordinates
`2 (f(a)₀ - f(d)₀)`, `2 (f(c)₁ - f(b)₁)`, `2 (f(a)₂ - f(b)₂ + f(c)₂ - f(d)₂)`.  The three orbit
directions, six crossed homomorphisms on which this vanishes and twice three crossed
homomorphisms on which it takes the values `i`, `j`, `k` form a frame; `Casson.surfaceFrame` is
its matrix.

## Main results

* `Casson.det_quaternionFrameThree`, `Casson.det_quaternionFrame`: both determinants are `8`.
* `Casson.quaternionFrame_orbit`, `Casson.quaternionFrame_tangent`,
  `Casson.quaternionFrame_normal`: the three blocks of rows of the larger matrix, generator by
  generator; `Casson.quaternionFrameThree_orbit`, `Casson.quaternionFrameThree_tangent`: those
  of the smaller one.
* `Casson.det_surfaceFrame`: the determinant of the frame of the surface of genus two is `8`;
  `Casson.surfaceFrame_orbit`, `Casson.surfaceFrame_tangent`, `Casson.surfaceFrame_normal`: its
  three blocks of rows.
-/

namespace Casson

open Matrix

/-- The matrix of the frame for the presentation with four generators and one relator: rows `0`
to `2` are the orbit directions, rows `3` to `8` the six crossed homomorphisms, rows `9` to `11`
the normal directions; the columns list the coordinates of the values at `a`, `b`, `c`, `d`. -/
def quaternionFrame : Fin 12 → Fin 12 → ℤ :=
  ![![0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0],
    ![0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0],
    ![0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

/-- A permutation of the columns that makes `quaternionFrame` upper triangular: a cycle of
length seven, which is even. -/
def quaternionFramePerm : Equiv.Perm (Fin 12) :=
  ⟨![6, 1, 5, 0, 4, 8, 2, 3, 7, 9, 10, 11], ![3, 1, 6, 7, 4, 2, 0, 8, 5, 9, 10, 11],
    by decide, by decide⟩

/-- The determinant of `quaternionFrame` is `8`. -/
theorem det_quaternionFrame : (Matrix.of quaternionFrame).det = 8 := by
  have hs : Equiv.Perm.sign quaternionFramePerm = 1 := by decide
  have h1 := Matrix.det_permute' quaternionFramePerm (Matrix.of quaternionFrame)
  have h2 : ((Matrix.of quaternionFrame).submatrix id quaternionFramePerm).det =
      ∏ i, quaternionFrame i (quaternionFramePerm i) :=
    Matrix.det_of_isUpperTriangular (by
      have h : ∀ i j : Fin 12, j < i → quaternionFrame i (quaternionFramePerm j) = 0 := by
        decide
      exact fun i j hij => h i j hij)
  have h3 : ∏ i, quaternionFrame i (quaternionFramePerm i) = 8 := by decide
  rw [hs, h2, h3] at h1
  simpa using h1.symm

/-- The rows of a frame of twelve vectors listed with the last three first: rows `9`, `10`, `11`,
then rows `0` to `8`.  It is an odd permutation. -/
def quaternionNormalFirstPerm : Equiv.Perm (Fin 12) :=
  ⟨![9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7, 8], ![3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 1, 2],
    by decide, by decide⟩

/-- With its last three rows listed first, `quaternionFrame` has determinant `-8`. -/
theorem det_quaternionFrame_normalFirst :
    ((Matrix.of quaternionFrame).submatrix quaternionNormalFirstPerm id).det = -8 := by
  have hs : Equiv.Perm.sign quaternionNormalFirstPerm = -1 := by decide
  rw [Matrix.det_permute, hs, det_quaternionFrame]
  norm_num

/-- The matrix of the frame for the presentation with three generators and no relator: the
first nine rows and columns of `quaternionFrame`. -/
def quaternionFrameThree : Fin 9 → Fin 9 → ℤ :=
  ![![0, 0, 0, 2, 0, 0, 2, 0, 0],
    ![0, 2, 0, 0, 0, 0, 0, 2, 0],
    ![0, 0, 2, 0, 0, 2, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0]]

/-- A permutation of the columns that makes `quaternionFrameThree` upper triangular: a cycle of
length seven, which is even. -/
def quaternionFrameThreePerm : Equiv.Perm (Fin 9) :=
  ⟨![6, 1, 5, 0, 4, 8, 2, 3, 7], ![3, 1, 6, 7, 4, 2, 0, 8, 5], by decide, by decide⟩

/-- The determinant of `quaternionFrameThree` is `8`. -/
theorem det_quaternionFrameThree : (Matrix.of quaternionFrameThree).det = 8 := by
  have hs : Equiv.Perm.sign quaternionFrameThreePerm = 1 := by decide
  have h1 := Matrix.det_permute' quaternionFrameThreePerm (Matrix.of quaternionFrameThree)
  have h2 : ((Matrix.of quaternionFrameThree).submatrix id quaternionFrameThreePerm).det =
      ∏ i, quaternionFrameThree i (quaternionFrameThreePerm i) :=
    Matrix.det_of_isUpperTriangular (by
      have h : ∀ i j : Fin 9, j < i →
          quaternionFrameThree i (quaternionFrameThreePerm j) = 0 := by
        decide
      exact fun i j hij => h i j hij)
  have h3 : ∏ i, quaternionFrameThree i (quaternionFrameThreePerm i) = 8 := by decide
  rw [hs, h2, h3] at h1
  simpa using h1.symm

/-- The coordinates of the three orbit directions at the four generators: `X - g X g⁻¹` for
`X = i, j, k` and `g = i, j, k, 1`. -/
def quaternionOrbitTable : Fin 3 → Fin 4 → Fin 3 → ℤ :=
  ![![![0, 0, 0], ![2, 0, 0], ![2, 0, 0], ![0, 0, 0]],
    ![![0, 2, 0], ![0, 0, 0], ![0, 2, 0], ![0, 0, 0]],
    ![![0, 0, 2], ![0, 0, 2], ![0, 0, 0], ![0, 0, 0]]]

/-- The coordinates of the six crossed homomorphisms at the four generators. -/
def quaternionTangentTable : Fin 6 → Fin 4 → Fin 3 → ℤ :=
  ![![![1, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]],
    ![![0, 0, 0], ![0, 1, 0], ![0, 0, 0], ![0, 0, 0]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 1], ![0, 0, 0]],
    ![![0, 0, 1], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]],
    ![![0, 0, 0], ![1, 0, 0], ![0, 0, 0], ![0, 0, 0]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 1, 0], ![0, 0, 0]]]

/-- The coordinates of the three normal directions at the four generators. -/
def quaternionNormalTable : Fin 3 → Fin 4 → Fin 3 → ℤ :=
  ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![1, 0, 0]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 1, 0]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 1]]]

/-- The first three rows of `quaternionFrame` are the orbit directions. -/
theorem quaternionFrame_orbit :
    ∀ (e : Fin 3) (g : Fin 4) (t : Fin 3),
      quaternionFrame (Fin.cast (rfl : 3 + (6 + 1 * 3) = 12) (Fin.castAdd (6 + 1 * 3) e))
        (finProdFinEquiv (g, t)) = quaternionOrbitTable e g t := by
  decide

/-- The next six rows of `quaternionFrame` are the six crossed homomorphisms. -/
theorem quaternionFrame_tangent :
    ∀ (j : Fin 6) (g : Fin 4) (t : Fin 3),
      quaternionFrame
        (Fin.cast (rfl : 3 + (6 + 1 * 3) = 12) (Fin.natAdd 3 (Fin.castAdd (1 * 3) j)))
        (finProdFinEquiv (g, t)) = quaternionTangentTable j g t := by
  decide

/-- The last three rows of `quaternionFrame` are the normal directions. -/
theorem quaternionFrame_normal :
    ∀ (e : Fin 3) (g : Fin 4) (t : Fin 3),
      quaternionFrame
        (Fin.cast (rfl : 3 + (6 + 1 * 3) = 12)
          (Fin.natAdd 3 (Fin.natAdd 6 (finProdFinEquiv ((0 : Fin 1), e)))))
        (finProdFinEquiv (g, t)) = quaternionNormalTable e g t := by
  decide

/-- The first three rows of `quaternionFrameThree` are the orbit directions. -/
theorem quaternionFrameThree_orbit :
    ∀ (e : Fin 3) (g : Fin 3) (t : Fin 3),
      quaternionFrameThree (Fin.cast (rfl : 3 + (6 + 0 * 3) = 9) (Fin.castAdd (6 + 0 * 3) e))
        (finProdFinEquiv (g, t)) = quaternionOrbitTable e (Fin.castSucc g) t := by
  decide

/-- The last six rows of `quaternionFrameThree` are the six crossed homomorphisms. -/
theorem quaternionFrameThree_tangent :
    ∀ (j : Fin 6) (g : Fin 3) (t : Fin 3),
      quaternionFrameThree
        (Fin.cast (rfl : 3 + (6 + 0 * 3) = 9) (Fin.natAdd 3 (Fin.castAdd (0 * 3) j)))
        (finProdFinEquiv (g, t)) = quaternionTangentTable j (Fin.castSucc g) t := by
  decide

/-- The matrix of a frame at the quaternion representation `a ↦ i`, `b ↦ j`, `c ↦ j`, `d ↦ i`
of the group of the closed surface of genus two, presented by four generators `a`, `b`, `c`, `d`
and the product of commutators `⁅a, b⁆ ⁅c, d⁆`: rows `0` to `2` are the orbit directions, rows
`3` to `8` six crossed homomorphisms that vanish on the relator, rows `9` to `11` twice three
directions normal to the relator; the columns list the coordinates of the values at `a`, `b`,
`c`, `d`. -/
def surfaceFrame : Fin 12 → Fin 12 → ℤ :=
  ![![0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0],
    ![0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0],
    ![0, 0, 2, 0, 0, 2, 0, 0, 2, 0, 0, 2],
    ![0, 0, 1, 0, 0, 2, 0, 0, 1, 0, 0, 0],
    ![0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0],
    ![1, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- A permutation of the columns that makes `surfaceFrame` upper triangular; it is even. -/
def surfaceFramePerm : Equiv.Perm (Fin 12) :=
  ⟨![6, 10, 11, 8, 5, 4, 9, 3, 1, 0, 7, 2], ![9, 8, 11, 7, 5, 4, 0, 10, 3, 6, 1, 2],
    by decide, by decide⟩

/-- The determinant of `surfaceFrame` is `8`. -/
theorem det_surfaceFrame : (Matrix.of surfaceFrame).det = 8 := by
  have hs : Equiv.Perm.sign surfaceFramePerm = 1 := by decide
  have h1 := Matrix.det_permute' surfaceFramePerm (Matrix.of surfaceFrame)
  have h2 : ((Matrix.of surfaceFrame).submatrix id surfaceFramePerm).det =
      ∏ i, surfaceFrame i (surfaceFramePerm i) :=
    Matrix.det_of_isUpperTriangular (by
      have h : ∀ i j : Fin 12, j < i → surfaceFrame i (surfaceFramePerm j) = 0 := by
        decide
      exact fun i j hij => h i j hij)
  have h3 : ∏ i, surfaceFrame i (surfaceFramePerm i) = 8 := by decide
  rw [hs, h2, h3] at h1
  simpa using h1.symm

/-- The coordinates of the three orbit directions at the four generators: `X - g X g⁻¹` for
`X = i, j, k` and `g = i, j, j, i`. -/
def surfaceOrbitTable : Fin 3 → Fin 4 → Fin 3 → ℤ :=
  ![![![0, 0, 0], ![2, 0, 0], ![2, 0, 0], ![0, 0, 0]],
    ![![0, 2, 0], ![0, 0, 0], ![0, 0, 0], ![0, 2, 0]],
    ![![0, 0, 2], ![0, 0, 2], ![0, 0, 2], ![0, 0, 2]]]

/-- The coordinates at the four generators of six crossed homomorphisms that vanish on the
relator `⁅a, b⁆ ⁅c, d⁆`. -/
def surfaceTangentTable : Fin 6 → Fin 4 → Fin 3 → ℤ :=
  ![![![0, 0, 1], ![0, 0, 2], ![0, 0, 1], ![0, 0, 0]],
    ![![0, 0, 1], ![0, 0, 1], ![0, 0, 0], ![0, 0, 0]],
    ![![0, 1, 0], ![0, 1, 0], ![0, 1, 0], ![0, 0, 0]],
    ![![1, 0, 0], ![-1, 0, 0], ![0, 0, 0], ![1, 0, 0]],
    ![![0, 0, 0], ![1, 0, 0], ![0, 0, 0], ![0, 0, 0]],
    ![![0, 1, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]]

/-- Twice the coordinates at the four generators of three crossed homomorphisms whose values on
the relator `⁅a, b⁆ ⁅c, d⁆` are `i`, `j`, `k`. -/
def surfaceNormalTable : Fin 3 → Fin 4 → Fin 3 → ℤ :=
  ![![![1, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 1, 0], ![0, 0, 0]],
    ![![0, 0, 1], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]]

/-- The first three rows of `surfaceFrame` are the orbit directions. -/
theorem surfaceFrame_orbit :
    ∀ (e : Fin 3) (g : Fin 4) (t : Fin 3),
      surfaceFrame (Fin.cast (rfl : 3 + (6 + 1 * 3) = 12) (Fin.castAdd (6 + 1 * 3) e))
        (finProdFinEquiv (g, t)) = surfaceOrbitTable e g t := by
  decide

/-- The next six rows of `surfaceFrame` are the six crossed homomorphisms. -/
theorem surfaceFrame_tangent :
    ∀ (j : Fin 6) (g : Fin 4) (t : Fin 3),
      surfaceFrame
        (Fin.cast (rfl : 3 + (6 + 1 * 3) = 12) (Fin.natAdd 3 (Fin.castAdd (1 * 3) j)))
        (finProdFinEquiv (g, t)) = surfaceTangentTable j g t := by
  decide

/-- The last three rows of `surfaceFrame` are twice the normal directions. -/
theorem surfaceFrame_normal :
    ∀ (e : Fin 3) (g : Fin 4) (t : Fin 3),
      surfaceFrame
        (Fin.cast (rfl : 3 + (6 + 1 * 3) = 12)
          (Fin.natAdd 3 (Fin.natAdd 6 (finProdFinEquiv ((0 : Fin 1), e)))))
        (finProdFinEquiv (g, t)) = surfaceNormalTable e g t := by
  decide

end Casson
