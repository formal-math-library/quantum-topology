import Mathlib.Data.Fintype.Basic
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic

/-!
# A triangulated cylinder over a circle

Six triangles on six vertices, with two different orders at the two ends.

## Main definitions

* `DefectTQFT.CircleModel.circleCylinder`, `DefectTQFT.CircleModel.cylinderSign`: the cylinder and
  its signs.
* `DefectTQFT.CircleModel.bottomCircle`, `DefectTQFT.CircleModel.topCircle`,
  `DefectTQFT.CircleModel.circleSign`: the two ends and their signs.
-/

noncomputable section

namespace DefectTQFT.CircleModel

/-- The complex of the given simplices and their faces. -/
def spanned {N : ℕ} (tops : Finset (Finset (Fin N))) : PreAbstractSimplicialComplex (Fin N) where
  faces := {s | s.Nonempty ∧ ∃ T ∈ tops, s ⊆ T}
  isRelLowerSet_faces := fun _ ⟨hs, T, hT, hsT⟩ =>
    ⟨hs, fun _ hts ht => ⟨ht, T, hT, hts.trans hsT⟩⟩

/-- The signs of the triangles of the cylinder over a circle with the points `a`, `b`, `c` in
this cyclic order, the time coming first: `0`, `1`, `2` lie over them at the bottom and `4`, `3`,
`5` at the top, so that the two ends order `a` and `b` differently. -/
def cylinderSign (s : Finset (Fin 6)) : ℤˣ :=
  if s = {1, 3, 5} ∨ s = {0, 2, 5} then 1 else -1

/-- The triangulated cylinder: two triangles over each edge. -/
def circleCylinder : PreAbstractSimplicialComplex (Fin 6) :=
  spanned {{0, 1, 3}, {0, 3, 4}, {1, 2, 5}, {1, 3, 5}, {0, 2, 5}, {0, 4, 5}}

/-- The circle at the bottom. -/
def bottomCircle : PreAbstractSimplicialComplex (Fin 6) := spanned {{0, 1}, {1, 2}, {0, 2}}

/-- The circle at the top. -/
def topCircle : PreAbstractSimplicialComplex (Fin 6) := spanned {{3, 4}, {3, 5}, {4, 5}}

/-- The orientation of the circle on the edges of an end: `b` follows `a`, `c` follows `b` and `a`
follows `c`. -/
def circleSign (s : Finset (Fin 6)) : ℤˣ :=
  if s = {0, 2} ∨ s = {3, 4} ∨ s = {4, 5} then -1 else 1

/-- The middles and halves of the three edges of the bottom, each with the middle of the triangle
over it. -/
def bottomStrata : List (List ℕ × ℕ) :=
  [([3], 11), ([1, 3], 11), ([2, 3], 11), ([6], 38), ([2, 6], 38), ([4, 6], 38),
    ([5], 37), ([1, 5], 37), ([4, 5], 37)]

/-- The same at the top, with the triangle under each edge. -/
def topStrata : List (List ℕ × ℕ) :=
  [([24], 25), ([8, 24], 25), ([16, 24], 25), ([40], 42), ([8, 40], 42), ([32, 40], 42),
    ([48], 49), ([16, 48], 49), ([32, 48], 49)]

end DefectTQFT.CircleModel

end
