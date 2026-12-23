import Canon.DefectTQFT.TrivialRT.Marking
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Coordinates for the labels of the trivial Reshetikhin–Turaev theory

The tensors of a label in the bases `Module.finBasis`, as functions of natural numbers that are
zero outside the range of the indices, and the relation of being joined inside a surface.

## Main definitions

* `DefectTQFT.SurfaceAlgebra.vec`, `DefectTQFT.SurfaceAlgebra.coord`: basis vectors and
  coordinates.
* `DefectTQFT.LineMultimodule.actEntry`, `DefectTQFT.LineMultimodule.rotationEntry`: matrix
  entries of actions and rotations.
* `DefectTQFT.SurfaceJoined`: joined within a surface, near a simplex.
-/

universe u

open scoped TensorProduct

noncomputable section

namespace DefectTQFT

variable {k : Type u} [Field k]

namespace SurfaceAlgebra

variable (A : SurfaceAlgebra k)

/-- The dimension. -/
abbrev rank : ℕ := Module.finrank k A.carrier

/-- The basis vector with the index `i`, zero for an index out of range. -/
def vec (i : ℕ) : A.carrier :=
  if h : i < A.rank then Module.finBasis k A.carrier ⟨i, h⟩ else 0

/-- The coordinate with the index `i`, zero for an index out of range. -/
def coord (i : ℕ) : A.carrier →ₗ[k] k :=
  if h : i < A.rank then (Module.finBasis k A.carrier).coord ⟨i, h⟩ else 0

/-- The element that the copairing makes of the coordinate with the index `i`. -/
def copairingVec (i : ℕ) : A.carrier :=
  TensorProduct.lid k A.carrier ((A.coord i).rTensor A.carrier A.frobenius.copairing)

end SurfaceAlgebra

namespace LineMultimodule

variable (x : LineMultimodule k)

/-- The dimension of the multimodule. -/
abbrev rank : ℕ := Module.finrank k x.carrier

/-- The basis vector with the index `j`, zero for an index out of range. -/
def vec (j : ℕ) : x.carrier :=
  if h : j < x.rank then Module.finBasis k x.carrier ⟨j, h⟩ else 0

/-- The coordinate with the index `j`, zero for an index out of range. -/
def coord (j : ℕ) : x.carrier →ₗ[k] k :=
  if h : j < x.rank then (Module.finBasis k x.carrier).coord ⟨j, h⟩ else 0

/-- The entry `(i, j)` of the action of the basis vector `b` of the algebra of a sheet. -/
def actEntry (s : Fin x.size) (b i j : ℕ) : k :=
  x.coord i (x.act s ((x.sheet s).surface.vec b) (x.vec j))

/-- The rotation by `r` keeps the list of the sheets. -/
def IsSymmetry (r : ℕ) : Prop :=
  ∀ s, x.sheet ((finRotate x.size ^ r) s) = x.sheet s

open Classical in
/-- The entry `(i, j)` of the automorphism of the rotation by `r`, zero unless the rotation keeps
the list. -/
def rotationEntry (r i j : ℕ) : k :=
  if h : x.IsSymmetry r then x.coord i (x.rotation r h (x.vec j)) else 0

end LineMultimodule

variable {P : Type (u + 1)} {c : ℕ}

/-- Two surface simplices are joined near the simplex `s`: one passes from one to the other
through simplices of the surface that contain `s`, crossing only faces that lie in the surface.
On a surface (`c = 1`, `s` empty) this is lying on one arc, near a vertex `v` of a bordism
(`c = 0`, `s = {v}`) lying on one sheet at `v`. -/
def SurfaceJoined (K : StratifiedComplex (trivialRTLabels k P) c) (s : Finset ℕ) :
    SurfaceCell K → SurfaceCell K → Prop :=
  Relation.ReflTransGen fun t t' => ∃ (f : Finset ℕ) (σ : SurfaceLabel k),
    s ⊆ f ∧ f ⊆ t.cell ∧ f ⊆ t'.cell ∧ f.card + c = 2 ∧ K.label f = some ⟨2, σ⟩

end DefectTQFT
