/-
The images of frames of a hyperbolic 3-manifold under a developing map.
-/
import Canon.Hyperbolic.DevelopingPair
import Canon.Manifold.SpinStructure
import Canon.Lemmas.Hyperbolic.OrientationCharacter
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Developed frames

A developing pair reads a tangent vector of the manifold, through a sheet of the covering, as a
tangent vector of the upper half-space. This file has the words for frames read in this way,
with the coordinates of `ℂ × ℝ` on the half-space.

## Main definitions

* `Hyperbolic.IsHyperbolicOrthonormal z w`: orthonormality at a point of `H³`.
* `Hyperbolic.MapsFrame A z w z' w'`: the isometry of `A` carries one framed point to the other.
* `Hyperbolic.DevelopingPair.developedMap P q`: the developing map, read on the manifold through
  the sheet of the covering at `q`.
* `Hyperbolic.DevelopingPair.IsImmersion I P`: the developing map is a local diffeomorphism.
* `Hyperbolic.DevelopingPair.developedFrame P q p`: the images of the vectors of a frame `p` at
  the projection of `q` under the differential of this map.
-/

open scoped Manifold Matrix MatrixGroups
open Module ComplexConjugate

noncomputable section

namespace Hyperbolic

/-- The vectors `w i` of `ℂ × ℝ`, tangent at the point `z = (z, t)` of the upper half-space, are
orthonormal for the hyperbolic metric `(|dz|² + dt²) / t²`. -/
def IsHyperbolicOrthonormal {n : ℕ} (z : UpperHalfSpace) (w : Fin n → ℂ × ℝ) : Prop :=
  ∀ i j, ((w i).1 * conj (w j).1).re + (w i).2 * (w j).2 = if i = j then z.t ^ 2 else 0

/-- The isometry given by the matrix `A` of `SL(2, ℂ)` sends the point `z` of `H³` to `z'` and
its differential at `z`, in the coordinates of `ℂ × ℝ`, sends the vectors `w i` to the `w' i`. -/
def MapsFrame {n : ℕ} (A : SL(2, ℂ)) (z : UpperHalfSpace) (w : Fin n → ℂ × ℝ)
    (z' : UpperHalfSpace) (w' : Fin n → ℂ × ℝ) : Prop :=
  moebius A z = z' ∧
    ∀ i, fderiv ℝ (coordinateMap (moebius A)) (UpperHalfSpace.coords z) (w i) = w' i

namespace DevelopingPair

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]
  {E : Type*} [TopologicalSpace E] {Γ : Type*} [Group Γ] [MulAction Γ E]
  {e : X ≃ₜ MulAction.orbitRel.Quotient Γ E}

/-- The developing map read on `X` near the projection of `q`: a local inverse of the covering
projection through `q`, followed by the developing map and the coordinates of `ℂ × ℝ`. -/
def developedMap (P : DevelopingPair e) (q : E) : X → ℂ × ℝ := fun x =>
  UpperHalfSpace.coords
    (P.dev (P.isQuotientCoveringMap_proj.isCoveringMap.isLocalHomeomorph.localInverseAt q x))

variable (I) in
/-- The developing map of `P` is an immersion for the differentiable structure of `X`: near the
projection of every point `q` of `E`, the map `P.developedMap q` is a diffeomorphism of class
`C¹` onto an open subset of `ℂ × ℝ`. -/
def IsImmersion (P : DevelopingPair e) : Prop :=
  ∀ q : E, IsLocalDiffeomorphAt I 𝓘(ℝ, ℂ × ℝ) 1 (P.developedMap q) (e.symm (Quotient.mk _ q))

/-- The images in `ℂ × ℝ` of the vectors of the frame `p`, at the projection of `q`, under the
differential of the developing map. -/
def developedFrame {o : Manifold.Orientation I X} (P : DevelopingPair e) (q : E)
    (p : Manifold.OrientedFrameBundle o) (i : Fin (finrank ℝ V)) : ℂ × ℝ :=
  (tangentMap I 𝓘(ℝ, ℂ × ℝ) (P.developedMap q) (p.1.2 i)).2

end DevelopingPair

end Hyperbolic
