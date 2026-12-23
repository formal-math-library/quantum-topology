/-
The canonical decomposition of a cusped hyperbolic 3-manifold by Epstein and Penner.
-/
import Canon.Hyperbolic.CompactCore
import Canon.Hyperbolic.CuspCompactification
import Canon.Hyperbolic.IdealSimplex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-!
# The Epstein–Penner decomposition

A horoball is a point of the light cone in the space of Hermitian matrices.  The lifts of chosen
horoball neighbourhoods of the cusps of a hyperbolic manifold give an invariant set of such
points, and the facets of its convex hull project to convex ideal polyhedra, the cells of the
decomposition.  With neighbourhoods of equal volume the decomposition is canonical, and only these are
decomposed here.

## Main definitions

* `Hyperbolic.kleinPoint p`: a point at infinity in the Klein model.
* `Hyperbolic.CompleteStructure.IsEqualVolumeSystem S g`: cusp neighbourhoods of equal volume.
* `Hyperbolic.CompleteStructure.IsCanonicalCell S g P`: the ideal vertices of a cell.
-/

noncomputable section

open scoped ENNReal Matrix OnePoint

namespace Hyperbolic

/-- The point of the unit sphere of the Klein model at a point at infinity: the null matrix
`(a, b; conj b, d)` gives `(2 Re b, 2 Im b, a - d) / (a + d)`. -/
def kleinPoint (p : OnePoint ℂ) : Fin 3 → ℝ :=
  ((idealPointMatrix p 0 0).re + (idealPointMatrix p 1 1).re)⁻¹ •
    ![2 * (idealPointMatrix p 0 1).re, 2 * (idealPointMatrix p 0 1).im,
      (idealPointMatrix p 0 0).re - (idealPointMatrix p 1 1).re]

/-- Four points at infinity are the vertices of a positively oriented tetrahedron of the Klein
model, in the orientation of the coordinates `(Re z, Im z, t)` of the upper half-space. -/
def IsPositiveTetrahedron (v : Fin 4 → OnePoint ℂ) : Prop :=
  0 < (Matrix.of fun (i j : Fin 3) => kleinPoint (v i.succ) j - kleinPoint (v 0) j).det

/-- The point of the light cone of the horoball with coordinate `g`: the horoball consists of the
points of the hyperboloid whose pairing with it is less than one. -/
def lightConePoint (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (g : Matrix (Fin 2) (Fin 2) ℂ) * !![1, 0; 0, 0] * (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X]

/-- The volume of the image of the open horoball with coordinate `g`: the supremum of the volumes
of its measurable parts that are disjoint from their translates, as for
`Hyperbolic.CompleteStructure.volume`. -/
def horoballVolume (S : CompleteStructure X) (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) : ℝ≥0∞ :=
  ⨆ B ∈ {B : Set UpperHalfSpace | MeasurableSet B ∧ B ⊆ horoball g ∧
      ∀ γ ∈ S.Γ, γ ≠ 1 → Disjoint (γ '' B) B},
    MeasureTheory.volume B

/-- The horoballs with coordinates `g` are lifts of **disjoint neighbourhoods of all the cusps,
of equal volume**.

See more: ghrs-1-efficient-triangulations p.31
Convention: a neighbourhood is given by one of its lifts; only the ratios of the volumes matter for the decomposition. -/
def IsEqualVolumeSystem (S : CompleteStructure X) {k : ℕ}
    (g : Fin k → Matrix.SpecialLinearGroup (Fin 2) ℂ) : Prop :=
  (∃ B : S.CuspBasis k, B.IsHoroballSystem g) ∧
    ∀ i j, S.horoballVolume (g i) = S.horoballVolume (g j)

/-- The coordinates of the lifts of the horoball neighbourhoods: the horoballs that the group of
the structure, whether it preserves orientation or not, makes of those with coordinates `g`. -/
def horoballOrbit (S : CompleteStructure X) {k : ℕ}
    (g : Fin k → Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    Set (Matrix.SpecialLinearGroup (Fin 2) ℂ) :=
  {g' | ∃ i, ∃ γ ∈ S.Γ, γ '' horoball (g i) = horoball g'}

/-- `P` is the set of ideal vertices of a 3-cell of the **canonical Epstein–Penner decomposition**
of a cusped hyperbolic manifold, lifted to hyperbolic space: `g` are lifts of disjoint
neighbourhoods of all the cusps, one for each, of equal volume; the points of the light cone given
by the translates of these horoballs lie on or beyond an affine hyperplane that misses the origin,
and those on it lie over `P`, which is not contained in a plane of the Klein model.

See more: ghrs-1-efficient-triangulations p.31
Convention: the scale vector has all entries equal, as the source chooses; cusps and finite volume come with the horoball system, whose complement is compact. Cells are given by their vertices in the universal cover, as facets of the convex hull of the orbit in the light cone. -/
def IsCanonicalCell (S : CompleteStructure X) {k : ℕ}
    (g : Fin k → Matrix.SpecialLinearGroup (Fin 2) ℂ) (P : Set (OnePoint ℂ)) : Prop :=
  S.IsEqualVolumeSystem g ∧ ∃ L : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] ℝ,
    (∀ g' ∈ S.horoballOrbit g, 1 ≤ L (lightConePoint g')) ∧
      P = {p | ∃ g' ∈ S.horoballOrbit g, moebiusAtInfinity g' ∞ = p ∧
        L (lightConePoint g') = 1} ∧
      affineSpan ℝ (kleinPoint '' P) = ⊤

end CompleteStructure

end Hyperbolic

end
