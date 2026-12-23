/-
Sutured instanton homology from the surface of a closure.
-/
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Canon.InstantonFloer.Admissible.Operators

/-!
# Sutured instanton homology

For a closure `(Y, R̄)` of a balanced sutured manifold and a closed curve `w` whose dual line bundle
has odd degree on `R̄`, `I_*(Y|R̄)_w` is the simultaneous generalised eigenspace of `μ(R̄)` and
`μ(point)` on `I_*(Y)_w` for the eigenvalues `2g - 2` and `2`.

## Main definitions

* `InstantonFloer.Admissible.FibreSurface.IsOdd R w`: the line bundle dual to `w` has odd degree on
  the surface `R`.
* `InstantonFloer.Admissible.OrientationData.suturedHomology d R`: `I_*(Y|R)_w`, which is `SHI` for
  the surface of a closure.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace InstantonFloer.Admissible

section Algebra

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The simultaneous generalised eigenspace of `R` and `P` for the eigenvalues `2g - 2` and `2`. -/
def topEigenspace (R P : V →ₗ[ℂ] V) (g : ℤ) : Submodule ℂ V :=
  Module.End.maxGenEigenspace R (2 * (g : ℂ) - 2) ⊓ Module.End.maxGenEigenspace P 2

/-- The part of the subspace `S` on which `T` has the generalised eigenvalue `2 i`. -/
def doubledEigenPart (S : Submodule ℂ V) (T : V →ₗ[ℂ] V) (i : ℤ) : Submodule ℂ V :=
  S ⊓ Module.End.maxGenEigenspace T (2 * (i : ℂ))

/-- For parts `P` graded modulo two, the dimension of the even part of `S` less that of its odd
part. -/
def gradedDifference (S : Submodule ℂ V) (P : ZMod 2 → Submodule ℂ V) : ℤ :=
  (finrank ℂ ↥(S ⊓ P 0) : ℤ) - finrank ℂ ↥(S ⊓ P 1)

end Algebra

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y] [T2Space Y]
  [CompactSpace Y] [BoundarylessManifold I Y] {oY : Manifold.Orientation I Y}
  {w : Set Y} {a : FloerData oY w}

/-- The genus of the surface, from its Euler characteristic `2 - 2g`. -/
def FibreSurface.genus (R : FibreSurface I Y) : ℤ :=
  1 - AlgebraicTopology.eulerCharacteristic R.carrier / 2

/-- The line bundle dual to the closed curve `w` has odd degree on the surface `R`: turned by some
unit number `z`, the map of `R` to the circle has a fibre over `1` that `w` crosses transversely in
an odd number of points.  The degree may be read there, as the fibres over regular values are
homologous to `R`: every `z` for which the crossings are transverse gives the same parity.  The
curve may touch `R` itself. -/
def FibreSurface.IsOdd (R : FibreSurface I Y) (w : Set Y) : Prop :=
  ∃ z : Circle, IsTransverseCurve I (fun y => z * R.map y) w ∧
    Odd (w ∩ {y | z * R.map y = 1}).ncard

open Classical in
/-- The homology `I_*(Y|R)_w` of a closed surface `R` of genus `g` in `Y`, on which the line bundle
dual to `w` has odd degree: the simultaneous eigenspace of `μ(R)` and `μ(point)` on `I_*(Y)_w` for
the eigenvalues `2g - 2` and `2`.  The definition takes generalised eigenspaces, and
`InstantonFloer.Admissible.OrientationData.suturedHomology_eq_inf_eigenspace` shows that for every
such connected `R` this is `ker (μ(R) - (2g - 2)) ∩ ker (μ(point) - 2)`.  If `R` has several
components and `w` is odd on each, it is the simultaneous eigenspace for all of them:
`InstantonFloer.Admissible.OrientationData.suturedHomology_eq_iInf_eigenspace`.  Its value at the
surface of a closure of a sutured manifold, with a standard curve, is the sutured homology `SHI`.

See more: kronheimer-mrowka-knots-sutures-excision p.41 ; kronheimer-mrowka-knots-sutures-excision p.44
Convention: `w` is given by a dual curve; generalised eigenspaces, as the operators need not be diagonalisable; zero, a default, if `R` is connected and `w` even on it; for several components, the eigenspace for `-χ(R)`: the source's common one if `w` is odd on each, else a default; a default for genus zero. -/
def OrientationData.suturedHomology (d : OrientationData a) (R : FibreSurface I Y) :
    Submodule ℂ d.homology :=
  if IsConnected R.carrier ∧ ¬R.IsOdd w then ⊥ else topEigenspace (d.mu R) d.muPoint R.genus

omit [IsManifold I ∞ Y] [T2Space Y] [CompactSpace Y] [BoundarylessManifold I Y] in
/-- A curve that crosses the surface itself transversely in an odd number of points is odd on
it. -/
theorem MeetsOddly.isOdd {R : FibreSurface I Y} (h : MeetsOddly R w) : R.IsOdd w := by
  refine ⟨1, ?_, ?_⟩
  · simpa using h.1
  · have : R.carrier = {y | R.map y = 1} := R.2.1
    simpa [← this] using h.2

omit [BoundarylessManifold I Y] in
/-- For a curve of odd intersection it is the eigenspace. -/
theorem OrientationData.suturedHomology_eq (d : OrientationData a) {R : FibreSurface I Y}
    (h : MeetsOddly R w) : d.suturedHomology R = topEigenspace (d.mu R) d.muPoint R.genus :=
  if_neg fun h' => h'.2 h.isOdd

omit [BoundarylessManifold I Y] in
/-- It lies in the generalised eigenspace of `μ(point)` for the eigenvalue `2`. -/
theorem OrientationData.suturedHomology_le (d : OrientationData a) (R : FibreSurface I Y) :
    d.suturedHomology R ≤ Module.End.maxGenEigenspace d.muPoint 2 := by
  unfold OrientationData.suturedHomology
  split_ifs
  exacts [bot_le, inf_le_right]

end InstantonFloer.Admissible
