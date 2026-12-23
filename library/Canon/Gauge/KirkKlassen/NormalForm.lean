/-
Collar coordinates at the boundary torus of a knot exterior, and connection forms in normal form
in them.
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Geometry.Manifold.Instances.Icc
import Canon.Gauge.Connection
import Canon.Knot.Tube

/-!
# Normal forms near the boundary torus

Along the boundary torus of a knot exterior one fixes coordinates `(x, y) ∈ ℝ² / ℤ²` in which the
meridian is the `x`-circle and the longitude the `y`-circle, and extends them to a collar
`T² × [0, 1]`.  A connection of a `2 × 2` matrix group is in normal form with parameters `(a, b)`
in these coordinates when on the collar it is `2πi (a dx + b dy) diag (1, -1)`.

## Main definitions

* `Gauge.IsTorusCollar I c`: `c` parametrises a collar `T² × [0, 1]` of a boundary torus.
* `Knot.Tube.IsPeripheralCollar T ι c`: `c` gives collar coordinates for the pair meridian,
  longitude of the tube `T`, in a manifold with boundary that `ι` embeds onto the exterior, its
  boundary going to the boundary torus.
* `Gauge.Connection.IsInNormalForm A c a b`: `c` is a collar and the connection is in normal form
  along it.

## See more

* S. Gukov, *Three-dimensional quantum gravity, Chern–Simons theory, and the A-polynomial*, §5.
* P. Kirk, E. Klassen, Math. Ann. 287 (1990), 343–367.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator

open Set

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace Gauge

variable (I) in
/-- Coordinates `(x, y, r)` of a collar of a boundary torus: a smooth map `c` of `ℝ² × [0, 1]`
with injective differential, of period `1` in `x` and in `y` and otherwise injective, so that it
embeds `T² × [0, 1]`, with the face `r = 0` in the boundary of `M` and the part `r < 1` open
in `M`. -/
def IsTorusCollar (c : (ℝ × ℝ) × Icc (0 : ℝ) 1 → M) : Prop :=
  ContMDiff ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) I ∞ c ∧
    (∀ p, Function.Injective (mfderiv ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) I c p)) ∧
    (∀ p q : (ℝ × ℝ) × Icc (0 : ℝ) 1, c p = c q ↔
      p.2 = q.2 ∧ (∃ k : ℤ, p.1.1 - q.1.1 = k) ∧ ∃ k : ℤ, p.1.2 - q.1.2 = k) ∧
    c '' {p | (p.2 : ℝ) = 0} ⊆ I.boundary M ∧ IsOpen (c '' {p | (p.2 : ℝ) < 1})

end Gauge

namespace Knot.Tube

variable (I) {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {K : Link (𝓡 3) Y 1}

/-- Collar coordinates `(x, y, r)` along the boundary of the exterior of a tube `T` of a knot for
the meridian and the longitude, the exterior being given by an embedding `ι` of a manifold with
boundary `M` onto it that identifies the boundary of `M` with the boundary torus of the tube:
coordinates of a collar `T² × [0, 1]` whose face `r = 0` is the whole boundary of `M`, the
`x`-circle on the meridian `x ↦ T (0, e^{2πix})` and the `y`-circle on the longitude
`y ↦ T (-2πy, 1)` of the solid torus.  When `T` is zero-framed this longitude is the preferred
longitude of the knot.

See more: standard textbooks
Convention: `K` lies in any 3-manifold `Y`, as for Kirk-Klassen (`S³` a case); `ι` embeds `M` topologically onto the exterior, not asked smooth; longitude: any parallel curve, framed as the tube (preferred at framing 0), run backwards so meridian · longitude = `+1`, outward normal first. -/
structure IsPeripheralCollar (T : Tube K) (ι : M → Y)
    (c : (ℝ × ℝ) × Icc (0 : ℝ) 1 → M) : Prop where
  /-- The coordinates are those of a collar of a boundary torus. -/
  isTorusCollar : Gauge.IsTorusCollar I c
  /-- The face `r = 0` is all of the boundary. -/
  boundary_subset : I.boundary M ⊆ c '' {p | (p.2 : ℝ) = 0}
  /-- The face `r = 0` goes to the boundary torus of the tube. -/
  mapsTo_boundaryTorus : ∀ p, (p.2 : ℝ) = 0 → ι (c p) ∈ T.boundaryTorus 0
  /-- The `x`-circle is the meridian. -/
  meridian : ∀ x : ℝ, ι (c ((x, 0), ⟨0, left_mem_Icc.2 zero_le_one⟩)) =
    T 0 (0, Complex.exp (2 * Real.pi * x * Complex.I))
  /-- The `y`-circle is the longitude. -/
  longitude : ∀ y : ℝ, ι (c ((0, y), ⟨0, left_mem_Icc.2 zero_le_one⟩)) =
    T 0 (-(2 * Real.pi * y), 1)
  /-- `M` lies in the ambient manifold with the subspace topology. -/
  isEmbedding : Topology.IsEmbedding ι
  /-- The image of `M` is the whole exterior of the tube. -/
  range_eq_exterior : range ι = T.exterior
  /-- The whole boundary torus of the tube is boundary of `M`. -/
  boundaryTorus_subset : T.boundaryTorus 0 ⊆ ι '' I.boundary M

variable {I}

/-- The face `r = 0` of peripheral collar coordinates is the boundary. -/
theorem IsPeripheralCollar.boundary_eq {T : Tube K} {ι : M → Y}
    {c : (ℝ × ℝ) × Icc (0 : ℝ) 1 → M} (h : T.IsPeripheralCollar I ι c) :
    I.boundary M = c '' {p | (p.2 : ℝ) = 0} :=
  h.boundary_subset.antisymm h.isTorusCollar.2.2.2.1

/-- The boundary corresponds one to one to the boundary torus of the tube. -/
theorem IsPeripheralCollar.bijOn_boundary {T : Tube K} {ι : M → Y}
    {c : (ℝ × ℝ) × Icc (0 : ℝ) 1 → M} (h : T.IsPeripheralCollar I ι c) :
    BijOn ι (I.boundary M) (T.boundaryTorus 0) := by
  refine ⟨fun z hz => ?_, h.isEmbedding.injective.injOn, h.boundaryTorus_subset⟩
  obtain ⟨p, hp, rfl⟩ := h.boundary_subset hz
  exact h.mapsTo_boundaryTorus p hp

/-- In the coordinates of the face `r = 0` this correspondence is continuous. -/
theorem IsPeripheralCollar.continuous_face {T : Tube K} {ι : M → Y}
    {c : (ℝ × ℝ) × Icc (0 : ℝ) 1 → M} (h : T.IsPeripheralCollar I ι c) :
    Continuous fun v : ℝ × ℝ => ι (c (v, ⟨0, left_mem_Icc.2 zero_le_one⟩)) :=
  h.isEmbedding.continuous.comp (h.isTorusCollar.1.continuous.comp (by fun_prop))

end Knot.Tube

namespace Gauge.Connection

variable [IsManifold I ∞ M] {G : Submonoid (Matrix (Fin 2) (Fin 2) ℂ)}

/-- The connection `A` is in normal form with parameters `(a, b)` on the collar `c`: the
coordinates `c` embed `T² × [0, 1]` as a collar of a boundary torus, and the pull-back of `A` by
`c` is the constant form `2πi (a dx + b dy) H`, `H = diag (1, -1)`, at every point of the collar
and in every direction, the direction of `r` included.

See more: standard textbooks
Convention: the collar is the closed `T² × [0, 1]`, its face `r = 0` on the boundary (`Gauge.IsTorusCollar`); the parameters are complex and are logarithms of the eigenvalues of the boundary holonomies over `2πi`, up to sign. -/
def IsInNormalForm (A : Connection I M G) (c : (ℝ × ℝ) × Icc (0 : ℝ) 1 → M) (a b : ℂ) :
    Prop :=
  IsTorusCollar I c ∧ ∀ (p : (ℝ × ℝ) × Icc (0 : ℝ) 1) (v : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 1)),
    A (c p) ![mfderiv ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) I c p v] =
      (2 * Real.pi * Complex.I * (a * v.1.1 + b * v.1.2)) • Matrix.diagonal ![(1 : ℂ), -1]

end Gauge.Connection
