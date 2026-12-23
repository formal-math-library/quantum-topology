/-
Triangulations of stratified surfaces.
-/
import Canon.AlgebraicTopology.TQFT.Defect.Incidence
import Canon.DefectTQFT.Bord.Complex

/-!
# Triangulations of stratified surfaces

A labelled complex of dimension two triangulates a surface with smooth oriented strata when a
homeomorphism of its realisation carries the open simplices of index `j + 1` to the strata of
dimension `j` and keeps the orientations.

## Main definitions

* `DefectTQFT.StratifiedComplex.simplexCoords`: the coordinates of the points of a simplex.
* `OrientedStratified.Stratification.HasTopCoordinates`: topological coordinates of a stratum.
* `DefectTQFT.StratifiedComplex.IsTriangulation`: triangulations.
* `DefectTQFT.StratifiedComplex.IsSmoothOnWalls`: triangulations that are smooth along the walls.
-/

open Filter Topology SignedModel

universe u v

namespace OrientedStratified.Stratification

/-- Near `x` the map `q` gives topological coordinates on the strata of dimension `j` whose frame
has the sign `σ` for the chosen orientation. -/
def HasTopCoordinates {X : Type u} [TopologicalSpace X] {C : ∀ j, Set (Fin j → ℝ)} {n : ℕ}
    (M : Stratification C n X) (j : ℕ) (σ : ℤˣ) (q : X → Fin j → ℝ) (x : X) : Prop :=
  ∃ hx : x ∈ M.stratum j, ∃ c ∈ (M.strataAtlas j).charts, ⟨x, hx⟩ ∈ c.source ∧
    ∃ g, HasLocalDegree (σ * (c ⟨x, hx⟩).1) g (c ⟨x, hx⟩).2 ∧
      ∀ᶠ y : M.stratum j in 𝓝 ⟨x, hx⟩, q y = g (c y).2

end OrientedStratified.Stratification

namespace DefectTQFT.StratifiedComplex

open OrientedStratified

/-- The barycentric coordinates of a point of the simplex `s`, except the one at the least
vertex. -/
noncomputable def simplexCoords {k : ℕ} {s : Finset ℕ} (hs : s.card = k + 1) (x : ℕ → ℝ) :
    Fin k → ℝ :=
  fun i => x (s.orderEmbOfFin hs i.succ)

variable {L : Fin 4 → Type v} {X : Type u} [TopologicalSpace X]

/-- The homeomorphism `h` of the realisation of the complex `S` triangulates the stratified surface
`M`: the points of index `j + 1` go to the strata of dimension `j`, and the coordinates of a simplex
that is top in its stratum have its sign there. -/
structure IsTriangulation (S : StratifiedComplex L 1) (M : Stratification fullSpace 2 X)
    (h : S.Space ≃ₜ X) : Prop where
  mem_stratum : ∀ {x y}, S.labelAt x = some y → ∃ j, j + 1 = (y.1 : ℕ) ∧ h x ∈ M.stratum j
  hasTopCoordinates : ∀ {k s} (hs : s.card = k + 1), S.IsTop s → ∀ {x}, S.support x.1 = s →
    M.HasTopCoordinates k (S.orient s) (fun y => simplexCoords hs (h.symm y).1) (h x)

/-- The triangulation `h` is smooth along the walls: the coordinate of an edge in a wall is smooth
on the open edge, and so is at a vertex in a wall the coordinate that is affine on the two edges
there. -/
structure IsSmoothOnWalls (S : StratifiedComplex L 1) (M : Stratification fullSpace 2 X)
    (h : S.Space ≃ₜ X) : Prop where
  edge : ∀ {s} (hs : s.card = 1 + 1), S.IsTop s → ∀ {x}, S.support x.1 = s →
    M.HasCoordinates 1 (S.orient s) (fun y => simplexCoords hs (h.symm y).1) (h x)
  vertex : ∀ {v y}, S.label {v} = some y → (y.1 : ℕ) = 2 → ∃ a b, S.IsTop {v, a} ∧
    S.IsTop {v, b} ∧ ∀ {x}, S.support x.1 = {v} →
      M.HasCoordinates 1 (-(S.link v).orient {b})
        (fun y => ![(h.symm y).1 b - (h.symm y).1 a]) (h x)

end DefectTQFT.StratifiedComplex
