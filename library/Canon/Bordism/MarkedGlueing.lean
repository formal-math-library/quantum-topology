/-
Glueing of a marked surface at a pair of marked points.
-/
import Canon.Bordism.MarkedGlueingMap
import Canon.Manifold.Orientation
import Canon.Lemmas.Bordism.PlanePolar
import Canon.Lemmas.Bordism.Pinch
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Glueing of a marked surface

A marked surface is glued to itself at two of its marked points `p₋`, `p₊` by means of a
glueing map `c`: the two points are blown up to the circles of tangent rays `P(T_{p₋}Σ)` and
`P(T_{p₊}Σ)`, and the two circles are identified by `c`.  The result is a closed oriented
surface `Σ_c` which contains `Σ - {p₋, p₊}` as the complement of a circle, the seam; it carries
the other marked points with their tangent rays, and the Lagrangian subgroup `L_c` induced
through the space `Σ'` in which `p₋` and `p₊` are one point.

The glued surface is not built here.  A marked surface `S'` is recognised as the glueing from
data on it: the seam, the collapse of `Σ_c` to `Σ`, and polar coordinates at the two points
which are smooth coordinates of `Σ_c` across the seam.  That there is one for every glueing map is
proved in `Canon.Lemmas.Bordism.GlueingExists`.

## Main definitions

* `BordismB.MarkedSurface.Glueing S p q c S'`: glueing data, which exhibit the marked surface
  `S'` as the glueing `(Σ_c, P, V, L_c)` of `S` at `(p, q)` by the glueing map `c`.
* `BordismB.MarkedSurface.IsGlueing S p q c S'`: the marked surface `S'` is the glueing of `S`
  at the ordered pair `(p, q)` with respect to the glueing map `c`.
-/

open AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

namespace MarkedSurface

/-- **Glueing data** for the marked surface `S = (Σ, {p₋, p₊} ⊔ P, {v₋, v₊} ⊔ V, L)`, its marked
points `p = p₋` and `q = p₊`, a glueing map `c` and a marked surface `S'`: they exhibit `S'` as the
glueing `(Σ_c, P, V, L_c)`.  Here `Σ_c` comes from `Σ` by blowing up `p₋` and `p₊` to their circles
of rays and identifying the circles by `c`.  Such an `S'` exists for every glueing map
(`BordismB.MarkedSurface.exists_glueing_of_isGlueingMap`), and its subgroup of `H₁(Σ_c; ℤ)` is
`L_c = (q_*)⁻¹(n_*(L))` (`BordismB.MarkedSurface.Glueing.duals_lagrangian_eq_preimage_image`), for
the maps `n : Σ → Σ'` and `q : Σ_c → Σ'` to the space in which `p₋` and `p₊` are one point.  The
classes of the seam lie in `L_c`
(`BordismB.MarkedSurface.Glueing.exists_mem_lagrangian_isPoincareDual_map`).  Any two such `S'` are
diffeomorphic as marked surfaces (`BordismB.MarkedSurface.Glueing.exists_markedDiffeo`).

Convention: the Lagrangian subgroups are the Poincaré dual subgroups of `H¹`, as for marked surfaces, so `(q_*)⁻¹(n_*(L))` reads `q^*((n^*)⁻¹(L))`; the glued surface is not built: the data are given on a marked surface `S'` and exhibit it as the glueing, with the smooth structure across the seam that of polar coordinates in local coordinates of `Σ` at the two points.

The data are the seam, the circle of rays at `p₋` in `Σ_c`, and the collapse, an oriented
diffeomorphism from the complement of the seam to `Σ - {p₋, p₊}` that sends the seam to `p₋`, where
only `q` is continuous.  Polar coordinates at the two points are smooth coordinates across the seam.

See more: standard textbooks
See more: andersen-ueno-rt-from-cft p.5
See more: andersen-ueno-rt-from-cft p.6 -/
structure Glueing (S : MarkedSurface) (p q : S.points)
    (c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier)))
    (S' : MarkedSurface) where
  /-- The map `c` is a glueing map for `S` at the ordered pair `(p, q)`. -/
  isGlueingMap : S.IsGlueingMap p q c
  /-- The seam: the image in the glued surface of the circle of rays at `p`. -/
  seam : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) → S'.surface.carrier
  /-- The collapse, a map of the glued surface to the surface of `S`. -/
  collapse : S'.surface.carrier → S.surface.carrier
  /-- Different rays at `p` give different points of the seam. -/
  injective_seam : Function.Injective seam
  /-- The collapse sends the seam to `p`. -/
  collapse_seam : ∀ u, collapse (seam u) = p
  /-- The collapse is a bijection from the complement of the seam onto the complement of the two
  points `p` and `q`. -/
  bijOn_collapse : Set.BijOn collapse (Set.range seam)ᶜ
    {(p : S.surface.carrier), (q : S.surface.carrier)}ᶜ
  /-- The collapse is smooth off the seam. -/
  contMDiffOn_collapse : ContMDiffOn (𝓡 2) (𝓡 2) ∞ collapse (Set.range seam)ᶜ
  /-- Off the seam the differential of the collapse is invertible and carries the orientation of
  the glued surface to the orientation of the surface of `S`. -/
  preservesAt_collapse : ∀ y ∉ Set.range seam,
    S'.surface.orientation.PreservesAt S.surface.orientation collapse y
  /-- Polar coordinates across the seam: there are smooth maps `P`, `Q` of the plane into the
  surface of `S`, local coordinates at `p` and at `q` with differentials `A`, `B` at the origin,
  in which `c` is the reflection `θ ↦ -θ` of directions, and a map `Ψ` of the `(r, θ)`-plane
  into the glued surface, a local diffeomorphism at every point with `r = 0`, which carries
  `(0, θ)` to the point of the seam of direction `θ` and, followed by the collapse, is
  `P (r cos θ, r sin θ)` for small `r > 0` and `Q (-r cos θ, r sin θ)` for small `r < 0`. -/
  exists_polar : ∃ (P Q : EuclideanSpace ℝ (Fin 2) → S.surface.carrier)
      (A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] TangentSpace (𝓡 2) (p : S.surface.carrier))
      (B : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] TangentSpace (𝓡 2) (q : S.surface.carrier))
      (Ψ : ℝ × ℝ → S'.surface.carrier) (ε : ℝ), 0 < ε ∧
    ContMDiff (𝓡 2) (𝓡 2) ∞ P ∧ P 0 = p ∧ (∀ v, A v = mfderiv (𝓡 2) (𝓡 2) P 0 v) ∧
    ContMDiff (𝓡 2) (𝓡 2) ∞ Q ∧ Q 0 = q ∧ (∀ v, B v = mfderiv (𝓡 2) (𝓡 2) Q 0 v) ∧
    (∀ θ, c (Module.Ray.map A (planeRay θ)) = Module.Ray.map B (planeRay (-θ))) ∧
    (∀ θ, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ Ψ (0, θ)) ∧
    (∀ θ, Ψ (0, θ) = seam (Module.Ray.map A (planeRay θ))) ∧
    (∀ r θ, 0 < r → r < ε → collapse (Ψ (r, θ)) = P (polar r θ)) ∧
    ∀ r θ, -ε < r → r < 0 → collapse (Ψ (r, θ)) = Q (polar (-r) (-θ))
  /-- The collapse followed by the natural map onto the space in which `p` and `q` are one
  point is continuous. -/
  continuous_pinch : Continuous fun y => pinchMap (p : S.surface.carrier) q (collapse y)
  /-- The marked points of `S'` are the points off the seam which the collapse sends to marked
  points of `S`. -/
  mem_points_iff : ∀ y, y ∈ S'.points ↔ y ∉ Set.range seam ∧ collapse y ∈ S.points
  /-- At a marked point of `S'`, the differential of the collapse carries the ray of `S'` to the
  ray of `S` at the image point. -/
  ray_eq : ∀ (y : S'.points) (x : S.points), collapse y = x →
    ∃ D : TangentSpace (𝓡 2) (y : S'.surface.carrier) ≃ₗ[ℝ]
        TangentSpace (𝓡 2) (x : S.surface.carrier),
      (∀ v, D v = mfderiv (𝓡 2) (𝓡 2) collapse y v) ∧ Module.Ray.map D (S'.ray y) = S.ray x
  /-- The Lagrangian subgroup of `S'` is the induced subgroup `L_c`: the classes pulled back
  along `q : Σ_c → Σ'` from the classes of `Σ'` whose pull-back along `n : Σ → Σ'` lies in the
  Lagrangian subgroup of `S`. -/
  lagrangian_eq : S'.lagrangian =
    (S.lagrangian.comap
        (singularCohomologyB.map ℤ ℤ 1 (pinchMap (p : S.surface.carrier) q))).map
      (singularCohomologyB.map ℤ ℤ 1
        (⟨fun y => pinchMap (p : S.surface.carrier) q (collapse y), continuous_pinch⟩ :
          C(S'.surface.carrier, Pinch (p : S.surface.carrier) q)))

/-- The marked surface `S'` is the **glueing** of the marked surface
`S = (Σ, {p₋, p₊} ⊔ P, {v₋, v₊} ⊔ V, L)` at the ordered pair `((p₋, v₋), (p₊, v₊))` of two of
its marked points `p = p₋`, `q = p₊` with respect to the glueing map `c`: the map `c` is a
glueing map for `S` at `(p, q)`, and `S'` is the marked surface `(Σ_c, P, V, L_c)`.

That is, there are glueing data for `S`, `(p, q)`, `c` and `S'`: they exhibit the surface of
`S'` as the closed oriented surface `Σ_c` obtained by blowing up `p₋` and `p₊`, so that each
becomes a boundary circle of rays, and identifying the two circles by `c`, its marked points
and their rays as the points `P` and the rays `V`, unchanged in `Σ - {p₋, p₊} ⊂ Σ_c`, and its
Lagrangian subgroup as the induced subgroup `L_c = (q_*)⁻¹(n_*(L))`.  Every glueing map has a
glueing, `BordismB.MarkedSurface.exists_glueing_of_isGlueingMap`.

See more: standard textbooks
See more: andersen-ueno-rt-from-cft p.6
Convention: a relation: the glued surface is not built, and every marked surface with glueing data is a glueing, as the construction fixes it up to such data only; the Lagrangian subgroups are given in `H¹` by Poincaré duality, as for marked surfaces. -/
def IsGlueing (S : MarkedSurface) (p q : S.points)
    (c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier)))
    (S' : MarkedSurface) : Prop :=
  Nonempty (S.Glueing p q c S')

end MarkedSurface

end BordismB
