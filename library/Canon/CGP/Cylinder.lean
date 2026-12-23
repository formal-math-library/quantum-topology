/-
Mapping cylinders and degree cylinders of decorated surfaces.
-/
import Canon.CGP.DecoratedCobordism
import Canon.Manifold.Orientation.Interval
import Canon.Manifold.Orientation.Prod

/-!
# Cylinders over decorated surfaces

The cylinder `[0, 1] × S` over a decorated surface `S`, with the vertical ribbons over the marked
points and the pull-back of the class of `S`, is the identity of `S` for the gluing of decorated
cobordisms.  Reading its incoming end through a diffeomorphism gives the mapping cylinder, and
changing its class by a class of `H⁰(S; ℂ / 2ℤ)` gives the degree cylinders.

## Main definitions

* `CGP.IsCylinderMap W f ψ`: the diffeomorphism `ψ` identifies the bordism `W` with a cylinder
  whose incoming end is read through `f`.
* `CGP.verticalFigure S j`: the figure of the vertical ribbons over the marked points of `S` in
  a 3-manifold parametrised as a cylinder over `S` by `j`.
* `CGP.DecoratedCobordism.IsMappingCylinder f M`: `M` is a mapping cylinder of `f`.
* `CGP.DecoratedCobordism.IsDegreeCylinder φ M`: `M` is a degree cylinder `Id_S^φ`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Set

noncomputable section

namespace CGP

variable {r : ℕ}

/-- The diffeomorphism `ψ` identifies the bordism `W` from `M` to `N` with the cylinder
`[0, 1] × N` whose incoming end `{0} × N` is parametrised by `M` through the map `f` and whose
outgoing end `{1} × N` is `N` itself: it carries the orientation of `W` to the product of the
standard orientation of the segment and the orientation of `N`, and near the boundary it carries
the collars of `W` to the collars `(u, x) ↦ (u / (1 + 2 u), f x)` and
`(u, y) ↦ (1 - u / (1 + 2 u), y)` of the two ends of the cylinder, which are the collars of
`BordismB.cylinder`. -/
def IsCylinderMap {m : ℕ} {M N : ClosedOrientedManifold m} (W : BordismB M N)
    (f : M.carrier → N.carrier)
    (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯ (Icc (0 : ℝ) 1 × N.carrier)) : Prop :=
  W.orientation.Preserves ((Manifold.Orientation.icc 0 1).prod N.orientation) ψ ∧
    ∃ ε : ℝ, 0 < ε ∧
      (∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
        ((ψ (W.inCollar p)).1 : ℝ) = p.1.1 0 / (1 + 2 * p.1.1 0) ∧
          (ψ (W.inCollar p)).2 = f p.2) ∧
      ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
        ((ψ (W.outCollar p)).1 : ℝ) = 1 - p.1.1 0 / (1 + 2 * p.1.1 0) ∧
          (ψ (W.outCollar p)).2 = p.2

/-- The figure of the vertical ribbons over the marked points of a decorated surface `S`, in a
3-manifold `X` parametrised as a cylinder over `S` by the map `j`, where `j t x` is the point at
the height `t` over the point `x` of `S`: over each marked point `p` the segment `t ↦ j t p`, at
the heights strictly between `0` and `1`, with the colour of `p`, directed upwards, towards the
height `1`, exactly when `p` is positive, and framed by minus the tangent vector of `p` carried
along the segment (the direction and the framing vector opposite to those of the source, as in
`CGP.CobordismGraph`).  There are no coupons. -/
def verticalFigure (S : DecoratedSurface r) {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] (j : ℝ → S.surface.carrier → X) :
    ManifoldFigure r X :=
  ({z | ∃ p ∈ S.marks, ∃ t ∈ Ioo (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
    z = ⟨j t p.pt,
      (a * if p.positive then 1 else -1) •
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => j s p.pt) t 1,
      b • mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (j t) p.pt (-p.vec) +
        c • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => j s p.pt) t 1,
      p.colour⟩}, ∅)

namespace DecoratedCobordism

variable [NeZero r] {S S' : DecoratedSurface r}

/-- The decorated cobordism `M` from `S` to `S'` is a **mapping cylinder** of the diffeomorphism
`f` from the surface of `S` onto the surface of `S'`: its manifold is identified, by an
orientation-preserving diffeomorphism `ψ` which respects the collars near the boundary, with the
cylinder `[0, 1] × S'` whose incoming end is parametrised through `f` and whose outgoing end is
`S'` itself; its graph is formed by the vertical ribbons over the marked points of `S'`; its
class is the pull-back of the class of `S'` along the projection of the cylinder; and its weight
is `0`.  Such an `M` exists only if `f` preserves orientation and carries the base points, the
marked points and the class of `S` to those of `S'`.

For the identity this is the identity cylinder of `S`; for two decorated surfaces which differ
only by their Lagrangian subspaces it is the cylinder between the two Lagrangian subspaces.

See more: bcgp-non-semisimple-tqft p.13
Convention: a relation between representatives: `M` is any decorated cobordism identified with the product of the unit interval and `S'`, interval first, with the collars of `BordismB.cylinder`; the Lagrangian subspaces are not compared, which includes the source's cylinders between two Lagrangian subspaces. -/
def IsMappingCylinder (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier)
    (M : DecoratedCobordism S S') : Prop :=
  ∃ ψ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), (𝓡∂ 1).prod (𝓡 2)⟯
      (Icc (0 : ℝ) 1 × S'.surface.carrier),
    IsCylinderMap M.toBordismB f ψ ∧
    M.graph.figure =
      verticalFigure S' (fun t x => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one t, x)) ∧
    relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
      (fun x => (ψ x).2) M.cohomologyClass S'.cohomologyClass ∧
    M.weight = 0

/-- The decorated cobordism `M` from `S` to itself is a **degree cylinder** `Id_S^φ` of the
function `φ` on the components of `S`, a class of `H⁰(S; ℂ / 2ℤ)`: its manifold is identified
with the cylinder `[0, 1] × S`, by an orientation-preserving diffeomorphism `ψ` which respects
the collars near the boundary; its graph is formed by the vertical ribbons over the marked
points; its weight is `0`; and its class is `π^* ω + ∂φ`, where `π^* ω` is the pull-back of the
class of `S` along the projection and `∂φ` takes the value `0` on every closed curve and the
value `φ i` on the vertical path over the `i`-th base point, from the incoming to the outgoing
end.

See more: bcgp-non-semisimple-tqft p.13
Convention: a relation between representatives; a class of `H⁰(S; ℂ / 2ℤ)` is given by its values on the components of `S`, in their order; the segment is the first factor and the collars of the model are those of `BordismB.cylinder`. -/
def IsDegreeCylinder (φ : Fin S.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (M : DecoratedCobordism S S) : Prop :=
  ∃ ψ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), (𝓡∂ 1).prod (𝓡 2)⟯
      (Icc (0 : ℝ) 1 × S.surface.carrier),
    IsCylinderMap M.toBordismB id ψ ∧
    M.graph.figure =
      verticalFigure S (fun t x => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one t, x)) ∧
    M.weight = 0 ∧
    ∃ c : relativeCohomology ℤ ↥(M.graph.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        M.graph.basePoints 1,
      relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
        (fun x => (ψ x).2) c S.cohomologyClass ∧
      (∀ (y : ↥(M.graph.support)ᶜ) (γ : Path y y),
        relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ
          (M.cohomologyClass - c) = 0) ∧
      ∀ (i : Fin S.numComponentsB) (y₀ y₁ : ↥(M.graph.support)ᶜ) (h₀ : y₀ ∈ M.graph.basePoints)
        (h₁ : y₁ ∈ M.graph.basePoints) (γ : Path y₀ y₁),
        (∀ t : unitInterval, (γ t : M.toBordismB.carrier) = ψ.symm (t, S.base i)) →
        relativeCohomology.evalPath ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ h₀ h₁ γ
          (M.cohomologyClass - c) = φ i

end DecoratedCobordism

end CGP
