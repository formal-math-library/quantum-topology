/-
The degree cylinder of a decorated surface with respect to a class of degree zero.
-/
import Canon.CGP.Cylinder

/-!
# The degree cylinder of a decorated surface

Let `S` be a decorated surface and `φ` a class of `H⁰(S; ℂ / 2ℤ)`.  The degree cylinder
`Id_S^φ` is the cylinder `S × [0, 1]`, from `S` to itself, with the vertical ribbons over the
marked points, the weight `0`, and the class `π^* ω + ∂φ`: the pull-back of the class `ω` of
`S` along the projection, changed by the coboundary of `φ`.  A morphism of the category of
decorated cobordisms is a decorated cobordism up to diffeomorphism, and the degree cylinder is
given here by the decorated cobordisms that represent it.  The conditions on a representative
are written out; they are those of the relation `CGP.DecoratedCobordism.IsDegreeCylinder`.

## Main definitions

* `CGP.DecoratedSurface.degreeCylinder S φ`: the degree cylinder `Id_S^φ`, as the set of the
  decorated cobordisms from `S` to itself that represent it.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Set

namespace CGP

namespace DecoratedSurface

variable {r : ℕ} [NeZero r]

/-- The **degree cylinder** `Id_S^φ` of the decorated surface `S` with respect to the class
`φ` of `H⁰(S; ℂ / 2ℤ)`, as the set of the decorated cobordisms `M` from `S` to itself that
represent it:

* the manifold of `M` is the cylinder `S × [0, 1]`, its two ends being `S` through the
  identity, at the heights `0` and `1`;
* its graph is formed by the vertical ribbons over the marked points of `S`;
* its class is `π^* ω + ∂φ`, where `π^* ω` is the pull-back of the class `ω` of `S` along the
  projection of the cylinder, and `∂φ` is the class that vanishes on every closed curve and
  takes the value `φ i` on the vertical path over the `i`-th base point of `S`, from the
  incoming end to the outgoing end;
* its weight, the integer of the decorated cobordism, is `0`.

See more: bcgp-non-semisimple-tqft p.13
See more: bcgp-non-semisimple-tqft p.14
See more: bcgp-non-semisimple-tqft p.13
See more: bcgp-non-semisimple-tqft p.14
Convention: the degree cylinder is given by the set of its representatives, any two of which are diffeomorphic; a class of `H⁰(S; ℂ / 2ℤ)` is given by its values on the components of `S`, in the order of their base points; the cylinder is identified with `Icc 0 1 × S`, interval first. -/
def degreeCylinder (S : DecoratedSurface r)
    (φ : Fin S.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    Set (DecoratedCobordism S S) :=
  {M | ∃ ψ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), (𝓡∂ 1).prod (𝓡 2)⟯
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
          (M.cohomologyClass - c) = φ i}

end DecoratedSurface

end CGP
