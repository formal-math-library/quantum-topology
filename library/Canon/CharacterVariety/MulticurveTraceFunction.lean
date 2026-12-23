import Canon.CharacterVariety.Character
import Canon.FundamentalGroup.FreeLoop
import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# The trace function of a multicurve

Let `G` be `SU(2)` or `SL₂(ℂ)`, or any group with a homomorphism to `SL₂(ℂ)`, and let `M` be a
space with fundamental group `π`.  An element `t` of `π` gives the function `χ_t` sending a
representation `ρ : π → G` to `-tr (ρ t)`.  A multicurve in `M`, a finite union of closed curves
`C_1, …, C_n`, gives the product `f = χ_{t_1} ⋯ χ_{t_n}`, where `t_i` is an element of `π`
freely homotopic to `C_i`.

## Main definition

* `CharacterVariety.multicurveTraceFunction ι x₀ C`: the trace function of the multicurve with
  components `C i`.
-/

namespace CharacterVariety

/-- The trace function `f_{γ,G}` of a multicurve `γ` in a path-connected space `M` with base
point `x₀`, for a group `G` with a homomorphism `ι` to `SL₂(ℂ)`: the multicurve has the closed
curves `C i` as components, and the function sends a representation `ρ : π₁(M, x₀) → G` to the
product over the components of the numbers `χ_{t_i}(ρ) = -tr (ρ t_i)`, where `t_i` is the class
of the loop running along a path from `x₀` to the point `C i 1`, once around `C i`, and back
along the path, and the trace is that of the matrix `ι (ρ t_i)`.

See more: charles-marche-multicurves p.3
See more: charles-marche-multicurves p.4
See more: charles-marche-multicurves p.1; charles-marche-multicurves p.3 ; charles-marche-multicurves p.4
Convention: the source's `G` is `SU(2)` or `SL₂(ℂ)`, with `ι` the inclusion or the identity; the function is given on the representations and is constant on conjugacy classes, the standard equivalent form of a function on the quotient `Hom(π, G)/G`; a multicurve is given by a finite family of parametrised closed curves, continuous maps from the unit circle, and the function depends neither on the numbering, nor on the directions, nor on the curves within their free homotopy classes; the connecting paths are those chosen by `PathConnectedSpace.somePath`, and every `t_i` freely homotopic to `C i` gives the same function; the empty multicurve gives the constant `1`; `M` is any path-connected space, the source's being a manifold. -/
noncomputable def multicurveTraceFunction {G : Type*} [Group G]
    (ι : G →* Matrix.SpecialLinearGroup (Fin 2) ℂ) {M : Type*} [TopologicalSpace M]
    [PathConnectedSpace M] (x₀ : M) {κ : Type*} [Fintype κ] (C : κ → C(Circle, M)) :
    (FundamentalGroup M x₀ →* G) → ℂ :=
  fun ρ => ∏ i, -character (ι.comp ρ)
    ((FundamentalGroup.fundamentalGroupMulEquivOfPath
        (PathConnectedSpace.somePath x₀ (C i 1))).symm
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (FundamentalGroup.circleLoop (C i)))))

end CharacterVariety
