import Canon.CharacterVariety.Character
import Canon.FundamentalGroup.FreeLoop

/-!
# The character of a representation evaluated at a knot

The character `χ_ρ` of a representation `ρ : π₁(M, x₀) → SL₂(ℂ)` is a function on the fundamental
group.  It also has a value at a knot `K` in `M`, a circle in `M` with no base point and no
direction: the value of `χ_ρ` at any element of `π₁(M, x₀)` freely homotopic to the knot.

## Main definition

* `CharacterVariety.knotCharacter ρ k`: the value `χ_ρ(K)` at the knot traced by the closed
  curve `k`.
-/

namespace CharacterVariety

/-- The value `χ_ρ(K)` of the character of a representation `ρ : π₁(M, x₀) → SL₂(ℂ)` at a knot
`K` in `M`, traced by a closed curve `k`: the value `χ_ρ(γ)`, the trace of the matrix `ρ γ`, at
the element `γ` of `π₁(M, x₀)` that is the class of the loop running along a path from `x₀` to
the point `k 1` of the knot, once around the knot, and back along the path.

See more: bullock-characters p.3; bullock-characters p.3
Convention: the knot is given by a parametrisation, a continuous map `k` from the unit circle, run once counterclockwise from the point `k 1`; the connecting path is the one chosen by `PathConnectedSpace.somePath`; every element of `π₁(M, x₀)` freely homotopic to `k`, in either direction, gives the same value, and so does every other injective parametrisation of the same subset of a Hausdorff `M`; `M` is any path-connected space and `k` any closed curve, the source's `M` being a compact orientable 3-manifold and `k` an embedding. -/
noncomputable def knotCharacter {M : Type*} [TopologicalSpace M] [PathConnectedSpace M] {x₀ : M}
    (ρ : FundamentalGroup M x₀ →* Matrix.SpecialLinearGroup (Fin 2) ℂ) (k : C(Circle, M)) : ℂ :=
  character ρ
    ((FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath x₀ (k 1))).symm
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (FundamentalGroup.circleLoop k))))

end CharacterVariety
