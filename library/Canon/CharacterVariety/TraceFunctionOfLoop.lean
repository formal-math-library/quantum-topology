import Canon.CharacterVariety.Character
import Canon.FundamentalGroup.FreeLoop

/-!
# The trace function of a loop on the set of characters

For a path-connected space `M` with base point `x₀`, the set `X(M)` of the `SL₂(ℂ)`-characters
of `π₁(M, x₀)` carries, for every element `γ` of `π₁(M, x₀)`, the trace function `t_γ`, which
sends the character of `ρ` to the trace of `ρ γ`.  A closed curve `c` in `M`, with no condition
at the base point and no preferred direction, has a trace function too: that of any element of
`π₁(M, x₀)` freely homotopic to `c`.

## Main definition

* `CharacterVariety.traceFunctionOfLoop x₀ c`: the trace function of the closed curve `c`.
-/

namespace CharacterVariety

/-- The trace function `t_c` of a closed curve `c` in a path-connected space `M` with base point
`x₀`, a complex function on the set `X(M)` of the `SL₂(ℂ)`-characters of `π₁(M, x₀)`: the trace
function `t_γ` of the element `γ` of `π₁(M, x₀)` that is the class of the loop running along a
path from `x₀` to the point `c 1` of the curve, once around the curve, and back along the path.
It sends the character of a representation `ρ` to the trace of the matrix `ρ γ`.

See more: detcherry-kalfagianni-sikora-small-manifolds p.14
See more: bullock-characters p.3
See more: chesebro-closed-surfaces-character-varieties p.8; detcherry-kalfagianni-sikora-small-manifolds p.14 ; bullock-characters p.3
Convention: a closed curve is a continuous map from the unit circle, run once counterclockwise from the point `c 1`; for a curve that is a loop at `x₀` this is the trace function of the class of the loop; the connecting path is the one chosen by `PathConnectedSpace.somePath`, and every element freely homotopic to the curve, in either direction, gives the same function; `M` is any path-connected space, the source's being a 3-manifold. -/
noncomputable def traceFunctionOfLoop {M : Type*} [TopologicalSpace M] [PathConnectedSpace M]
    (x₀ : M) (c : C(Circle, M)) : characterSet (FundamentalGroup M x₀) → ℂ :=
  traceFunction
    ((FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath x₀ (c 1))).symm
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (FundamentalGroup.circleLoop c))))

end CharacterVariety
