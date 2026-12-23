import Canon.CharacterVariety.TraceAlgebra
import Canon.FundamentalGroup.FreeLoop
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The trace function of a closed curve

For a path-connected space `M` with base point `x₀`, every closed curve `γ` in `M`, a continuous
map from the circle with no condition at the base point, defines a complex-valued function on the
set of representations `π₁(M, x₀) →* SL₂(ℂ)`: join `x₀` to the curve by a path, read the curve as
an element of `π₁(M, x₀)` and take the trace of its image.

## Main definition

* `CharacterVariety.loopTraceFunction x₀ γ`: the trace function of the closed curve `γ`.
-/

namespace CharacterVariety

open Matrix

/-- The trace function `tr_γ` of a closed curve `γ` in a path-connected space `M` with base point
`x₀`: the function on the representations `ρ : π₁(M, x₀) →* SL₂(ℂ)` that sends `ρ` to the trace
of the matrix `ρ g`, where `g` is the class of the loop based at `x₀` that runs along a path
from `x₀` to the point `γ 1` of the curve, once around the curve, and back along the path.

See more: bullock-characters p.3
See more: bullock-characters p.5
Convention: a closed curve is a continuous map from the unit circle, run once counterclockwise from the point `γ 1`; for a curve through `x₀` the value at `ρ` is the trace of `ρ` at the class of the curve; the connecting path is the one chosen by `PathConnectedSpace.somePath`, and another path gives the same function; `M` is any path-connected space. -/
noncomputable def loopTraceFunction {M : Type*} [TopologicalSpace M] [PathConnectedSpace M]
    (x₀ : M) (γ : C(Circle, M)) :
    (FundamentalGroup M x₀ →* SpecialLinearGroup (Fin 2) ℂ) → ℂ :=
  traceFun SpecialLinearGroup.coeMonoidHom
    ((FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath x₀ (γ 1))).symm
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (FundamentalGroup.circleLoop γ))))

end CharacterVariety
