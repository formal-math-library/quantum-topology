import Canon.Algebra.Vertex.Conformal.Basic
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Radial quantization

This file describes two-dimensional field theories on the plane in terms of operators. The map
`z = e^{-iw}` (`CFT.cylinderToPlane`) carries the cylinder `S¹ × ℝ`, with its coordinate
`w = σ + iτ`, onto the plane without the origin. Under it the Euclidean time `τ` becomes
`log |z|` (`CFT.radialTime`), and circles around the origin are the slices of equal time. Ordering
operators in time therefore means ordering them by radius, and the correlation functions are
recovered as vacuum expectation values of products ordered in this way, taken on a Hilbert space.

## Main definitions

* `CFT.RadialQuantizationOf corr H`: the data of a radial quantization on the Hilbert space `H`
  for the theory with correlation functions `corr`.
-/

namespace CFT

/-- Let a two-dimensional theory be given by its local fields `Φ` and its correlation functions
`corr`, the value `corr [(φ₁, z₁), …, (φₙ, zₙ)]` being read as `⟨φ₁(z₁) ⋯ φₙ(zₙ)⟩`. A
**radial quantization** of the theory on the Hilbert space `H` consists of a vacuum state `|0⟩`
in `H` together with an operator `φ(z)` on `H` for each local field `φ` and each point `z`. These
are required to reproduce the correlation functions as the vacuum expectation values
`⟨0| T φ₁(z₁) ⋯ φₙ(zₙ) |0⟩`. Here `T` is time ordering for the cylinder time `τ = log |z|`
(`CFT.radialTime`), in other words radial ordering: operators are placed from left to right by
decreasing `|z|`.

See more: standard textbooks
Convention: the theory enters only through its local fields `Φ` and correlation functions `corr`, with no conformal invariance asked, so any such system is allowed; the law is asked at points `zᵢ ≠ 0` of pairwise different `|zᵢ|`, where the time order is defined. -/
structure RadialQuantizationOf {Φ : Type*} (corr : List (Φ × ℂ) → ℂ) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  /-- The state `|0⟩`, the vacuum of the theory. -/
  vacuum : H
  /-- The vacuum is normalized to length one. -/
  norm_vacuum : ‖vacuum‖ = 1
  /-- The operator `φ(z)` on `H` attached to a local field `φ` and a point `z`. -/
  op : Φ → ℂ → Module.End ℂ H
  /-- Correlation functions are vacuum expectation values of radially ordered products. -/
  corr_eq : ∀ s : List (Φ × ℂ),
    (∀ a ∈ s, a.2 ≠ 0) →
    s.Pairwise (fun a b => radialTime a.2 ≠ radialTime b.2) →
    corr s =
      inner ℂ vacuum
        (((s.mergeSort fun a b => decide (radialTime b.2 ≤ radialTime a.2)).map
          (fun a => op a.1 a.2)).prod vacuum)

end CFT
