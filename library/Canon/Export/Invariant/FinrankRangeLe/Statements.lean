import Canon.Export.Invariant.TLTensorAction
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The image of a Jones–Wenzl element on a tensor power
-/

noncomputable section

namespace Export

/-- An element of the Temperley–Lieb algebra on `n` strands at loop value `-ζ - ζ⁻¹` that every
generator `eᵢ` annihilates acts on the `n`-th tensor power of the natural module of quantum `sl₂`
with an image of dimension at most `n + 1`, over any field and for any invertible `ζ`.

Catalogue: qt-thm-w-export-finrank-range-le
Convention: annihilation is asked on the left only, `eᵢ x = 0`; elements annihilated on both sides are among these. -/
theorem finrank_range_tlTensorAction_le (k : Type*) [Field k] (ζ : kˣ) (n : ℕ)
    (x : TemperleyLieb k (-(ζ : k) - ((ζ⁻¹ : kˣ) : k)) n)
    (hx : ∀ i : Fin (n - 1), TemperleyLieb.e k _ n i * x = 0) :
    Module.finrank k (LinearMap.range (tlTensorAction ζ n x)) ≤ n + 1 := by
  sorry

end Export
