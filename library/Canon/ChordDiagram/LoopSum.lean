/-
The sum of the complexified spaces of chord diagrams on numbered loops.
-/
import Canon.ChordDiagram.Space
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# The space `Ω` of chord diagrams on numbered loops

Le and Murakami write `Ω_n` for the space of chord diagrams whose support is `n` numbered loops,
a rational vector space, and `Ω` for the direct sum of the complexified spaces `Ω_n ⊗ ℂ` over all
`n ≥ 0`. The closure of a braid on `n` strands, decorated with chords, is a chord diagram on as
many loops as the permutation of the braid has cycles, so the closures of the braids on all
numbers of strands take their values in `Ω`.

## Main definitions

* `ChordDiagram.LoopSum`: the space `Ω`.
* `ChordDiagram.LoopSum.of n D`: the class in `Ω` of a chord diagram `D` on `n` numbered loops.
-/

noncomputable section

open scoped TensorProduct DirectSum

namespace ChordDiagram

/-- The space `Ω` of chord diagrams on numbered loops: the direct sum, over all numbers `n ≥ 0`
of loops, of the complexifications `Ω_n ⊗ ℂ` of the spaces `Ω_n` of chord diagrams on `n`
numbered loops. Here `Ω_n` is `ChordDiagram.Space ℚ n`, the rational vector space spanned by the
chord diagrams on `n` numbered oriented circles modulo the four-term relations.

See more: le-murakami-universal-vk p.23
See more: le-murakami-universal-vk p.23
Convention: `Ω_n` is the space of chord diagrams of Le and Murakami whose support is `n` numbered oriented circles, the rational vector space `ChordDiagram.Space ℚ n` of all degrees, not completed; its complexification `Ω_n ⊗ ℂ` is written `ℂ ⊗[ℚ] Ω_n`. -/
def LoopSum : Type :=
  ⨁ n : ℕ, ℂ ⊗[ℚ] Space ℚ n
deriving AddCommGroup, Module ℂ

/-- The class in `Ω` of a chord diagram on `n` numbered loops: the class of the diagram in `Ω_n`,
taken in the complexification `Ω_n ⊗ ℂ`, the summand of index `n` of `Ω`. -/
def LoopSum.of (n : ℕ) (D : OnCircles n) : LoopSum :=
  DirectSum.of (fun n => ℂ ⊗[ℚ] Space ℚ n) n (1 ⊗ₜ[ℚ] Space.of ℚ D)

end ChordDiagram

end
