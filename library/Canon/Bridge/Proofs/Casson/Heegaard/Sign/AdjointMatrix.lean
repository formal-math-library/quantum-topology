import Canon.Lemmas.Casson.Sign.AdjointMatrix
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Transverse.Relator

/-!
# The coordinates of `su(2)` of the other part of the library

The other part of the library's coordinates on `su(2)` are those of this one.

## Main results

* `Casson.HeegaardSign.ofCoords_eq`, `Casson.HeegaardSign.toCoords_eq`
-/

noncomputable section

open Matrix

namespace Casson.HeegaardSign

/-- The two names of the matrix of `su(2)` with given coordinates. -/
theorem ofCoords_eq (s : Fin 3 → ℝ) :
    Canon.CharacterVariety.ofCoords s = SU2Rep.su2Mat (s 0) (s 1) (s 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Canon.CharacterVariety.ofCoords, SU2Rep.su2Mat]

/-- The two names of the coordinates on `su(2)`. -/
theorem toCoords_eq (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Canon.CharacterVariety.toCoords X = fun t => SU2Rep.su2CoordLin t X := by
  funext t
  fin_cases t <;> rfl

end Casson.HeegaardSign

end
