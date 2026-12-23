/-
Defect data with a line in one phase.
-/
import Canon.DefectTQFT.Bord.Spheres
import Canon.Lemmas.DefectTQFT.Bord.TransverseSpheres

/-!
# A line in one phase

The simplest defect data with a line: one phase, one line label without surfaces around it and
nothing else.

## Main definitions

* `DefectTQFT.SingleLine.line`: these defect data.
-/

noncomputable section

namespace DefectTQFT.SingleLine

open StratifiedComplex

/-- The labels: one phase and one line. -/
abbrev LineLabels : Fin 4 → Type
  | 3 => Unit
  | 1 => Unit
  | _ => Empty

/-- The circle of the phase around the line, for either sign. -/
def lineSphere : ∀ i : Fin 3, LineLabels i.castSucc → ℤˣ → Class LineLabels (i + 1)
  | 1, _, ε => if ε = 1 then Class.mk (circleSphere (n := 0) Fin.elim0 fun _ => ())
      else (Class.mk (circleSphere (n := 0) Fin.elim0 fun _ => ())).reverse
  | 2, x, _ => x.elim
  | 0, x, _ => x.elim

/-- The circle of the phase is a decorated sphere. -/
theorem isDefectSphere_circle :
    IsDefectSphere lineSphere (i := 1) (circleSphere (n := 0) Fin.elim0 fun _ => ()) :=
  isDefectSphere_circleSphere (L := LineLabels) lineSphere (fun x : Empty => x.elim)
    (fun x : Empty => x.elim) (fun x : Empty => x.elim) fun i => i.elim0

/-- The defect data of a line in one phase. -/
def line : DefectData.{0} 3 where
  Label := LineLabels
  adjacency := lineSphere
  adjacency_neg
    | 1, _ => rfl
    | 2, x => x.elim
    | 0, x => x.elim
  exists_isDefectSphere
    | 1, _, ε => by
      rcases Int.units_eq_one_or ε with rfl | rfl
      · exact ⟨_, rfl, isDefectSphere_circle⟩
      · exact ⟨_, rfl, isDefectSphere_circle.reverse⟩
    | 2, x, _ => x.elim
    | 0, x, _ => x.elim

end DefectTQFT.SingleLine

end
