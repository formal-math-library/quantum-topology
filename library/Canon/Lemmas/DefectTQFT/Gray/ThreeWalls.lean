/-
Defect data with three walls meeting in a line.
-/
import Canon.Lemmas.DefectTQFT.Bord.TransverseSpheres

/-!
# Three walls around a line

Three walls separate three phases around a line; one of them is oriented against the other two.
Their order around the line is the smallest in which a rotation differs from the reverse.

## Main definitions

* `DefectTQFT.ThreeWalls.data`: these defect data.
* `DefectTQFT.ThreeWalls.letters`: the word of the line.
-/

noncomputable section

namespace DefectTQFT.ThreeWalls

open StratifiedComplex

/-- The labels: three phases, three walls and a line. -/
abbrev Labels : Fin 4 → Type
  | 3 => Fin 3
  | 2 => Fin 3
  | 1 => Unit
  | _ => Empty

/-- The phases before the walls in their orientation. -/
def src : Labels 2 → Labels 3 := (![2, 1, 1] : Fin 3 → Fin 3)

/-- The phases behind the walls in their orientation. -/
def tgt : Labels 2 → Labels 3 := (![0, 0, 2] : Fin 3 → Fin 3)

/-- The walls met along the circle around the line, with the signs of their points. -/
def walls : Fin 3 → Labels 2 × ℤˣ :=
  ![((0 : Fin 3), 1), ((1 : Fin 3), -1), ((2 : Fin 3), 1)]

/-- The phases met along the circle around the line. -/
def phases (i : ℕ) : Labels 3 :=
  (⟨i % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3)

/-- The spheres around the line and around the walls. -/
def sphere : ∀ i : Fin 3, Labels i.castSucc → ℤˣ → Class Labels (i + 1)
  | 2, y, ε => if ε = 1 then Class.mk (twoPointSphere (src y) (tgt y))
      else (Class.mk (twoPointSphere (src y) (tgt y))).reverse
  | 1, _, ε => if ε = 1 then Class.mk (circleSphere walls phases)
      else (Class.mk (circleSphere walls phases)).reverse
  | 0, x, _ => x.elim

theorem isDefectSphere_circle : IsDefectSphere sphere (i := 1) (circleSphere walls phases) :=
  isDefectSphere_circleSphere (L := Labels) sphere (wall := walls) (region := phases) src tgt
    (fun _ => rfl) fun i => by
    fin_cases i <;> exact ⟨rfl, rfl⟩

/-- The defect data of three walls around a line. -/
def data : DefectData.{0} 3 where
  Label := Labels
  adjacency := sphere
  adjacency_neg
    | 1, _ => rfl
    | 2, _ => rfl
    | 0, x => x.elim
  exists_isDefectSphere
    | 1, _, ε => by
      rcases Int.units_eq_one_or ε with rfl | rfl
      · exact ⟨_, rfl, isDefectSphere_circle⟩
      · exact ⟨_, rfl, isDefectSphere_circle.reverse⟩
    | 2, y, ε => by
      rcases Int.units_eq_one_or ε with rfl | rfl
      · exact ⟨_, rfl, isDefectSphere_twoPointSphere sphere (src y) (tgt y)⟩
      · exact ⟨_, rfl, (isDefectSphere_twoPointSphere sphere (src y) (tgt y)).reverse⟩
    | 0, x, _ => x.elim

/-- The walls against the orientation of the circle, with the signs opposite to those of their
points. -/
def letters : List (Labels 2 × ℤˣ) :=
  [((2 : Fin 3), -1), ((1 : Fin 3), 1), ((0 : Fin 3), -1)]

end DefectTQFT.ThreeWalls

end
