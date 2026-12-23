import Canon.CobordismLow.Structured.Proofs.Stage.Fields

/-!
# The tower of stages

From a subdiagram hereditary in all directions the stages in the directions `0, 1, …` form a
tower.  Its `j`th member is hereditary from the direction `j` on and the first member includes
locally in every other one.

## Main definitions

* `CobordismLow.Stage.stageTower Y j`: the tower.

## Main results

* `CobordismLow.Stage.isLocal_le_stageTower`.
-/

open Canon.Bordism HigherCat
open CobordismLow.Opens (fieldBord)

noncomputable section

namespace CobordismLow.Stage

variable {n : ℕ} {D : FieldType n}

/-- The tower of stages: the member after `j` is the next stage in the direction `j`, for `j < n`,
and the tower is constant from `n` on. -/
def stageTower (Y : Local.Sub (fieldBord D)) : ℕ → Local.Sub (fieldBord D)
  | 0 => Y
  | j + 1 => if h : j < n then nextStage (stageTower Y j) ⟨j, h⟩ else stageTower Y j

variable {Y : Local.Sub (fieldBord D)}

/-- A member of the tower below `n` is followed by its next stage. -/
theorem stageTower_succ {j : ℕ} (hj : j < n) :
    stageTower Y (j + 1) = nextStage (stageTower Y j) ⟨j, hj⟩ :=
  dif_pos hj

/-- The members of the tower are hereditary from their direction on. -/
theorem isHereditary_stageTower (hY : IsHereditary Y 0) :
    ∀ j ≤ n, IsHereditary (stageTower Y j) j
  | 0, _ => hY
  | j + 1, hj => by
    rw [stageTower_succ hj]
    exact isHereditary_nextStage (i := ⟨j, hj⟩)

/-- The first member lies in the others. -/
theorem le_stageTower (hY : IsHereditary Y 0) : ∀ j ≤ n, Y ≤ stageTower Y j
  | 0, _ => fun _ _ _ h ↦ h
  | j + 1, hj => by
    rw [stageTower_succ hj]
    exact fun _ _ _ h ↦ le_nextStage (i := ⟨j, hj⟩) (isHereditary_stageTower hY j (by omega)) _
      (le_stageTower hY j (by omega) _ h)

/-- The first member includes locally in the others. -/
theorem isLocal_le_stageTower (hY : IsHereditary Y 0) :
    ∀ j, (hj : j ≤ n) → Local.IsLocal (Local.Sub.homOfLE (le_stageTower hY j hj))
  | 0, hj => by
    have : CategoryTheory.IsIso (Local.Sub.homOfLE (le_stageTower hY 0 hj)) :=
      inferInstanceAs (CategoryTheory.IsIso (CategoryTheory.CategoryStruct.id Y.toDiagram))
    exact Local.isLocal_of_isIso _
  | j + 1, hj => by
    have hs := isHereditary_stageTower hY j (Nat.le_of_succ_le hj)
    have h := (isLocal_le_stageTower hY j (Nat.le_of_succ_le hj)).comp
      (isLocal_le_nextStage (i := ⟨j, hj⟩) hs)
    have key : ∀ {Z : Local.Sub (fieldBord D)} (_ : nextStage (stageTower Y j) ⟨j, hj⟩ = Z)
        (hle : Y ≤ Z), Local.IsLocal (Local.Sub.homOfLE hle) := by
      rintro _ rfl hle
      exact h
    exact key (stageTower_succ hj).symm _

end CobordismLow.Stage
