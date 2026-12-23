/-
Bordisms that avoid the intervals of the first two directions as closed cells and paths of them.
-/
import Canon.Lemmas.FusionFieldTheory.Closed.AvoidingCells

/-!
# Bordisms between the intervals of the first two directions

A simplex of bordisms of the level of the objects of the closed cells of dimension two whose
points lie strictly between the two intervals of each of the first two directions has empty
faces there. A vertex of this kind is a closed cell, and a path is a path of closed cells.

## Main results

* `FusionFieldTheory.IsBetween.avoidsIntervals`: its points avoid the intervals, so
  `FusionFieldTheory.exists_closedPath_of_avoids` applies to a path.
* `FusionFieldTheory.hasUnitFaces_of_between`: a vertex is a closed cell.
-/

open Bundle Set CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace

noncomputable section

namespace FusionFieldTheory

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {n : ℕ}

/-- The points of a simplex at the level of the objects lie strictly between the intervals of
the first two directions. -/
def IsBetween {l : ℕ} (p : (((PBordStrGamma F E n (1 + 2)).obj (1 : ℕ)).obj
    (op (loopIndex 2 (zeroIndex 1)))) _⦋l⦌) : Prop :=
  ∀ y ∈ GraphInf.support F E (p.1.2 0), ∀ i : Fin 3, (i : ℕ) < 2 →
    (p.1.1 i).b 0 y.2.2 < y.2.1 i ∧ y.2.1 i < (p.1.1 i).a (Fin.last _) y.2.2

/-- A simplex between the intervals avoids them. -/
theorem IsBetween.avoidsIntervals {l : ℕ} {p : (((PBordStrGamma F E n (1 + 2)).obj (1 : ℕ)).obj
      (op (loopIndex 2 (zeroIndex 1)))) _⦋l⦌} (hp : IsBetween p) : AvoidsIntervals p := by
  intro y hy i hi j
  obtain ⟨hb, ha⟩ := hp y hy i hi
  have hlen : (loopIndex 2 (zeroIndex 1) i).len = 1 := by
    fin_cases i
    · rfl
    · rfl
    · exact absurd hi (by simp)
  rcases (show (j : ℕ) = 0 ∨ (j : ℕ) = (loopIndex 2 (zeroIndex 1) i).len by
    have h : (j : ℕ) < (loopIndex 2 (zeroIndex 1) i).len + 1 := j.2
    omega) with hj | hj
  · obtain rfl : j = 0 := Fin.ext hj
    exact Or.inr hb.le
  · obtain rfl : j = Fin.last _ := Fin.ext hj
    exact Or.inl ha.le

/-- A vertex between the intervals is a closed cell. -/
theorem hasUnitFaces_of_between {p : (((PBordStrGamma F E n (1 + 2)).obj (1 : ℕ)).obj
      (op (loopIndex 2 (zeroIndex 1)))) _⦋0⦌} (hp : IsBetween p) :
    closedCells.HasUnitFaces 2 (PBordStrGamma F E n (1 + 2)) (zeroIndex 1) p :=
  hasUnitFaces_of_avoids hp.avoidsIntervals

end FusionFieldTheory
