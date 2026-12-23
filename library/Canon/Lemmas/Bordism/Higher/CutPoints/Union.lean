import Canon.Lemmas.Bordism.Higher.CutPoints.Wide

/-!
# Framed bordisms cut transversally within some distance of the cut points

The conditions on cut points and graphs that depend on a positive distance are joined to the
condition that one of them holds.

## Main definition

* `HigherBord.CutCondition.union C`: one of the conditions `C w` with `w > 0` holds.
-/

namespace HigherBord.CutCondition

variable {n d : ℕ}

/-- The condition that one of the conditions `C w` with `w > 0` holds. -/
def union (C : ℝ → CutCondition n d) : CutCondition n d where
  Holds p := ∃ w > 0, (C w).Holds p
  spatial f _ := fun ⟨w, hw, h⟩ => ⟨w, hw, (C w).spatial f h⟩
  reindex g _ := fun ⟨w, hw, h⟩ => ⟨w, hw, (C w).reindex g h⟩
  gamma f _ := fun ⟨w, hw, h⟩ => ⟨w, hw, (C w).gamma f h⟩

end HigherBord.CutCondition
