/-
The sign of the relabelling that switches two crossings.
-/
import Canon.ClarkMorrisonWalker.StepEntry

/-!
# The sign of a switch of two crossings

The relabelling that switches the order of a pair of crossings, and leaves the order of all other
pairs, acts by `-1` on the states which resolve both crossings in the disoriented way and by `1` on
the others.
-/

open BarNatan

namespace ClarkMorrisonWalker

variable {X Y : OrientedTangleDiagram []} {e : Fin X.numCrossings ≃ Fin Y.numCrossings}
  {i j : Fin X.numCrossings}

open scoped Classical in
/-- **The sign of a switch**: `-1` if both crossings are resolved in the disoriented way, else `1`. -/
theorem relabelSign_switch (hij : i < j) (h : ∀ c d, c < d → (e d < e c ↔ c = i ∧ d = j))
    (a : Fin X.numCrossings → Bool) :
    relabelSign e a = if IsDisoriented X a i ∧ IsDisoriented X a j then -1 else 1 := by
  have hs : {p : Fin X.numCrossings × Fin X.numCrossings | decide (IsDisoriented X a p.1) = true ∧
      decide (IsDisoriented X a p.2) = true ∧ p.1 < p.2 ∧ e p.2 < e p.1} =
        if IsDisoriented X a i ∧ IsDisoriented X a j then {(i, j)} else ∅ := by
    ext ⟨c, d⟩
    have hcd : c < d ∧ e d < e c ↔ c = i ∧ d = j :=
      ⟨fun h' => (h c d h'.1).1 h'.2, by rintro ⟨rfl, rfl⟩; exact ⟨hij, (h _ _ hij).2 ⟨rfl, rfl⟩⟩⟩
    split_ifs with h' <;> simp only [Set.mem_ofPred_eq, decide_eq_true_eq, hcd] <;> aesop
  refine (congrArg (fun s => (-1 : ℤ) ^ Set.ncard s) hs).trans ?_
  split_ifs <;> simp

end ClarkMorrisonWalker
