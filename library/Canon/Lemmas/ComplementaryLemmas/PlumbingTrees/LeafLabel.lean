import Canon.Lemmas.Plumbing.BlowUpLabel

/-!
# The labels of a plumbing tree with a new leaf

A blow-up at the end of a new edge changes the label of a spinᶜ structure at the new vertex and at
its neighbour only, in one of two ways, which stand for the same structure.
-/

open Plumbing Plumbing.Graph

namespace ComplementaryLemmas.LeafLabel

/-- For a new leaf at the vertex `v` the label `b` becomes `b + ε` at `v` and `-ε` at the leaf,
with either sign `ε`. -/
theorem isBlowUpLabel_blowUpVertex {s : ℕ} {Γ : Graph s} {b : Fin s → ℤ} (hb : Γ.IsSpinCLabel b)
    (v : Fin s) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    Γ.IsBlowUpLabel (Γ.blowUpVertex v) b (Fin.snoc (Function.update b v (b v + ε)) (-ε)) := by
  obtain ⟨hold, hcol, hrow, hnew⟩ := linkingMatrix_blowUpVertex Γ v
  obtain ⟨hd, hdv, hde⟩ := degree_of_blowUp_leaf hold hcol hrow hnew
  refine isBlowUpLabel_of_sameSpinCLabel hold hcol hrow hnew (.inl ⟨v, rfl⟩) hb (fun i => ?_)
    ⟨0, ?_⟩
  · refine Fin.lastCases ?_ (fun w => ?_) i
    · rw [Fin.snoc_last, hde]
      obtain rfl | rfl := hε <;> decide
    · have h := hb w
      rw [Fin.snoc_castSucc]
      rcases eq_or_ne w v with rfl | hw
      · rw [Function.update_self, hdv]
        simp only [Int.ModEq] at h ⊢
        push_cast
        omega
      · rwa [Function.update_of_ne hw, hd w hw]
  · ext w
    rcases eq_or_ne w v with rfl | hw
    · simp
    · simp [hw]

end ComplementaryLemmas.LeafLabel
