/-
The natural action on the localised coordinate ring of a quiver.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.NaturalAction

/-!
# The natural action on `O(M_fr(Q, d)°)`

## Main results

* `QuantumGroup.QuiverFrobenius.isNaturalAction_framedAction`: `framedAction` is natural.
-/

noncomputable section

universe u v

open SourceTargetQuiver

namespace QuantumGroup.QuiverFrobenius

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] [Fintype Q.I₁] {d : Q.I₀ → ℕ}

/-- `framedAction` is the natural action on `FramedCoordinateRing`. -/
theorem isNaturalAction_framedAction :
    IsNaturalAction (FramedCoordinateRing.gen ℂ Q d) (framedAction (Q := Q) (d := d)) := by
  obtain ⟨hh, he, hf⟩ := isNaturalAction_naturalAction (Q := Q) (d := d)
  refine ⟨fun w x i j μ => ?_, fun w x i j p => ?_, fun w x i j p => ?_⟩
  · rw [← toFramed_gen, framedAction_toFramed, hh, map_smul]
  · rw [← toFramed_gen, framedAction_toFramed, he, map_sub]
    congr 1 <;> split_ifs <;> simp [toFramed_gen]
  · rw [← toFramed_gen, framedAction_toFramed, hf, map_sub]
    congr 1 <;> split_ifs <;> simp [toFramed_gen]

end QuantumGroup.QuiverFrobenius

end
