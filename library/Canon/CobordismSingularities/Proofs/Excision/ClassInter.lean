import Canon.CobordismSingularities.Proofs.Excision.Class

/-!
# Classes cut down by a condition at single parameters

A hereditary subdiagram in which membership is decided at single parameters cuts a class of
families for excision down to such a class: for instance the configurations without a stratum of
top depth inside all configurations.

## Main results

* `CobordismSingularities.Excision.IsExcisionClass.inter`.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow.Opens (fieldBord)

namespace CobordismSingularities.Excision

open CobordismLow

variable {n : ℕ} {D : FieldType n} {Z C : Local.Sub (fieldBord D)}

/-- **Intersection.** A class of families intersected with a hereditary subdiagram decided at
single parameters is a class of families. -/
theorem IsExcisionClass.inter (hZ : IsExcisionClass Z) (hC : Stage.IsHereditary C 0)
    (hpoint : ∀ {d : Local.Index n} {l : ℕ} (x : ((fieldBord D).obj d) _⦋l⦌),
      (∀ s : Canon.TopologicalSimplex l, C.Mem ((Stage.fieldPullbacks D).pull
        (ContinuousMap.const (Canon.TopologicalSimplex 0) s) x)) → C.Mem x) :
    IsExcisionClass (Local.Sub.inter C Z) where
  pull u _ h := ⟨Tower.mem_pull_of_isHereditary hC u h.1, hZ.pull u h.2⟩
  trim r _ h := ⟨Tower.isTrimClosed_of_isHereditary hC r h.1, hZ.trim r h.2⟩
  insert h hσ := ⟨hC _ _ _ ((Stage.isPiece_insertFam h).mono (Nat.zero_le _)) hσ.1,
    hZ.insert h hσ.2⟩
  local_parameter x h := by
    refine ⟨hpoint x fun s ↦ ?_, hZ.local_parameter x fun s ↦ ?_⟩
    · obtain ⟨O, -, hs, hu⟩ := h s
      exact (hu _ (by rintro _ ⟨_, rfl⟩; exact hs)).1
    · obtain ⟨O, hO, hs, hu⟩ := h s
      exact ⟨O, hO, hs, fun u hu' ↦ (hu u hu').2⟩
  horn ρ x h := by
    let P := Stage.fieldPullbacks D
    refine ⟨hpoint _ fun s ↦ ?_, hZ.horn ρ x fun s ↦ let ⟨j, hj, ht⟩ := h s; ⟨j, hj.2, ht⟩⟩
    obtain ⟨j, hj, t, ht⟩ := h s
    have h₁ := Tower.mem_pull_of_isHereditary hC
      (ContinuousMap.const (Canon.TopologicalSimplex 0) t) hj.1
    rw [← P.pull_map, P.pull_pull, ContinuousMap.comp_const] at h₁
    rw [P.pull_pull, ρ.comp_const, ht]
    exact h₁

end CobordismSingularities.Excision
