/-
From the word of a link diagram to its code on bit strings.
-/
import Canon.Bridge.Proofs.Complexity.DiagramCode
import Canon.Lemmas.Complexity.PolyFun.Forward

/-!
# The code on bit strings computed from the word of a diagram

The translation of `Canon.Bridge.Proofs.Complexity.DiagramCode` as a function on words over the
alphabet of stack machines.

## Main results

* `Complexity.exists_polyFunOn_toUnoriented_code`.
-/

namespace Complexity

/-- The code on bit strings of a diagram is computed in polynomial time from its word. -/
theorem exists_polyFunOn_toUnoriented_code :
    ∃ g, PolyFunOn (Set.range Diagram.PD.code) g ∧
      ∀ P : Diagram.PD, g P.code = P.toUnoriented.code := by
  obtain ⟨τ, hτ, hτP⟩ := Diagram.CodeBridge.exists_translation
  obtain ⟨⟨M, time, hout⟩⟩ := hτ.polyTimeComputable
  exact ⟨fun w => τ (w.flatMap Diagram.CodeBridge.letterBits),
    ((polyFun_iff.2 ⟨M, time, fun x => ⟨hout x⟩⟩).comp
      (polyFun_flatMap Diagram.CodeBridge.letterBits)).polyFunOn _, hτP⟩

end Complexity
