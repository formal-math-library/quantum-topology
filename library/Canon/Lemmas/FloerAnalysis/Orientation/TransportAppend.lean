/-
Transport of orientations along a joined path.
-/
import Canon.InstantonFloer.Orientation

/-!
# Transport of orientations along a joined path
-/

open scoped ContDiff
open Set SingularInstanton

noncomputable section

namespace FloerAnalysis.Orientation

section Borders

variable {U T : Type*}

/-- A concatenation is carried along piece by piece. -/
theorem transport_append (e : T → T) (e' : U → U) (f g : Border U T) :
    (f.append g).transport e e' = (f.transport e e').append (g.transport e e') := by
  obtain ⟨m, n, ψ, Q, M⟩ := f
  obtain ⟨m', n', φ, P, N⟩ := g
  have h : (fun j => e (Fin.append ψ φ j)) = Fin.append (fun j => e (ψ j)) fun j => e (φ j) := by
    funext j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp
  show (⟨m + m', n + n', fun j => e (Fin.append ψ φ j), _, _⟩ : Border U T) = _
  rw [h]
  rfl

end Borders

end FloerAnalysis.Orientation
