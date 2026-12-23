import Canon.CobordismSingularities.Structured.Proofs.Collar.Shadow

/-!
# Frames with a link

A frame of the deepest bundle is linked when the link over it has a point.  Over the other frames
a collar family has no stratum next to the deepest one, so identifications with the links give
collar families only for classes over linked frames.

## Main definitions

* `CobordismSingularities.Collar.IsLinked X f`: the link over the frame is not empty.

## Main results

* `CobordismSingularities.Collar.isLinked_smul_iff`: rotations keep this.
-/

open Set
open CobordismSingularities.Structured.Excision (ConfigShape)

namespace CobordismSingularities.Collar

variable {n k : ℕ} (X : ConfigShape n (k + 1))

/-- The link of the deepest stratum over a frame has a point. -/
def IsLinked (f : X.Frame (Fin.last k).succ) : Prop :=
  ∃ j, (X.link (Fin.last k) f j).Nonempty

/-- Rotations keep linked frames. -/
theorem isLinked_smul_iff (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)
    (f : X.Frame (Fin.last k).succ) : IsLinked X (g • f) ↔ IsLinked X f := by
  have key : ∀ (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) f,
      IsLinked X f → IsLinked X (g • f) := fun g f ⟨j, x, hx⟩ ↦
    ⟨j, _, X.mem_link_smul (Fin.last k) f j g x.1 x.2 hx⟩
  refine ⟨fun h ↦ ?_, key g f⟩
  have := key g⁻¹ _ h
  rwa [inv_smul_smul] at this

end CobordismSingularities.Collar
