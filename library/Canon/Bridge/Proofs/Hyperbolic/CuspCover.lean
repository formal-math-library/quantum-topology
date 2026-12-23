import Canon.Bridge.Proofs.Hyperbolic.FiniteVolume
import Canon.Bridge.Proofs.JSJ.LimitSet

/-!
# Cusp covers of complete structures of finite volume

The group of a complete structure on an orientable space consists of Poincaré extensions, so
finite volume gives a cusp cover.

## Main result

* `Hyperbolic.CompleteStructure.exists_cuspCover`
-/

noncomputable section

open MeasureTheory
open scoped MatrixGroups

namespace Hyperbolic.CompleteStructure

variable {X : Type*} [TopologicalSpace X]

/-- The group of a structure on an orientable space consists of Poincaré extensions. -/
theorem exists_toIsometryEquiv_eq (S : CompleteStructure X)
    (hX : Canon.IsOrientableManifold 3 X) (γ : otherGroup S.Γ) :
    ∃ A : SL(2, ℂ), Canon.UpperHalfSpace3.toIsometryEquiv A = γ.1 :=
  (S.isUniformizingGroup.exists_eq_toIsometryEquiv hX γ.2).imp fun _ e => e.symm

/-- A complete structure of finite volume on an orientable space has a cusp cover. -/
theorem exists_cuspCover (S : CompleteStructure X) (hX : Canon.IsOrientableManifold 3 X)
    (hS : S.volume < ⊤) : ∃ κ : Type, Finite κ ∧ Nonempty (Canon.CuspCover (otherGroup S.Γ) κ) := by
  obtain ⟨s, -, hs, hsf⟩ := S.exists_isFundamentalDomain_ne_top hS
  exact S.isUniformizingGroup.exists_cuspCover_of_measure_ne_top
    (S.exists_toIsometryEquiv_eq hX) hs hsf

end Hyperbolic.CompleteStructure

end
