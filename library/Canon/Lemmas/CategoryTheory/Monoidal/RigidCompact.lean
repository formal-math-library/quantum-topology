/-
The compact objects of a rigid tensor category.
-/
import Canon.CategoryTheory.Monoidal.Module.Rigid
import Canon.Lemmas.CoendAlgebra.Compact

/-!
# Compact objects and duals

## Main results

* `CategoryTheory.LFPCat.isRigid_iff_isFinitelyPresentable_iff`: the compact objects of a rigid
  tensor category are the objects with a left and a right dual.
-/

namespace CategoryTheory.LFPCat

universe w v u

/-- **A tensor category in `Pr_c` is rigid if and only if its compact objects are the objects with a
left and a right dual.**  Objects with a right dual are compact in any case, as the unit is. -/
theorem isRigid_iff_isFinitelyPresentable_iff {k : Type w} [CommRing k] (A : LFPCat.{w, v, u} k)
    [MonoidalCategory A] [LFPCat.IsTensorCategory A] : LFPCat.IsRigid A ↔
      ∀ X : A, IsFinitelyPresentable.{v} X ↔
        Nonempty (HasRightDual X) ∧ Nonempty (HasLeftDual X) := by
  refine ⟨fun h X => ⟨fun hX => ⟨?_, ?_⟩, fun ⟨⟨_⟩, _⟩ => ?_⟩, fun h X hX => ?_⟩
  · obtain ⟨⟨Y, ⟨p⟩⟩, -⟩ := h X hX
    exact ⟨{ rightDual := Y, exact := p }⟩
  · obtain ⟨-, Z, ⟨p⟩⟩ := h X hX
    exact ⟨{ leftDual := Z, exact := p }⟩
  · exact isFinitelyPresentable_of_hasRightDual X
      LFPCat.IsTensorCategory.isFinitelyPresentable_tensorUnit fun Y =>
        ((inferInstance : Pr.IsTensorCategory k A.toPr).isBilinearCocontinuous_tensor.2 Y).2.2
  · obtain ⟨⟨d⟩, ⟨e⟩⟩ := (h X).1 hX
    exact ⟨⟨_, ⟨d.exact⟩⟩, _, ⟨e.exact⟩⟩

end CategoryTheory.LFPCat
