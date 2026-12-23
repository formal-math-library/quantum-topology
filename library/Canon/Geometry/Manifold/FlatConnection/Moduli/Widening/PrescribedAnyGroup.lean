import Canon.Geometry.Manifold.FlatConnection.Moduli
import Mathlib.GroupTheory.SpecificGroups.Dihedral


namespace FlatConnection.PrescribedAnyGroup

open DihedralGroup

theorem nonempty_prescribed_dihedral :
    ConjClasses.mk (r (-2) : DihedralGroup 0) ≠ ConjClasses.mk 1 ∧
      Nonempty (PrescribedHolonomyModuli 1 (DihedralGroup 0) (ConjClasses.mk (r (-2)))) := by
  have e : surfaceWord 1 = [((0, 0), true), ((0, 1), true), ((0, 0), false), ((0, 1), false)] :=
    rfl
  refine ⟨fun h => ?_, ⟨Quotient.mk _ ⟨fun x => if x.2 = 0 then sr 0 else r 1, ?_⟩⟩⟩
  · rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_one_left] at h
    exact absurd h (by decide)
  · show ConjClasses.mk _ = _
    rw [FreeGroup.lift_mk, e]
    exact congrArg ConjClasses.mk (by decide)

theorem not_compact_dihedral :
    ¬ @CompactSpace (DihedralGroup 0) ⊥ ∧ Infinite (DihedralGroup 0) := by
  let _ : TopologicalSpace (DihedralGroup 0) := ⊥
  have : DiscreteTopology (DihedralGroup 0) := ⟨rfl⟩
  exact ⟨fun _ => @not_finite (DihedralGroup 0) _ finite_of_compact_of_discrete, inferInstance⟩

end FlatConnection.PrescribedAnyGroup
