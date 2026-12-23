import Canon.Geometry.Manifold.Bordism.Higher.CylindricalFibre

namespace Bordism.CylindricalFibreSanity

/-- The axis `ℝ × {0}` is cylindrical over `ℝ` with fibre `{0}`; the lemma gives the fibre as a
closed subset of `ℝ^{Unit}`, cut from it by a closed set. -/
theorem fibre_subset_isClosed_axis :
    ({0} : Set (Unit → ℝ)) ⊆ Set.univ ∧
      ∃ C : Set (Unit → ℝ), IsClosed C ∧ ({0} : Set (Unit → ℝ)) = C ∩ Set.univ := by
  refine IsCylindricalOver.fibre_subset_isClosed (A₁ := Unit) (M₁ := Set.univ)
    (W := {x : Unit ⊕ Unit → ℝ | (fun b => x (.inr b)) = 0}) (U := Set.univ) ?_ ?_ ?_
    ⟨0, trivial⟩ ?_
  · intro x _
    exact ⟨trivial, trivial⟩
  · refine ⟨{x : Unit ⊕ Unit → ℝ | (fun b => x (.inr b)) = 0}, ?_, ?_⟩
    · exact isClosed_eq (continuous_pi fun b => continuous_apply (Sum.inr b)) continuous_const
    · ext x
      exact ⟨fun h => ⟨h, trivial, trivial⟩, fun h => h.1⟩
  · exact ⟨Set.univ, isOpen_univ, (Set.univ_inter _).symm⟩
  · intro x _
    exact Iff.rfl

end Bordism.CylindricalFibreSanity
