import Canon.Braid.LabelledClosure
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Braid.ClosedBraid.WellDefined
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.TrefoilChiral
import Canon.Lemmas.ReshetikhinTuraev.ClosedBraidLinking

/-!
# The handedness and the numbering of labelled closures

The right trefoil is a labelled closure of three positive crossings on two strands and the left
trefoil of three negative ones, and neither is one of the other word, whatever the slot. For
`σ₀²` on
three strands the linking numbers tell the numberings of the components apart.
-/

open scoped Manifold

namespace Braid

/-- The right trefoil is a labelled closure of `σ₀³`. -/
theorem exists_isLabelledClosure_rightTrefoil :
    ∃ f : Fin 1 → Fin 2, IsLabelledClosure
      ([(0, true), (0, true), (0, true)] : List (Fin (2 - 1) × Bool)) f Knot.rightTrefoil := by
  obtain ⟨L, hL, hiso⟩ := ClosedBraid.exists_isClosedBraid_isotopic_leftTrefoil
  obtain ⟨f, hf⟩ := hL.mirror
  exact ⟨f, L.mirror, hf, hiso.map _ _ _ _⟩

/-- The left trefoil is a labelled closure of `σ₀⁻³`. -/
theorem exists_isLabelledClosure_leftTrefoil :
    ∃ f : Fin 1 → Fin 2, IsLabelledClosure
      ([(0, false), (0, false), (0, false)] : List (Fin (2 - 1) × Bool)) f Knot.leftTrefoil := by
  obtain ⟨L, ⟨f, hf⟩, hiso⟩ := ClosedBraid.exists_isClosedBraid_isotopic_leftTrefoil
  exact ⟨f, L, hf, hiso⟩

/-- The left trefoil is no labelled closure of `σ₀³`. -/
theorem not_isLabelledClosure_cube_leftTrefoil (f : Fin 1 → Fin 2) :
    ¬ IsLabelledClosure ([(0, true), (0, true), (0, true)] : List (Fin (2 - 1) × Bool)) f
      Knot.leftTrefoil := by
  rintro ⟨L, hL, hiso⟩
  obtain ⟨g, L', hL', hiso'⟩ := exists_isLabelledClosure_rightTrefoil
  have h : IsClosure (BraidGroup.mk 2 (FreeGroup.mk [(0, true), (0, true), (0, true)]))
      Knot.leftTrefoil := ⟨_, L, rfl, ⟨f, hL⟩, hiso⟩
  exact Knot.not_isotopic_leftTrefoil_rightTrefoil
    (Knot.Link.equivalent_iff_isotopic.1 (h.equivalent ⟨_, L', rfl, ⟨g, hL'⟩, hiso'⟩))

/-- For `σ₀²` on three strands the components through the slots `0`, `1`, `2` in this order form
a labelled closure that is none with the last two slots exchanged. -/
theorem exists_isLabelledClosure_not_swap :
    ∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 3,
      IsLabelledClosure ([(0, true), (0, true)] : List (Fin (3 - 1) × Bool)) ![0, 1, 2] L ∧
        ¬ IsLabelledClosure ([(0, true), (0, true)] : List (Fin (3 - 1) × Bool)) ![0, 2, 1] L := by
  let w : List (Fin (3 - 1) × Bool) := [(0, true), (0, true)]
  have hf : ∀ k : Fin 3, ∃! c : Fin 3, (strandPerm w).SameCycle (![0, 1, 2] c) k := fun k => by
    have h1 : strandPerm w = 1 := by decide
    have hid : ∀ c : Fin 3, ![0, 1, 2] c = c := by decide
    simp only [h1, hid, Equiv.Perm.sameCycle_one, existsUnique_eq]
  have hL := ClosedBraid.isClosedBraidFrom_closedBraid w ![0, 1, 2] hf
  refine ⟨ClosedBraid.closedBraid w ![0, 1, 2] hf, ⟨_, hL, Knot.Link.IsotopicB.refl _⟩, ?_⟩
  rintro ⟨L', hL', hiso⟩
  have h := hiso.linkingNumber_eq 0 1
  rw [ReshetikhinTuraev.linkingNumber_eq_linkingMatrix hL' (by decide),
    ReshetikhinTuraev.linkingNumber_eq_linkingMatrix hL (by decide)] at h
  revert h
  decide

end Braid
