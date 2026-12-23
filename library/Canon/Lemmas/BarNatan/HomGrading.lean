/-
Categories with graded groups of morphisms as categories with internal direct sums.
-/
import Canon.Lemmas.GradedModule.Internal
import Canon.Topology.Knot.Khovanov.BarNatan.Grading

/-!
# Graded groups of morphisms

A preadditive category has graded groups of morphisms when each of them is the internal direct sum
of its parts, degrees add up under composition and identities have degree zero.

## Main results

* `CategoryTheory.HomGrading.existsUnique_iff`: the gradings with given parts.
-/

namespace CategoryTheory.HomGrading

/-- **Graded groups of morphisms.**  Subgroups `D X Y d` of the groups of morphisms of a category
are the parts of a grading, of exactly one, if and only if each group of morphisms is their internal
direct sum, degrees add up under composition and identities have degree `0`. -/
theorem existsUnique_iff {C : Type*} [Category C] [Preadditive C]
    {D : ∀ X Y : C, ℤ → AddSubgroup (X ⟶ Y)} : (∃! G : HomGrading C, G.homDeg = D) ↔
      (∀ X Y, DirectSum.IsInternal (D X Y)) ∧ (∀ (X Y Z : C) (f : X ⟶ Y) (g : Y ⟶ Z) (a b : ℤ),
        f ∈ D X Y a → g ∈ D Y Z b → f ≫ g ∈ D X Z (a + b)) ∧ ∀ X, 𝟙 X ∈ D X X 0 := by
  simp only [GradedModule.isInternal_addSubgroup_iff]
  constructor
  · rintro ⟨G, rfl, -⟩
    exact ⟨fun X Y => ⟨G.iSupIndep_homDeg X Y, G.iSup_homDeg X Y⟩,
      fun _ _ _ _ _ _ _ => G.comp_mem, G.id_mem⟩
  · rintro ⟨h, hc, hi⟩
    refine ⟨⟨D, fun X Y => (h X Y).1, fun X Y => (h X Y).2, hc _ _ _ _ _ _ _, hi⟩, rfl, ?_⟩
    rintro ⟨⟩ rfl
    rfl

end CategoryTheory.HomGrading
