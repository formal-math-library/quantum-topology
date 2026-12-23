/-
Functions of the number of chords respect the four-term relations.
-/
import Canon.ChordDiagram.Space
import Canon.Lemmas.ChordDiagram.Order

/-!
# Functions of the number of chords

The four diagrams of a four-term relation have the same number of chords. Hence a linear map on
the free module on the chord diagrams whose value at a diagram depends only on the number of its
chords vanishes on the four-term relations
(`ChordDiagram.fourTerm_le_ker_linearCombination_order`), and so induces a linear map on the space
of chord diagrams.
-/

namespace ChordDiagram

open Finsupp

/-- The four diagrams of a four-term relation have the same number of chords: a linear map on the
free module on the chord diagrams on `k` circles whose value at a diagram is a function `g` of the
number of its chords vanishes on the four-term relations. -/
theorem fourTerm_le_ker_linearCombination_order (R : Type*) [CommRing R] (k : ℕ) {M : Type*}
    [AddCommGroup M] [Module R M] (g : ℕ → M) :
    fourTerm R k ≤ LinearMap.ker
      (Finsupp.linearCombination R fun D : OnCircles k => g D.order) := by
  refine Submodule.span_le.mpr ?_
  rintro x ⟨w, a, b, c₁, c₂, i₁, i₂, k₁, k₂, k₃, k₄, h₁, h₂, -, rfl⟩
  have hi₁ : i₁ < (w c₁).length := (List.getElem?_eq_some_iff.mp h₁).1
  have hi₂ : i₂ < (w c₂).length := (List.getElem?_eq_some_iff.mp h₂).1
  have horder : ∀ (c : Fin k) (i : ℕ) (_ : i ≤ (w c).length) (h : IsCode (insertAt w c i b)),
      (OnCircles.mk _ h).order = ((flat w).length + 1) / 2 := fun c i hi h => by
    rw [OnCircles.order_mk, ← length_flat, length_flat_insertAt w c hi]
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  simp only [map_sub, map_add, Finsupp.linearCombination_single, one_smul]
  rw [horder c₁ i₁ hi₁.le k₁, horder c₁ (i₁ + 1) hi₁ k₂, horder c₂ i₂ hi₂.le k₃,
    horder c₂ (i₂ + 1) hi₂ k₄]
  abel

end ChordDiagram
