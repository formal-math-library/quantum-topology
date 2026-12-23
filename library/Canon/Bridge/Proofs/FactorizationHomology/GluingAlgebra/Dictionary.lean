import Canon.AlgebraicTopology.FactorizationHomology.GluingPattern
import Canon.Bridge.Proofs.FactorizationHomology.GluingAlgebra.CoendDictionary
import Canon.Bridge.Proofs.FactorizationHomology.Pattern.Basic
import Canon.Lemmas.CoendAlgebra.Crossing
import Canon.Other.Proofs.FactorizationHomology.GluingPattern
import Canon.Other.Proofs.Lemmas.Category.Pattern.Algebra

/-!
# Coend algebras and gluing patterns in the two parts of the library

The crossings prescribed by a gluing pattern for a coend algebra are those that the translated
pattern prescribes for the translated algebra; gluing patterns differ only in the name of the type
of the feet.

* `FactorizationHomology.Bridge.isCrossing_crossing`: the prescribed crossings agree.
-/

open CategoryTheory MonoidalCategory
open CategoryTheory.BraidedCategory (CoendAlgebra)

universe v u

noncomputable section

namespace FactorizationHomology.Bridge

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

variable {n : ℕ} (A : CoendAlgebra C) [∀ X : C, (tensorLeft X).IsLeftAdjoint]

/-- The linked crossing of a coend algebra is that of its translation. -/
theorem isLinkedCrossing_linkedCrossing :
    Canon.IsLinkedCrossing (coendToOther A) A.linkedCrossing :=
  fun V W _ _ => A.ι_linkedCrossing_hom V W

/-- The nested crossing of a coend algebra is that of its translation. -/
theorem isNestedCrossing_nestedCrossing :
    Canon.IsNestedCrossing (coendToOther A) A.nestedCrossing :=
  fun V W _ _ => A.ι_nestedCrossing_hom V W

/-- The crossing of two different handles is the one that the translated pattern prescribes. -/
theorem isCrossing_crossing (P : GluingPattern n) {i j : Fin n} (h : i ≠ j) :
    (ofPattern P).IsCrossing (coendToOther A) i j
      (P.crossing A.linkedCrossing A.nestedCrossing i j) := by
  have hi := P.lt i
  have hj := P.lt j
  have h₁ : P.foot (.inl i) ≠ P.foot (.inl j) := fun e => h (Sum.inl.inj (P.foot.injective e))
  have h₂ : P.foot (.inr i) ≠ P.foot (.inr j) := fun e => h (Sum.inr.inj (P.foot.injective e))
  have h₃ : P.foot (.inl i) ≠ P.foot (.inr j) := fun e =>
    Sum.inl_ne_inr (P.foot.injective e)
  have h₄ : P.foot (.inr i) ≠ P.foot (.inl j) := fun e =>
    Sum.inr_ne_inl (P.foot.injective e)
  unfold Canon.GluingPattern.IsCrossing GluingPattern.crossing
  rw [dif_pos ⟨i.2, j.2⟩]
  simp only [Fin.eta]
  split_ifs with c₁ c₂ c₃ c₄ c₅ c₆
  · exact Or.inl ⟨c₁, _, isLinkedCrossing_linkedCrossing A, rfl⟩
  · exact Or.inr (Or.inl ⟨c₂, _, isLinkedCrossing_linkedCrossing A, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨⟨c₃.1, c₃.2.2⟩, _, isNestedCrossing_nestedCrossing A, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨⟨c₄.1, c₄.2.2⟩, _, isNestedCrossing_nestedCrossing A, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c₅.2.1, rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c₆.2.1, rfl⟩))))
  · exfalso
    omega

end FactorizationHomology.Bridge

end
