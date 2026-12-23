/-
Dual families for a row of colours with a projective one.
-/
import Canon.DGGPR.Proofs.CuttingAlgebra
import Canon.DGGPR.Proofs.Spanning.Neck.CouponFigure
import Canon.Lemmas.ModifiedTrace.ProjectiveTrace
import Canon.Lyubashenko.Proofs.Contraction.Slices

/-!
# Rows with a projective colour

The projective objects are an ideal that contains the duals of its members, so the object of a row
of signed colours is projective as soon as one colour is, and the modified trace has dual
families on it: the colours of the coupons of the neck step.

## Main results

* `DGGPR.Spanning.isProjective_lineObj`: the object of a row with a projective colour.
* `DGGPR.Spanning.isProjective_rowObj`: the same for the object that the coupons of a cut see.
* `DGGPR.Spanning.exists_row_dualFamily`: dual families on it.
-/

open CategoryTheory MonoidalCategory TensorCat Canon Canon.SlicedTangle
open Lyubashenko.Contraction

noncomputable section

universe w v u

namespace DGGPR.Spanning

section Projective

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The right dual of a projective object is projective, as a retract of a product with it. -/
theorem isProjective_rightDual {X : C} (hX : isProjective C X) : isProjective C (Xᘁ : C) := by
  have hI := ModifiedTrace.isIdeal_isProjective (C := C)
  have := hI.1
  have h : isProjective C (((Xᘁ : C) ⊗ X) ⊗ (Xᘁ : C)) := (hI.2 _ _ (hI.2 X (Xᘁ : C) hX).2).1
  exact (isProjective C).prop_of_retract
    { i := (ρ_ (Xᘁ : C)).inv ≫ (Xᘁ : C) ◁ η_ X (Xᘁ : C) ≫ (α_ _ _ _).inv
      r := ε_ X (Xᘁ : C) ▷ (Xᘁ : C) ≫ (λ_ _).hom
      retract := by simp } h

/-- The object of a row of signed colours, one of them projective, is projective. -/
theorem isProjective_lineObj (s : List (TangleEnd C)) (h : ∃ a ∈ s, Projective a.1) :
    isProjective C (lineObj s) := by
  have hI := ModifiedTrace.isIdeal_isProjective (C := C)
  induction s with
  | nil => simp at h
  | cons a s ih =>
    obtain ⟨b, hb, hP⟩ := h
    rcases List.mem_cons.1 hb with rfl | hb
    · refine (hI.2 _ _ ?_).1
      obtain ⟨X, o⟩ := b
      cases o
      · exact isProjective_rightDual hP
      · exact hP
    · exact (hI.2 _ _ (ih ⟨b, hb, hP⟩)).2

/-- The object of a row of coupon ends with a projective colour is projective. -/
theorem isProjective_rowObj (s : List (C × Bool)) (h : ∃ a ∈ s, Projective a.1) :
    isProjective C (rowObj s) := by
  have hI := ModifiedTrace.isIdeal_isProjective (C := C)
  have hcol : ∀ a : C × Bool, Projective a.1 → isProjective C (endColour a) := by
    rintro ⟨X, o⟩ hX
    cases o
    · exact isProjective_rightDual hX
    · exact hX
  induction s with
  | nil => simp at h
  | cons a s ih =>
    obtain ⟨b, hb, hP⟩ := h
    match s, ih with
    | [], _ => exact (List.mem_singleton.1 hb) ▸ hcol b hP
    | c :: s, ih =>
      rcases List.mem_cons.1 hb with rfl | hb
      · exact (hI.2 _ _ (hcol b hP)).1
      · exact (hI.2 _ _ (ih ⟨b, hb, hP⟩)).2

end Projective

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C]

/-- Dual families of morphisms from and to the unit on a row with a projective colour. -/
theorem exists_row_dualFamily (hC : TensorCat.IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C))
    (hu : IsDistinguishedInvertible (𝟙_ C)) {θ : 𝟭 C ≅ 𝟭 C}
    {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t) (ht0 : t ≠ 0)
    (row : List (C × Bool)) (h : ∃ a ∈ row, Projective a.1) :
    ∃ (n : ℕ) (x : Module.Basis (Fin n) k (𝟙_ C ⟶ rowObj row))
      (y : Fin n → (rowObj row ⟶ 𝟙_ C)),
      ∀ a b, t ⟨rowObj row, isProjective_rowObj row h⟩ (y a ≫ x b) = if a = b then 1 else 0 :=
  exists_dualFamily hC h1 hu ht ht0 ⟨rowObj row, isProjective_rowObj row h⟩

end DGGPR.Spanning

end
