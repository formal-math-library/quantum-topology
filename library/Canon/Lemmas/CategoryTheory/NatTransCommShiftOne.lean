import Canon.Lemmas.CategoryTheory.CommShiftOfOne

/-!
# Transformations compatible with the shift by one

A transformation of functors that commute with shifts by integers is compatible with all shifts
if it is compatible with the shift by one.

## Main results

* `CategoryTheory.NatTrans.CommShift.of_one`
-/

namespace CategoryTheory.NatTrans

open Category

variable {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D} {τ : F ⟶ G}

/-- Compatibility with a shift can be cancelled. -/
theorem CommShiftCore.of_add {A : Type*} [AddGroup A] [HasShift C A] [HasShift D A]
    [F.CommShift A] [G.CommShift A] {a b : A} (hb : CommShiftCore τ b)
    (h : CommShiftCore τ (a + b)) : CommShiftCore τ a where
  shift_comm := by
    ext X
    apply (shiftFunctor D b).map_injective
    have h₁ := h.shift_app_comm τ X
    have h₂ := (shiftFunctorAdd D a b).inv.naturality (τ.app X)
    dsimp at h₂ ⊢
    rw [F.commShiftIso_add, G.commShiftIso_add, Functor.CommShift.isoAdd_hom_app,
      Functor.CommShift.isoAdd_hom_app, assoc, assoc, assoc, ← h₂, ← τ.naturality_assoc,
      cancel_epi, ← assoc, ← assoc, ← assoc, ← assoc, cancel_mono, assoc, assoc] at h₁
    have h₃ := (cancel_epi _).1 (h₁.trans (hb.shift_app_comm_assoc τ _ _).symm)
    simpa using h₃

variable [HasShift C ℤ] [HasShift D ℤ] [F.CommShift ℤ] [G.CommShift ℤ]

/-- A transformation compatible with the shift by one is compatible with all shifts. -/
theorem CommShift.of_one (h : CommShiftCore τ (1 : ℤ)) : CommShift τ ℤ :=
  .of_core fun a => by
    induction a using Int.induction_on with
    | zero => exact .zero ℤ
    | succ n ih => exact ih.add h
    | pred n ih => exact .of_add h (by rwa [sub_add_cancel])

end CategoryTheory.NatTrans
