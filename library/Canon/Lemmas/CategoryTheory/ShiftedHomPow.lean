import Canon.Lemmas.CategoryTheory.Triangulated.CompactThick
import Mathlib.CategoryTheory.Shift.ShiftedHom

/-!
# Powers of endomorphisms of any degree

An endomorphism `φ : X ⟶ X⟦m⟧` has powers `X ⟶ X⟦n * m⟧`, and steps `X⟦n * m⟧ ⟶ X⟦(n + 1) * m⟧`
whose composites are its powers.  A functor that kills a power kills as many steps anywhere.

## Main definitions

* `CategoryTheory.ShiftedHom.pow`
* `CategoryTheory.ShiftedHom.step`

## Main results

* `CategoryTheory.ShiftedHom.map_pow`
* `CategoryTheory.ShiftedHom.pow_eq_zero_of_stepTo`
* `CategoryTheory.ShiftedHom.map_stepTo_step_eq_zero`
-/

open CategoryTheory Limits
open CategoryTheory.Triangulated.CompactThick

noncomputable section

namespace CategoryTheory.ShiftedHom

variable {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ] {X : C} {m : ℤ}

/-- The powers of an endomorphism of any degree. -/
def pow (φ : ShiftedHom X X m) (n : ℕ) : ShiftedHom X X (n * m) :=
  n.rec (motive := fun n => ShiftedHom X X (n * m)) (mk₀ _ (by simp) (𝟙 X))
    fun _ ψ => ψ.comp φ (by push_cast; ring)

theorem pow_zero (φ : ShiftedHom X X m) : φ.pow 0 = mk₀ _ (by simp) (𝟙 X) := rfl

theorem pow_succ (φ : ShiftedHom X X m) (n : ℕ) :
    φ.pow (n + 1) = (φ.pow n).comp φ (by push_cast; ring) := rfl

/-- An endomorphism of any degree on the shifts by its multiples. -/
def step (φ : ShiftedHom X X m) (n : ℕ) : X⟦(n * m : ℤ)⟧ ⟶ X⟦((n + 1 : ℕ) * m : ℤ)⟧ :=
  ShiftedHom.comp (𝟙 (X⟦(n * m : ℤ)⟧) : ShiftedHom (X⟦(n * m : ℤ)⟧) X (n * m)) φ
    (by push_cast; ring)

variable (F : C ⥤ D) [F.CommShift ℤ]

/-- Functors that commute with shifts keep powers. -/
theorem map_pow (φ : ShiftedHom X X m) (n : ℕ) : (φ.pow n).map F = (φ.map F).pow n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, map_mk₀, F.map_id]
  | succ n ih => rw [pow_succ, pow_succ, map_comp, ih]

/-- A functor with shifts kills a morphism of some degree if it kills it as a morphism. -/
theorem map_eq_zero_iff [Preadditive D] {Y : C} {a : ℤ} (f : ShiftedHom X Y a) :
    f.map F = 0 ↔ F.map f = 0 :=
  ⟨fun h => (cancel_mono ((F.commShiftIso a).hom.app Y)).1 (h.trans Limits.zero_comp.symm),
    fun h => (congrArg (· ≫ _) h).trans Limits.zero_comp⟩

variable [Preadditive C]

/-- Repeated steps are powers. -/
theorem stepTo_step (φ : ShiftedHom X X m) (a n : ℕ) :
    stepTo (fun n : ℕ => X⟦(n * m : ℤ)⟧) φ.step a (a + n) =
      ShiftedHom.comp (𝟙 (X⟦(a * m : ℤ)⟧) : ShiftedHom (X⟦(a * m : ℤ)⟧) X (a * m)) (φ.pow n)
        (by push_cast; ring) := by
  induction n with
  | zero => exact (stepTo_self _ _ a).trans (comp_mk₀_id _ _ _).symm
  | succ n ih =>
    refine (stepTo_comp _ φ.step (Nat.le_add_right a n)).symm.trans ?_
    rw [ih, pow_succ, ← comp_assoc _ _ φ (show (n : ℤ) * m + a * m = (a + n : ℕ) * m by
      push_cast; ring) _ (by push_cast; ring)]
    exact congrArg (_ ≫ ·) (Category.id_comp _)

/-- If finitely many steps from the start vanish, the power does. -/
theorem pow_eq_zero_of_stepTo [∀ n : ℤ, (shiftFunctor C n).Additive] {φ : ShiftedHom X X m}
    {n : ℕ} (h : stepTo (fun n : ℕ => X⟦(n * m : ℤ)⟧) φ.step 0 n = 0) : φ.pow n = 0 := by
  have h₁ : ∀ n', n' = n → stepTo (fun n : ℕ => X⟦(n * m : ℤ)⟧) φ.step 0 n' = 0 := by
    rintro _ rfl
    exact h
  have h₂ := (stepTo_step φ 0 n).symm.trans (h₁ _ (Nat.zero_add n))
  rw [ShiftedHom.comp, Category.id_comp] at h₂
  exact (shiftFunctor C ((0 : ℕ) * m : ℤ)).map_injective
    (((cancel_mono _).1 (h₂.trans Limits.zero_comp.symm)).trans (Functor.map_zero _ _ _).symm)

/-- A functor that kills a power of an endomorphism of some degree kills so many steps. -/
theorem map_stepTo_step_eq_zero [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]
    {φ : ShiftedHom X X m} {n : ℕ} (h : (φ.map F).pow n = 0) (a : ℕ) :
    F.map (stepTo (fun n : ℕ => X⟦(n * m : ℤ)⟧) φ.step a (a + n)) = 0 := by
  rw [stepTo_step, ← map_eq_zero_iff, map_comp, map_pow, h, comp_zero]

end CategoryTheory.ShiftedHom

end
