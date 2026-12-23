import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-!
# Exact functors that detect degrees

A triangulated functor between categories with t-structures that respects both of them and detects
zero objects detects the degrees of objects.

## Main results

* `CategoryTheory.Triangulated.le_obj_of_le_zero`: upper bounds are a matter of degree zero.
* `CategoryTheory.Triangulated.le_obj_iff_of_exact`: upper bounds are detected.
* `CategoryTheory.Triangulated.ge_obj_iff_of_exact`: lower bounds are detected.
-/

namespace CategoryTheory.Triangulated

open Category Limits Pretriangulated

variable {B Y : Type*} [Category* B] [Category* Y] [Preadditive B] [Preadditive Y]
  [HasZeroObject B] [HasZeroObject Y] [HasShift B ℤ] [HasShift Y ℤ]
  [∀ n : ℤ, (shiftFunctor B n).Additive] [∀ n : ℤ, (shiftFunctor Y n).Additive]
  [Pretriangulated B] [Pretriangulated Y] {t : TStructure B} {s : TStructure Y} {q : B ⥤ Y}
  [q.CommShift ℤ]

/-- A functor that commutes with shifts keeps upper bounds if it keeps the bound zero. -/
theorem le_obj_of_le_zero (h : ∀ M, t.le 0 M → s.le 0 (q.obj M)) (M : B) (n : ℤ)
    (hM : t.le n M) : s.le n (q.obj M) :=
  have : s.IsLE ((q.obj M)⟦n⟧) 0 := ⟨(s.le 0).prop_of_iso ((q.commShiftIso n).app M)
    (h _ (t.le_shift n n 0 (by lia) _ hM))⟩
  (s.isLE_of_shift (q.obj M) n n 0).le

variable [q.IsTriangulated] (hle : ∀ M n, t.le n M → s.le n (q.obj M))
  (hge : ∀ M n, t.ge n M → s.ge n (q.obj M)) (hq : ∀ M, IsZero (q.obj M) → IsZero M)

include hle hge hq

/-- **A conservative exact functor detects upper bounds.** -/
theorem le_obj_iff_of_exact (M : B) (n : ℤ) : s.le n (q.obj M) ↔ t.le n M := by
  refine ⟨fun h => ?_, hle M n⟩
  obtain ⟨X, Z, hX, hZ, f, g, d, hT⟩ := t.exists_triangle M n (n + 1) rfl
  have hT' := q.map_distinguished _ hT
  obtain ⟨e, he⟩ := Triangle.yoneda_exact₃ _ hT' (𝟙 _) ((comp_id _).trans
    (s.zero_of_isLE_of_isGE (q.map g) n (n + 1) (by lia) ⟨h⟩ ⟨hge _ _ hZ⟩))
  have he₀ : e = 0 := s.zero_of_isLE_of_isGE e (n - 1) (n + 1) (by lia)
    ⟨s.le_shift n 1 (n - 1) (by lia) _ (hle _ _ hX)⟩ ⟨hge _ _ hZ⟩
  have hz : IsZero Z := hq _ ((IsZero.iff_id_eq_zero _).2
    (he.trans ((congrArg (_ ≫ ·) he₀).trans comp_zero)))
  have : IsIso f := (Triangle.isZero₃_iff_isIso₁ _ hT).1 hz
  exact (t.le n).prop_of_iso (asIso f) hX

/-- **A conservative exact functor detects lower bounds.** -/
theorem ge_obj_iff_of_exact (M : B) (n : ℤ) : s.ge n (q.obj M) ↔ t.ge n M := by
  refine ⟨fun h => ?_, hge M n⟩
  obtain ⟨X, Z, hX, hZ, f, g, d, hT⟩ := t.exists_triangle M (n - 1) n (by lia)
  have hT' := q.map_distinguished _ (inv_rot_of_distTriang _ hT)
  obtain ⟨e, he⟩ := Triangle.coyoneda_exact₂ _ hT' (𝟙 _) ((id_comp _).trans
    (s.zero_of_isLE_of_isGE (q.map f) (n - 1) n (by lia) ⟨hle _ _ hX⟩ ⟨h⟩))
  have he₀ : e = 0 := s.zero_of_isLE_of_isGE e (n - 1) (n + 1) (by lia) ⟨hle _ _ hX⟩
    ⟨hge _ _ (t.ge_shift n (-1) (n + 1) (by lia) _ hZ)⟩
  have hz : IsZero X := hq _ ((IsZero.iff_id_eq_zero _).2
    (he.trans ((congrArg (· ≫ _) he₀).trans zero_comp)))
  have : IsIso g := (Triangle.isZero₁_iff_isIso₂ _ hT).1 hz
  exact (t.ge n).prop_of_iso (asIso g).symm hZ

end CategoryTheory.Triangulated
