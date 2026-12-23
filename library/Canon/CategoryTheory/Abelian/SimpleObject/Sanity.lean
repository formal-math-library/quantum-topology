/-
Tests for simple objects of an abelian category.
-/
import Canon.CategoryTheory.Abelian.SimpleObject
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.ZMod.Basic

/-!
# Tests for simple objects of an abelian category

Agreement with Mathlib's `CategoryTheory.Simple` and with simple modules; the line `ℚ` and the
group `ℤ/3` as simple objects; the zero module, the plane `ℚ²` and the group `ℤ/4`, which is
indecomposable, as objects that are not simple; invariance under isomorphism and Schur's lemma.
-/

namespace CategoryTheory.Abelian.SimpleObjectSanity

open CategoryTheory Limits

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The notion agrees with Mathlib's `CategoryTheory.Simple`, which asks that a monomorphism into
the object be an isomorphism exactly when it is not zero. -/
theorem isSimpleObject_iff_simple (X : C) : IsSimpleObject X ↔ Simple X := by
  constructor
  · rintro ⟨h0, h⟩
    have h1 : Nontrivial (Subobject X) := Subobject.nontrivial_of_not_isZero h0
    have h2 : IsSimpleOrder (Subobject X) := ⟨h⟩
    exact simple_of_isSimpleOrder_subobject X
  · intro h
    exact ⟨Simple.not_isZero X, fun S => eq_bot_or_eq_top S⟩

/-- An object is simple exactly when its lattice of subobjects is a simple order: it has exactly
two elements, the least and the greatest. -/
theorem isSimpleObject_iff_isSimpleOrder (X : C) :
    IsSimpleObject X ↔ IsSimpleOrder (Subobject X) := by
  rw [isSimpleObject_iff_simple, simple_iff_subobject_isSimpleOrder]

/-- A zero object is not simple. -/
theorem not_isSimpleObject_of_isZero {X : C} (h : IsZero X) : ¬ IsSimpleObject X :=
  fun hX => hX.1 h

/-- Simplicity is invariant under isomorphism. -/
theorem isSimpleObject_of_iso {X Y : C} (e : X ≅ Y) (hY : IsSimpleObject Y) :
    IsSimpleObject X := by
  rw [isSimpleObject_iff_simple] at hY ⊢
  exact Simple.of_iso e

/-- Schur's lemma: a morphism between simple objects that is not zero is an isomorphism. -/
theorem isIso_of_isSimpleObject {X Y : C} (hX : IsSimpleObject X) (hY : IsSimpleObject Y)
    {f : X ⟶ Y} (hf : f ≠ 0) : IsIso f := by
  rw [isSimpleObject_iff_simple] at hX hY
  exact isIso_of_hom_simple hf

/-- A monomorphism into a simple object is zero or an isomorphism. -/
theorem eq_zero_or_isIso_of_mono {X Y : C} (hX : IsSimpleObject X) (f : Y ⟶ X) [Mono f] :
    f = 0 ∨ IsIso f := by
  rcases hX.2 (Subobject.mk f) with h | h
  · exact Or.inl (Subobject.mk_eq_bot_iff_zero.mp h)
  · exact Or.inr ((Subobject.isIso_iff_mk_eq_top f).mpr h)

/-- In the category of modules over a ring, the simple objects are the simple modules. -/
theorem isSimpleObject_moduleCat_iff (R : Type u) [Ring R] (M : Type v) [AddCommGroup M]
    [Module R M] : IsSimpleObject (ModuleCat.of R M) ↔ IsSimpleModule R M := by
  rw [isSimpleObject_iff_simple, simple_iff_isSimpleModule]

/-- The line `ℚ` is a simple object of the category of rational vector spaces. -/
theorem isSimpleObject_rat : IsSimpleObject (ModuleCat.of ℚ ℚ) := by
  rw [isSimpleObject_moduleCat_iff]
  infer_instance

/-- The zero vector space is not a simple object. -/
theorem not_isSimpleObject_punit : ¬ IsSimpleObject (ModuleCat.of ℚ PUnit) := by
  rw [isSimpleObject_moduleCat_iff]
  intro h
  exact not_nontrivial PUnit (IsSimpleModule.nontrivial ℚ PUnit)

/-- The plane `ℚ²` is not a simple object: the first axis is a subobject which is neither zero
nor the whole plane. -/
theorem not_isSimpleObject_rat_prod : ¬ IsSimpleObject (ModuleCat.of ℚ (ℚ × ℚ)) := by
  rw [isSimpleObject_moduleCat_iff]
  intro h
  rcases eq_bot_or_eq_top (LinearMap.ker (LinearMap.snd ℚ ℚ ℚ)) with h1 | h1
  · have h2 : ((1 : ℚ), (0 : ℚ)) ∈ LinearMap.ker (LinearMap.snd ℚ ℚ ℚ) := by simp
    rw [h1, Submodule.mem_bot] at h2
    simp at h2
  · have h2 : ((0 : ℚ), (1 : ℚ)) ∈ LinearMap.ker (LinearMap.snd ℚ ℚ ℚ) := by
      rw [h1]; exact Submodule.mem_top
    simp at h2

/-- The cyclic group `ℤ/3` is a simple object of the category of abelian groups. -/
theorem isSimpleObject_zmod_three : IsSimpleObject (ModuleCat.of ℤ (ZMod 3)) := by
  rw [isSimpleObject_moduleCat_iff]
  have hnt : Nontrivial (Submodule ℤ (ZMod 3)) :=
    ⟨⟨⊥, ⊤, fun h => by
      have h1 : (1 : ZMod 3) ∈ (⊥ : Submodule ℤ (ZMod 3)) := by rw [h]; exact Submodule.mem_top
      rw [Submodule.mem_bot] at h1
      exact absurd h1 (by decide)⟩⟩
  have hs : IsSimpleOrder (Submodule ℤ (ZMod 3)) := by
    refine ⟨fun N => ?_⟩
    by_cases hN : N = ⊥
    · exact Or.inl hN
    · refine Or.inr (eq_top_iff.mpr fun x _ => ?_)
      obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff N).mp hN
      have key : ∀ y x : ZMod 3, y ≠ 0 → x = 0 ∨ x = y ∨ x = y + y := by decide
      rcases key y x hy0 with rfl | rfl | rfl
      · exact N.zero_mem
      · exact hy
      · exact N.add_mem hy hy
  exact { }

/-- The cyclic group `ℤ/4` is not a simple object of the category of abelian groups: its
subgroup of order two is neither zero nor the whole group. -/
theorem not_isSimpleObject_zmod_four : ¬ IsSimpleObject (ModuleCat.of ℤ (ZMod 4)) := by
  rw [isSimpleObject_moduleCat_iff]
  intro h
  have key : ∀ x : ZMod 4, x ∈ Submodule.span ℤ {(2 : ZMod 4)} → x = 0 ∨ x = 2 := by
    intro x hx
    obtain ⟨n, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have h2 : ∀ m : ZMod 4, m * 2 = 0 ∨ m * 2 = 2 := by decide
    simpa using h2 (n : ZMod 4)
  rcases eq_bot_or_eq_top (Submodule.span ℤ {(2 : ZMod 4)}) with h1 | h1
  · have h2 : (2 : ZMod 4) ∈ Submodule.span ℤ {(2 : ZMod 4)} := Submodule.mem_span_singleton_self _
    rw [h1, Submodule.mem_bot] at h2
    exact absurd h2 (by decide)
  · have h2 : (1 : ZMod 4) ∈ Submodule.span ℤ {(2 : ZMod 4)} := by
      rw [h1]; exact Submodule.mem_top
    rcases key 1 h2 with h3 | h3 <;> exact absurd h3 (by decide)

end CategoryTheory.Abelian.SimpleObjectSanity
