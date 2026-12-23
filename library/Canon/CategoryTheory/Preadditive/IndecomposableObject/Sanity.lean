import Canon.CategoryTheory.Preadditive.IndecomposableObject
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.RingTheory.Ideal.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Simple
import Mathlib.Data.ZMod.Basic

/-!
# Tests for `CategoryTheory.IsIndecomposableObject`
-/

namespace CategoryTheory.IsIndecomposableObject

open CategoryTheory Limits

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- With binary biproducts, being a direct sum of `Y` and `Z` by inclusions and projections is
being isomorphic to Mathlib's biproduct `Y ⊞ Z`. -/
theorem isBinaryDirectSum_iff_nonempty_iso [HasBinaryBiproducts C] (X Y Z : C) :
    IsBinaryDirectSum X Y Z ↔ Nonempty (X ≅ Y ⊞ Z) := by
  constructor
  · rintro ⟨vY, vZ, pY, pZ, hsum, hY, hZ, hZY, hYZ⟩
    refine ⟨⟨biprod.lift pY pZ, biprod.desc vY vZ, ?_, ?_⟩⟩
    · rw [biprod.lift_desc, hsum]
    · ext
      · simp only [biprod.inl_desc_assoc, Category.assoc, biprod.lift_fst, hY,
          Category.id_comp, biprod.inl_fst]
      · simp only [biprod.inl_desc_assoc, Category.assoc, biprod.lift_snd, hYZ,
          Category.id_comp, biprod.inl_snd]
      · simp only [biprod.inr_desc_assoc, Category.assoc, biprod.lift_fst, hZY,
          Category.id_comp, biprod.inr_fst]
      · simp only [biprod.inr_desc_assoc, Category.assoc, biprod.lift_snd, hZ,
          Category.id_comp, biprod.inr_snd]
  · rintro ⟨e⟩
    refine ⟨biprod.inl ≫ e.inv, biprod.inr ≫ e.inv, e.hom ≫ biprod.fst, e.hom ≫ biprod.snd,
      ?_, ?_, ?_, ?_, ?_⟩
    · have h : e.hom ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ e.inv = 𝟙 X := by
        rw [biprod.total, Category.id_comp, e.hom_inv_id]
      simpa only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc] using h
    · simp only [Category.assoc, Iso.inv_hom_id_assoc, biprod.inl_fst]
    · simp only [Category.assoc, Iso.inv_hom_id_assoc, biprod.inr_snd]
    · simp only [Category.assoc, Iso.inv_hom_id_assoc, biprod.inr_fst]
    · simp only [Category.assoc, Iso.inv_hom_id_assoc, biprod.inl_snd]

/-- In the source's setting, a preadditive category with binary biproducts, the notion is
Mathlib's `CategoryTheory.Indecomposable`. -/
theorem iff_indecomposable [HasBinaryBiproducts C] (X : C) :
    IsIndecomposableObject X ↔ Indecomposable X := by
  unfold IsIndecomposableObject Indecomposable
  simp only [isBinaryDirectSum_iff_nonempty_iso, ← IsZero.iff_id_eq_zero, ne_eq]
  refine and_congr Iff.rfl ⟨fun h Y Z e => ?_, fun h ⟨Y, Z, hY, hZ, ⟨e⟩⟩ => ?_⟩
  · by_contra hYZ
    rw [not_or] at hYZ
    exact h ⟨Y, Z, hYZ.1, hYZ.2, ⟨e⟩⟩
  · exact (h Y Z e).elim hY hZ

/-- If the only idempotent endomorphisms of a non-zero object are `0` and the identity, the
object is indecomposable. No splitting of idempotents is needed for this direction. -/
theorem of_idempotents {X : C} (h0 : 𝟙 X ≠ 0)
    (h : ∀ e : X ⟶ X, e ≫ e = e → e = 0 ∨ e = 𝟙 X) : IsIndecomposableObject X := by
  refine ⟨h0, ?_⟩
  rintro ⟨Y, Z, hY0, hZ0, vY, vZ, pY, pZ, hsum, hY, hZ, hZY, hYZ⟩
  have he : (pY ≫ vY) ≫ (pY ≫ vY) = pY ≫ vY := by
    rw [Category.assoc, ← Category.assoc vY, hY, Category.id_comp]
  rcases h _ he with h' | h'
  · apply hY0
    calc 𝟙 Y = vY ≫ (pY ≫ vY) ≫ pY := by
          rw [Category.assoc, hY, ← Category.assoc, hY, Category.comp_id]
      _ = 0 := by rw [h', zero_comp, comp_zero]
  · apply hZ0
    have hz : pZ ≫ vZ = 0 := by
      rw [h'] at hsum
      exact add_eq_left.mp hsum
    calc 𝟙 Z = vZ ≫ (pZ ≫ vZ) ≫ pZ := by
          rw [Category.assoc, hZ, ← Category.assoc, hZ, Category.comp_id]
      _ = 0 := by rw [hz, zero_comp, comp_zero]

/-- Where every idempotent splits, an object is indecomposable exactly when it is non-zero and
its only idempotent endomorphisms are `0` and the identity. -/
theorem iff_idempotents [IsIdempotentComplete C] (X : C) :
    IsIndecomposableObject X ↔
      𝟙 X ≠ 0 ∧ ∀ e : X ⟶ X, e ≫ e = e → e = 0 ∨ e = 𝟙 X := by
  refine ⟨fun hX => ⟨hX.1, fun p hp => ?_⟩, fun h => of_idempotents h.1 h.2⟩
  obtain ⟨Y, i, e, h₁, h₂⟩ := IsIdempotentComplete.idempotents_split X p hp
  obtain ⟨Y', i', e', h₁', h₂'⟩ :=
    IsIdempotentComplete.idempotents_split X (𝟙 X - p) (Idempotents.idem_of_id_sub_idem p hp)
  by_contra hne
  rw [not_or] at hne
  apply hX.2
  refine ⟨Y, Y', ?_, ?_, i, i', e, e', ?_, h₁, h₁', ?_, ?_⟩
  · intro hY
    apply hne.1
    rw [← h₂, ← Category.comp_id e, hY, comp_zero, zero_comp]
  · intro hY'
    apply hne.2
    have : 𝟙 X - p = 0 := by rw [← h₂', ← Category.comp_id e', hY', comp_zero, zero_comp]
    exact (sub_eq_zero.mp this).symm
  · rw [h₂, h₂', add_sub_cancel]
  · have hi' : i' ≫ (𝟙 X - p) = i' := by rw [← h₂', ← Category.assoc, h₁', Category.id_comp]
    have he : p ≫ e = e := by rw [← h₂, Category.assoc, h₁, Category.comp_id]
    calc i' ≫ e = i' ≫ ((𝟙 X - p) ≫ p) ≫ e := by
          rw [Category.assoc, he, ← Category.assoc, hi']
      _ = 0 := by
          rw [Preadditive.sub_comp, Category.id_comp, hp, sub_self, zero_comp, comp_zero]
  · have hi : i ≫ p = i := by rw [← h₂, ← Category.assoc, h₁, Category.id_comp]
    have he' : (𝟙 X - p) ≫ e' = e' := by rw [← h₂', Category.assoc, h₁', Category.comp_id]
    calc i ≫ e' = i ≫ (p ≫ (𝟙 X - p)) ≫ e' := by
          rw [Category.assoc, he', ← Category.assoc, hi]
      _ = 0 := by
          rw [Preadditive.comp_sub, Category.comp_id, hp, sub_self, zero_comp, comp_zero]

/-- Indecomposability is invariant under isomorphism. -/
theorem of_iso {X X' : C} (hX : IsIndecomposableObject X) (φ : X ≅ X') :
    IsIndecomposableObject X' := by
  refine ⟨fun h => hX.1 ?_, ?_⟩
  · rw [← φ.hom_inv_id, ← Category.comp_id φ.hom, h, comp_zero, zero_comp]
  · rintro ⟨Y, Z, hY0, hZ0, vY, vZ, pY, pZ, hsum, hY, hZ, hZY, hYZ⟩
    refine hX.2 ⟨Y, Z, hY0, hZ0, vY ≫ φ.inv, vZ ≫ φ.inv, φ.hom ≫ pY, φ.hom ≫ pZ, ?_, ?_, ?_, ?_, ?_⟩
    · have h : φ.hom ≫ (pY ≫ vY + pZ ≫ vZ) ≫ φ.inv = 𝟙 X := by
        rw [hsum, Category.id_comp, φ.hom_inv_id]
      simpa only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc] using h
    · simp only [Category.assoc, Iso.inv_hom_id_assoc, hY]
    · simp only [Category.assoc, Iso.inv_hom_id_assoc, hZ]
    · simp only [Category.assoc, Iso.inv_hom_id_assoc, hZY]
    · simp only [Category.assoc, Iso.inv_hom_id_assoc, hYZ]

/-- In a decomposition of an indecomposable object into two summands, one summand is zero and
the other is indecomposable. -/
theorem summands {X Y Z : C} (hX : IsIndecomposableObject X) (h : IsBinaryDirectSum X Y Z) :
    𝟙 Y = 0 ∧ IsIndecomposableObject Z ∨ IsIndecomposableObject Y ∧ 𝟙 Z = 0 := by
  obtain ⟨vY, vZ, pY, pZ, hsum, hY, hZ, hZY, hYZ⟩ := h
  by_cases hY0 : 𝟙 Y = 0
  · have hpv : pY ≫ vY = 0 := by rw [← Category.id_comp vY, hY0, zero_comp, comp_zero]
    rw [hpv, zero_add] at hsum
    exact Or.inl ⟨hY0, of_iso hX ⟨pZ, vZ, hsum, hZ⟩⟩
  · have hZ0 : 𝟙 Z = 0 := by
      by_contra hZ0
      exact hX.2 ⟨Y, Z, hY0, hZ0, vY, vZ, pY, pZ, hsum, hY, hZ, hZY, hYZ⟩
    have hpv : pZ ≫ vZ = 0 := by rw [← Category.id_comp vZ, hZ0, zero_comp, comp_zero]
    rw [hpv, add_zero] at hsum
    exact Or.inr ⟨of_iso hX ⟨pY, vY, hsum, hY⟩, hZ0⟩

/-- A zero object is never indecomposable. -/
theorem not_of_id_eq_zero {X : C} (h : 𝟙 X = 0) : ¬ IsIndecomposableObject X :=
  fun hX => hX.1 h

/-- A simple object of a preadditive category with biproducts is indecomposable. -/
theorem of_simple [HasBinaryBiproducts C] (X : C) [Simple X] : IsIndecomposableObject X :=
  (iff_indecomposable X).mpr (indecomposable_of_simple X)

/-- The identity of a module with a non-zero element is not the zero morphism. -/
theorem moduleCat_id_ne_zero {R : Type} [Ring R] {M : Type} [AddCommGroup M] [Module R M]
    (m : M) (hm : m ≠ 0) : 𝟙 (ModuleCat.of R M) ≠ 0 := fun h =>
  hm (by simpa using congrArg (fun f : ModuleCat.of R M ⟶ ModuleCat.of R M => f.hom m) h)

/-- The one-dimensional rational vector space is indecomposable. -/
theorem rat : IsIndecomposableObject (ModuleCat.of ℚ ℚ) := by
  refine of_idempotents (moduleCat_id_ne_zero (1 : ℚ) one_ne_zero) fun e he => ?_
  have hx : ∀ x : ℚ, e.hom x = x * e.hom 1 := fun x => by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have h1 : e.hom 1 * e.hom 1 = e.hom 1 := by
    have := congrArg (fun f : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ => f.hom 1) he
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
    rw [hx (e.hom 1)] at this
    exact this
  rcases mul_eq_zero.mp (show e.hom 1 * (e.hom 1 - 1) = 0 by rw [mul_sub, h1, mul_one, sub_self])
    with h | h
  · left
    ext
    simpa using h
  · right
    ext
    simpa using sub_eq_zero.mp h

/-- The two-dimensional rational vector space is a direct sum of two lines, so it is not
indecomposable. -/
theorem not_rat_prod : ¬ IsIndecomposableObject (ModuleCat.of ℚ (ℚ × ℚ)) := fun h =>
  h.2 ⟨ModuleCat.of ℚ ℚ, ModuleCat.of ℚ ℚ, moduleCat_id_ne_zero (1 : ℚ) one_ne_zero,
    moduleCat_id_ne_zero (1 : ℚ) one_ne_zero,
    ModuleCat.ofHom (LinearMap.inl ℚ ℚ ℚ), ModuleCat.ofHom (LinearMap.inr ℚ ℚ ℚ),
    ModuleCat.ofHom (LinearMap.fst ℚ ℚ ℚ), ModuleCat.ofHom (LinearMap.snd ℚ ℚ ℚ),
    by ext <;> simp, by ext; simp, by ext; simp, by ext; simp, by ext; simp⟩

/-- The zero vector space is not indecomposable. -/
theorem not_punit : ¬ IsIndecomposableObject (ModuleCat.of ℚ PUnit.{1}) :=
  not_of_id_eq_zero (by ext)

/-- The integers, as a module over themselves, are indecomposable. -/
theorem int : IsIndecomposableObject (ModuleCat.of ℤ ℤ) := by
  refine of_idempotents (moduleCat_id_ne_zero (1 : ℤ) one_ne_zero) fun e he => ?_
  have hx : ∀ x : ℤ, e.hom x = x * e.hom 1 := fun x => by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have h1 : e.hom 1 * e.hom 1 = e.hom 1 := by
    have := congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => f.hom 1) he
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
    rw [hx (e.hom 1)] at this
    exact this
  rcases mul_eq_zero.mp (show e.hom 1 * (e.hom 1 - 1) = 0 by rw [mul_sub, h1, mul_one, sub_self])
    with h | h
  · left
    ext
    simpa using h
  · right
    ext
    simpa using sub_eq_zero.mp h

/-- The integers are not a simple module over themselves: indecomposable objects need not be
simple. -/
theorem int_not_simple : ¬ Simple (ModuleCat.of ℤ ℤ) := by
  rw [simple_iff_isSimpleModule, isSimpleModule_iff]
  intro h
  obtain ⟨b, hb⟩ := (Ring.isField_iff_isSimpleOrder_ideal.mpr h).mul_inv_cancel
    (show (2 : ℤ) ≠ 0 by norm_num)
  omega

end CategoryTheory.IsIndecomposableObject
