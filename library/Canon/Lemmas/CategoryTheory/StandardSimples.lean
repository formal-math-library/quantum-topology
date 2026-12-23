import Canon.CategoryTheory.Linear.Semisimple
import Mathlib.CategoryTheory.Linear.Basic

/-!
# Categories spanned by objects with scalar endomorphisms

Let a family of non-zero objects of a linear category have only scalar endomorphisms and only
zero morphisms between two different members.  It spans the category when every object is a
finite direct sum of members.  Then the members are, up to isomorphism, the simple objects, and
the category is presemisimple.

## Main definitions and results

* `CategoryTheory.IsStandardFamily k S`: the family `S` is such a spanning family.
* `CategoryTheory.IsStandardFamily.simple`: the members are simple.
* `CategoryTheory.IsStandardFamily.exists_iso_of_simple`: a simple object is isomorphic to a
  member.
* `CategoryTheory.IsStandardFamily.isPresemisimple`: the category is presemisimple.
-/

universe w v u

namespace CategoryTheory

open Limits

/-- A family of non-zero objects with scalar endomorphisms and no non-zero morphisms between
different members, of which every object is a finite direct sum. -/
structure IsStandardFamily (k : Type*) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] {ι : Type w} (S : ι → C) : Prop where
  id_ne_zero (i : ι) : 𝟙 (S i) ≠ 0
  exists_eq_smul_id (i : ι) (φ : S i ⟶ S i) : ∃ c : k, φ = c • 𝟙 (S i)
  eq_zero_of_ne {i j : ι} (h : i ≠ j) (φ : S i ⟶ S j) : φ = 0
  exists_decomposition (X : C) : ∃ (n : ℕ) (t : Fin n → ι) (inj : ∀ a, S (t a) ⟶ X)
    (prj : ∀ a, X ⟶ S (t a)), (∀ a, inj a ≫ prj a = 𝟙 (S (t a))) ∧
      (∀ a b, a ≠ b → inj a ≫ prj b = 0) ∧ ∑ a, prj a ≫ inj a = 𝟙 X

namespace IsStandardFamily

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {ι : Type w} {S : ι → C} (h : IsStandardFamily k S)

include h

/-- A member with a non-zero morphism into it from an object has a non-zero morphism into it
from a direct summand of the object that is a member. -/
theorem exists_inj_comp_ne_zero {X Y : C} {f : X ⟶ Y} (hf : f ≠ 0) :
    ∃ (i : ι) (inj : S i ⟶ X) (prj : X ⟶ S i), inj ≫ prj = 𝟙 _ ∧ inj ≫ f ≠ 0 := by
  obtain ⟨n, t, inj, prj, h₁, -, h₃⟩ := h.exists_decomposition X
  by_contra hne
  push Not at hne
  apply hf
  rw [← Category.id_comp f, ← h₃, Preadditive.sum_comp]
  exact Finset.sum_eq_zero fun a _ => by
    rw [Category.assoc, hne (t a) (inj a) (prj a) (h₁ a), comp_zero]

omit h in
/-- A decomposition indexed by a finite type gives one indexed by `Fin n`. -/
theorem exists_decomposition_of_fintype {X : C} {J : Type*} [Fintype J] (t : J → ι)
    (inj : ∀ a, S (t a) ⟶ X) (prj : ∀ a, X ⟶ S (t a))
    (h₁ : ∀ a, inj a ≫ prj a = 𝟙 (S (t a))) (h₂ : ∀ a b, a ≠ b → inj a ≫ prj b = 0)
    (h₃ : ∑ a, prj a ≫ inj a = 𝟙 X) :
    ∃ (n : ℕ) (t : Fin n → ι) (inj : ∀ a, S (t a) ⟶ X) (prj : ∀ a, X ⟶ S (t a)),
      (∀ a, inj a ≫ prj a = 𝟙 (S (t a))) ∧ (∀ a b, a ≠ b → inj a ≫ prj b = 0) ∧
        ∑ a, prj a ≫ inj a = 𝟙 X :=
  ⟨_, fun a => t ((Fintype.equivFin J).symm a), fun _ => inj _, fun _ => prj _,
    fun _ => h₁ _, fun _ _ hab => h₂ _ _ fun he => hab ((Fintype.equivFin J).symm.injective he),
    ((Fintype.equivFin J).symm.sum_comp fun a => prj a ≫ inj a).trans h₃⟩

/-- The members of a standard family are simple. -/
theorem simple (i : ι) : Simple (S i) where
  mono_isIso_iff_nonzero {Y} f _ := by
    constructor
    · intro _ h0
      exact h.id_ne_zero i ((IsIso.inv_hom_id f).symm.trans
        ((congrArg (inv f ≫ ·) h0).trans comp_zero))
    · intro hf
      obtain ⟨j, inj, prj, -, hne⟩ := h.exists_inj_comp_ne_zero hf
      obtain rfl : j = i := not_not.1 fun hji => hne (h.eq_zero_of_ne hji _)
      obtain ⟨c, hc⟩ := h.exists_eq_smul_id j (inj ≫ f)
      have hc0 : c ≠ 0 := fun h0 => hne (by rw [hc, h0, zero_smul])
      have h1 : (c⁻¹ • inj) ≫ f = 𝟙 _ := by
        rw [Linear.smul_comp, hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
      refine ⟨c⁻¹ • inj, ?_, h1⟩
      rw [← cancel_mono f, Category.assoc, h1, Category.comp_id, Category.id_comp]

/-- Every simple object is isomorphic to a member of the family. -/
theorem exists_iso_of_simple (X : C) [Simple X] : ∃ i, Nonempty (X ≅ S i) := by
  obtain ⟨i, inj, prj, hip, hne⟩ := h.exists_inj_comp_ne_zero (id_nonzero X)
  rw [Category.comp_id] at hne
  have : Mono inj := ⟨fun a b hab => by
    have := congrArg (· ≫ prj) hab
    simpa [Category.assoc, hip] using this⟩
  have := isIso_of_mono_of_nonzero hne
  exact ⟨i, ⟨(asIso inj).symm⟩⟩

/-- An object with only scalar endomorphisms and with a non-zero identity is isomorphic to a
member of the family. -/
theorem exists_iso_of_scalar {X : C} (h0 : 𝟙 X ≠ 0)
    (hX : ∀ φ : X ⟶ X, ∃ c : k, φ = c • 𝟙 X) : ∃ i, Nonempty (X ≅ S i) := by
  obtain ⟨i, inj, prj, hip, -⟩ := h.exists_inj_comp_ne_zero h0
  obtain ⟨c, hc⟩ := hX (prj ≫ inj)
  have h1 : inj ≫ (prj ≫ inj) ≫ prj = inj ≫ prj := by
    rw [Category.assoc, hip, Category.comp_id, hip]
  have hc1 : c = 1 := by
    rw [hc, Linear.smul_comp, Category.id_comp, Linear.comp_smul, hip] at h1
    exact smul_left_injective k (h.id_ne_zero i) (h1.trans (one_smul k _).symm)
  exact ⟨i, ⟨⟨prj, inj, by rw [hc, hc1, one_smul], hip⟩⟩⟩

/-- Two members that are isomorphic are equal. -/
theorem eq_of_iso {i j : ι} (e : S i ≅ S j) : i = j := by
  by_contra hne
  exact h.id_ne_zero i (by rw [← e.hom_inv_id, h.eq_zero_of_ne hne e.hom, zero_comp])

/-- A category with a standard family is presemisimple. -/
theorem isPresemisimple : IsPresemisimple C where
  isSemisimpleObject X := by
    obtain ⟨n, t, inj, prj, h₁, h₂, h₃⟩ := h.exists_decomposition X
    classical
    refine ⟨n, fun a => S (t a),
      { pt := X
        π := prj
        ι := inj
        ι_π := fun a b => ?_ },
      fun a => h.simple (t a), ⟨isBilimitOfTotal _ h₃⟩, ⟨Iso.refl _⟩⟩
    by_cases hab : a = b
    · subst hab
      rw [dif_pos rfl, eqToHom_refl]
      exact h₁ a
    · rw [dif_neg hab]
      exact h₂ a b hab
  comp_ne_zero {X Y Z} _ _ _ {f g} hf hg := by
    obtain ⟨i, ⟨eX⟩⟩ := h.exists_iso_of_simple X
    obtain ⟨j, ⟨eY⟩⟩ := h.exists_iso_of_simple Y
    obtain ⟨l, ⟨eZ⟩⟩ := h.exists_iso_of_simple Z
    have hf' : eX.inv ≫ f ≫ eY.hom ≠ 0 := fun h0 => hf (by
      rw [← cancel_mono eY.hom, ← cancel_epi eX.inv, h0, zero_comp, comp_zero])
    have hg' : eY.inv ≫ g ≫ eZ.hom ≠ 0 := fun h0 => hg (by
      rw [← cancel_mono eZ.hom, ← cancel_epi eY.inv, h0, zero_comp, comp_zero])
    obtain rfl : i = j := not_not.1 fun hne => hf' (h.eq_zero_of_ne hne _)
    obtain rfl : i = l := not_not.1 fun hne => hg' (h.eq_zero_of_ne hne _)
    obtain ⟨c, hc⟩ := h.exists_eq_smul_id i (eX.inv ≫ f ≫ eY.hom)
    obtain ⟨d, hd⟩ := h.exists_eq_smul_id i (eY.inv ≫ g ≫ eZ.hom)
    intro h0
    have h1 : (eX.inv ≫ f ≫ eY.hom) ≫ eY.inv ≫ g ≫ eZ.hom = 0 := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [← Category.assoc f g, h0, zero_comp, comp_zero]
    rw [hc, hd, Linear.smul_comp, Category.id_comp, smul_smul] at h1
    rcases smul_eq_zero.1 h1 with h2 | h2
    · rcases mul_eq_zero.1 h2 with h3 | h3
      · exact hf' (by rw [hc, h3, zero_smul])
      · exact hg' (by rw [hd, h3, zero_smul])
    · exact h.id_ne_zero i h2

end IsStandardFamily

end CategoryTheory
