import Canon.FieldTheory.WeissDescent
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Homology.Augment

/-!
# Cochain complexes of elements of a group

Subsets `C m` of an abelian group and maps `d m` form a complex if and only if they are the images
of the groups and of the differential of a cochain complex.

## Main results

* `IsComplexOn.exists_addCommGrp_iff`
-/

universe u

open CategoryTheory

/-- **Complexes of elements of an abelian group** `A` are the cochain complexes of abelian groups
whose groups are subgroups of `A`. -/
theorem IsComplexOn.exists_addCommGrp_iff {A : Type u} [AddCommGroup A] {C : ℤ → Set A}
    {d : ℤ → A → A} : (∃ (K : CochainComplex AddCommGrpCat.{u} ℤ) (i : ∀ m, K.X m →+ A),
      (∀ m, Function.Injective (i m) ∧ Set.range (i m) = C m) ∧
        ∀ m x, i (m + 1) (K.d m (m + 1) x) = d m (i m x)) ↔ IsComplexOn C d := by
  refine ⟨fun ⟨K, i, h, hd⟩ => ?_, fun h => ?_⟩
  · obtain rfl : (fun m => Set.range (i m)) = C := funext fun m => (h m).2
    refine ⟨fun m => ⟨0, map_zero _⟩, ?_, ?_, ?_, ?_⟩
    · rintro m _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      exact ⟨x - y, map_sub _ x y⟩
    · rintro m _ ⟨x, rfl⟩
      exact ⟨_, hd m x⟩
    · rintro m _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      simp only [← map_sub, ← hd]
    · rintro m _ ⟨x, rfl⟩
      rw [← hd, ← hd, ← ConcreteCategory.comp_apply, K.d_comp_d]
      exact map_zero _
  · let S (m : ℤ) : AddSubgroup A := .ofSub (C m) ⟨0, h.zero_mem m⟩ fun {a} ha {b} hb =>
      sub_eq_add_neg a b ▸ h.sub_mem m a ha b hb
    let f (m : ℤ) : S m →+ S (m + 1) := .ofMapSub (fun a => ⟨d m a, h.d_mem m a a.2⟩)
      fun a b => Subtype.ext (h.d_sub m a a.2 b b.2)
    refine ⟨.of (fun m => .of (S m)) (fun m => AddCommGrpCat.ofHom (f m)) fun m => ?_,
      fun m => (S m).subtype, fun m => ⟨Subtype.val_injective, Subtype.range_coe⟩, fun m x => ?_⟩
    · ext a
      exact h.d_d m a a.2
    · exact congrArg Subtype.val (ConcreteCategory.congr_hom (CochainComplex.of_d _ _ m) x)
