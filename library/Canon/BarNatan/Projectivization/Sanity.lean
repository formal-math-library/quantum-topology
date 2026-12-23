import Canon.BarNatan.Projectivization
import Canon.BarNatan.Cob3
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.CategoryTheory.Preadditive.Mat
import Mathlib.CategoryTheory.Preadditive.SingleObj
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Tests for the projectivization of a preadditive category

The characteristic property (two morphisms have the same class exactly when they agree up to
sign), the universal property, and the examples of the ring `ℤ` seen as a one-object
preadditive category (where `End` becomes `ℤ/± ≃ ℕ`), of `ZMod 2` (nothing is identified) and
of abelian groups.
-/

namespace BarNatan

namespace Projectivization

open CategoryTheory

universe v u v' u'

section General

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Equality up to sign is an equivalence relation on each morphism set and is compatible with
composition on both sides, so the quotient category identifies nothing more. -/
theorem signRel_congruence : Congruence (signRel C) where
  equivalence := by
    refine ⟨fun f => Or.inl rfl, ?_, ?_⟩
    · rintro f g (h | h)
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h, neg_neg])
    · rintro f g k (h | h) (h' | h')
      · exact Or.inl (h.trans h')
      · exact Or.inr (h.trans h')
      · exact Or.inr (by rw [h, h'])
      · exact Or.inl (by rw [h, h', neg_neg])
  comp_left := by
    rintro X Y Z f g g' (h | h)
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h, Preadditive.comp_neg])
  comp_right := by
    rintro X Y Z f f' g (h | h)
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h, Preadditive.neg_comp])

/-- Two morphisms of `C` have the same class in `C/±` exactly when they are equal or opposite. -/
theorem functor_map_eq_iff {X Y : C} (f g : X ⟶ Y) :
    (functor C).map f = (functor C).map g ↔ f = g ∨ f = -g :=
  @Quotient.functor_map_eq_iff _ _ (signRel C) signRel_congruence _ _ f g

/-- Every morphism has the same class as its negative. -/
theorem functor_map_neg {X Y : C} (f : X ⟶ Y) :
    (functor C).map (-f) = (functor C).map f :=
  (functor_map_eq_iff _ _).2 (Or.inr rfl)

/-- Only the zero morphism has the class of the zero morphism. -/
theorem functor_map_eq_map_zero_iff {X Y : C} (f : X ⟶ Y) :
    (functor C).map f = (functor C).map 0 ↔ f = 0 := by
  rw [functor_map_eq_iff]
  constructor
  · rintro (h | h)
    · exact h
    · rw [h, neg_zero]
  · exact fun h => Or.inl h

/-- `C/±` has the same objects as `C`. -/
theorem functor_obj_bijective : Function.Bijective (functor C).obj :=
  ⟨fun _ _ h => congrArg Quotient.as h, fun X => ⟨X.as, rfl⟩⟩

/-- Every morphism of `C/±` is the class of a morphism of `C`. -/
theorem functor_map_surjective (X Y : C) :
    Function.Surjective (fun f : X ⟶ Y => (functor C).map f) :=
  fun f => (Quotient.full_functor (signRel C)).map_surjective f

/-- The universal property: a functor out of `C` that does not see signs factors through `C/±`
in exactly one way. -/
theorem existsUnique_lift {D : Type u'} [Category.{v'} D] (F : C ⥤ D)
    (hF : ∀ (X Y : C) (f : X ⟶ Y), F.map (-f) = F.map f) :
    ∃! G : Projectivization C ⥤ D, functor C ⋙ G = F := by
  have H : ∀ (x y : C) (f₁ f₂ : x ⟶ y), signRel C f₁ f₂ → F.map f₁ = F.map f₂ := by
    rintro x y f₁ f₂ (h | h)
    · rw [h]
    · rw [h, hF]
  exact ⟨CategoryTheory.Quotient.lift (signRel C) F H,
    CategoryTheory.Quotient.lift_spec (signRel C) F H,
    fun G hG => CategoryTheory.Quotient.lift_unique (signRel C) F H G hG⟩

/-- A functor that factors through `C/±` cannot see signs. -/
theorem map_neg_of_factors {D : Type u'} [Category.{v'} D] (G : Projectivization C ⥤ D)
    {X Y : C} (f : X ⟶ Y) : (functor C ⋙ G).map (-f) = (functor C ⋙ G).map f := by
  simp only [Functor.comp_map, functor_map_neg]

/-- A morphism whose class is invertible in `C/±` is invertible in `C`: its inverse up to sign
can be corrected by a sign. -/
theorem isIso_of_isIso_map {X Y : C} (f : X ⟶ Y) [h : IsIso ((functor C).map f)] : IsIso f := by
  obtain ⟨g', hg₁, hg₂⟩ := h
  obtain ⟨g, rfl⟩ := functor_map_surjective Y X g'
  have h₁ : f ≫ g = 𝟙 X ∨ f ≫ g = -𝟙 X := by
    rw [← functor_map_eq_iff, (functor C).map_comp, (functor C).map_id]
    exact hg₁
  have h₂ : g ≫ f = 𝟙 Y ∨ g ≫ f = -𝟙 Y := by
    rw [← functor_map_eq_iff, (functor C).map_comp, (functor C).map_id]
    exact hg₂
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact ⟨g, h₁, h₂⟩
  · have h₃ : g = -g := by
      calc g = g ≫ (f ≫ g) := by rw [h₁, Category.comp_id]
        _ = (g ≫ f) ≫ g := by rw [Category.assoc]
        _ = -g := by rw [h₂, Preadditive.neg_comp, Category.id_comp]
    refine ⟨g, h₁, ?_⟩
    calc g ≫ f = (-g) ≫ f := by rw [← h₃]
      _ = -(g ≫ f) := Preadditive.neg_comp _ _
      _ = 𝟙 Y := by rw [h₂, neg_neg]
  · have h₃ : g = -g := by
      calc g = (g ≫ f) ≫ g := by rw [h₂, Category.id_comp]
        _ = g ≫ (f ≫ g) := by rw [Category.assoc]
        _ = -g := by rw [h₁, Preadditive.comp_neg, Category.comp_id]
    refine ⟨g, ?_, h₂⟩
    calc f ≫ g = f ≫ (-g) := by rw [← h₃]
      _ = -(f ≫ g) := Preadditive.comp_neg _ _
      _ = 𝟙 X := by rw [h₁, neg_neg]
  · exact ⟨-g, by rw [Preadditive.comp_neg, h₁, neg_neg],
      by rw [Preadditive.neg_comp, h₂, neg_neg]⟩

end General

section Integers

/-- In the one-object category of the ring `ℤ`, two integers have the same class in the
projectivization exactly when they have the same absolute value: `End` becomes `ℤ/± ≃ ℕ`. -/
theorem int_map_eq_iff (a b : ℤ) :
    (functor (SingleObj ℤ)).map (X := SingleObj.star ℤ) (Y := SingleObj.star ℤ) a =
      (functor (SingleObj ℤ)).map (X := SingleObj.star ℤ) (Y := SingleObj.star ℤ) b ↔
      a.natAbs = b.natAbs := by
  rw [functor_map_eq_iff, Int.natAbs_eq_natAbs_iff]

/-- The classes of `1` and `-1` coincide. -/
theorem int_map_neg_one :
    (functor (SingleObj ℤ)).map (X := SingleObj.star ℤ) (Y := SingleObj.star ℤ) (-1 : ℤ) =
      (functor (SingleObj ℤ)).map (X := SingleObj.star ℤ) (Y := SingleObj.star ℤ) (1 : ℤ) := by
  rw [int_map_eq_iff]
  rfl

/-- The classes of `1` and `2` differ: only signs are identified. -/
theorem int_map_one_ne_map_two :
    (functor (SingleObj ℤ)).map (X := SingleObj.star ℤ) (Y := SingleObj.star ℤ) (1 : ℤ) ≠
      (functor (SingleObj ℤ)).map (X := SingleObj.star ℤ) (Y := SingleObj.star ℤ) (2 : ℤ) := by
  rw [Ne, int_map_eq_iff]
  decide

/-- The classes of `1` and `0` differ. -/
theorem int_map_one_ne_map_zero :
    (functor (SingleObj ℤ)).map (X := SingleObj.star ℤ) (Y := SingleObj.star ℤ) (1 : ℤ) ≠
      (functor (SingleObj ℤ)).map (X := SingleObj.star ℤ) (Y := SingleObj.star ℤ) (0 : ℤ) := by
  rw [Ne, int_map_eq_iff]
  decide

/-- Addition does not descend to `C/±`: `1 ~ -1` and `1 ~ 1`, but `1 + 1 = 2` and
`-1 + 1 = 0` have different classes.  So the projectivization is no longer preadditive. -/
theorem int_add_not_well_defined :
    ∃ a a' b b' : ℤ,
      (functor (SingleObj ℤ)).map (X := SingleObj.star ℤ) (Y := SingleObj.star ℤ) a =
        (functor (SingleObj ℤ)).map (X := SingleObj.star ℤ) (Y := SingleObj.star ℤ) a' ∧
      (functor (SingleObj ℤ)).map (X := SingleObj.star ℤ) (Y := SingleObj.star ℤ) b =
        (functor (SingleObj ℤ)).map (X := SingleObj.star ℤ) (Y := SingleObj.star ℤ) b' ∧
      (functor (SingleObj ℤ)).map (X := SingleObj.star ℤ) (Y := SingleObj.star ℤ) (a + b) ≠
        (functor (SingleObj ℤ)).map (X := SingleObj.star ℤ) (Y := SingleObj.star ℤ) (a' + b') := by
  refine ⟨1, -1, 1, 1, ?_, rfl, ?_⟩
  · rw [int_map_eq_iff]
    rfl
  · rw [Ne, int_map_eq_iff]
    decide

/-- The composite of the classes of `a` and `b` is the class of the product: composition does
descend. -/
theorem int_map_comp (a b : ℤ) :
    (functor (SingleObj ℤ)).map (X := SingleObj.star ℤ) (Y := SingleObj.star ℤ) a ≫
      (functor (SingleObj ℤ)).map (X := SingleObj.star ℤ) (Y := SingleObj.star ℤ) b =
      (functor (SingleObj ℤ)).map (X := SingleObj.star ℤ) (Y := SingleObj.star ℤ) (b * a) := by
  rw [← Functor.map_comp]
  rfl

end Integers

section Characteristic

/-- Over `ZMod 2` a morphism is its own negative, so the projectivization identifies nothing:
the quotient functor is injective on morphisms. -/
theorem zmod_two_map_injective :
    Function.Injective (fun a : ZMod 2 =>
      (functor (SingleObj (ZMod 2))).map (X := SingleObj.star _) (Y := SingleObj.star _) a) := by
  intro a b h
  have hneg : ∀ b : ZMod 2, -b = b := by decide
  rcases (functor_map_eq_iff (C := SingleObj (ZMod 2)) (X := SingleObj.star _)
    (Y := SingleObj.star _) a b).1 h with h | h
  · exact h
  · exact h.trans (hneg b)

/-- Over `ZMod 3` the two units `1` and `2 = -1` are identified, and `0` stays apart. -/
theorem zmod_three_map_one_eq_map_two :
    (functor (SingleObj (ZMod 3))).map (X := SingleObj.star _) (Y := SingleObj.star _)
        (1 : ZMod 3) =
      (functor (SingleObj (ZMod 3))).map (X := SingleObj.star _) (Y := SingleObj.star _)
        (2 : ZMod 3) := by
  rw [functor_map_eq_iff]
  refine Or.inr ?_
  show (1 : ZMod 3) = -2
  decide

end Characteristic

section Modules

/-- In the category of abelian groups (`ℤ`-modules), the identity of `ℤ` and its negative
become equal in the projectivization, while the identity and its double stay different. -/
theorem moduleCat_map_id_ne_map_two_smul :
    (functor (ModuleCat.{0} ℤ)).map (𝟙 (ModuleCat.of ℤ ℤ)) =
        (functor (ModuleCat.{0} ℤ)).map (-𝟙 (ModuleCat.of ℤ ℤ)) ∧
      (functor (ModuleCat.{0} ℤ)).map (𝟙 (ModuleCat.of ℤ ℤ)) ≠
        (functor (ModuleCat.{0} ℤ)).map (𝟙 (ModuleCat.of ℤ ℤ) + 𝟙 (ModuleCat.of ℤ ℤ)) := by
  refine ⟨(functor_map_neg _).symm, ?_⟩
  rw [Ne, functor_map_eq_iff]
  rintro (h | h)
  · have := congrArg (fun f => f.hom (1 : ℤ)) h
    simp at this
  · have := congrArg (fun f => f.hom (1 : ℤ)) h
    simp at this

end Modules

section Kob

/-- In `Kob/±`, the projectivization of the complexes over the additive closure of the category of
cobordisms with `k` boundary points modulo the local relations, two maps of complexes have the same
class exactly when they are equal or opposite. -/
theorem kob_map_eq_iff {k : ℕ} {X Y : CochainComplex (Mat_ (Cob3l k)) ℤ} (f g : X ⟶ Y) :
    (functor (CochainComplex (Mat_ (Cob3l k)) ℤ)).map f = (functor _).map g ↔ f = g ∨ f = -g :=
  functor_map_eq_iff f g

/-- In `Kob/±h` they have the same class exactly when they are homotopic up to sign. -/
theorem kob_map_quotient_eq_iff {k : ℕ} {X Y : CochainComplex (Mat_ (Cob3l k)) ℤ} (f g : X ⟶ Y) :
    (functor (HomotopyCategory (Mat_ (Cob3l k)) (.up ℤ))).map
        ((HomotopyCategory.quotient _ _).map f) =
      (functor _).map ((HomotopyCategory.quotient _ _).map g) ↔
        Nonempty (Homotopy f g) ∨ Nonempty (Homotopy f (-g)) := by
  rw [functor_map_eq_iff, ← Functor.map_neg]
  exact or_congr ⟨fun h => ⟨HomotopyCategory.homotopyOfEq _ _ h⟩, fun ⟨h⟩ =>
      HomotopyCategory.eq_of_homotopy _ _ h⟩
    ⟨fun h => ⟨HomotopyCategory.homotopyOfEq _ _ h⟩, fun ⟨h⟩ =>
      HomotopyCategory.eq_of_homotopy _ _ h⟩

end Kob

end Projectivization

end BarNatan
