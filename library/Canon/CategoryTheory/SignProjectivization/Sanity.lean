import Canon.CategoryTheory.SignProjectivization
import Canon.BarNatan.Projectivization
import Canon.BarNatan.Cob3
import Canon.Lemmas.BarNatan.BracketHom
import Mathlib.CategoryTheory.Preadditive.SingleObj
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Algebra.Ring.Units
import Mathlib.Data.ZMod.Basic

/-!
# Tests for the projectivization of a category with a negation

Every morphism has the class of its negative; for a negation compatible with composition
nothing else is identified; objects and the universal property. Examples: the ring of integers
as a category with one object, where the classes are the absolute values; the field of rational
numbers, where invertible scalars other than the sign are not divided out; the group of nonzero
rationals, a category with a negation that is not preadditive; the integers modulo two, where
nothing is identified; Bar-Natan's categories of formal complexes of cobordisms and of such
complexes up to homotopy. For a preadditive category the construction is compared with
`BarNatan.Projectivization`.
-/

namespace CategoryTheory

namespace SignProjectivizationSanity

open SignProjectivization

universe v u v' u'

section General

variable {C : Type u} [Category.{v} C] [∀ X Y : C, Neg (X ⟶ Y)]

/-- Property. Every morphism has the same class as its negative. -/
theorem functor_map_neg {X Y : C} (f : X ⟶ Y) :
    (functor C).map (-f) = (functor C).map f :=
  (Quotient.sound (negRel C) rfl).symm

/-- Property. The projectivization has the same objects as `C`. -/
theorem functor_obj_bijective : Function.Bijective (functor C).obj :=
  ⟨fun _ _ h => congrArg Quotient.as h, fun X => ⟨X.as, rfl⟩⟩

/-- Property. Every morphism of the projectivization is the class of a morphism of `C`. -/
theorem functor_map_surjective (X Y : C) :
    Function.Surjective (fun f : X ⟶ Y => (functor C).map f) :=
  fun f => (Quotient.full_functor (negRel C)).map_surjective f

/-- Property. The universal property: a functor on `C` that takes the same value on every
morphism and its negative factors through the projectivization in exactly one way. -/
theorem existsUnique_lift {D : Type u'} [Category.{v'} D] (F : C ⥤ D)
    (hF : ∀ (X Y : C) (f : X ⟶ Y), F.map (-f) = F.map f) :
    ∃! G : SignProjectivization C ⥤ D, functor C ⋙ G = F := by
  have H : ∀ (x y : C) (f₁ f₂ : x ⟶ y), negRel C f₁ f₂ → F.map f₁ = F.map f₂ := by
    rintro x y f₁ f₂ h
    rw [show f₂ = -f₁ from h, hF]
  exact ⟨Quotient.lift (negRel C) F H, Quotient.lift_spec (negRel C) F H,
    fun G hG => Quotient.lift_unique (negRel C) F H G hG⟩

/-- Property. For a negation that is an involution and is compatible with composition on both
sides, the case of the source, two morphisms have the same class exactly when they are equal or
opposite: nothing else is identified. -/
theorem functor_map_eq_iff (hneg : ∀ {X Y : C} (f : X ⟶ Y), - -f = f)
    (hl : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), (-f) ≫ g = -(f ≫ g))
    (hr : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), f ≫ (-g) = -(f ≫ g))
    {X Y : C} (f g : X ⟶ Y) :
    (functor C).map f = (functor C).map g ↔ f = g ∨ f = -g := by
  let s : HomRel C := fun _ _ f g => f = g ∨ f = -g
  have hs : Congruence s :=
    { equivalence := by
        refine ⟨fun f => Or.inl rfl, ?_, ?_⟩
        · rintro f g (h | h)
          · exact Or.inl h.symm
          · exact Or.inr (by rw [h, hneg])
        · rintro f g k (h | h) (h' | h')
          · exact Or.inl (h.trans h')
          · exact Or.inr (h.trans h')
          · exact Or.inr (by rw [h, h'])
          · exact Or.inl (by rw [h, h', hneg])
      comp_left := by
        rintro X Y Z f g g' (h | h)
        · exact Or.inl (by rw [h])
        · exact Or.inr (by rw [h, hr])
      comp_right := by
        rintro X Y Z f f' g (h | h)
        · exact Or.inl (by rw [h])
        · exact Or.inr (by rw [h, hl]) }
  constructor
  · intro h
    have H : ∀ (x y : C) (f₁ f₂ : x ⟶ y), negRel C f₁ f₂ →
        (Quotient.functor s).map f₁ = (Quotient.functor s).map f₂ := by
      rintro x y f₁ f₂ h
      exact Quotient.sound s (Or.inr (by rw [show f₂ = -f₁ from h, hneg]))
    have h' := congrArg (Quotient.lift (negRel C) (Quotient.functor s) H).map h
    exact (@Quotient.functor_map_eq_iff _ _ s hs _ _ f g).1 h'
  · rintro (h | h)
    · rw [h]
    · rw [h, functor_map_neg]

end General

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Example. In a preadditive category, the instance named by the source, two morphisms have
the same class exactly when they are equal or opposite. -/
theorem functor_map_eq_iff_of_preadditive {X Y : C} (f g : X ⟶ Y) :
    (functor C).map f = (functor C).map g ↔ f = g ∨ f = -g :=
  functor_map_eq_iff (fun f => neg_neg f) (fun f g => Preadditive.neg_comp f g)
    (fun f g => Preadditive.comp_neg f g) f g

/-- Property. For a preadditive category the projectivization identifies the same morphisms as
`BarNatan.Projectivization`, the quotient by equality up to sign. -/
theorem functor_map_eq_iff_barNatan {X Y : C} (f g : X ⟶ Y) :
    (functor C).map f = (functor C).map g ↔
      (BarNatan.Projectivization.functor C).map f =
        (BarNatan.Projectivization.functor C).map g := by
  have hs : Congruence (BarNatan.signRel C) :=
    { equivalence := by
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
        · exact Or.inr (by rw [h, Preadditive.neg_comp]) }
  rw [functor_map_eq_iff_of_preadditive]
  exact (@Quotient.functor_map_eq_iff _ _ (BarNatan.signRel C) hs _ _ f g).symm

/-- Property. For a preadditive category the projectivization is isomorphic, under `C`, to
`BarNatan.Projectivization`: there are functors in both directions, inverse to each other, that
commute with the two quotient functors. -/
theorem exists_iso_barNatan :
    ∃ (F : SignProjectivization C ⥤ BarNatan.Projectivization C)
      (G : BarNatan.Projectivization C ⥤ SignProjectivization C),
      functor C ⋙ F = BarNatan.Projectivization.functor C ∧
        BarNatan.Projectivization.functor C ⋙ G = functor C ∧
        F ⋙ G = 𝟭 _ ∧ G ⋙ F = 𝟭 _ := by
  have H : ∀ (x y : C) (f₁ f₂ : x ⟶ y), negRel C f₁ f₂ →
      (BarNatan.Projectivization.functor C).map f₁ =
        (BarNatan.Projectivization.functor C).map f₂ := by
    rintro x y f₁ f₂ h
    exact Quotient.sound (BarNatan.signRel C)
      (Or.inr (by rw [show f₂ = -f₁ from h, neg_neg]))
  have H' : ∀ (x y : C) (f₁ f₂ : x ⟶ y), BarNatan.signRel C f₁ f₂ →
      (functor C).map f₁ = (functor C).map f₂ := by
    rintro x y f₁ f₂ (h | h)
    · rw [h]
    · rw [h, functor_map_neg]
  refine ⟨Quotient.lift (negRel C) _ H, Quotient.lift (BarNatan.signRel C) _ H',
    Quotient.lift_spec _ _ H, Quotient.lift_spec _ _ H', ?_, ?_⟩
  · have h1 : functor C ⋙ (Quotient.lift (negRel C) _ H ⋙
        Quotient.lift (BarNatan.signRel C) _ H') = functor C := by
      have e : functor C ⋙ Quotient.lift (negRel C) _ H = BarNatan.Projectivization.functor C :=
        Quotient.lift_spec _ _ H
      rw [← Functor.assoc, e]
      exact Quotient.lift_spec _ _ H'
    have hid : ∀ (x y : C) (f₁ f₂ : x ⟶ y), negRel C f₁ f₂ →
        (functor C).map f₁ = (functor C).map f₂ := fun x y f₁ f₂ h => Quotient.sound _ h
    exact (Quotient.lift_unique (negRel C) (functor C) hid _ h1).trans
      (Quotient.lift_unique (negRel C) (functor C) hid (𝟭 _) rfl).symm
  · have h1 : BarNatan.Projectivization.functor C ⋙ (Quotient.lift (BarNatan.signRel C) _ H' ⋙
        Quotient.lift (negRel C) _ H) = BarNatan.Projectivization.functor C := by
      have e : BarNatan.Projectivization.functor C ⋙ Quotient.lift (BarNatan.signRel C) _ H' =
          functor C := Quotient.lift_spec _ _ H'
      rw [← Functor.assoc, e]
      exact Quotient.lift_spec _ _ H
    have hid : ∀ (x y : C) (f₁ f₂ : x ⟶ y), BarNatan.signRel C f₁ f₂ →
        (BarNatan.Projectivization.functor C).map f₁ =
          (BarNatan.Projectivization.functor C).map f₂ :=
      fun x y f₁ f₂ h => Quotient.sound _ h
    exact (Quotient.lift_unique (BarNatan.signRel C) _ hid _ h1).trans
      (Quotient.lift_unique (BarNatan.signRel C) _ hid (𝟭 _) rfl).symm

end Preadditive

section Integers

/-- Example. In the category with one object of the ring of integers, two integers have the
same class exactly when they have the same absolute value. -/
theorem int_map_eq_iff (a b : ℤ) :
    (functor (SingleObj ℤ)).map (X := SingleObj.star ℤ) (Y := SingleObj.star ℤ) a =
      (functor (SingleObj ℤ)).map (X := SingleObj.star ℤ) (Y := SingleObj.star ℤ) b ↔
      a.natAbs = b.natAbs := by
  rw [functor_map_eq_iff_of_preadditive, Int.natAbs_eq_natAbs_iff]

/-- Value. The classes of `1` and `-1` coincide. -/
theorem int_map_neg_one :
    (functor (SingleObj ℤ)).map (X := SingleObj.star ℤ) (Y := SingleObj.star ℤ) (-1 : ℤ) =
      (functor (SingleObj ℤ)).map (X := SingleObj.star ℤ) (Y := SingleObj.star ℤ) (1 : ℤ) := by
  rw [int_map_eq_iff]
  rfl

/-- Value. The classes of `1` and `2` differ: only signs are identified. -/
theorem int_map_one_ne_map_two :
    (functor (SingleObj ℤ)).map (X := SingleObj.star ℤ) (Y := SingleObj.star ℤ) (1 : ℤ) ≠
      (functor (SingleObj ℤ)).map (X := SingleObj.star ℤ) (Y := SingleObj.star ℤ) (2 : ℤ) := by
  rw [Ne, int_map_eq_iff]
  decide

/-- Property. Composition is induced from `C`: the composite of the classes of two integers is
the class of their product. -/
theorem int_map_comp (a b : ℤ) :
    (functor (SingleObj ℤ)).map (X := SingleObj.star ℤ) (Y := SingleObj.star ℤ) a ≫
      (functor (SingleObj ℤ)).map (X := SingleObj.star ℤ) (Y := SingleObj.star ℤ) b =
      (functor (SingleObj ℤ)).map (X := SingleObj.star ℤ) (Y := SingleObj.star ℤ) (b * a) := by
  rw [← Functor.map_comp]
  rfl

/-- Example. Over the integers modulo two every morphism is its own negative, and the
projectivization identifies nothing. -/
theorem zmod_two_map_injective :
    Function.Injective (fun a : ZMod 2 =>
      (functor (SingleObj (ZMod 2))).map (X := SingleObj.star _) (Y := SingleObj.star _) a) := by
  intro a b h
  have hneg : ∀ b : ZMod 2, -b = b := by decide
  rcases (functor_map_eq_iff_of_preadditive (C := SingleObj (ZMod 2)) (X := SingleObj.star _)
    (Y := SingleObj.star _) a b).1 h with h | h
  · exact h
  · exact h.trans (hneg b)

end Integers

section Rationals

/-- Example. In the category with one object of the field of rational numbers, two rationals
have the same class exactly when they have the same absolute value. -/
theorem rat_map_eq_iff (a b : ℚ) :
    (functor (SingleObj ℚ)).map (X := SingleObj.star ℚ) (Y := SingleObj.star ℚ) a =
      (functor (SingleObj ℚ)).map (X := SingleObj.star ℚ) (Y := SingleObj.star ℚ) b ↔
      abs a = abs b := by
  rw [functor_map_eq_iff_of_preadditive, abs_eq_abs]

/-- Value. The rational numbers `1` and `2` are both invertible, and their classes differ: the
projectivization divides out the sign only, not every invertible scalar. -/
theorem rat_map_one_ne_map_two :
    (functor (SingleObj ℚ)).map (X := SingleObj.star ℚ) (Y := SingleObj.star ℚ) (1 : ℚ) ≠
      (functor (SingleObj ℚ)).map (X := SingleObj.star ℚ) (Y := SingleObj.star ℚ) (2 : ℚ) := by
  rw [Ne, rat_map_eq_iff]
  norm_num

end Rationals

section Units

/-- The group of nonzero rational numbers as a category with one object: a morphism is a
nonzero rational number, and the composite of `a` and then `b` is `b * a`. -/
def RatUnits : Type :=
  SingleObj ℚˣ

instance RatUnits.instCategory : Category RatUnits :=
  inferInstanceAs (Category (SingleObj ℚˣ))

/-- The negation of the morphisms of `RatUnits`: that of the rational numbers. -/
instance RatUnits.instNeg (X Y : RatUnits) : Neg (X ⟶ Y) :=
  inferInstanceAs (Neg ℚˣ)

/-- Example. The group of nonzero rational numbers, as a category with one object, carries a
negation compatible with composition and is not preadditive: it has no zero morphism. In its
projectivization two nonzero rationals have the same class exactly when they are equal or
opposite, so `2` and `-2` are identified and `2` and `3` are not. -/
theorem units_map_eq_iff (X Y : RatUnits) (a b : X ⟶ Y) :
    (functor RatUnits).map a = (functor RatUnits).map b ↔ a = b ∨ a = -b :=
  functor_map_eq_iff (C := RatUnits) (fun f => neg_neg (G := ℚˣ) f)
    (fun f g => mul_neg (α := ℚˣ) g f) (fun f g => neg_mul (α := ℚˣ) g f) a b

end Units

section Kob

open BarNatan

/-- Example. In Bar-Natan's category `Kob` of formal complexes over the additive closure of
the cobordism category modulo local relations, two chain maps have the same class in `Kob/±`
exactly when they are equal or opposite. -/
theorem kob_map_eq_iff (k : ℕ) {K L : Kom (Mat_ (Cob3l k))} (f g : K ⟶ L) :
    (functor (Kom (Mat_ (Cob3l k)))).map f = (functor (Kom (Mat_ (Cob3l k)))).map g ↔
      f = g ∨ f = -g :=
  functor_map_eq_iff_of_preadditive f g

/-- Example. In the category `Kob/h` of the same complexes up to homotopy, two homotopy classes
of chain maps have the same class in `Kob/±h` exactly when they are equal or opposite. -/
theorem kobH_map_eq_iff (k : ℕ) {K L : KomH (Mat_ (Cob3l k))} (f g : K ⟶ L) :
    (functor (KomH (Mat_ (Cob3l k)))).map f = (functor (KomH (Mat_ (Cob3l k)))).map g ↔
      f = g ∨ f = -g :=
  functor_map_eq_iff_of_preadditive f g

end Kob

end SignProjectivizationSanity

end CategoryTheory
