import Canon.CategoryTheory.Bicategory.Gray
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Tactic.Ring

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace CategoryTheory.Bicategory.GraySanity

/-- The arrow category `[1] = {0 ≤ 1}` as a locally discrete (strict) 2-category. -/
abbrev Arrow2 : Type := LocallyDiscrete (Fin 2)

/-- The generating arrow `0 ⟶ 1` of `[1]`. -/
def arr : (⟨0⟩ : Arrow2) ⟶ ⟨1⟩ := (homOfLE (by decide : (0 : Fin 2) ≤ 1)).toLoc

/-- The single object of the 2-category of monotone self-maps of `ℕ`. -/
structure MonoN : Type where
  /-- The unique point. -/
  pt : Unit

/-- 1-cells are monotone maps `ℕ →o ℕ`, `f ≫ g = g ∘ f`, 2-cells are pointwise `≤`. -/
instance : Bicategory.{0, 0} MonoN where
  Hom _ _ := ℕ →o ℕ
  id _ := OrderHom.id
  comp f g := g.comp f
  homCategory _ _ := Preorder.smallCategory (ℕ →o ℕ)
  whiskerLeft f _ _ η := homOfLE (OrderHom.le_def.mpr fun n => OrderHom.le_def.mp (leOfHom η) (f n))
  whiskerRight η h :=
    homOfLE (OrderHom.le_def.mpr fun n => h.monotone (OrderHom.le_def.mp (leOfHom η) n))
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  whiskerLeft_id _ _ := Subsingleton.elim _ _
  whiskerLeft_comp _ _ _ _ _ _ := Subsingleton.elim _ _
  id_whiskerLeft _ := Subsingleton.elim _ _
  comp_whiskerLeft _ _ _ _ _ := Subsingleton.elim _ _
  id_whiskerRight _ _ := Subsingleton.elim _ _
  comp_whiskerRight _ _ _ := Subsingleton.elim _ _
  whiskerRight_id _ := Subsingleton.elim _ _
  whiskerRight_comp _ _ _ := Subsingleton.elim _ _
  whisker_assoc _ _ _ _ _ := Subsingleton.elim _ _
  whisker_exchange _ _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

/-- `MonoN` is a strict 2-category. -/
instance : Bicategory.Strict MonoN where
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  leftUnitor_eqToIso _ := Iso.ext (Subsingleton.elim _ _)
  rightUnitor_eqToIso _ := Iso.ext (Subsingleton.elim _ _)
  associator_eqToIso _ _ _ := Iso.ext (Subsingleton.elim _ _)

/-- A 1-cell of `MonoN` as the monotone map it is. -/
def toOH {x y : MonoN} (f : x ⟶ y) : ℕ →o ℕ := f

/-- A 2-cell of `MonoN` from a pointwise inequality. -/
def twoCell {x y : MonoN} {f g : x ⟶ y} (h : ∀ n, toOH f n ≤ toOH g n) : f ⟶ g :=
  @homOfLE (ℕ →o ℕ) _ f g (OrderHom.le_def.mpr h)

/-- The pointwise inequality underlying a 2-cell of `MonoN`. -/
lemma le_of_twoCell {x y : MonoN} {f g : x ⟶ y} (φ : f ⟶ g) (n : ℕ) : toOH f n ≤ toOH g n :=
  OrderHom.le_def.mp (@leOfHom (ℕ →o ℕ) _ f g φ) n

/-- 1-cells of `MonoN` agreeing pointwise are equal. -/
lemma hom_ext {x y : MonoN} {f g : x ⟶ y} (h : ∀ n, toOH f n = toOH g n) : f = g :=
  @DFunLike.ext (ℕ →o ℕ) ℕ (fun _ => ℕ) _ f g h

/-- `n ↦ (n + a) * 2 ^ b`. -/
def shiftScale (a b : ℕ) : ℕ →o ℕ :=
  ⟨fun n => (n + a) * 2 ^ b, fun _ _ h => Nat.mul_le_mul_right _ (Nat.add_le_add_right h _)⟩

lemma shiftScale_comp_le (n a a' b b' : ℕ) :
    ((n + a) * 2 ^ b + a') * 2 ^ b' ≤ (n + (a + a')) * 2 ^ (b + b') := by
  have h1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have h2 : a' * 2 ^ b' ≤ a' * 2 ^ b' * 2 ^ b := Nat.le_mul_of_pos_right _ h1
  calc ((n + a) * 2 ^ b + a') * 2 ^ b' = (n + a) * (2 ^ b * 2 ^ b') + a' * 2 ^ b' := by ring
    _ ≤ (n + a) * (2 ^ b * 2 ^ b') + a' * 2 ^ b' * 2 ^ b := Nat.add_le_add_left h2 _
    _ = (n + (a + a')) * 2 ^ (b + b') := by rw [pow_add]; ring

/-- The lax square `[1] × [1] ⥤ᴸ MonoN`, `(i, j) ⟶ (i', j')` ↦
`shiftScale (i' - i) (j' - j)`. -/
def laxSquare : Arrow2 × Arrow2 ⥤ᴸ MonoN where
  obj _ := ⟨()⟩
  map {x y} _ := shiftScale (y.1.as.val - x.1.as.val) (y.2.as.val - x.2.as.val)
  map₂ _ := 𝟙 _
  mapId x := twoCell fun n => by
    show n ≤ (n + (x.1.as.val - x.1.as.val)) * 2 ^ (x.2.as.val - x.2.as.val)
    simp
  mapComp {x y z} f g := twoCell fun n => by
    have h1 : x.1.as.val ≤ y.1.as.val := leOfHom f.1.as
    have h2 : y.1.as.val ≤ z.1.as.val := leOfHom g.1.as
    have h3 : x.2.as.val ≤ y.2.as.val := leOfHom f.2.as
    have h4 : y.2.as.val ≤ z.2.as.val := leOfHom g.2.as
    show ((n + (y.1.as.val - x.1.as.val)) * 2 ^ (y.2.as.val - x.2.as.val) +
        (z.1.as.val - y.1.as.val)) * 2 ^ (z.2.as.val - y.2.as.val) ≤
      (n + (z.1.as.val - x.1.as.val)) * 2 ^ (z.2.as.val - x.2.as.val)
    rw [show z.1.as.val - x.1.as.val = (y.1.as.val - x.1.as.val) + (z.1.as.val - y.1.as.val) by
        omega,
      show z.2.as.val - x.2.as.val = (y.2.as.val - x.2.as.val) + (z.2.as.val - y.2.as.val) by
        omega]
    exact shiftScale_comp_le _ _ _ _ _
  map₂_id _ := Subsingleton.elim _ _
  map₂_comp _ _ := Subsingleton.elim _ _
  mapComp_naturality_left _ _ := Subsingleton.elim _ _
  mapComp_naturality_right := by intros; exact Subsingleton.elim _ _
  map₂_associator _ _ _ := Subsingleton.elim _ _
  map₂_leftUnitor _ := Subsingleton.elim _ _
  map₂_rightUnitor _ := Subsingleton.elim _ _

/-- Characterisation: the lax square, a lax functor on `[1] × [1]`, is a lax cubical functor:
strictly unital, strict on `(f, g₁) ≫ (1, g₂)` and `(f₁, 1) ≫ (f₂, g)`.
Catalogue: ht-con-gray-tensor-product-2. -/
theorem laxSquare_isCubical : laxSquare.IsCubical := by
  refine ⟨fun x => ⟨hom_ext fun n => ?_, Subsingleton.elim _ _⟩,
    fun {a a' b b' b''} f g₁ g₂ => ⟨hom_ext fun n => ?_, Subsingleton.elim _ _⟩,
    fun {a a' a'' b b'} f₁ f₂ g => ⟨hom_ext fun n => ?_, Subsingleton.elim _ _⟩⟩
  · show n = (n + (x.1.as.val - x.1.as.val)) * 2 ^ (x.2.as.val - x.2.as.val)
    simp
  · have h3 : b.as.val ≤ b'.as.val := leOfHom g₁.as
    have h4 : b'.as.val ≤ b''.as.val := leOfHom g₂.as
    show ((n + (a'.as.val - a.as.val)) * 2 ^ (b'.as.val - b.as.val) + (a'.as.val - a'.as.val)) *
        2 ^ (b''.as.val - b'.as.val) = (n + (a'.as.val - a.as.val)) * 2 ^ (b''.as.val - b.as.val)
    rw [show b''.as.val - b.as.val = (b'.as.val - b.as.val) + (b''.as.val - b'.as.val) by omega,
      pow_add, Nat.sub_self, Nat.add_zero, Nat.mul_assoc]
  · have h1 : a.as.val ≤ a'.as.val := leOfHom f₁.as
    have h2 : a'.as.val ≤ a''.as.val := leOfHom f₂.as
    show ((n + (a'.as.val - a.as.val)) * 2 ^ (b.as.val - b.as.val) + (a''.as.val - a'.as.val)) *
        2 ^ (b'.as.val - b.as.val) = (n + (a''.as.val - a.as.val)) * 2 ^ (b'.as.val - b.as.val)
    rw [show a''.as.val - a.as.val = (a'.as.val - a.as.val) + (a''.as.val - a'.as.val) by omega,
      Nat.sub_self, pow_zero, Nat.mul_one, Nat.add_assoc]

/-- Test (ht-con-gray-tensor-product-2; dimension additivity, `1 + 1 = 2`): in any lax Gray tensor
product `[1] ⊠ [1]`, the interchange 2-cell `(1, g) ≫ (f, 1) ⟶ (f, g)` of the two generating arrows
is NOT invertible, so `[1] ⊠ [1]` is a genuine 2-category, whereas `[1] × [1]` is locally discrete.
-/
theorem laxGrayTensorProduct_arrow_interchange_not_isIso
    (T : LaxGrayTensorProduct Arrow2 Arrow2) :
    ¬ IsIso (T.univ.interchange arr arr) := by
  intro hiso
  let G := T.lift laxSquare laxSquare_isCubical
  have key : ∀ K : Arrow2 × Arrow2 ⥤ᴸ MonoN, T.univ.comp G.toPseudofunctor.toLax = K →
      Nonempty (K.map ((𝟙 (⟨0⟩ : Arrow2) ×ₘ arr) ≫ (arr ×ₘ 𝟙 (⟨1⟩ : Arrow2))) ⟶
        K.map (𝟙 (⟨0⟩ : Arrow2) ×ₘ arr) ≫ K.map (arr ×ₘ 𝟙 (⟨1⟩ : Arrow2))) := by
    rintro K rfl
    exact ⟨G.map₂ (inv (T.univ.interchange arr arr)) ≫ (G.mapComp _ _).hom⟩
  obtain ⟨φ⟩ := key _ (T.univ_comp_lift _ _)
  have h : (2 : ℕ) ≤ 1 := le_of_twoCell φ 0
  exact absurd h (by decide)

/-- Agreement (ht-con-gray-tensor-product-2) with the cartesian product (of which `⊠` is a
localization): every strict 2-functor out of `B × C` is a lax cubical functor (all its constraints
are identities). -/
theorem isCubical_of_strictPseudofunctor {B C D : Type} [Bicategory.{0, 0} B]
    [Bicategory.{0, 0} C] [Bicategory.{0, 0} D] (F : StrictPseudofunctor (B × C) D) :
    F.toPseudofunctor.toLax.IsCubical := by
  refine ⟨fun x => ⟨(F.map_id x).symm, ?_⟩, fun f g₁ g₂ => ⟨(F.map_comp _ _).symm, ?_⟩,
    fun f₁ f₂ g => ⟨(F.map_comp _ _).symm, ?_⟩⟩
  · simp [F.mapId_eq_eqToIso]
    rfl
  · simp [F.mapComp_eq_eqToIso]
    rfl
  · simp [F.mapComp_eq_eqToIso]
    rfl

/-- A non-normal functor `[1] × [1] ⥤ᴸ MonoN` sending every 1-cell to `n ↦ max n 1`. -/
def maxOne : Arrow2 × Arrow2 ⥤ᴸ MonoN where
  obj _ := ⟨()⟩
  map _ := ⟨fun n => max n 1, fun _ _ h => max_le_max h le_rfl⟩
  map₂ _ := 𝟙 _
  mapId _ := twoCell fun n => le_max_left n 1
  mapComp _ _ := twoCell fun n => by
    show max (max n 1) 1 ≤ max n 1
    exact max_le le_rfl (le_max_right _ _)
  map₂_id _ := Subsingleton.elim _ _
  map₂_comp _ _ := Subsingleton.elim _ _
  mapComp_naturality_left _ _ := Subsingleton.elim _ _
  mapComp_naturality_right := by intros; exact Subsingleton.elim _ _
  map₂_associator _ _ _ := Subsingleton.elim _ _
  map₂_leftUnitor _ := Subsingleton.elim _ _
  map₂_rightUnitor _ := Subsingleton.elim _ _

/-- Non-instance (ht-con-gray-tensor-product-2; normality): the functor sending every 1-cell to `n ↦
max n 1` is strict on every composite, yet is NOT lax cubical, because it does not send identity
1-cells to identities. -/
theorem maxOne_not_isCubical : ¬ maxOne.IsCubical := by
  intro h
  obtain ⟨e, -⟩ := h.1 (⟨0⟩, ⟨0⟩)
  have h0 : (0 : ℕ) = 1 := congrArg (fun k => toOH k 0) e
  exact absurd h0 (by decide)

end CategoryTheory.Bicategory.GraySanity

