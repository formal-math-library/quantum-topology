/-
Tests of condensations in an `n`-category: the cases `n = 0`, `1`, `2` and `3`.
-/
import Canon.CategoryTheory.Idempotents.Condensation
import Canon.CategoryTheory.Idempotents.HigherCondensation
import Canon.Lemmas.CategoryTheory.Bicategory.VecCopies
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Tests of condensations in an `n`-category

* `n = 0`: a condensation is an equality.
* `n = 1`: a condensation of `X` onto `Y` in a category is a retraction of `X` onto `Y`, that is,
  Mathlib's `Retract Y X`; `Bool` condenses onto `PUnit` and not the other way; the source's
  example, a non-zero morphism to an object with scalar endomorphisms, with its instances for
  the projection of the plane onto the line over the rational and over the complex numbers.
* `n = 2`: in a bicategory it is `CategoryTheory.Bicategory.Condensation`; the set `Bool` in the
  one-object bicategory of sets, where the composite is not isomorphic to the identity.
* `n = 3`: the same set one level further down.
-/

namespace CategoryTheory.PreNCategory.CondensationSanity

universe t w v u

open Category

/-! ### Every level -/

/-- For `n = 0` a condensation is an equality. -/
theorem nonempty_condensation_zero_iff (C : PreNCategory.{u} 0) (X Y : C.Obj) :
    Nonempty (Condensation C X Y) ↔ X = Y :=
  ⟨fun ⟨h⟩ => h.down.down, fun h => ⟨⟨⟨h⟩⟩⟩⟩

/-- For `n = 0` there is at most one condensation. -/
theorem subsingleton_condensation_zero (C : PreNCategory.{u} 0) (X Y : C.Obj) :
    Subsingleton (Condensation C X Y) :=
  ⟨fun ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ => rfl⟩

/-- The two 1-morphisms of a condensation one level up, and the condensation one level down
that it contains. -/
theorem nonempty_condensation_succ_iff {n : ℕ} (C : PreNCategory.{u} (n + 1)) (X Y : C.Obj) :
    Nonempty (Condensation C X Y) ↔
      ∃ (f : (C.Hom X Y).Obj) (g : (C.Hom Y X).Obj),
        Nonempty (Condensation (C.Hom Y Y) (C.comp g f) (C.id Y)) :=
  ⟨fun ⟨c⟩ => ⟨c.1, c.2.1, ⟨c.2.2⟩⟩, fun ⟨f, g, ⟨c⟩⟩ => ⟨⟨f, g, c⟩⟩⟩

/-! ### Categories -/

section Categories

variable {C : Type u} [Category.{v} C]

/-- In a category a condensation of `X` onto `Y` is the same as the structure of a retract of `X`
on `Y`: the morphism `f : X ⟶ Y` is the retraction and `g : Y ⟶ X` the section. -/
def condensationEquivRetract (X Y : C) :
    Condensation (ofCategory.{t} C) ⟨X⟩ ⟨Y⟩ ≃ Retract Y X where
  toFun c := ⟨c.2.1.down, c.1.down, congrArg ULift.down c.2.2.down.down⟩
  invFun r := ⟨⟨r.r⟩, ⟨r.i⟩, ⟨⟨congrArg ULift.up r.retract⟩⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- An object `X` of a category condenses onto `Y` exactly when `Y` is a retract of `X`. -/
theorem nonempty_condensation_ofCategory_iff_nonempty_retract (X Y : C) :
    Nonempty (Condensation (ofCategory.{t} C) ⟨X⟩ ⟨Y⟩) ↔ Nonempty (Retract Y X) :=
  (condensationEquivRetract X Y).nonempty_congr

/-- In a category a condensation of `X` onto `Y` is a pair `f : X ⟶ Y`, `g : Y ⟶ X` with
`g ≫ f = 𝟙 Y`. -/
theorem nonempty_condensation_ofCategory_iff (X Y : C) :
    Nonempty (Condensation (ofCategory.{t} C) ⟨X⟩ ⟨Y⟩) ↔
      ∃ (f : X ⟶ Y) (g : Y ⟶ X), g ≫ f = 𝟙 Y :=
  ⟨fun ⟨c⟩ => ⟨c.1.down, c.2.1.down, congrArg ULift.down c.2.2.down.down⟩,
    fun ⟨f, g, h⟩ => ⟨⟨⟨f⟩, ⟨g⟩, ⟨⟨congrArg ULift.up h⟩⟩⟩⟩⟩

/-- Every object of a category condenses onto itself. -/
theorem nonempty_condensation_ofCategory_self (X : C) :
    Nonempty (Condensation (ofCategory.{t} C) ⟨X⟩ ⟨X⟩) :=
  (nonempty_condensation_ofCategory_iff X X).2 ⟨𝟙 X, 𝟙 X, comp_id _⟩

/-- Isomorphic objects of a category condense onto each other. -/
theorem nonempty_condensation_ofCategory_of_iso {X Y : C} (e : X ≅ Y) :
    Nonempty (Condensation (ofCategory.{t} C) ⟨X⟩ ⟨Y⟩) :=
  (nonempty_condensation_ofCategory_iff X Y).2 ⟨e.hom, e.inv, e.inv_hom_id⟩

/-- Condensations in a category compose. -/
theorem nonempty_condensation_ofCategory_trans {X Y Z : C}
    (h₁ : Nonempty (Condensation (ofCategory.{t} C) ⟨X⟩ ⟨Y⟩))
    (h₂ : Nonempty (Condensation (ofCategory.{t} C) ⟨Y⟩ ⟨Z⟩)) :
    Nonempty (Condensation (ofCategory.{t} C) ⟨X⟩ ⟨Z⟩) := by
  obtain ⟨f, g, h⟩ := (nonempty_condensation_ofCategory_iff X Y).1 h₁
  obtain ⟨f', g', h'⟩ := (nonempty_condensation_ofCategory_iff Y Z).1 h₂
  exact (nonempty_condensation_ofCategory_iff X Z).2
    ⟨f ≫ f', g' ≫ g, by rw [assoc, ← assoc g, h, id_comp, h']⟩

/-- The source's example: in a category linear over a field `k`, let `one` be an object all of
whose endomorphisms are scalars, and `f : X ⟶ one` a morphism that is non-zero on the image of
some `s : one ⟶ X`.  Then `f`, with a multiple of `s`, is a condensation of `X` onto `one`. -/
theorem exists_condensation_of_comp_ne_zero {k : Type w} [Field k] [Preadditive C] [Linear k C]
    {X one : C} (hone : ∀ φ : one ⟶ one, ∃ a : k, φ = a • 𝟙 one) (f : X ⟶ one) (s : one ⟶ X)
    (hsf : s ≫ f ≠ 0) :
    ∃ c : Condensation (ofCategory.{t} C) ⟨X⟩ ⟨one⟩, c.1 = ⟨f⟩ := by
  obtain ⟨a, ha⟩ := hone (s ≫ f)
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hsf (by rw [ha, zero_smul])
  exact ⟨⟨⟨f⟩, ⟨a⁻¹ • s⟩, ⟨⟨congrArg ULift.up
    (by rw [Linear.smul_comp, ha, smul_smul, inv_mul_cancel₀ ha0, one_smul])⟩⟩⟩, rfl⟩

end Categories

/-! ### Sets and vector spaces -/

/-- The set `Bool` condenses onto `PUnit` in the category of sets. -/
theorem nonempty_condensation_bool_punit :
    Nonempty (Condensation (ofCategory.{0} (Type)) ⟨Bool⟩ ⟨PUnit⟩) :=
  (nonempty_condensation_ofCategory_iff _ _).2 ⟨↾fun _ => PUnit.unit, ↾fun _ => true, rfl⟩

/-- The direction matters: `PUnit` does not condense onto `Bool`. -/
theorem not_nonempty_condensation_punit_bool :
    ¬ Nonempty (Condensation (ofCategory.{0} (Type)) ⟨PUnit⟩ ⟨Bool⟩) := by
  rw [nonempty_condensation_ofCategory_iff]
  rintro ⟨f, g, h⟩
  have h' : ∀ b : Bool, f (g b) = b := fun b => congrArg (fun φ : (Bool : Type) ⟶ Bool => φ b) h
  exact Bool.false_ne_true ((h' false).symm.trans (h' true))

/-- The projection of the rational plane onto its first coordinate is a condensation of the
plane onto the line in the category of rational vector spaces: an instance of
`exists_condensation_of_comp_ne_zero`, every endomorphism of the line being a scalar. -/
theorem exists_condensation_fst :
    ∃ c : Condensation (ofCategory.{0} (ModuleCat.{0} ℚ)) ⟨ModuleCat.of ℚ (ℚ × ℚ)⟩
        ⟨ModuleCat.of ℚ ℚ⟩,
      c.1 = ⟨ModuleCat.ofHom (LinearMap.fst ℚ ℚ ℚ)⟩ := by
  refine exists_condensation_of_comp_ne_zero (k := ℚ)
    (fun (φ : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ) => ⟨ModuleCat.Hom.hom φ (1 : ℚ), ?_⟩) _
    (ModuleCat.ofHom (LinearMap.inl ℚ ℚ ℚ)) ?_
  · ext
    simp
  · intro h
    have h1 := congrArg (fun ψ : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ =>
      ModuleCat.Hom.hom ψ (1 : ℚ)) h
    simp at h1

/-- The source's example over the complex numbers.  In the category of complex vector spaces,
which is semisimple, the line is a simple object and the projection of the plane onto its first
coordinate is a non-zero morphism to it; with the inclusion of the first coordinate as its
splitting, it is a condensation of the plane onto the line. -/
theorem exists_condensation_fst_complex :
    Simple (ModuleCat.of ℂ ℂ) ∧ ModuleCat.ofHom (LinearMap.fst ℂ ℂ ℂ) ≠ 0 ∧
      ∃ c : Condensation (ofCategory.{0} (ModuleCat.{0} ℂ)) ⟨ModuleCat.of ℂ (ℂ × ℂ)⟩
          ⟨ModuleCat.of ℂ ℂ⟩,
        c.1 = ⟨ModuleCat.ofHom (LinearMap.fst ℂ ℂ ℂ)⟩ ∧
          c.2.1 = ⟨ModuleCat.ofHom (LinearMap.inl ℂ ℂ ℂ)⟩ := by
  refine ⟨simple_of_finrank_eq_one (k := ℂ) (Module.finrank_self ℂ), fun h => ?_,
    ⟨⟨ModuleCat.ofHom (LinearMap.fst ℂ ℂ ℂ)⟩, ⟨ModuleCat.ofHom (LinearMap.inl ℂ ℂ ℂ)⟩,
      ⟨⟨congrArg ULift.up ?_⟩⟩⟩, rfl, rfl⟩
  · have h1 := congrArg (fun ψ : ModuleCat.of ℂ (ℂ × ℂ) ⟶ ModuleCat.of ℂ ℂ =>
      ModuleCat.Hom.hom ψ ((1 : ℂ), (0 : ℂ))) h
    simp at h1
  · ext
    simp

/-- The line does not condense onto the plane. -/
theorem not_nonempty_condensation_line_plane :
    ¬ Nonempty (Condensation (ofCategory.{0} (ModuleCat.{0} ℚ)) ⟨ModuleCat.of ℚ ℚ⟩
      ⟨ModuleCat.of ℚ (ℚ × ℚ)⟩) := by
  rw [nonempty_condensation_ofCategory_iff]
  rintro ⟨f, g, h⟩
  have hinj : Function.Injective (ModuleCat.Hom.hom g) := by
    intro x y hxy
    have hx := congrArg (fun ψ : ModuleCat.of ℚ (ℚ × ℚ) ⟶ ModuleCat.of ℚ (ℚ × ℚ) =>
      ModuleCat.Hom.hom ψ x) h
    have hy := congrArg (fun ψ : ModuleCat.of ℚ (ℚ × ℚ) ⟶ ModuleCat.of ℚ (ℚ × ℚ) =>
      ModuleCat.Hom.hom ψ y) h
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply]
      at hx hy
    rw [← hx, ← hy, hxy]
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simp at this

/-! ### Bicategories -/

section Bicategories

variable {B : Type u} [Bicategory.{w, v} B]

/-- In a bicategory the condensations defined by induction are the condensations
`CategoryTheory.Bicategory.Condensation`: two 1-morphisms `f : X ⟶ Y` and `g : Y ⟶ X` and a
retraction of `g ≫ f` onto `𝟙 Y`. -/
def condensationEquivBicategory (X Y : B) :
    Condensation (ofBicategory B) ⟨X⟩ ⟨Y⟩ ≃ Bicategory.Condensation X Y where
  toFun c := ⟨c.1.down, c.2.1.down,
    ⟨c.2.2.2.1.down, c.2.2.1.down, congrArg ULift.down c.2.2.2.2.down.down⟩⟩
  invFun c := ⟨⟨c.f⟩, ⟨c.g⟩, ⟨c.retract.r⟩, ⟨c.retract.i⟩, ⟨⟨congrArg ULift.up c.retract.retract⟩⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- An object `X` of a bicategory condenses onto `Y` in the sense of the induction exactly when
there is a condensation `CategoryTheory.Bicategory.Condensation X Y`. -/
theorem nonempty_condensation_ofBicategory_iff_nonempty (X Y : B) :
    Nonempty (Condensation (ofBicategory B) ⟨X⟩ ⟨Y⟩) ↔ Nonempty (Bicategory.Condensation X Y) :=
  (condensationEquivBicategory X Y).nonempty_congr

/-- In a bicategory a condensation of `X` onto `Y` consists of 1-morphisms `f`, `g` and
2-morphisms `i : 𝟙 Y ⟶ g ≫ f` and `r : g ≫ f ⟶ 𝟙 Y` with `i ≫ r = 𝟙`. -/
theorem nonempty_condensation_ofBicategory_iff (X Y : B) :
    Nonempty (Condensation (ofBicategory B) ⟨X⟩ ⟨Y⟩) ↔
      ∃ (f : X ⟶ Y) (g : Y ⟶ X) (i : 𝟙 Y ⟶ g ≫ f) (r : g ≫ f ⟶ 𝟙 Y), i ≫ r = 𝟙 (𝟙 Y) :=
  ⟨fun ⟨c⟩ => ⟨c.1.down, c.2.1.down, c.2.2.2.1.down, c.2.2.1.down,
      congrArg ULift.down c.2.2.2.2.down.down⟩,
    fun ⟨f, g, i, r, h⟩ => ⟨⟨⟨f⟩, ⟨g⟩, ⟨r⟩, ⟨i⟩, ⟨⟨congrArg ULift.up h⟩⟩⟩⟩⟩

/-- Every object of a bicategory condenses onto itself, by the identity 1-morphisms and the
unitor. -/
theorem nonempty_condensation_ofBicategory_self (X : B) :
    Nonempty (Condensation (ofBicategory B) ⟨X⟩ ⟨X⟩) :=
  (nonempty_condensation_ofBicategory_iff X X).2
    ⟨𝟙 X, 𝟙 X, (Bicategory.leftUnitor (𝟙 X)).inv, (Bicategory.leftUnitor (𝟙 X)).hom,
      (Bicategory.leftUnitor (𝟙 X)).inv_hom_id⟩

end Bicategories

/-! ### The one-object bicategory of sets -/

section Sets

open MonoidalCategory

/-- In the one-object bicategory of sets, whose 1-morphisms are the sets, composed by the
product, and whose 2-morphisms are the maps, the set `Bool`, with itself, is a condensation of
the object onto itself: `PUnit` is a retract of `Bool × Bool`. -/
theorem exists_condensation_bool :
    ∃ c : Condensation (ofBicategory (MonoidalSingleObj (Type))) ⟨MonoidalSingleObj.star (Type)⟩
        ⟨MonoidalSingleObj.star (Type)⟩,
      c.1 = ⟨Bool⟩ ∧ c.2.1 = ⟨Bool⟩ :=
  ⟨⟨⟨Bool⟩, ⟨Bool⟩, ⟨↾fun _ => PUnit.unit⟩, ⟨↾fun _ => (true, true)⟩, ⟨⟨rfl⟩⟩⟩, rfl, rfl⟩

/-- The set `Bool`, as a 1-morphism of the one-object bicategory of sets. -/
abbrev boolCell : MonoidalSingleObj.star (Type) ⟶ MonoidalSingleObj.star (Type) := Bool

/-- This condensation is not an equivalence: the composite of `Bool` with itself is not
isomorphic to the identity 1-morphism. -/
theorem not_nonempty_iso_bool_comp_bool : ¬ Nonempty (boolCell ≫ boolCell ≅ 𝟙 _) := by
  rintro ⟨e⟩
  have e' : (Bool × Bool : Type) ≅ PUnit := e
  exact absurd (e'.toEquiv.injective (Subsingleton.elim (e'.toEquiv (true, true))
    (e'.toEquiv (false, false)))) (by decide)

/-- No condensation of the object onto itself has the empty set as its first 1-morphism: the
product of a set with the empty set has no element. -/
theorem not_exists_condensation_pempty :
    ¬ ∃ c : Condensation (ofBicategory (MonoidalSingleObj (Type)))
        ⟨MonoidalSingleObj.star (Type)⟩ ⟨MonoidalSingleObj.star (Type)⟩,
      c.1 = ⟨PEmpty⟩ := by
  rintro ⟨⟨f, g, r, i, h⟩, rfl⟩
  have i' : (𝟙_ (Type)) ⟶ (g.down : Type) ⊗ (PEmpty : Type) := i.down
  exact PEmpty.elim (i' PUnit.unit).2

end Sets

/-! ### Two copies of the one-object bicategory of vector spaces -/

section Copies

open Limits

/-- In two disjoint copies of the one-object bicategory of rational vector spaces, the object of
one copy does not condense onto the object of the other: every 1-morphism between them is zero,
and the identity 1-morphism of an object is not a retract of a zero 1-morphism. -/
theorem not_nonempty_condensation_vecCopies :
    ¬ Nonempty (Condensation (ofBicategory (VecCopies ℚ (⊥ : Setoid Bool))) ⟨⟨true⟩⟩ ⟨⟨false⟩⟩) := by
  rw [nonempty_condensation_ofBicategory_iff]
  rintro ⟨f, g, i, r, h⟩
  have hg : IsZero g := by
    by_contra hg
    have h' := VecCopies.rel_of_not_isZero hg
    rw [Setoid.bot_def] at h'
    exact Bool.noConfusion h'
  have h0 : 𝟙 (𝟙 (⟨false⟩ : VecCopies ℚ (⊥ : Setoid Bool))) = 0 := by
    rw [← h, (VecCopies.isZero_comp_left f hg).eq_of_tgt i 0, zero_comp]
  exact VecCopies.not_isZero_id _ ((IsZero.iff_id_eq_zero _).2 h0)

/-- In the same bicategory each object condenses onto itself. -/
theorem nonempty_condensation_vecCopies_self (b : Bool) :
    Nonempty (Condensation (ofBicategory (VecCopies ℚ (⊥ : Setoid Bool))) ⟨⟨b⟩⟩ ⟨⟨b⟩⟩) :=
  nonempty_condensation_ofBicategory_self _

end Copies

/-! ### One level further -/

section Deloop

/-- The structure with one object whose endomorphisms form `C`, the identity being `one` and the
composition `mul`: one level above `C`. -/
def deloop {n : ℕ} (C : PreNCategory.{u} n) (one : C.Obj) (mul : C.Obj → C.Obj → C.Obj) :
    PreNCategory.{u} (n + 1) :=
  mk PUnit (fun _ _ => C) (fun _ => one) fun _ _ _ f g => mul f g

/-- A condensation of the object of `deloop C one mul` onto itself: two objects `f`, `g` of `C`
and a condensation of `mul g f` onto `one` in `C`. -/
theorem nonempty_condensation_deloop_iff {n : ℕ} (C : PreNCategory.{u} n) (one : C.Obj)
    (mul : C.Obj → C.Obj → C.Obj) :
    Nonempty (Condensation (deloop C one mul) PUnit.unit PUnit.unit) ↔
      ∃ f g : C.Obj, Nonempty (Condensation C (mul g f) one) :=
  nonempty_condensation_succ_iff (deloop C one mul) PUnit.unit PUnit.unit

/-- A structure of level `3` with a condensation: one object, one 1-morphism, the sets as
2-morphisms and the maps as 3-morphisms. -/
theorem nonempty_condensation_deloop_sets :
    Nonempty (Condensation (deloop (ofBicategory (MonoidalSingleObj (Type)))
      ⟨MonoidalSingleObj.star (Type)⟩ fun _ _ => ⟨MonoidalSingleObj.star (Type)⟩)
      PUnit.unit PUnit.unit) :=
  (nonempty_condensation_deloop_iff _ _ _).2
    ⟨⟨MonoidalSingleObj.star (Type)⟩, ⟨MonoidalSingleObj.star (Type)⟩,
      exists_condensation_bool.nonempty⟩

/-- A structure of level `3` without one: one object, the two elements of `Bool` as
1-morphisms with identity `true`, every composite being `false`, and nothing above but
identities.  A condensation would contain an equality `false = true`, two levels down. -/
theorem not_nonempty_condensation_deloop_bool :
    ¬ Nonempty (Condensation
      (deloop (deloop (deloop (show PreNCategory.{0} 0 from Bool) true fun _ _ => false)
        PUnit.unit fun _ _ => PUnit.unit) PUnit.unit fun _ _ => PUnit.unit)
      PUnit.unit PUnit.unit) := by
  rintro ⟨_, _, _, _, _, _, h⟩
  exact Bool.false_ne_true h.down.down

end Deloop

/-! ### The structures of a category and of a bicategory -/

section Structures

/-- The objects, the morphisms, the identities and the composition of the structure of a
category are those of the category. -/
theorem ofCategory_id_comp {C : Type u} [Category.{v} C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (ofCategory.{t} C).id ⟨X⟩ = ⟨𝟙 X⟩ ∧
      (ofCategory.{t} C).comp (X := ⟨X⟩) (Y := ⟨Y⟩) (Z := ⟨Z⟩) ⟨f⟩ ⟨g⟩ = ⟨f ≫ g⟩ :=
  ⟨rfl, rfl⟩

/-- The morphisms between two objects of the structure of a bicategory form the structure of
the category of 1-morphisms, and identities and composition are those of the bicategory. -/
theorem ofBicategory_hom_id_comp {B : Type u} [Bicategory.{w, v} B] {X Y Z : B} (f : X ⟶ Y)
    (g : Y ⟶ Z) :
    (ofBicategory B).Hom ⟨X⟩ ⟨Y⟩ = ofCategory.{u} (X ⟶ Y) ∧ (ofBicategory B).id ⟨X⟩ = ⟨𝟙 X⟩ ∧
      (ofBicategory B).comp (X := ⟨X⟩) (Y := ⟨Y⟩) (Z := ⟨Z⟩) ⟨f⟩ ⟨g⟩ = ⟨f ≫ g⟩ :=
  ⟨rfl, rfl, rfl⟩

end Structures

end CategoryTheory.PreNCategory.CondensationSanity
