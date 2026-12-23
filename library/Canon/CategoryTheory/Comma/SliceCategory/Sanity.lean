import Canon.CategoryTheory.Comma.SliceCategory
import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Types.Basic

/-!
# Tests for the slice category
-/

namespace SliceCategorySanity

universe v u

open CategoryTheory Limits

variable {C : Type u} [Category.{v} C] {X : C}

/-- A morphism `φ : U ⟶ X` is an object of `C/X`, with underlying object `U` and structure
morphism `φ`. -/
theorem mk_left_hom {U : C} (φ : U ⟶ X) :
    (Over.mk φ : SliceCategory X).left = U ∧ (Over.mk φ : SliceCategory X).hom = φ :=
  ⟨rfl, rfl⟩

/-- Every object of `C/X` is the pair of its underlying object and its structure morphism. -/
theorem eq_mk (Y : SliceCategory X) : Y = Over.mk Y.hom := rfl

/-- The triangle over `X` of a morphism of `C/X` commutes. -/
theorem left_comp_hom {Y Z : SliceCategory X} (f : Y ⟶ Z) : f.left ≫ Z.hom = Y.hom :=
  Over.w f

/-- The morphisms from `(U, φ)` to `(U', φ')` are exactly the morphisms `f : U ⟶ U'` of `C`
with `f ≫ φ' = φ`. -/
theorem exists_hom_left_eq_iff {U U' : C} (φ : U ⟶ X) (φ' : U' ⟶ X) (f : U ⟶ U') :
    (∃ F : (Over.mk φ : SliceCategory X) ⟶ Over.mk φ', F.left = f) ↔ f ≫ φ' = φ := by
  constructor
  · rintro ⟨F, rfl⟩
    exact Over.w F
  · intro h
    exact ⟨Over.homMk f h, rfl⟩

/-- A morphism of `C/X` is determined by its underlying morphism of `C`. -/
theorem hom_eq_of_left_eq {Y Z : SliceCategory X} (f g : Y ⟶ Z) (h : f.left = g.left) : f = g :=
  Over.OverMorphism.ext h

/-- Composition and identities in `C/X` are those of `C`. -/
theorem comp_left_id_left {Y Z W : SliceCategory X} (f : Y ⟶ Z) (g : Z ⟶ W) :
    (f ≫ g).left = f.left ≫ g.left ∧ (𝟙 Y : Y ⟶ Y).left = 𝟙 Y.left :=
  ⟨rfl, rfl⟩

/-- The identity of `X` is a terminal object of `C/X`: every object has exactly one morphism to
it. -/
theorem exists_forall_hom_mk_id_eq (Y : SliceCategory X) :
    ∃ f : Y ⟶ (Over.mk (𝟙 X) : SliceCategory X), ∀ g : Y ⟶ Over.mk (𝟙 X), g = f := by
  refine ⟨Over.homMk Y.hom (by simp), fun g => ?_⟩
  apply Over.OverMorphism.ext
  have := Over.w g
  simpa using this

/-- A product of `(U₁, φ₁)` and `(U₂, φ₂)` in `C/X` is a fibre product of `φ₁` and `φ₂`: the
underlying square in `C` is a pullback square. -/
theorem isPullback_of_isLimit_binaryFan {Y Z : SliceCategory X} (c : BinaryFan Y Z)
    (hc : IsLimit c) : IsPullback c.fst.left c.snd.left Y.hom Z.hom :=
  Over.isPullback_of_binaryFan_isLimit c hc

/-- The universal property of the fibre product, for a product `(P, p₁, p₂)` of `(U₁, φ₁)` and
`(U₂, φ₂)` in `C/X`: the square commutes, and every pair `g₁ : V ⟶ U₁`, `g₂ : V ⟶ U₂` with
`g₁ ≫ φ₁ = g₂ ≫ φ₂` factors through exactly one `h : V ⟶ P`. -/
theorem fibre_product_universal {Y Z : SliceCategory X} (c : BinaryFan Y Z) (hc : IsLimit c) :
    c.fst.left ≫ Y.hom = c.snd.left ≫ Z.hom ∧
      ∀ (V : C) (g₁ : V ⟶ Y.left) (g₂ : V ⟶ Z.left), g₁ ≫ Y.hom = g₂ ≫ Z.hom →
        ∃! h : V ⟶ c.pt.left, h ≫ c.fst.left = g₁ ∧ h ≫ c.snd.left = g₂ := by
  have hp := Over.isPullback_of_binaryFan_isLimit c hc
  refine ⟨hp.w, fun V g₁ g₂ w => ⟨hp.lift g₁ g₂ w, ⟨hp.lift_fst _ _ _, hp.lift_snd _ _ _⟩, ?_⟩⟩
  rintro h ⟨h1, h2⟩
  exact hp.hom_ext (h1.trans (hp.lift_fst _ _ _).symm) (h2.trans (hp.lift_snd _ _ _).symm)

/-- Conversely a pullback square in `C` over `X` gives a product in `C/X`. -/
theorem nonempty_isLimit_of_isPullback {U₁ U₂ P : C} {φ₁ : U₁ ⟶ X} {φ₂ : U₂ ⟶ X} {p₁ : P ⟶ U₁}
    {p₂ : P ⟶ U₂} (h : IsPullback p₁ p₂ φ₁ φ₂) :
    ∃ (Q : SliceCategory X) (q₁ : Q ⟶ Over.mk φ₁) (q₂ : Q ⟶ Over.mk φ₂),
      Q.left = P ∧ Nonempty (IsLimit (BinaryFan.mk q₁ q₂)) :=
  ⟨_, _, _, rfl, ⟨IsLimit.pullbackConeEquivBinaryFanFunctor h.isLimit⟩⟩

/-- The parity map from the natural numbers to the truth values. -/
def parity : ℕ → Bool := fun n => decide (n % 2 = 0)

/-- The one-point set over the truth values, with value `true`. -/
def pointTrue : Unit → Bool := fun _ => true

/-- In the slice of the category of sets over the two truth values, a morphism from the point
over `true` to the natural numbers with their parity is an even number: `2` gives a morphism, and
`1` does not. -/
theorem type_slice_point_parity :
    (∃ F : (Over.mk (↾pointTrue) : SliceCategory (Bool : Type)) ⟶ Over.mk (↾parity),
        F.left = ↾fun _ : Unit => (2 : ℕ)) ∧
      ¬∃ F : (Over.mk (↾pointTrue) : SliceCategory (Bool : Type)) ⟶ Over.mk (↾parity),
        F.left = ↾fun _ : Unit => (1 : ℕ) := by
  refine ⟨⟨Over.homMk (↾fun _ : Unit => (2 : ℕ)) (by ext x; simp [parity, pointTrue]), rfl⟩, ?_⟩
  rintro ⟨F, hF⟩
  have h := Over.w F
  rw [hF] at h
  have h' := congrFun (congrArg (fun f : Unit ⟶ Bool => (f : Unit → Bool)) h) ()
  change parity 1 = pointTrue () at h'
  revert h'
  decide

end SliceCategorySanity
