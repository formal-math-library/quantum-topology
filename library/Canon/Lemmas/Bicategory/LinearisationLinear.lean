/-
The linear structure of the linearisation of a category.
-/
import Canon.Lemmas.Bicategory.Linearisation
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Simple
import Mathlib.CategoryTheory.SingleObj

/-!
# The linearisation of a category is locally linear

For a commutative ring `R` and a category `C`, the categories of 1-morphisms of the bicategory
`CategoryTheory.Linearisation R C` are `R`-linear: the 2-morphisms between two equal 1-morphisms
are the elements of `R`.  Over a field every 1-morphism is a simple object of its category of
1-morphisms, isomorphic 1-morphisms are equal, and an isomorphism of `C` is a left adjoint
1-morphism, with unit and counit the scalar `1`.
-/

universe u v w

namespace CategoryTheory

namespace Linearisation

open Bicategory

variable {R : Type u} {C : Type w} [Category.{v} C] [CommRing R]

/-- Scalar multiples of 2-morphisms. -/
instance cellsSMul {X Y : C} (f g : X ⟶ Y) : SMul R (cells (R := R) f g) :=
  ⟨fun r x => ⟨r * x.1, x.2.imp (fun h => by rw [h, mul_zero]) id⟩⟩

/-- The 2-morphisms between two 1-morphisms form an `R`-module, a submodule of `R`. -/
instance cellsModule {X Y : C} (f g : X ⟶ Y) : Module R (cells (R := R) f g) :=
  Function.Injective.module R (cells (R := R) f g).subtype Subtype.val_injective fun _ _ => rfl

/-- The categories of 1-morphisms of `Linearisation R C` are preadditive. -/
instance homPreadditive (a b : Linearisation R C) : Preadditive (a ⟶ b) where
  homGroup f g := inferInstanceAs (AddCommGroup (cells (R := R) f.as g.as))
  add_comp _ _ _ _ _ _ := Subtype.ext (add_mul _ _ _)
  comp_add _ _ _ _ _ _ := Subtype.ext (mul_add _ _ _)

/-- The categories of 1-morphisms of `Linearisation R C` are `R`-linear. -/
instance homLinear (a b : Linearisation R C) : Linear R (a ⟶ b) where
  homModule f g := inferInstanceAs (Module R (cells (R := R) f.as g.as))
  smul_comp _ _ _ _ _ _ := Subtype.ext (mul_assoc _ _ _)
  comp_smul _ _ _ _ _ _ := Subtype.ext (mul_left_comm _ _ _)

section Scalars

variable {a b c d : Linearisation R C} {f g h : a ⟶ b}

/-- The scalar of a 2-morphism of `Linearisation R C`. -/
def scalar (η : f ⟶ g) : R := η.1

/-- A 2-morphism of `Linearisation R C` is determined by its scalar. -/
theorem hom_ext {η θ : f ⟶ g} (hηθ : scalar η = scalar θ) : η = θ := Subtype.ext hηθ

/-- A 2-morphism between different 1-morphisms has scalar `0`. -/
theorem scalar_eq_zero (η : f ⟶ g) (hfg : f ≠ g) : scalar η = 0 :=
  η.2.resolve_right fun h => hfg (by cases f; cases g; exact congrArg Hom.mk h)

/-- Vertical composition multiplies scalars. -/
theorem scalar_comp (η : f ⟶ g) (θ : g ⟶ h) : scalar (η ≫ θ) = scalar η * scalar θ := rfl

/-- An identity 2-morphism has scalar `1`. -/
theorem scalar_id (f : a ⟶ b) : scalar (𝟙 f) = 1 := rfl

/-- The zero 2-morphism has scalar `0`. -/
theorem scalar_zero : scalar (0 : f ⟶ g) = 0 := rfl

/-- Left whiskering keeps the scalar. -/
theorem scalar_whiskerLeft (f : c ⟶ a) (η : g ⟶ h) : scalar (f ◁ η) = scalar η := rfl

/-- Right whiskering keeps the scalar. -/
theorem scalar_whiskerRight (η : f ⟶ g) (h : b ⟶ c) : scalar (η ▷ h) = scalar η := rfl

/-- The associator has scalar `1`. -/
theorem scalar_associator_hom (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    scalar (α_ f g h).hom = 1 := rfl

/-- The inverse associator has scalar `1`. -/
theorem scalar_associator_inv (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    scalar (α_ f g h).inv = 1 := rfl

/-- The left unitor has scalar `1`. -/
theorem scalar_leftUnitor_hom (f : a ⟶ b) : scalar (λ_ f).hom = 1 := rfl

/-- The inverse left unitor has scalar `1`. -/
theorem scalar_leftUnitor_inv (f : a ⟶ b) : scalar (λ_ f).inv = 1 := rfl

/-- The right unitor has scalar `1`. -/
theorem scalar_rightUnitor_hom (f : a ⟶ b) : scalar (ρ_ f).hom = 1 := rfl

/-- The inverse right unitor has scalar `1`. -/
theorem scalar_rightUnitor_inv (f : a ⟶ b) : scalar (ρ_ f).inv = 1 := rfl

/-- The triangle identity of an adjunction of `Linearisation R C`: the scalars of the unit and of
the counit are inverse to each other. -/
theorem scalar_unit_mul_scalar_counit {f : a ⟶ b} {g : b ⟶ a} (adj : Bicategory.Adjunction f g) :
    scalar adj.unit * scalar adj.counit = 1 := by
  have h := congrArg scalar adj.left_triangle
  simp only [leftZigzag, bicategoricalComp, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, Iso.trans_hom,
    Iso.refl_hom, whiskerRightIso_hom, scalar_id, scalar_associator_hom, scalar_leftUnitor_hom,
    scalar_rightUnitor_inv, scalar_comp, scalar_whiskerLeft, scalar_whiskerRight] at h
  simpa only [one_mul, mul_one] using h

end Scalars

section Iso

variable {a b : Linearisation R C}

/-- A 1-morphism of the linearisation whose morphism of `C` is a monomorphism is fully
faithful. -/
theorem isFullyFaithful_of_mono (f : a ⟶ b) (hf : Mono f.as) : IsFullyFaithful f := fun _ =>
  ⟨⟨fun η => ⟨⟨η.1, η.2.imp id fun h => (cancel_mono f.as).1 h⟩, rfl⟩⟩,
    ⟨fun {u v} _ _ h => hom_ext (congrArg (scalar (f := u ≫ f) (g := v ≫ f)) h)⟩⟩

/-- The 2-morphism with scalar `1` between two 1-morphisms with the same morphism of `C`. -/
def one {f g : a ⟶ b} (h : f.as = g.as) : f ⟶ g :=
  (oneIso (R := R) (f := f) (g := g) h).hom

/-- The scalar of `Linearisation.one` is `1`. -/
theorem scalar_one {f g : a ⟶ b} (h : f.as = g.as) : scalar (one (R := R) h) = 1 := rfl

/-- The adjunction between the two 1-morphisms of an isomorphism of `C`, with unit and counit
the scalar `1`. -/
def adjunctionOfIso (e : a.as ≅ b.as) :
    Bicategory.Adjunction (B := Linearisation R C) (a := a) (b := b) (Hom.mk e.hom)
      (Hom.mk e.inv) where
  unit := one (f := 𝟙 a) (g := (Hom.mk e.hom : a ⟶ b) ≫ (Hom.mk e.inv : b ⟶ a))
    e.hom_inv_id.symm
  counit := one (f := (Hom.mk e.inv : b ⟶ a) ≫ (Hom.mk e.hom : a ⟶ b)) (g := 𝟙 b)
    e.inv_hom_id
  left_triangle := hom_ext (by
    simp only [leftZigzag, bicategoricalComp, BicategoricalCoherence.refl_iso,
      BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, Iso.trans_hom,
      Iso.refl_hom, whiskerRightIso_hom, scalar_id, scalar_associator_hom, scalar_leftUnitor_hom,
      scalar_rightUnitor_inv, scalar_comp, scalar_whiskerLeft, scalar_whiskerRight, scalar_one,
      mul_one])
  right_triangle := hom_ext (by
    simp only [rightZigzag, bicategoricalComp, BicategoricalCoherence.refl_iso,
      BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom,
      Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom, scalar_id, scalar_associator_inv,
      scalar_leftUnitor_inv, scalar_rightUnitor_hom, scalar_comp, scalar_whiskerLeft,
      scalar_whiskerRight, scalar_one, mul_one])

end Iso

section Field

variable {k : Type u} [Field k] {a b : Linearisation k C}

/-- Over a field every 1-morphism of the linearisation is a simple object of its category of
1-morphisms. -/
theorem simple (f : a ⟶ b) : Simple f where
  mono_isIso_iff_nonzero {g} η _ := by
    constructor
    · intro hiso h0
      obtain ⟨θ, hθ, -⟩ := hiso.out
      have h1 : scalar η * scalar θ = 1 := congrArg scalar hθ
      rw [h0, scalar_zero, zero_mul] at h1
      exact zero_ne_one h1
    · intro hη
      have hη' : scalar η ≠ 0 := fun h => hη (hom_ext h)
      have hgf : g.as = f.as := η.2.resolve_left hη'
      exact ⟨⟨⟨(scalar η)⁻¹, Or.inr hgf.symm⟩, hom_ext (mul_inv_cancel₀ hη'),
        hom_ext (inv_mul_cancel₀ hη')⟩⟩

/-- Over a field isomorphic 1-morphisms of the linearisation are equal. -/
theorem eq_of_iso {f g : a ⟶ b} (i : f ≅ g) : f = g := by
  by_contra hne
  have h1 : scalar i.hom * scalar i.inv = 1 := congrArg scalar i.hom_inv_id
  rw [scalar_eq_zero i.hom hne, zero_mul] at h1
  exact zero_ne_one h1

/-- Over a field, a simple object of the linearisation receives no monomorphism of `C` other
than isomorphisms. -/
theorem isIso_of_isSimple {a : Linearisation k C} (ha : IsSimple a) {c : C} (f : c ⟶ a.as)
    [Mono f] : IsIso f := by
  rcases ha.2 ⟨c⟩ (Hom.mk f) (isFullyFaithful_of_mono (Hom.mk f) ‹_›) with h | ⟨e, ⟨i⟩⟩
  · exact absurd h (not_isZeroObject _)
  · have h1 : e.hom = Hom.mk f := eq_of_iso i
    have h2 : e.hom.as ≫ e.inv.as = 𝟙 c := (congrArg Hom.as (eq_of_iso e.unit)).symm
    have h3 : e.inv.as ≫ e.hom.as = 𝟙 a.as := congrArg Hom.as (eq_of_iso e.counit)
    rw [h1] at h2 h3
    exact ⟨e.inv.as, h2, h3⟩

end Field

section Monoid

variable (k : Type u) [Field k]

/-- The linearisation of the multiplicative monoid of natural numbers has no simple object:
multiplication by `2` is a monomorphism and not an isomorphism. -/
theorem not_isSimple_singleObj_nat (a : Linearisation k (SingleObj ℕ)) : ¬IsSimple a := fun ha => by
  have hmono : Mono (show a.as ⟶ a.as from (2 : ℕ)) :=
    ⟨fun {_} u v h => Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      (show 2 * (show ℕ from u) = 2 * (show ℕ from v) from h)⟩
  obtain ⟨g, hg, -⟩ := (isIso_of_isSimple ha (show a.as ⟶ a.as from (2 : ℕ))).out
  have h2 : (show ℕ from g) * 2 = 1 := hg
  omega

end Monoid

end Linearisation

end CategoryTheory
