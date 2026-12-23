/-
Tests for condensations, condensation monads and Karoubi complete bicategories.
-/
import Canon.CategoryTheory.Bicategory.Linear.Additive
import Canon.CategoryTheory.Idempotents.Condensation
import Canon.CategoryTheory.Idempotents.HigherCondensation
import Canon.Lemmas.CategoryTheory.Bicategory.DoubleDeloop
import Canon.Lemmas.CategoryTheory.Bicategory.MonoidalSingleObjLinear
import Canon.Models.KarCondensates
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Tests for condensations and condensation monads

* General facts: a condensation is a condensation in the sense of the induction on `n`, at
  `n = 2`; identities and equivalences are condensations; a condensation induces a
  condensation monad; the comultiplication of a condensation monad is coassociative, and the
  associativity of its multiplication follows from the other laws.
* Locally discrete bicategories: a condensation is a retraction, a condensation monad is an
  idempotent, and for a discrete category a condensation is an equality.
* One-object bicategories of monoidal categories: sets under the product and rational vector
  spaces under the tensor product, with examples and non-examples.
* Karoubi completeness: for a locally discrete bicategory it says that the idempotents of the
  category split; the Karoubi completion of a bicategory is Karoubi complete; two bicategories
  that fail it, one for each of its two conditions.
* Additive and linear bicategories: the links with the notions of the files on additive and on
  linear bicategories; the one-object bicategory of rational vector spaces is linear and not
  additive.
-/

namespace CategoryTheory.Bicategory.CondensationSanity

universe w v u

open Category

section General

variable {B : Type u} [Bicategory.{w, v} B]

/-- A condensation of `X` onto `Y` in a bicategory is exactly a condensation at level `2` in the
sense of `PreNCategory.Condensation`, with the same two 1-morphisms. -/
theorem exists_condensation_iff_preNCategory {X Y : B} (f : X ⟶ Y) (g : Y ⟶ X) :
    (∃ c : Condensation X Y, c.f = f ∧ c.g = g) ↔
      ∃ c : PreNCategory.Condensation (PreNCategory.ofBicategory B) ⟨X⟩ ⟨Y⟩,
        c.1 = ⟨f⟩ ∧ c.2.1 = ⟨g⟩ :=
  ⟨by
    rintro ⟨c, rfl, rfl⟩
    exact ⟨⟨⟨c.f⟩, ⟨c.g⟩, ⟨c.retract.r⟩, ⟨c.retract.i⟩, ⟨⟨congrArg ULift.up c.retract.retract⟩⟩⟩,
      rfl, rfl⟩,
    by
    rintro ⟨⟨⟨f'⟩, ⟨g'⟩, ⟨r⟩, ⟨i⟩, h⟩, hf, hg⟩
    cases hf
    cases hg
    exact ⟨⟨f, g, ⟨i, r, congrArg ULift.down h.down.down⟩⟩, rfl, rfl⟩⟩

/-- Every object condenses onto itself, by identity 1-morphisms. -/
theorem exists_condensation_id (X : B) : ∃ c : Condensation X X, c.f = 𝟙 X ∧ c.g = 𝟙 X :=
  ⟨⟨𝟙 X, 𝟙 X, ⟨(λ_ (𝟙 X)).inv, (λ_ (𝟙 X)).hom, Iso.inv_hom_id _⟩⟩, rfl, rfl⟩

/-- A pair of 1-morphisms whose composite on `Y` is isomorphic to the identity is a
condensation; in particular every equivalence is one. -/
theorem exists_condensation_of_iso {X Y : B} {f : X ⟶ Y} {g : Y ⟶ X} (e : g ≫ f ≅ 𝟙 Y) :
    ∃ c : Condensation X Y, c.f = f ∧ c.g = g :=
  ⟨⟨f, g, ⟨e.inv, e.hom, e.inv_hom_id⟩⟩, rfl, rfl⟩

/-- Two 2-morphisms `μ : e ≫ e ⟶ e` and `δ : e ⟶ e ≫ e` that satisfy the two Frobenius laws and
`δ ≫ μ = 𝟙 e` make `μ` associative. -/
theorem mul_assoc_of_frobenius {X : B} {e : X ⟶ X} (μ : e ≫ e ⟶ e) (δ : e ⟶ e ≫ e)
    (hr : δ ▷ e ≫ (α_ e e e).hom ≫ e ◁ μ = μ ≫ δ) (hl : e ◁ δ ≫ (α_ e e e).inv ≫ μ ▷ e = μ ≫ δ)
    (hs : δ ≫ μ = 𝟙 e) : (α_ e e e).inv ≫ μ ▷ e ≫ μ = e ◁ μ ≫ μ := by
  calc (α_ e e e).inv ≫ μ ▷ e ≫ μ
      = (α_ e e e).inv ≫ μ ▷ e ≫ (μ ≫ δ) ≫ μ := by
        rw [Category.assoc, hs, Category.comp_id]
    _ = (α_ e e e).inv ≫ (μ ≫ δ) ▷ e ≫ (α_ e e e).hom ≫ e ◁ μ ≫ μ := by
        conv_lhs => rw [← hr]
        bicategory
    _ = (α_ e e e).inv ≫ (e ◁ δ ≫ (α_ e e e).inv ≫ μ ▷ e) ▷ e ≫ (α_ e e e).hom ≫ e ◁ μ ≫ μ := by
        rw [hl]
    _ = e ◁ (δ ▷ e) ≫ e ◁ (α_ e e e).hom ≫ (α_ e e (e ≫ e)).inv ≫ (μ ▷ (e ≫ e) ≫ e ◁ μ) ≫ μ := by
        bicategory
    _ = e ◁ (δ ▷ e ≫ (α_ e e e).hom ≫ e ◁ μ) ≫ (α_ e e e).inv ≫ μ ▷ e ≫ μ := by
        rw [← whisker_exchange]
        bicategory
    _ = e ◁ μ ≫ (e ◁ δ ≫ (α_ e e e).inv ≫ μ ▷ e) ≫ μ := by
        rw [hr]
        bicategory
    _ = e ◁ μ ≫ μ := by
        rw [hl, Category.assoc, hs, Category.comp_id]

/-- The associativity of the multiplication is a consequence of the other laws: 2-morphisms
`μ` and `δ` satisfying the two Frobenius laws and `δ ≫ μ = 𝟙` form a condensation monad. -/
theorem exists_condensationMonad_of_frobenius {X : B} {e : X ⟶ X} (μ : e ≫ e ⟶ e)
    (δ : e ⟶ e ≫ e) (hr : δ ▷ e ≫ (α_ e e e).hom ≫ e ◁ μ = μ ≫ δ)
    (hl : e ◁ δ ≫ (α_ e e e).inv ≫ μ ▷ e = μ ≫ δ) (hs : δ ≫ μ = 𝟙 e) :
    ∃ P : CondensationMonad e, P.mul = μ ∧ P.comul = δ :=
  ⟨⟨μ, δ, mul_assoc_of_frobenius μ δ hr hl hs, hr, hl, hs⟩, rfl, rfl⟩

/-- The identity 1-morphism of an object is a condensation monad, by its unitors. -/
theorem exists_condensationMonad_id (X : B) :
    ∃ P : CondensationMonad (𝟙 X), P.mul = (λ_ (𝟙 X)).hom ∧ P.comul = (λ_ (𝟙 X)).inv :=
  exists_condensationMonad_of_frobenius _ _ (by bicategory) (by bicategory) (Iso.inv_hom_id _)

/-- A condensation `c` of `X` onto `Y` makes the endomorphism `c.f ≫ c.g` of `X` a condensation
monad, with the multiplication and comultiplication induced by `c`. -/
theorem exists_condensationMonad_of_condensation {X Y : B} (c : Condensation X Y) :
    ∃ P : CondensationMonad (c.f ≫ c.g), P.mul = c.mul ∧ P.comul = c.comul := by
  have hmd : c.mul ≫ c.comul =
      𝟙 _ ⊗≫ c.f ◁ (𝟙 Y ◁ (c.retract.r ▷ c.g) ≫ c.retract.i ▷ (𝟙 Y ≫ c.g)) ⊗≫
        𝟙 ((c.f ≫ c.g) ≫ (c.f ≫ c.g)) := by
    simp only [Condensation.mul, Condensation.comul]
    bicategory
  refine exists_condensationMonad_of_frobenius _ _ ?_ ?_ ?_
  · have h : c.comul ▷ (c.f ≫ c.g) ≫ (α_ (c.f ≫ c.g) (c.f ≫ c.g) (c.f ≫ c.g)).hom ≫
        (c.f ≫ c.g) ◁ c.mul =
        𝟙 _ ⊗≫ c.f ◁ (c.retract.i ▷ ((c.g ≫ c.f) ≫ c.g) ≫
          (c.g ≫ c.f) ◁ (c.retract.r ▷ c.g)) ⊗≫ 𝟙 ((c.f ≫ c.g) ≫ (c.f ≫ c.g)) := by
      simp only [Condensation.mul, Condensation.comul]
      bicategory
    rw [h, hmd, whisker_exchange]
  · have h : (c.f ≫ c.g) ◁ c.comul ≫ (α_ (c.f ≫ c.g) (c.f ≫ c.g) (c.f ≫ c.g)).inv ≫
        c.mul ▷ (c.f ≫ c.g) =
        𝟙 _ ⊗≫ c.f ◁ ((c.g ≫ c.f) ◁ (c.retract.i ▷ c.g) ≫
          c.retract.r ▷ ((c.g ≫ c.f) ≫ c.g)) ⊗≫ 𝟙 ((c.f ≫ c.g) ≫ (c.f ≫ c.g)) := by
      simp only [Condensation.mul, Condensation.comul]
      bicategory
    have hmd' : c.mul ≫ c.comul =
        𝟙 _ ⊗≫ c.f ◁ (c.retract.r ▷ (𝟙 Y ≫ c.g) ≫ 𝟙 Y ◁ (c.retract.i ▷ c.g)) ⊗≫
          𝟙 ((c.f ≫ c.g) ≫ (c.f ≫ c.g)) := by
      simp only [Condensation.mul, Condensation.comul]
      bicategory
    rw [h, hmd', whisker_exchange]
  · simp only [Condensation.mul, Condensation.comul, assoc, Iso.inv_hom_id_assoc,
      whiskerLeft_hom_inv_assoc]
    rw [← whiskerLeft_comp, ← whiskerLeft_comp, ← whiskerLeft_comp, ← comp_whiskerRight_assoc,
      c.retract.retract, id_whiskerRight, id_comp, Iso.inv_hom_id, whiskerLeft_id]

/-- The comultiplication of a condensation monad is coassociative. -/
theorem comul_coassoc {X : B} {e : X ⟶ X} (P : CondensationMonad e) :
    P.comul ≫ P.comul ▷ e ≫ (α_ e e e).hom = P.comul ≫ e ◁ P.comul := by
  calc P.comul ≫ P.comul ▷ e ≫ (α_ e e e).hom
      = (P.comul ≫ P.mul ≫ P.comul) ≫ P.comul ▷ e ≫ (α_ e e e).hom := by
        rw [reassoc_of% P.comul_mul]
    _ = P.comul ≫ e ◁ P.comul ≫ (α_ e e e).inv ≫ (P.mul ≫ P.comul) ▷ e ≫ (α_ e e e).hom := by
        conv_lhs => rw [← P.frobenius_left]
        bicategory
    _ = P.comul ≫ e ◁ P.comul ≫ (α_ e e e).inv ≫
          (P.comul ▷ e ≫ (α_ e e e).hom ≫ e ◁ P.mul) ▷ e ≫ (α_ e e e).hom := by
        rw [P.frobenius_right]
    _ = P.comul ≫ (e ◁ P.comul ≫ P.comul ▷ (e ≫ e)) ≫ (α_ e e (e ≫ e)).hom ≫
          e ◁ (α_ e e e).inv ≫ e ◁ (P.mul ▷ e) := by
        bicategory
    _ = P.comul ≫ P.comul ▷ e ≫ (α_ e e e).hom ≫
          e ◁ (e ◁ P.comul ≫ (α_ e e e).inv ≫ P.mul ▷ e) := by
        rw [whisker_exchange]
        bicategory
    _ = P.comul ≫ (P.comul ▷ e ≫ (α_ e e e).hom ≫ e ◁ P.mul) ≫ e ◁ P.comul := by
        rw [P.frobenius_left]
        bicategory
    _ = P.comul ≫ e ◁ P.comul := by
        rw [P.frobenius_right, Category.assoc, reassoc_of% P.comul_mul]

end General

section LocallyDiscrete

variable {C : Type u} [Category.{v} C]

/-- In the locally discrete bicategory of a category, a condensation of `X` onto `Y` with given
1-morphisms `f` and `g` exists exactly when `g ≫ f` is the identity of `Y`: the case `n = 1`. -/
theorem exists_condensation_locallyDiscrete_iff {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) :
    (∃ c : Condensation (LocallyDiscrete.mk X) (LocallyDiscrete.mk Y),
      c.f = f.toLoc ∧ c.g = g.toLoc) ↔ g ≫ f = 𝟙 Y := by
  constructor
  · rintro ⟨⟨f', g', r⟩, rfl, rfl⟩
    have h := LocallyDiscrete.eq_of_hom r.i
    rw [← Quiver.Hom.comp_toLoc, ← Quiver.Hom.id_toLoc] at h
    exact (congrArg Discrete.as h).symm
  · intro h
    have h' : 𝟙 (LocallyDiscrete.mk Y) = g.toLoc ≫ f.toLoc := by
      rw [← Quiver.Hom.comp_toLoc, h, Quiver.Hom.id_toLoc]
    exact ⟨⟨f.toLoc, g.toLoc, ⟨eqToHom h', eqToHom h'.symm, Subsingleton.elim _ _⟩⟩, rfl, rfl⟩

/-- In the locally discrete bicategory of a category, `X` condenses onto `Y` exactly when `Y` is
a retract of `X`. -/
theorem nonempty_condensation_locallyDiscrete_iff (X Y : C) :
    Nonempty (Condensation (LocallyDiscrete.mk X) (LocallyDiscrete.mk Y)) ↔
      Nonempty (Retract Y X) := by
  constructor
  · rintro ⟨c⟩
    have h := (exists_condensation_locallyDiscrete_iff c.f.as c.g.as).1 ⟨c, rfl, rfl⟩
    exact ⟨⟨c.g.as, c.f.as, h⟩⟩
  · rintro ⟨r⟩
    obtain ⟨c, -⟩ := (exists_condensation_locallyDiscrete_iff r.r r.i).2 r.retract
    exact ⟨c⟩

/-- For a discrete category, a condensation in its locally discrete bicategory is an equality
of objects: the case `n = 0`. -/
theorem nonempty_condensation_discrete_iff {α : Type u} (x y : α) :
    Nonempty (Condensation (LocallyDiscrete.mk (Discrete.mk x))
      (LocallyDiscrete.mk (Discrete.mk y))) ↔ x = y := by
  rw [nonempty_condensation_locallyDiscrete_iff]
  constructor
  · rintro ⟨r⟩
    exact (Discrete.eq_of_hom r.i).symm
  · rintro rfl
    exact ⟨Retract.refl _⟩

/-- The source's example: in a category linear over a field `k`, let `one` be an object all of
whose endomorphisms are scalars, and `f : X ⟶ one` a morphism that is non-zero on the image of
some `s : one ⟶ X`.  Then `f`, with a multiple of `s`, is a condensation of `X` onto `one`. -/
theorem exists_condensation_of_comp_ne_zero {k : Type w} [Field k] [Preadditive C] [Linear k C]
    {X one : C} (hone : ∀ φ : one ⟶ one, ∃ a : k, φ = a • 𝟙 one) (f : X ⟶ one) (s : one ⟶ X)
    (hsf : s ≫ f ≠ 0) :
    ∃ c : Condensation (LocallyDiscrete.mk X) (LocallyDiscrete.mk one), c.f = f.toLoc := by
  obtain ⟨a, ha⟩ := hone (s ≫ f)
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hsf (by rw [ha, zero_smul])
  obtain ⟨c, hf, -⟩ := (exists_condensation_locallyDiscrete_iff f (a⁻¹ • s)).2
    (by rw [Linear.smul_comp, ha, smul_smul, inv_mul_cancel₀ ha0, one_smul])
  exact ⟨c, hf⟩

/-- The projection of the rational plane onto its first coordinate is a condensation of the
plane onto the line, in the locally discrete bicategory of rational vector spaces: an instance
of `exists_condensation_of_comp_ne_zero`, the line being simple. -/
theorem exists_condensation_fst :
    ∃ c : Condensation (LocallyDiscrete.mk (ModuleCat.of ℚ (ℚ × ℚ)))
        (LocallyDiscrete.mk (ModuleCat.of ℚ ℚ)),
      c.f = (ModuleCat.ofHom (LinearMap.fst ℚ ℚ ℚ)).toLoc := by
  refine exists_condensation_of_comp_ne_zero (k := ℚ)
    (fun (φ : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ) => ⟨ModuleCat.Hom.hom φ (1 : ℚ), ?_⟩) _
    (ModuleCat.ofHom (LinearMap.inl ℚ ℚ ℚ)) ?_
  · ext
    simp
  · intro h
    have h1 := congrArg (fun ψ : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ =>
      ModuleCat.Hom.hom ψ (1 : ℚ)) h
    simp at h1

/-- The sets `Bool` and `PUnit`, in the locally discrete bicategory of the category of sets:
`Bool` condenses onto `PUnit`. -/
theorem nonempty_condensation_bool_punit :
    Nonempty (Condensation (LocallyDiscrete.mk (Bool : Type)) (LocallyDiscrete.mk (PUnit : Type))) :=
  (nonempty_condensation_locallyDiscrete_iff _ _).2
    ⟨⟨↾fun _ => true, ↾fun _ => PUnit.unit, rfl⟩⟩

/-- The direction matters: `PUnit` does not condense onto `Bool`. -/
theorem not_nonempty_condensation_punit_bool :
    ¬ Nonempty (Condensation (LocallyDiscrete.mk (PUnit : Type)) (LocallyDiscrete.mk (Bool : Type))) := by
  rw [nonempty_condensation_locallyDiscrete_iff]
  rintro ⟨r⟩
  have h : ∀ b : Bool, r.r (r.i b) = b := fun b => congrArg (fun φ : (Bool : Type) ⟶ Bool => φ b) r.retract
  exact Bool.false_ne_true ((h false).symm.trans (h true))

/-- In the locally discrete bicategory of a category, a condensation monad on an endomorphism
`e` exists exactly when `e` is idempotent: the case `n = 1`. -/
theorem nonempty_condensationMonad_locallyDiscrete_iff {X : C} (e : X ⟶ X) :
    Nonempty (CondensationMonad e.toLoc) ↔ e ≫ e = e := by
  constructor
  · rintro ⟨P⟩
    have h := LocallyDiscrete.eq_of_hom P.mul
    rw [← Quiver.Hom.comp_toLoc] at h
    exact congrArg Discrete.as h
  · intro h
    have h' : e.toLoc ≫ e.toLoc = e.toLoc := by rw [← Quiver.Hom.comp_toLoc, h]
    exact ⟨⟨eqToHom h', eqToHom h'.symm, Subsingleton.elim _ _, Subsingleton.elim _ _,
      Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

end LocallyDiscrete

section Delooping

open MonoidalCategory

variable {M : Type u} [Category.{v} M] [MonoidalCategory M]

/-- In the one-object bicategory of a monoidal category, a condensation of the object onto
itself with 1-morphisms `f` and `g` is a retraction of `g ⊗ f` onto the unit. -/
theorem exists_condensation_monoidalSingleObj_iff (f g : M) :
    (∃ c : Condensation (MonoidalSingleObj.star M) (MonoidalSingleObj.star M),
      c.f = f ∧ c.g = g) ↔ Nonempty (Retract (𝟙_ M) (g ⊗ f)) :=
  ⟨by rintro ⟨⟨_, _, r⟩, rfl, rfl⟩; exact ⟨r⟩, fun ⟨r⟩ => ⟨⟨f, g, r⟩, rfl, rfl⟩⟩

/-- In the one-object bicategory of sets under the product, the set `Bool` with itself is a
condensation of the object onto itself. -/
theorem exists_condensation_bool :
    ∃ c : Condensation (MonoidalSingleObj.star (Type)) (MonoidalSingleObj.star (Type)),
      c.f = Bool ∧ c.g = Bool :=
  (exists_condensation_monoidalSingleObj_iff (M := Type) Bool Bool).2
    ⟨⟨↾fun _ => (true, true), ↾fun _ => PUnit.unit, rfl⟩⟩

/-- In the one-object bicategory of a monoidal category, a condensation monad on an object `A`
is a multiplication and a comultiplication on `A` that are associative, satisfy the two
Frobenius laws, and compose to the identity of `A`: a special Frobenius algebra without unit
and counit. -/
theorem exists_condensationMonad_monoidalSingleObj_iff (A : M) (μ : A ⊗ A ⟶ A)
    (δ : A ⟶ A ⊗ A) :
    (∃ P : CondensationMonad (X := MonoidalSingleObj.star M) A, P.mul = μ ∧ P.comul = δ) ↔
      ((MonoidalCategory.associator A A A).inv ≫ μ ▷ A ≫ μ = A ◁ μ ≫ μ ∧
        δ ▷ A ≫ (MonoidalCategory.associator A A A).hom ≫ A ◁ μ = μ ≫ δ ∧
        A ◁ δ ≫ (MonoidalCategory.associator A A A).inv ≫ μ ▷ A = μ ≫ δ ∧ δ ≫ μ = 𝟙 A) :=
  ⟨by rintro ⟨P, rfl, rfl⟩; exact ⟨P.mul_assoc, P.frobenius_right, P.frobenius_left, P.comul_mul⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨⟨μ, δ, h₁, h₂, h₃, h₄⟩, rfl, rfl⟩⟩

end Delooping

section Sets

open MonoidalCategory

/-- The set `Bool`, as a 1-morphism of the one-object bicategory of sets under the product. -/
abbrev boolCell : MonoidalSingleObj.star (Type) ⟶ MonoidalSingleObj.star (Type) := Bool

/-- The condensation of the object of the one-object bicategory of sets onto itself by the set
`Bool`: the section is the constant map at `(true, true)`. -/
def boolCondensation :
    Condensation (MonoidalSingleObj.star (Type)) (MonoidalSingleObj.star (Type)) :=
  ⟨boolCell, boolCell, ⟨↾fun _ => (true, true), ↾fun _ => PUnit.unit, rfl⟩⟩

/-- The multiplication induced by `boolCondensation` on the set of pairs forgets the two middle
entries. -/
theorem boolCondensation_mul :
    boolCondensation.mul = (↾fun x : (Bool × Bool) × (Bool × Bool) => (x.1.1, x.2.2)) :=
  rfl

/-- The comultiplication induced by `boolCondensation` on the set of pairs inserts the value of
the section in the middle. -/
theorem boolCondensation_comul :
    boolCondensation.comul = (↾fun x : Bool × Bool => ((x.1, true), (true, x.2))) :=
  rfl

/-- The condensation of `exists_condensation_bool` is not an equivalence: the composite of
`Bool` with itself is not isomorphic to the identity. -/
theorem not_nonempty_iso_bool_comp_bool : ¬ Nonempty (boolCell ≫ boolCell ≅ 𝟙 _) := by
  rintro ⟨e⟩
  have e' : (Bool × Bool : Type) ≅ PUnit := e
  exact absurd (e'.toEquiv.injective (Subsingleton.elim (e'.toEquiv (true, true))
    (e'.toEquiv (false, false)))) (by decide)

/-- The multiplication `((a, b), (c, d)) ↦ (a, d)` and the comultiplication
`(a, d) ↦ ((a, true), (true, d))` form a condensation monad on the composite of `Bool` with
itself: the one induced by `boolCondensation`. -/
theorem exists_condensationMonad_pair :
    ∃ P : CondensationMonad (boolCell ≫ boolCell),
      P.mul = (↾fun x : (Bool × Bool) × (Bool × Bool) => (x.1.1, x.2.2)) ∧
      P.comul = (↾fun x : Bool × Bool => ((x.1, true), (true, x.2))) :=
  ⟨⟨↾fun x : (Bool × Bool) × (Bool × Bool) => (x.1.1, x.2.2),
    ↾fun x : Bool × Bool => ((x.1, true), (true, x.2)), rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- The first projection and the diagonal satisfy every law of a condensation monad on `Bool`
except the second Frobenius law, and do not form one. -/
theorem not_exists_condensationMonad_fst :
    ¬ ∃ P : CondensationMonad boolCell,
      P.mul = (↾fun x : Bool × Bool => x.1) ∧ P.comul = (↾fun b : Bool => (b, b)) := by
  rintro ⟨P, hm, hd⟩
  have h := congrArg (fun φ : (Bool ⊗ Bool : Type) ⟶ Bool ⊗ Bool => φ (true, false))
    P.frobenius_left
  rw [hm, hd] at h
  have h' : ((true, false) : Bool × Bool) = (true, true) := h
  exact absurd h' (by decide)

/-- The second projection and the diagonal satisfy every law of a condensation monad on `Bool`
except the first Frobenius law, and do not form one. -/
theorem not_exists_condensationMonad_snd :
    ¬ ∃ P : CondensationMonad boolCell,
      P.mul = (↾fun x : Bool × Bool => x.2) ∧ P.comul = (↾fun b : Bool => (b, b)) := by
  rintro ⟨P, hm, hd⟩
  have h := congrArg (fun φ : (Bool ⊗ Bool : Type) ⟶ Bool ⊗ Bool => φ (true, false))
    P.frobenius_right
  rw [hm, hd] at h
  have h' : ((true, false) : Bool × Bool) = (false, false) := h
  exact absurd h' (by decide)

/-- A constant multiplication on `Bool` is not the multiplication of a condensation monad: it
is not a retraction of any comultiplication. -/
theorem not_exists_condensationMonad_const :
    ¬ ∃ P : CondensationMonad boolCell, P.mul = (↾fun _ : Bool × Bool => true) := by
  rintro ⟨P, hm⟩
  have h := congrArg (fun φ : (Bool : Type) ⟶ Bool => φ false) P.comul_mul
  rw [hm] at h
  have h' : true = false := h
  exact absurd h' (by decide)

end Sets

section Vect

open MonoidalCategory Limits

/-- The unit of the tensor product of rational vector spaces is not a retract of a tensor
product with a zero vector space. -/
theorem isEmpty_retract_unit_tensor_of_isZero (f g : ModuleCat.{0} ℚ) (hf : IsZero f) :
    IsEmpty (Retract (𝟙_ (ModuleCat.{0} ℚ)) (g ⊗ f)) := by
  refine ⟨fun r => ?_⟩
  have hz : IsZero (g ⊗ f) := by
    rw [IsZero.iff_id_eq_zero, ← MonoidalCategory.whiskerLeft_id, hf.eq_of_src (𝟙 f) 0,
      MonoidalPreadditive.whiskerLeft_zero]
  have h : 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) = 0 := by
    rw [← r.retract, hz.eq_of_tgt r.i 0, Limits.zero_comp]
  exact one_ne_zero (α := ℚ)
    (congrArg (fun φ : 𝟙_ (ModuleCat.{0} ℚ) ⟶ 𝟙_ (ModuleCat.{0} ℚ) => φ.hom (1 : ℚ)) h)

/-- In the one-object bicategory of rational vector spaces under the tensor product there is no
condensation whose first 1-morphism is a zero vector space, although zero maps exist in both
directions between the unit and its composite with any vector space. -/
theorem not_exists_condensation_isZero :
    ¬ ∃ c : Condensation (MonoidalSingleObj.star (ModuleCat.{0} ℚ))
      (MonoidalSingleObj.star (ModuleCat.{0} ℚ)), IsZero c.f := by
  rintro ⟨c, hf⟩
  exact (isEmpty_retract_unit_tensor_of_isZero c.f c.g hf).false c.retract

end Vect

section Karoubi

/-- The locally discrete bicategory of a category is Karoubi complete exactly when every
idempotent of the category splits: the case `n = 1`. -/
theorem isKaroubiComplete_locallyDiscrete_iff (C : Type u) [Category.{v} C] :
    IsKaroubiComplete (LocallyDiscrete C) ↔ IsIdempotentComplete C := by
  constructor
  · intro h
    refine ⟨fun X p hp => ?_⟩
    obtain ⟨P⟩ := (nonempty_condensationMonad_locallyDiscrete_iff p).2 hp
    obtain ⟨Y, c, φ, -, -⟩ := h.factors P
    refine ⟨Y.as, c.g.as, c.f.as, ?_, ?_⟩
    · exact (congrArg Discrete.as (LocallyDiscrete.eq_of_hom c.retract.i)).symm
    · exact congrArg Discrete.as (LocallyDiscrete.eq_of_hom φ.hom)
  · intro h
    refine ⟨fun {X e} P => ?_,
      fun a b => ⟨fun f p hp => ⟨f, 𝟙 f, 𝟙 f, id_comp _, Subsingleton.elim _ _⟩⟩⟩
    obtain ⟨Y, i, r, h1, h2⟩ := h.idempotents_split X.as e.as
      ((nonempty_condensationMonad_locallyDiscrete_iff e.as).1 ⟨P⟩)
    obtain ⟨c, hf, hg⟩ := (exists_condensation_locallyDiscrete_iff r i).2 h1
    have h3 : c.f ≫ c.g = e := by
      rw [hf, hg, ← Quiver.Hom.comp_toLoc, h2]
      rfl
    exact ⟨LocallyDiscrete.mk Y, c, eqToIso h3, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- Vector spaces: the locally discrete bicategory of the category of rational vector spaces is
Karoubi complete. -/
theorem isKaroubiComplete_locallyDiscrete_moduleCat :
    IsKaroubiComplete (LocallyDiscrete (ModuleCat.{0} ℚ)) :=
  (isKaroubiComplete_locallyDiscrete_iff _).2 inferInstance

/-- The Karoubi completion of a bicategory in which idempotent 2-morphisms have chosen
splittings, built from the condensation monads of the bicategory, is Karoubi complete. -/
theorem isKaroubiComplete_karObj (B : Type u) [Bicategory.{w, v} B]
    [KarCondensation.HomSplitting B] : IsKaroubiComplete (KarCondensation.KarObj B) :=
  inferInstance

/-- The locally discrete bicategory of the one-object category of the multiplicative monoid of
`ZMod 2` is not Karoubi complete: the idempotent `0` is a condensation monad that is not
induced by a condensation. -/
theorem not_isKaroubiComplete_locallyDiscrete_singleObj :
    ¬ IsKaroubiComplete (LocallyDiscrete (SingleObj (ZMod 2))) :=
  fun h => DoubleDeloop.not_isIdempotentComplete_singleObj
    ((isKaroubiComplete_locallyDiscrete_iff _).1 h)

/-- In the bicategory with one object, one 1-morphism and the multiplicative monoid of `ZMod 2`
as 2-morphisms, every condensation monad is induced by a condensation: its multiplication and
comultiplication are the identity. -/
theorem exists_condensation_doubleDeloop {X : DoubleDeloop (ZMod 2)} {e : X ⟶ X}
    (P : CondensationMonad e) :
    ∃ (Y : DoubleDeloop (ZMod 2)) (c : Condensation X Y) (φ : c.f ≫ c.g ≅ e),
      c.mul ≫ φ.hom = (φ.hom ▷ (c.f ≫ c.g) ≫ e ◁ φ.hom) ≫ P.mul ∧
        c.comul ≫ φ.hom ▷ (c.f ≫ c.g) ≫ e ◁ φ.hom = φ.hom ≫ P.comul := by
  have key : ∀ a b : ZMod 2, a * b = 1 → a = 1 ∧ b = 1 := by decide
  have h := key (DoubleDeloop.toMonoid P.mul) (DoubleDeloop.toMonoid P.comul)
    (congrArg DoubleDeloop.toMonoid P.comul_mul)
  refine ⟨DoubleDeloop.pt, ⟨𝟙 _, 𝟙 _, ⟨𝟙 _, 𝟙 _, id_comp _⟩⟩, Iso.refl _, ?_, ?_⟩
  · refine DoubleDeloop.toMonoid_injective ?_
    show (1 : ZMod 2) * (1 * (1 * (1 * 1))) = DoubleDeloop.toMonoid P.mul * (1 * 1)
    rw [h.1]
    decide
  · refine DoubleDeloop.toMonoid_injective ?_
    show (1 : ZMod 2) * (1 * (1 * (1 * (1 * 1)))) = DoubleDeloop.toMonoid P.comul * 1
    rw [h.2]
    decide

/-- That bicategory is nevertheless not Karoubi complete: in its category of 1-morphisms the
idempotent `0` does not split. -/
theorem not_isKaroubiComplete_doubleDeloop : ¬ IsKaroubiComplete (DoubleDeloop (ZMod 2)) :=
  fun h => DoubleDeloop.not_isIdempotentComplete_singleObj
    (h.homIdempotentComplete DoubleDeloop.pt DoubleDeloop.pt)

end Karoubi

section Additive

open Limits MonoidalCategory

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]

/-- An additive bicategory in the sense of this file is the same as a bicategory with finite
direct sums in the sense of the file on additive bicategories. -/
theorem isAdditive_iff_hasFiniteDirectSums : IsAdditive B ↔ HasFiniteDirectSums B := by
  constructor
  · intro h
    exact
      { homBiproducts := h.homBiproducts
        whiskerLeft_add := h.whiskerLeft_add
        add_whiskerRight := h.add_whiskerRight
        exists_isZero := h.zero
        nonempty_binaryDirectSum := fun X₁ X₂ => by
          obtain ⟨S, ι₁, ι₂, π₁, π₂, ⟨e₁⟩, ⟨e₂⟩, h₁, h₂, b, ⟨hb⟩, ⟨eb⟩⟩ := h.directSum X₁ X₂
          exact ⟨⟨S, ι₁, ι₂, π₁, π₂, e₁, e₂, h₁, h₂, b, hb, eb⟩⟩ }
  · intro h
    exact
      { homBiproducts := h.homBiproducts
        whiskerLeft_add := h.whiskerLeft_add
        add_whiskerRight := h.add_whiskerRight
        zero := h.exists_isZero
        directSum := fun X₁ X₂ => by
          obtain ⟨D⟩ := h.nonempty_binaryDirectSum X₁ X₂
          exact ⟨D.pt, D.ι₁, D.ι₂, D.π₁, D.π₂, ⟨D.ιπ₁⟩, ⟨D.ιπ₂⟩, D.isZero_ι₁_π₂, D.isZero_ι₂_π₁,
            D.bicone, ⟨D.isBilimit⟩, ⟨D.biconeIso⟩⟩ }

end Additive

section Linear

open MonoidalCategory

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

/-- The one-object bicategory of rational vector spaces under the tensor product is linear over
the rational numbers. -/
theorem isLinear_monoidalSingleObj_moduleCat :
    IsLinear ℚ (MonoidalSingleObj (ModuleCat.{0} ℚ)) where
  whiskerLeft_add f _ _ η θ :=
    MonoidalPreadditive.whiskerLeft_add (C := ModuleCat.{0} ℚ) (X := f) η θ
  add_whiskerRight η θ h :=
    MonoidalPreadditive.add_whiskerRight (C := ModuleCat.{0} ℚ) (X := h) η θ
  whiskerLeft_smul f _ _ r η := MonoidalLinear.whiskerLeft_smul (C := ModuleCat.{0} ℚ) f r η
  smul_whiskerRight r η h := MonoidalLinear.smul_whiskerRight (C := ModuleCat.{0} ℚ) r η h

/-- It is not additive: its only object is not a zero object. -/
theorem not_isAdditive_monoidalSingleObj_moduleCat :
    ¬ IsAdditive (MonoidalSingleObj (ModuleCat.{0} ℚ)) := by
  intro h
  obtain ⟨Z, hZ⟩ := h.zero
  have hz : IsEmpty (Retract (𝟙_ (ModuleCat.{0} ℚ)) (𝟙_ (ModuleCat.{0} ℚ) ⊗ 𝟙_ (ModuleCat.{0} ℚ))) :=
    isEmpty_retract_unit_tensor_of_isZero _ _ hZ
  exact hz.false ⟨(λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv, (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom, Iso.inv_hom_id _⟩

/-- A linear bicategory in the sense of this file whose spaces of 2-morphisms are
finite-dimensional is a locally linear bicategory in the sense of the file on linear
bicategories, and conversely. -/
theorem isLinear_iff_locallyLinear {k : Type w} [Field k] {B : Type u} [Bicategory.{w, v} B]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
    (hfin : ∀ a b : B, Linear.HomFinite k (a ⟶ b)) : IsLinear k B ↔ LocallyLinear k B :=
  ⟨fun h => ⟨hfin, h.whiskerLeft_add, h.whiskerLeft_smul, h.add_whiskerRight, h.smul_whiskerRight⟩,
    fun h => ⟨h.whiskerLeft_add, h.add_whiskerRight, h.whiskerLeft_smul, h.smul_whiskerRight⟩⟩

end Linear

end CategoryTheory.Bicategory.CondensationSanity
