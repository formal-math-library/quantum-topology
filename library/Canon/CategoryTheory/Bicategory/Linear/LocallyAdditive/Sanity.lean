import Canon.CategoryTheory.Bicategory.Linear.LocallyAdditive
import Canon.CategoryTheory.Bicategory.Linear.Additive
import Canon.Lemmas.CategoryTheory.Bicategory.LocallyDiscreteLinear
import Canon.Lemmas.CategoryTheory.Bicategory.MonoidalSingleObjLinear
import Canon.Models.VecZ4Linear
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Tests for locally additive 2-categories

General facts:

* in a locally additive 2-category any two objects are joined by a zero 1-morphism, every
  category of 1-morphisms has all finite direct sums, and a linear 2-category is locally
  additive exactly when this holds;
* composition with a 1-morphism, on either side, distributes over direct sums of 1-morphisms;
* for a linear 2-category the notion agrees with `CategoryTheory.Bicategory.IsLocallyAdditive`.

Examples:

* the one-object bicategory of a linear monoidal category with finite-dimensional spaces of
  morphisms is locally additive exactly when the category has a zero object and binary direct
  sums; so the finite-dimensional rational vector spaces, under the tensor product, give a
  locally additive 2-category;
* the locally discrete bicategory of a thin category is locally additive exactly when any two
  objects are joined by a morphism.

Things that fail:

* the linear 2-category with one object and 1-morphisms `ℤ/4`, which has no zero 1-morphism;
* the bicategory with two objects and identities only, which has an empty category of
  1-morphisms;
* all rational vector spaces under the tensor product: its categories of 1-morphisms are
  additive but its spaces of 2-morphisms are not finite-dimensional.
-/

namespace CategoryTheory.LocallyAdditiveSanity

open Bicategory Limits MonoidalCategory

universe w w' v u

attribute [local instance] LocallyDiscrete.preadditiveHom LocallyDiscrete.linearHom
  MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

section General

variable (k : Type w) [Field k] (B : Type u) [Bicategory.{w', v} B]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]

/-- In a locally additive 2-category every category of 1-morphisms has all finite direct
sums. -/
theorem hasFiniteBiproducts_hom [LocallyAdditive k B] (a b : B) :
    HasFiniteBiproducts (a ⟶ b) :=
  have := LocallyAdditive.hasZeroObject_hom k a b
  have := LocallyAdditive.hasBinaryBiproducts_hom k a b
  have : HasFiniteProducts (a ⟶ b) := hasFiniteProducts_of_has_binary_and_terminal
  HasFiniteBiproducts.of_hasFiniteProducts

/-- In a locally additive 2-category any two objects are joined by a 1-morphism, the zero
1-morphism, whose identity 2-morphism is zero. -/
theorem exists_hom_id_eq_zero [LocallyAdditive k B] (a b : B) : ∃ z : a ⟶ b, 𝟙 z = 0 :=
  Exists.imp (fun z hz => (IsZero.iff_id_eq_zero z).1 hz)
    (LocallyAdditive.hasZeroObject_hom k a b).zero

/-- A linear 2-category is locally additive exactly when each of its categories of 1-morphisms
has all finite direct sums, the empty one included. -/
theorem locallyAdditive_iff_hasFiniteBiproducts :
    LocallyAdditive k B ↔ LocallyLinear k B ∧ ∀ a b : B, HasFiniteBiproducts (a ⟶ b) :=
  ⟨fun h => ⟨h.toLocallyLinear, fun a b => hasFiniteBiproducts_hom k B a b⟩,
    fun ⟨h₁, h₂⟩ => { h₁ with
      hasZeroObject_hom := fun a b =>
        have := h₂ a b
        hasZeroObject_of_hasFiniteBiproducts _
      hasBinaryBiproducts_hom := fun a b =>
        have := h₂ a b
        hasBinaryBiproducts_of_finite_biproducts _ }⟩

/-- A locally additive 2-category is additive in the sense of
`CategoryTheory.Bicategory.IsLocallyAdditive`, which does not mention the field. -/
theorem isLocallyAdditive_of_locallyAdditive [LocallyAdditive k B] : IsLocallyAdditive B where
  homBiproducts := hasFiniteBiproducts_hom k B
  whiskerLeft_add := LocallyLinear.whiskerLeft_add (k := k)
  add_whiskerRight := LocallyLinear.add_whiskerRight (k := k)

/-- For a linear 2-category, being locally additive is the same as being additive in the sense
of `CategoryTheory.Bicategory.IsLocallyAdditive`. -/
theorem locallyAdditive_iff_isLocallyAdditive [LocallyLinear k B] :
    LocallyAdditive k B ↔ IsLocallyAdditive B :=
  ⟨fun _ => isLocallyAdditive_of_locallyAdditive k B, fun h =>
    (locallyAdditive_iff_hasFiniteBiproducts k B).2 ⟨inferInstance, h.homBiproducts⟩⟩

variable {B}

/-- In a locally additive 2-category, composition with a 1-morphism on the left distributes over
direct sums of 1-morphisms. -/
theorem nonempty_comp_biprod_iso [LocallyAdditive k B] {a b c : B} (f : a ⟶ b) (g h : b ⟶ c) :
    haveI := LocallyAdditive.hasBinaryBiproducts_hom k b c
    haveI := LocallyAdditive.hasBinaryBiproducts_hom k a c
    Nonempty (f ≫ (g ⊞ h) ≅ (f ≫ g) ⊞ (f ≫ h)) := by
  have := LocallyAdditive.hasBinaryBiproducts_hom k b c
  have := LocallyAdditive.hasBinaryBiproducts_hom k a c
  have : (precomp c f).Additive := ⟨fun {_ _ η θ} => LocallyLinear.whiskerLeft_add (k := k) f η θ⟩
  have : PreservesBinaryBiproducts (precomp c f) :=
    preservesBinaryBiproducts_of_preservesBiproducts _
  exact ⟨(precomp c f).mapBiprod g h⟩

/-- In a locally additive 2-category, composition with a 1-morphism on the right distributes
over direct sums of 1-morphisms. -/
theorem nonempty_biprod_comp_iso [LocallyAdditive k B] {a b c : B} (f g : a ⟶ b) (h : b ⟶ c) :
    haveI := LocallyAdditive.hasBinaryBiproducts_hom k a b
    haveI := LocallyAdditive.hasBinaryBiproducts_hom k a c
    Nonempty ((f ⊞ g) ≫ h ≅ (f ≫ h) ⊞ (g ≫ h)) := by
  have := LocallyAdditive.hasBinaryBiproducts_hom k a b
  have := LocallyAdditive.hasBinaryBiproducts_hom k a c
  have : (postcomp a h).Additive :=
    ⟨fun {_ _ η θ} => LocallyLinear.add_whiskerRight (k := k) η θ h⟩
  have : PreservesBinaryBiproducts (postcomp a h) :=
    preservesBinaryBiproducts_of_preservesBiproducts _
  exact ⟨(postcomp a h).mapBiprod f g⟩

end General

section SingleObj

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The one-object bicategory of a linear monoidal category, with finite-dimensional spaces of
morphisms, is locally additive exactly when the category has a zero object and binary direct
sums. -/
theorem locallyAdditive_monoidalSingleObj_iff (h : ∀ X Y : C, FiniteDimensional k (X ⟶ Y)) :
    LocallyAdditive k (MonoidalSingleObj C) ↔ HasZeroObject C ∧ HasBinaryBiproducts C :=
  ⟨fun hB => ⟨hB.hasZeroObject_hom (MonoidalSingleObj.star C) (MonoidalSingleObj.star C),
      hB.hasBinaryBiproducts_hom (MonoidalSingleObj.star C) (MonoidalSingleObj.star C)⟩,
    fun hC => { MonoidalSingleObj.locallyLinear k C h with
      hasZeroObject_hom := fun _ _ => hC.1
      hasBinaryBiproducts_hom := fun _ _ => hC.2 }⟩

end SingleObj

/-- The 2-category with one object whose 1-morphisms are the finite-dimensional rational vector
spaces, composed by the tensor product, is locally additive. -/
theorem locallyAdditive_monoidalSingleObj_fgModuleCat :
    LocallyAdditive ℚ (MonoidalSingleObj (FGModuleCat.{0} ℚ)) :=
  (locallyAdditive_monoidalSingleObj_iff ℚ (FGModuleCat.{0} ℚ) fun _ _ => inferInstance).2
    ⟨inferInstance, Abelian.hasBinaryBiproducts⟩

/-- The bicategory with one object whose 1-morphisms are all rational vector spaces, composed by
the tensor product, is not locally additive, although its category of 1-morphisms is additive:
the endomorphisms of the space of finitely supported rational sequences are not a
finite-dimensional space. -/
theorem not_locallyAdditive_monoidalSingleObj_moduleCat :
    ¬LocallyAdditive ℚ (MonoidalSingleObj (ModuleCat.{0} ℚ)) := fun h => by
  have hfin := (h.homFinite (MonoidalSingleObj.star _)
    (MonoidalSingleObj.star _)).finiteDimensional_hom
      (ModuleCat.of ℚ (ℕ →₀ ℚ)) (ModuleCat.of ℚ (ℕ →₀ ℚ))
  let ev : (ModuleCat.of ℚ (ℕ →₀ ℚ) ⟶ ModuleCat.of ℚ (ℕ →₀ ℚ)) →ₗ[ℚ] (ℕ →₀ ℚ) :=
    { toFun := fun f => f.hom (Finsupp.single 0 1)
      map_add' := fun f g => rfl
      map_smul' := fun r f => rfl }
  have hev : Function.Surjective ev := fun v =>
    ⟨ModuleCat.ofHom ((Finsupp.lapply 0).smulRight v), by
      change (Finsupp.single 0 (1 : ℚ)) 0 • v = v
      rw [Finsupp.single_eq_same, one_smul]⟩
  have : Module.Finite ℚ (ℕ →₀ ℚ) := Module.Finite.of_surjective ev hev
  have : Finite ℕ := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℚ) (ι := ℕ))
  exact not_finite ℕ

/-- The linear 2-category with one object, 1-morphisms the elements of `ℤ/4` and 2-morphisms
`ℤ/5` between equal 1-morphisms only, is not locally additive: the identity of each 1-morphism
is nonzero, so its category of 1-morphisms has no zero object. -/
theorem not_locallyAdditive_ptZ4 : ¬LocallyAdditive (ZMod 5) VecZ4Linear.PtZ4 := fun h => by
  obtain ⟨z, hz⟩ := (h.hasZeroObject_hom VecZ4Linear.PtZ4.star VecZ4Linear.PtZ4.star).zero
  have h1 : (1 : ZMod 5) = 0 := congrArg VecZ4Linear.Cell2.val ((IsZero.iff_id_eq_zero z).1 hz)
  exact absurd h1 (by decide)

/-- The locally discrete bicategory of a thin category, whose spaces of 2-morphisms are zero, is
locally additive exactly when any two objects of the category are joined by a morphism:
otherwise a category of 1-morphisms is empty, and has no zero object. -/
theorem locallyAdditive_locallyDiscrete_iff (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Quiver.IsThin C] :
    LocallyAdditive k (LocallyDiscrete C) ↔ ∀ a b : C, Nonempty (a ⟶ b) :=
  ⟨fun h a b =>
    have ⟨z, _⟩ := (h.hasZeroObject_hom (LocallyDiscrete.mk a) (LocallyDiscrete.mk b)).zero
    ⟨z.as⟩,
  fun h => { LocallyDiscrete.locallyLinear k with
    hasZeroObject_hom := fun a b =>
      have ⟨f⟩ := h a.as b.as
      ⟨⟨(Discrete.mk f : a ⟶ b), (IsZero.iff_id_eq_zero _).2 (Subsingleton.elim _ _)⟩⟩
    hasBinaryBiproducts_hom := LocallyDiscrete.hasBinaryBiproducts_hom }⟩

/-- The bicategory with two objects and no 1-morphisms or 2-morphisms but identities is a linear
2-category that is not locally additive: there is no 1-morphism between its two objects. -/
theorem not_locallyAdditive_locallyDiscrete_bool :
    ¬LocallyAdditive ℚ (LocallyDiscrete (Discrete Bool)) := fun h =>
  have ⟨f⟩ := (locallyAdditive_locallyDiscrete_iff ℚ (Discrete Bool)).1 h ⟨false⟩ ⟨true⟩
  Bool.false_ne_true (Discrete.eq_of_hom f)

end CategoryTheory.LocallyAdditiveSanity
