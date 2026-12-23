/-
Zero objects, equivalences and fully faithful 1-morphisms of a linear 2-category.
-/
import Canon.CategoryTheory.Bicategory.Linear.Additive
import Canon.CategoryTheory.Bicategory.Linear.Basic
import Canon.CategoryTheory.Bicategory.TwoCore

/-!
# Zero objects and equivalences in a linear 2-category

General facts on the zero objects (`CategoryTheory.Bicategory.IsZeroObject`), the equivalences
(`CategoryTheory.Bicategory.IsEquivalence`) and the fully faithful 1-morphisms
(`CategoryTheory.Bicategory.IsFullyFaithful`) of a bicategory, for the tests of the notions
about linear 2-categories.

## Main results

* `CategoryTheory.Bicategory.isZeroObject_iff_isZero_id`: in a linear 2-category an object is a
  zero object exactly when its identity 1-morphism is a zero object of its category of
  1-endomorphisms.
* `CategoryTheory.Bicategory.isEquivalence_iff_exists_equivalence`: a 1-morphism is an
  equivalence exactly when it is isomorphic to the 1-morphism of an adjoint equivalence.
* `CategoryTheory.Bicategory.IsEquivalence.of_iso`,
  `CategoryTheory.Bicategory.IsEquivalence.isFullyFaithful`: equivalences are stable under
  isomorphism and are fully faithful.
* `CategoryTheory.Bicategory.IsZeroObject.of_equivalent`: in a linear 2-category an object
  equivalent to a zero object is a zero object.
-/

namespace CategoryTheory.Bicategory

universe w w' v u

section General

variable {B : Type u} [Bicategory.{w', v} B]

/-- Any two parallel 2-morphisms between 1-endomorphisms of a zero object of a bicategory are
equal. -/
theorem IsZeroObject.hom_ext {z : B} (h : IsZeroObject z) {f g : z ⟶ z} (η θ : f ⟶ g) :
    η = θ := by
  obtain ⟨e⟩ := h
  exact e.functor.map_injective (Subsingleton.elim _ _)

/-- Any two 1-endomorphisms of a zero object of a bicategory are isomorphic. -/
theorem IsZeroObject.nonempty_iso {z : B} (h : IsZeroObject z) (f g : z ⟶ z) :
    Nonempty (f ≅ g) := by
  obtain ⟨e⟩ := h
  exact ⟨e.functor.preimageIso (eqToIso (Subsingleton.elim _ _))⟩

/-- Every 1-endomorphism of a zero object of a bicategory is a zero object of the category of
1-endomorphisms. -/
theorem IsZeroObject.isZero {z : B} (h : IsZeroObject z) (f : z ⟶ z) : Limits.IsZero f :=
  ⟨fun g => ⟨⟨⟨(h.nonempty_iso f g).some.hom⟩, fun _ => h.hom_ext _ _⟩⟩,
    fun g => ⟨⟨⟨(h.nonempty_iso g f).some.hom⟩, fun _ => h.hom_ext _ _⟩⟩⟩

/-- An object of a bicategory all of whose 1-endomorphisms are zero objects of their category is
a zero object. -/
theorem isZeroObject_of_forall_isZero {z : B} (h : ∀ f : z ⟶ z, Limits.IsZero f) :
    IsZeroObject z := by
  let F : (z ⟶ z) ⥤ Discrete PUnit.{1} := Functor.star _
  have : F.Full := ⟨fun {X Y} _ => ⟨(h X).to_ Y, Subsingleton.elim _ _⟩⟩
  have : F.Faithful := ⟨fun {X Y} {f g} _ => (h X).eq_of_src f g⟩
  have : F.EssSurj := ⟨fun Y => ⟨𝟙 z, ⟨eqToIso (Subsingleton.elim _ _)⟩⟩⟩
  have : F.IsEquivalence := {}
  exact ⟨F.asEquivalence⟩

/-- The identity 1-morphism of an object is an equivalence. -/
theorem isEquivalence_id (a : B) : IsEquivalence (𝟙 a) :=
  ⟨𝟙 a, ⟨(λ_ (𝟙 a)).symm⟩, ⟨λ_ (𝟙 a)⟩⟩

/-- A 1-morphism isomorphic to an equivalence is an equivalence. -/
theorem IsEquivalence.of_iso {a b : B} {f f' : a ⟶ b} (e : f ≅ f') (h : IsEquivalence f) :
    IsEquivalence f' := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := h
  exact ⟨g, ⟨η ≪≫ whiskerRightIso e g⟩, ⟨whiskerLeftIso g e.symm ≪≫ ε⟩⟩

/-- An equivalence has an inverse that is an equivalence. -/
theorem IsEquivalence.exists_inverse {a b : B} {f : a ⟶ b} (h : IsEquivalence f) :
    ∃ g : b ⟶ a, IsEquivalence g ∧ Nonempty (𝟙 a ≅ f ≫ g) ∧ Nonempty (g ≫ f ≅ 𝟙 b) := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := h
  exact ⟨g, ⟨f, ⟨ε.symm⟩, ⟨η.symm⟩⟩, ⟨η⟩, ⟨ε⟩⟩

/-- A 1-morphism is an equivalence exactly when it is isomorphic to the 1-morphism of an
adjoint equivalence. -/
theorem isEquivalence_iff_exists_equivalence {a b : B} (f : a ⟶ b) :
    IsEquivalence f ↔ ∃ e : Bicategory.Equivalence a b, Nonempty (e.hom ≅ f) := by
  constructor
  · rintro ⟨g, ⟨η⟩, ⟨ε⟩⟩
    exact ⟨Equivalence.mkOfAdjointifyCounit η ε, ⟨Iso.refl _⟩⟩
  · rintro ⟨e, ⟨i⟩⟩
    exact IsEquivalence.of_iso i ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩

/-- A 1-morphism isomorphic to a fully faithful 1-morphism is fully faithful. -/
theorem IsFullyFaithful.of_iso {A X : B} {f g : A ⟶ X} (e : f ≅ g) (hf : IsFullyFaithful f) :
    IsFullyFaithful g := fun a =>
  have e' : postcomp a f ≅ postcomp a g := (postcomposing a A X).mapIso e
  have := (hf a).1
  have := (hf a).2
  ⟨Functor.Full.of_iso e', Functor.Faithful.of_iso e'⟩

/-- The composite of two fully faithful 1-morphisms is fully faithful. -/
theorem IsFullyFaithful.comp {A X Y : B} {f : A ⟶ X} {g : X ⟶ Y} (hf : IsFullyFaithful f)
    (hg : IsFullyFaithful g) : IsFullyFaithful (f ≫ g) := fun a =>
  have e : postcomp a f ⋙ postcomp a g ≅ postcomp a (f ≫ g) := associatorNatIsoLeft a f g
  have := (hf a).1
  have := (hf a).2
  have := (hg a).1
  have := (hg a).2
  ⟨Functor.Full.of_iso e, Functor.Faithful.of_iso e⟩

/-- An equivalence is a fully faithful 1-morphism: composition with it is an equivalence of
categories of 1-morphisms. -/
theorem IsEquivalence.isFullyFaithful {A X : B} {f : A ⟶ X} (h : IsEquivalence f) :
    IsFullyFaithful f := fun a => by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := h
  let E : (a ⟶ A) ≌ (a ⟶ X) := CategoryTheory.Equivalence.mk (postcomp a f) (postcomp a g)
    ((rightUnitorNatIso a A).symm ≪≫ (postcomposing a A A).mapIso η ≪≫
      (associatorNatIsoLeft a f g).symm)
    (associatorNatIsoLeft a g f ≪≫ (postcomposing a X X).mapIso ε ≪≫ rightUnitorNatIso a X)
  exact ⟨E.full_functor, E.faithful_functor⟩

end General

section Linear

variable (k : Type w) [Field k] {B : Type u} [Bicategory.{w', v} B]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B]

include k

/-- In a linear 2-category, the composite of a zero 1-morphism with any 1-morphism is a zero
1-morphism. -/
theorem isZero_comp_of_isZero_left {a b c : B} {f : a ⟶ b} (hf : Limits.IsZero f) (g : b ⟶ c) :
    Limits.IsZero (f ≫ g) := by
  rw [Limits.IsZero.iff_id_eq_zero] at hf ⊢
  have h := LocallyLinear.smul_whiskerRight (k := k) (0 : k) (𝟙 f) g
  rw [zero_smul, zero_smul] at h
  rw [← id_whiskerRight, hf, h]

/-- In a linear 2-category, the composite of any 1-morphism with a zero 1-morphism is a zero
1-morphism. -/
theorem isZero_comp_of_isZero_right {a b c : B} (f : a ⟶ b) {g : b ⟶ c} (hg : Limits.IsZero g) :
    Limits.IsZero (f ≫ g) := by
  rw [Limits.IsZero.iff_id_eq_zero] at hg ⊢
  have h := LocallyLinear.whiskerLeft_smul (k := k) f (0 : k) (𝟙 g)
  rw [zero_smul, zero_smul] at h
  rw [← whiskerLeft_id, hg, h]

/-- In a linear 2-category, an object is a zero object exactly when its identity 1-morphism is a
zero object of its category of 1-endomorphisms. -/
theorem isZeroObject_iff_isZero_id (z : B) : IsZeroObject z ↔ Limits.IsZero (𝟙 z) :=
  ⟨fun h => h.isZero _, fun h => isZeroObject_of_forall_isZero fun f =>
    (isZero_comp_of_isZero_right k f h).of_iso (ρ_ f).symm⟩

/-- In a linear 2-category, an object equivalent to a zero object is a zero object. -/
theorem IsZeroObject.of_equivalent {x y : B} (hy : IsZeroObject y) (h : Equivalent B x y) :
    IsZeroObject x := by
  obtain ⟨f, g, ⟨η⟩, -⟩ := h
  rw [isZeroObject_iff_isZero_id k] at hy ⊢
  exact (isZero_comp_of_isZero_left k (isZero_comp_of_isZero_right k f hy) g).of_iso
    (η ≪≫ whiskerRightIso (ρ_ f).symm g)

end Linear

end CategoryTheory.Bicategory
