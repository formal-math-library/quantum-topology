import Canon.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Yoneda
import Mathlib.CategoryTheory.Equivalence
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# Tests for fully faithful functors

* Agreement with Mathlib: `IsFullyFaithful F` is `F.Full ∧ F.Faithful`, and is the existence of an
  element of `F.FullyFaithful`.
* Examples: identities, composites, equivalences, the Yoneda embedding.
* One-object categories: the functor of a monoid homomorphism `f` is fully faithful exactly when
  `f` is bijective. Doubling on the integers is faithful and not full; the homomorphism from the
  integers to the trivial group is full and not faithful.
* Discrete categories: the functor of a map `f` is fully faithful exactly when `f` is injective;
  the functor from two points to one point is not fully faithful although it is bijective on
  endomorphisms.
-/

namespace CategoryTheory

namespace Functor

universe v₁ v₂ v₃ u₁ u₂ u₃

section Mathlib

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]

/-- Fully faithful means full and faithful, in Mathlib's sense. -/
theorem isFullyFaithful_iff_full_and_faithful (F : A ⥤ B) :
    F.IsFullyFaithful ↔ F.Full ∧ F.Faithful := by
  constructor
  · intro h
    exact ⟨⟨fun {a a'} => (h a a').2⟩, ⟨fun {a a'} => (h a a').1⟩⟩
  · rintro ⟨hfull, hfaith⟩ a a'
    exact ⟨F.map_injective, F.map_surjective⟩

/-- Fully faithful means that Mathlib's structure `Functor.FullyFaithful` has an element. -/
theorem isFullyFaithful_iff_nonempty_fullyFaithful (F : A ⥤ B) :
    F.IsFullyFaithful ↔ Nonempty F.FullyFaithful := by
  rw [isFullyFaithful_iff_full_and_faithful]
  constructor
  · rintro ⟨hfull, hfaith⟩
    exact ⟨FullyFaithful.ofFullyFaithful F⟩
  · rintro ⟨h⟩
    exact ⟨h.full, h.faithful⟩

/-- A fully faithful functor reflects isomorphisms of objects. -/
theorem IsFullyFaithful.nonempty_iso {F : A ⥤ B} (h : F.IsFullyFaithful) {a a' : A}
    (e : F.obj a ≅ F.obj a') : Nonempty (a ≅ a') :=
  let ⟨h'⟩ := (isFullyFaithful_iff_nonempty_fullyFaithful F).1 h
  ⟨h'.preimageIso e⟩

end Mathlib

section Examples

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  {C : Type u₃} [Category.{v₃} C]

/-- The identity functor is fully faithful. -/
theorem isFullyFaithful_id : (𝟭 A).IsFullyFaithful :=
  fun _ _ => Function.bijective_id

/-- A composite of fully faithful functors is fully faithful. -/
theorem IsFullyFaithful.comp {F : A ⥤ B} {G : B ⥤ C} (hF : F.IsFullyFaithful)
    (hG : G.IsFullyFaithful) : (F ⋙ G).IsFullyFaithful :=
  fun a a' => (hG (F.obj a) (F.obj a')).comp (hF a a')

/-- If `F ⋙ G` and `G` are fully faithful then so is `F`. -/
theorem IsFullyFaithful.of_comp {F : A ⥤ B} {G : B ⥤ C} (hFG : (F ⋙ G).IsFullyFaithful)
    (hG : G.IsFullyFaithful) : F.IsFullyFaithful := by
  intro a a'
  have h : Function.Bijective
      ((G.map : (F.obj a ⟶ F.obj a') → _) ∘ (F.map : (a ⟶ a') → _)) := hFG a a'
  exact (Function.Bijective.of_comp_iff' (hG (F.obj a) (F.obj a')) _).1 h

/-- The functor of an equivalence of categories is fully faithful. -/
theorem isFullyFaithful_of_equivalence (e : A ≌ B) : e.functor.IsFullyFaithful :=
  (isFullyFaithful_iff_full_and_faithful _).2 ⟨inferInstance, inferInstance⟩

/-- The Yoneda embedding is fully faithful. -/
theorem isFullyFaithful_yoneda : (yoneda : A ⥤ Aᵒᵖ ⥤ Type v₁).IsFullyFaithful :=
  (isFullyFaithful_iff_nonempty_fullyFaithful _).2 ⟨Yoneda.fullyFaithful⟩

end Examples

section OneObject

variable {M : Type u₁} [Monoid M] {N : Type u₂} [Monoid N]

/-- Between one-object categories, the functor of a monoid homomorphism is fully faithful
exactly when the homomorphism is bijective. -/
theorem isFullyFaithful_toFunctor_iff (f : M →* N) :
    f.toFunctor.IsFullyFaithful ↔ Function.Bijective f := by
  constructor
  · intro h
    exact h (SingleObj.star M) (SingleObj.star M)
  · intro h a a'
    exact h

/-- Doubling, as an endomorphism of the integers under addition. -/
def intDouble : Multiplicative ℤ →* Multiplicative ℤ :=
  zpowGroupHom 2

/-- The functor of doubling on the integers is faithful. -/
theorem faithful_intDouble : intDouble.toFunctor.Faithful := by
  refine ⟨fun {a a'} x y h => ?_⟩
  have h' : (2 : ℤ) * Multiplicative.toAdd x = 2 * Multiplicative.toAdd y :=
    congrArg Multiplicative.toAdd h
  exact Multiplicative.toAdd.injective (by omega)

/-- The functor of doubling on the integers is not fully faithful: `1` is not a double. -/
theorem not_isFullyFaithful_intDouble : ¬intDouble.toFunctor.IsFullyFaithful := by
  rw [isFullyFaithful_toFunctor_iff]
  rintro ⟨-, hs⟩
  obtain ⟨x, hx⟩ := hs (Multiplicative.ofAdd 1)
  have h' : (2 : ℤ) * Multiplicative.toAdd x = 1 := congrArg Multiplicative.toAdd hx
  omega

/-- The homomorphism from the integers under addition to the trivial group. -/
def intToUnit : Multiplicative ℤ →* Unit :=
  1

/-- The functor from the integers, as a one-object category, to the one-point category is
full. -/
theorem full_intToUnit : intToUnit.toFunctor.Full :=
  ⟨fun _ => ⟨(1 : Multiplicative ℤ), rfl⟩⟩

/-- The functor from the integers to the one-point category is not fully faithful: it sends `0`
and `1` to the same morphism. -/
theorem not_isFullyFaithful_intToUnit : ¬intToUnit.toFunctor.IsFullyFaithful := by
  rw [isFullyFaithful_toFunctor_iff]
  rintro ⟨hi, -⟩
  have h : Multiplicative.ofAdd (1 : ℤ) = Multiplicative.ofAdd 0 := hi rfl
  exact absurd (congrArg Multiplicative.toAdd h) (by decide)

end OneObject

section Discrete

variable {I : Type u₁} {J : Type u₂}

/-- Between discrete categories, the functor of a map `f` is fully faithful exactly when `f` is
injective. -/
theorem isFullyFaithful_discrete_iff (f : I → J) :
    (Discrete.functor (fun i => Discrete.mk (f i))).IsFullyFaithful ↔ Function.Injective f := by
  constructor
  · intro h i j hij
    obtain ⟨g, -⟩ := (h (Discrete.mk i) (Discrete.mk j)).2 (Discrete.eqToHom hij)
    exact Discrete.eq_of_hom g
  · intro h a a'
    refine ⟨fun x y _ => Subsingleton.elim x y, fun g => ⟨Discrete.eqToHom ?_, Subsingleton.elim _ _⟩⟩
    exact h (Discrete.eq_of_hom g)

/-- The functor from the discrete category on two points to the one-point category is not fully
faithful. -/
theorem not_isFullyFaithful_bool_to_unit :
    ¬(Discrete.functor (fun _ : Bool => Discrete.mk ())).IsFullyFaithful := by
  rw [isFullyFaithful_discrete_iff (fun _ : Bool => ())]
  intro h
  exact absurd (h (a₁ := true) (a₂ := false) rfl) (by decide)

end Discrete

end Functor

end CategoryTheory
