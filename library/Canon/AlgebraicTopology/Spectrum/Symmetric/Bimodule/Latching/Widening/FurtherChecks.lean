import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Groupoid
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.TypeTags.Basic

namespace Canon.LatchingFurtherChecks

open CategoryTheory MonoidalCategory

universe v u

section General

variable {C : Type u} [Category.{v} C]

/-- The passage's notion of a groupoid, a category in which every morphism is an isomorphism,
agrees with Mathlib's `Groupoid`: every morphism of a category is an isomorphism exactly when the
category is the underlying category of a Mathlib `Groupoid` structure.
See more: Quantization of Hitchin's integrable system and Hecke eigensheaves, §3.4.6,
printed p. 77.
Catalogue: rt-def-picard-category. -/
theorem groupoid_iff_forall_isIso :
    (∀ {X Y : C} (f : X ⟶ Y), IsIso f) ↔
      ∃ G : Groupoid.{v} C, G.toCategory = ‹Category.{v} C› := by
  constructor
  · intro h
    exact ⟨Groupoid.ofIsIso h, rfl⟩
  · rintro ⟨G, hG⟩ X Y f
    subst hG
    exact IsIso.of_groupoid f

/-- In a Mathlib `BraidedCategory` (so in every `SymmetricCategory`) an inverse in the passage's
one-sided sense, `X ⊗ Y` a unit object, is also an inverse on the other side.
See more: Quantization of Hitchin's integrable system and Hecke eigensheaves, §3.4.6,
printed p. 77.
Catalogue: rt-def-picard-category. -/
theorem tensor_inverse_swap [MonoidalCategory C] [BraidedCategory C] {X Y : C}
    (e : X ⊗ Y ≅ 𝟙_ C) : Nonempty (Y ⊗ X ≅ 𝟙_ C) :=
  ⟨β_ Y X ≪≫ e⟩

end General

/-- Mathlib's braiding of `Discrete M`, for a commutative monoid `M`, as a term of Mathlib's
`SymmetricCategory`: an example.
See more: Quantization of Hitchin's integrable system and Hecke eigensheaves, §3.4.6,
printed pp. 77–78 (an example of a symmetric monoidal category; not the passage's notion).
Catalogue: rt-def-picard-category. -/
@[instance_reducible]
def symmetricOfDiscrete (M : Type u) [CommMonoid M] : SymmetricCategory (Discrete M) :=
  { (inferInstance : BraidedCategory (Discrete M)) with
    symmetry := fun _ _ => Subsingleton.elim _ _ }

/-- For a commutative group `G`, the discrete category `Discrete G`, with Mathlib's monoidal
structure and `symmetricOfDiscrete`, is a strictly commutative Picard category: every morphism is
invertible, every object `X` has the inverse `X.as⁻¹` with `X ⊗ X.as⁻¹` the unit, and the
commutativity isomorphism of `X ⊗ X` is the identity.
See more: Quantization of Hitchin's integrable system and Hecke eigensheaves, §3.4.6,
printed pp. 77–78.
Catalogue: rt-def-picard-category. -/
theorem discrete_commGroup_picard (G : Type u) [CommGroup G] :
    letI := symmetricOfDiscrete G
    (∀ {X Y : Discrete G} (f : X ⟶ Y), IsIso f) ∧
      (∀ X : Discrete G, ∃ Y : Discrete G, Nonempty (X ⊗ Y ≅ 𝟙_ (Discrete G))) ∧
      ∀ X : Discrete G, (β_ X X).hom = 𝟙 (X ⊗ X) := by
  refine ⟨fun f => inferInstance, fun X => ⟨Discrete.mk X.as⁻¹, ⟨Discrete.eqToIso ?_⟩⟩,
    fun X => Subsingleton.elim _ _⟩
  exact mul_inv_cancel X.as

/-- The one-object discrete category `Discrete PUnit` is a strictly commutative
Picard category.
See more: Quantization of Hitchin's integrable system and Hecke eigensheaves, §3.4.6,
printed pp. 77–78.
Catalogue: rt-def-picard-category. -/
theorem discrete_punit_picard :
    letI := symmetricOfDiscrete PUnit.{u + 1}
    (∀ {X Y : Discrete PUnit.{u + 1}} (f : X ⟶ Y), IsIso f) ∧
      (∀ X : Discrete PUnit.{u + 1},
        ∃ Y : Discrete PUnit.{u + 1}, Nonempty (X ⊗ Y ≅ 𝟙_ (Discrete PUnit.{u + 1}))) ∧
      ∀ X : Discrete PUnit.{u + 1}, (β_ X X).hom = 𝟙 (X ⊗ X) :=
  discrete_commGroup_picard PUnit.{u + 1}

/-- A value off the one-object case: in the strictly commutative Picard category
`Discrete (Multiplicative ℤ)` the object `ofAdd 1` is invertible (its inverse is `ofAdd (-1)`)
and is not isomorphic to the unit.
See more: Quantization of Hitchin's integrable system and Hecke eigensheaves, §3.4.6,
printed pp. 77–78.
Catalogue: rt-def-picard-category. -/
theorem discrete_int_invertible_not_unit :
    Nonempty (Discrete.mk (Multiplicative.ofAdd (1 : ℤ)) ⊗ Discrete.mk (Multiplicative.ofAdd (-1))
        ≅ 𝟙_ (Discrete (Multiplicative ℤ))) ∧
      ¬ Nonempty
        (Discrete.mk (Multiplicative.ofAdd (1 : ℤ)) ≅ 𝟙_ (Discrete (Multiplicative ℤ))) := by
  refine ⟨⟨Discrete.eqToIso ?_⟩, ?_⟩
  · exact mul_inv_cancel (Multiplicative.ofAdd (1 : ℤ))
  · rintro ⟨e⟩
    have h : Multiplicative.ofAdd (1 : ℤ) = 1 := Discrete.eq_of_hom e.hom
    have h0 : (1 : ℤ) = 0 := congrArg Multiplicative.toAdd h
    omega

/-- A near miss for the invertibility clause: in `Discrete (Multiplicative ℕ)` (a symmetric
monoidal groupoid by `symmetricOfDiscrete`, strictly commutative) the object `ofAdd 1` has no
inverse, so the passage's clause that every object `X` has some `Y` with `X ⊗ Y ≅ 𝟙` fails there.
See more: Quantization of Hitchin's integrable system and Hecke eigensheaves, §3.4.6,
printed p. 77.
Catalogue: rt-def-picard-category. -/
theorem discrete_nat_not_all_invertible :
    ¬ ∀ X : Discrete (Multiplicative ℕ),
      ∃ Y : Discrete (Multiplicative ℕ), Nonempty (X ⊗ Y ≅ 𝟙_ (Discrete (Multiplicative ℕ))) := by
  intro h
  obtain ⟨Y, ⟨e⟩⟩ := h (Discrete.mk (Multiplicative.ofAdd 1))
  have h1 : Multiplicative.ofAdd (1 : ℕ) * Y.as = 1 := Discrete.eq_of_hom e.hom
  have h2 : 1 + Multiplicative.toAdd Y.as = 0 := congrArg Multiplicative.toAdd h1
  omega

end Canon.LatchingFurtherChecks
