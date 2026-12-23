import Canon.Lemmas.InfinityCat.EquivalenceCalculus

/-!
# Equivalences of infinity-categories and classes of functors

A functor is an equivalence exactly when composition with it is a bijection on functors out of every
infinity-category, taken up to invertible natural transformations: equivalences are the functors
that become isomorphisms when such functors are identified (Cisinski, *Higher categories and
homotopical algebra*, Section 1.6).

## Main results

* `Checks.EquivalenceClasses.isEquivalence_iff`: the equivalence.
-/

universe u

open CategoryTheory SSet InfinityCat

namespace Checks.EquivalenceClasses

variable {X Y : SSet.{u}}

/-- A functor is an equivalence exactly when composition with it is bijective on the functors out of
every infinity-category up to invertible natural transformations. -/
theorem isEquivalence_iff [Quasicategory X] [Quasicategory Y] (F : X ⟶ Y) :
    IsEquivalence F ↔ ∀ Z : SSet.{u}, Quasicategory Z →
      (∀ b : Z ⟶ Y, ∃ a : Z ⟶ X, AreNaturallyEquivalent (a ≫ F) b) ∧
        ∀ a a' : Z ⟶ X, AreNaturallyEquivalent (a ≫ F) (a' ≫ F) → AreNaturallyEquivalent a a' := by
  constructor
  · rintro ⟨-, -, G, h₁, h₂⟩ Z -
    refine ⟨fun b ↦ ⟨b ≫ G, ?_⟩, fun a a' h ↦ ?_⟩
    · simpa only [Category.assoc, Category.comp_id] using h₂.comp_left b
    · have e : ∀ c : Z ⟶ X, AreNaturallyEquivalent c ((c ≫ F) ≫ G) := fun c ↦ by
        simpa only [Category.assoc, Category.comp_id] using h₁.comp_left c
      exact (e a).trans ((h.comp_right G).trans (e a').symm)
  · intro h
    obtain ⟨G, hG⟩ := (h Y inferInstance).1 (𝟙 Y)
    refine ⟨inferInstance, inferInstance, G, ((h X inferInstance).2 (F ≫ G) (𝟙 X) ?_).symm, hG⟩
    simpa only [Category.assoc, Category.comp_id, Category.id_comp] using hG.comp_left F

end Checks.EquivalenceClasses
