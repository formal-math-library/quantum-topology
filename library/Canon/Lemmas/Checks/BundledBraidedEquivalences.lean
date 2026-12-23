/-
Braided equivalences given by their tensor comparison alone.
-/
import Canon.CategoryTheory.Monoidal.Fusion.BraidedAutoequivalence
import Canon.Lemmas.Checks.MonoidalFunctors

/-!
# Braided equivalences in the form of the source

Etingof, Gelaki, Nikshych and Ostrik give a braided equivalence as a pair `(F, J)` of an equivalence
of categories and natural isomorphisms `J : F X ⊗ F Y ≅ F (X ⊗ Y)`.  The bundled braided
equivalences `CategoryTheory.LaxMonoidalFunctor.isBraidedEquivalence` are these pairs.

## Main results

* `Checks.MonoidalFunctors.existsUnique_isBraidedEquivalence_iff`
-/

universe w v₁ v₂ u₁ u₂

namespace Checks.MonoidalFunctors

open CategoryTheory MonoidalCategory

/-- Etingof, Gelaki, Nikshych and Ostrik (Definitions 2.4.1 and 8.1.7) give a braided equivalence as
an equivalence `F` with natural isomorphisms `J : F X ⊗ F Y ≅ F (X ⊗ Y)` that are compatible with
the associators (2.23) and with the braidings (8.5).  For a linear functor `F` these are the braided
equivalences of the library: the isomorphism of the unit objects exists and is unique. -/
theorem existsUnique_isBraidedEquivalence_iff (k : Type w) [Semiring k]
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]
    [Linear k C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
    [Preadditive D] [Linear k D] (F : C ⥤ D) (J : ∀ X Y : C, F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y)) :
    (∃! m : F.LaxMonoidal, (∀ X Y, m.μ X Y = (J X Y).hom) ∧
      LaxMonoidalFunctor.isBraidedEquivalence k C D ⟨F, m⟩) ↔
    F.IsEquivalence ∧ (∃ _ : F.Additive, F.Linear k) ∧
      (∀ {X X' Y Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y'),
        (F.map f ⊗ₘ F.map g) ≫ (J Y Y').hom = (J X X').hom ≫ F.map (f ⊗ₘ g)) ∧
      (∀ X Y Z : C, (J X Y).hom ▷ F.obj Z ≫ (J (X ⊗ Y) Z).hom ≫ F.map (α_ X Y Z).hom =
        (α_ _ _ _).hom ≫ F.obj X ◁ (J Y Z).hom ≫ (J X (Y ⊗ Z)).hom) ∧
      ∀ X Y : C, (β_ _ _).hom ≫ (J Y X).hom = (J X Y).hom ≫ F.map (β_ X Y).hom := by
  constructor
  · rintro ⟨m, ⟨hm, -, hL, hE, hβ⟩, -⟩
    refine ⟨hE, hL, fun f g ↦ ?_, fun X Y Z ↦ ?_, fun X Y ↦ ?_⟩
    · rw [← hm, ← hm]
      exact Functor.LaxMonoidal.μ_natural F f g
    · rw [← hm, ← hm, ← hm, ← hm]
      exact Functor.LaxMonoidal.associativity F X Y Z
    · rw [← hm, ← hm]
      exact (hβ X Y).symm
  · rintro ⟨hE, hL, natural, assoc, braided⟩
    obtain ⟨e⟩ := nonempty_unit_iso J
    obtain ⟨m, hm, h⟩ := existsUnique_monoidal J natural assoc e
    refine ⟨m.toLaxMonoidal, ⟨hm, ⟨?_, fun X Y ↦ ?_⟩, hL, hE, fun X Y ↦ ?_⟩, fun m' hm' ↦ ?_⟩
    · exact inferInstanceAs (IsIso (Functor.LaxMonoidal.ε F))
    · exact inferInstanceAs (IsIso (Functor.LaxMonoidal.μ F X Y))
    · change m.μ X Y ≫ _ = _ ≫ m.μ Y X
      rw [hm, hm]
      exact (braided X Y).symm
    · obtain ⟨hμ, ⟨_, _⟩, -⟩ := hm'
      have := h (@Functor.Monoidal.ofLaxMonoidal _ _ _ _ _ _ F m' ‹_› ‹_›) hμ
      rw [← this]
      rfl

end Checks.MonoidalFunctors
