import Canon.Lemmas.InfinityCat.FullyFaithfulLeftAdjointValues

/-!
# Fully faithful functors reflect isomorphic objects

## Main results

* `ComplementaryLemmas.nonempty_iso_of_isFullyFaithful`
* `ComplementaryLemmas.nonempty_iso_of_areNaturallyEquivalent`: naturally equivalent functors have
  isomorphic values.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat
open SSet.Truncated (HomotopyCategory)

namespace ComplementaryLemmas

variable {C D : SSet.{u}} [Quasicategory C] [Quasicategory D]

/-- Objects with isomorphic images under a fully faithful functor are isomorphic. -/
theorem nonempty_iso_of_isFullyFaithful {F : C ⟶ D} (hF : InfinityCat.IsFullyFaithful F) {x y : C _⦋0⦌}
    (h : Nonempty (HomotopyCategory.mk (V := (truncation 2).obj D) (F.app _ x) ≅
      HomotopyCategory.mk (F.app _ y))) :
    Nonempty (HomotopyCategory.mk (V := (truncation 2).obj C) x ≅ HomotopyCategory.mk y) := by
  let F₁ : (⟨C, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨D, inferInstance⟩ := ObjectProperty.homMk F
  have : (HoCat.functor F₁).Full := ⟨fun {X Y} f => by
    obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective X
    obtain ⟨y, rfl⟩ := HomotopyCategory.mk_surjective Y
    exact (MappingClass.bijective_map_of_isHomotopyEquivalence F (isFullyFaithful_iff.1 hF x y)).2
      f⟩
  have : (HoCat.functor F₁).Faithful := ⟨fun {X Y} => by
    obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective X
    obtain ⟨y, rfl⟩ := HomotopyCategory.mk_surjective Y
    exact (MappingClass.bijective_map_of_isHomotopyEquivalence F (isFullyFaithful_iff.1 hF x y)).1⟩
  exact h.map fun i => (HoCat.functor F₁).preimageIso i

/-- Naturally equivalent functors have isomorphic values. -/
theorem nonempty_iso_of_areNaturallyEquivalent {F G : C ⟶ D} (h : AreNaturallyEquivalent F G)
    (x : C _⦋0⦌) : Nonempty (HomotopyCategory.mk (V := (truncation 2).obj D) (F.app _ x) ≅
      HomotopyCategory.mk (G.app _ x)) := by
  obtain ⟨d, d₀, d₁, hd⟩ := h
  have := (TwoCells.isInvertibleTransformation_iff_isIso (C := ⟨C, inferInstance⟩)
    (D := ⟨D, inferInstance⟩) (f := ObjectProperty.homMk F) (g := ObjectProperty.homMk G) d d₀
    d₁).1 hd x
  exact ⟨@asIso _ _ _ _ _ this⟩

end ComplementaryLemmas
