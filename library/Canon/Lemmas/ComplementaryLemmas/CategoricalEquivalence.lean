/-
Categorical equivalences of quasicategories.
-/
import Canon.CategoryTheory.InfinityTwo.Basic
import Canon.Lemmas.InfinityCat.FreeLinear.EquivalenceLifting
import Canon.Lemmas.InfinityCat.HoEquivalence

/-!
# Categorical equivalences of quasicategories

A map `f : X ⟶ Y` is a categorical equivalence in the sense of `SSet.IsCategoricalEquivalence` when
composition with it gives an equivalence from the homotopy category of `X ^ A` to that of `Y ^ A`
for every simplicial set `A`. Between quasicategories these are the maps with an inverse up to
natural equivalence.

## Main results

* `ComplementaryLemmas.isCategoricalEquivalence_iff_isEquivalence`
-/

universe u

open CategoryTheory SSet InfinityCat SimplicialCategory MonoidalCategory Simplicial

namespace ComplementaryLemmas

/-- A map of quasicategories is a categorical equivalence exactly when it has an inverse up to
natural equivalence. -/
theorem isCategoricalEquivalence_iff_isEquivalence {X Y : SSet.{u}} [Quasicategory X]
    [Quasicategory Y] {f : X ⟶ Y} : IsCategoricalEquivalence f ↔ IsEquivalence f := by
  refine ⟨fun h => ?_, fun h A => isEquivalence_hoFunctor_map (h.ihom_map A)⟩
  obtain ⟨c, ⟨i⟩⟩ := (h Y).essSurj.mem_essImage
    (Truncated.HomotopyCategory.mk (V := (truncation 2).obj (sHom Y Y)) (MapEdge.mapVertex (𝟙 Y)))
  obtain ⟨a, rfl⟩ := (hoFunctor.obj.equiv _).symm.surjective c
  obtain ⟨g, rfl⟩ : ∃ g : Y ⟶ X, MapEdge.mapVertex g = a := (homVertexEquiv Y X).surjective a
  have h₁ : AreNaturallyEquivalent (g ≫ f) (𝟙 Y) := areNaturallyEquivalent_of_iso i
  obtain ⟨j⟩ := areNaturallyEquivalent_iff_nonempty_iso.1 (h₁.comp_left f)
  have := h X
  let v (k : X ⟶ X) : hoFunctor.obj (sHom X X) :=
    Truncated.HomotopyCategory.mk (V := (truncation 2).obj (sHom X X)) (MapEdge.mapVertex k)
  exact ⟨inferInstance, inferInstance, g, (areNaturallyEquivalent_of_iso
    ((hoEHomMap X f).preimageIso (X := v (f ≫ g)) (Y := v (𝟙 X)) j)).symm, h₁⟩

end ComplementaryLemmas
