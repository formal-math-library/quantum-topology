import Canon.Lemmas.ComplementaryLemmas.FiniteFlat.Points
import Canon.Lemmas.ComplementaryLemmas.Spectral.ClassicalStacks

/-!
# Points in a geometry with discrete algebras

In the geometry that a category of spaces with a category of algebras gives, the points of a space
over an algebra, up to homotopy, are the maps from the spectrum of the algebra.

## Main results

* `ComplementaryLemmas.FiniteFlat.exists_elementPoint`: elements of sets as points of discrete spaces.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory
open InfinityCat Opposite SSet ComplementaryLemmas.Spectral
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace ComplementaryLemmas.FiniteFlat

/-- The elements of sets are points of the discrete spaces of these sets, compatibly with maps. -/
theorem exists_elementPoint :
    ∃ (g : Edge SSet.kanComplexNerve.point.{u} (discreteMap.app _ (nerveEquiv.symm PUnit.{u + 1})))
      (e : ∀ V : Type u, V → Edge SSet.kanComplexNerve.point.{u}
        (discreteMap.app _ (nerveEquiv.symm V))),
      IsInvertibleEdge g ∧
        (∀ V t, Nonempty (Edge.CompStruct g ((nerve.edgeMk (↾fun _ : PUnit.{u + 1} ↦ t)).map
          discreteMap) (e V t))) ∧
        ∀ (V V' : Type u) (h : V ⟶ V') (t : V), Nonempty (Edge.CompStruct (e V t)
          ((nerve.edgeMk h).map discreteMap) (e V' (h t))) := by
  have := quasicategory_infinityCategoryOfSpaces.{u}
  obtain ⟨g, hg⟩ := RepresentableTwoPoints.exists_isInvertibleEdge_point.{u}
  choose e he using fun (V : Type u) (t : V) => TwoCells.exists_homMk_eq
    (E := infinityCategoryOfSpaces.{u}) (HomotopyCategory.homMk g.toTruncated ≫
      HomotopyCategory.homMk
        ((nerve.edgeMk (↾fun _ : PUnit.{u + 1} ↦ t)).map discreteMap).toTruncated)
  refine ⟨g, e, hg, fun V t => (TwoCells.nonempty_compStruct_iff _ _ _).2 (he V t).symm,
    fun V V' h t => (TwoCells.nonempty_compStruct_iff _ _ _).2 ?_⟩
  rw [he, he, Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  exact HomotopyCategory.homMk_comp_homMk (((nerve.nonempty_compStruct_iff _ _ _).2 rfl).some.map
    discreteMap).toTruncated

variable {C J : Type (u + 1)} [Category.{u} C] [Category.{u} J] (spec : Jᵒᵖ ⥤ C)
  [spec.Full] [spec.Faithful] (P : Fin 5 → ObjectProperty C) [∀ i, (P i).IsClosedUnderIsomorphisms]

theorem pairValues_mk₁ (F : C ⥤ J ⥤ Type u) {b b' : J} {c c' : C} (u : b ⟶ b') (v : c ⟶ c') :
    (pairValues F).app (op ⦋1⦌) (ComposableArrows.mk₁ u, ComposableArrows.mk₁ v) =
      ComposableArrows.mk₁ ((F.map v).app b ≫ (F.obj c').map u) := by
  refine ComposableArrows.ext₁ (F := (ComposableArrows.mk₁ v).prod' (ComposableArrows.mk₁ u) ⋙
    Functor.uncurry.obj F) rfl rfl ?_
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

end ComplementaryLemmas.FiniteFlat

end
