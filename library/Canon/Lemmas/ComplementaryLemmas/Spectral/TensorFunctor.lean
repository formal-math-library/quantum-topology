import Canon.Lemmas.ComplementaryLemmas.Spectral.TensorOfRetraction
import Canon.Lemmas.InfinityCat.KanExtension.ColimitCriterion
import Canon.Lemmas.InfinityCat.NerveEquivalent

/-!
# The functor of a tensor product of tuples

For a category over finite pointed sets, a tensor product of tuples is a functor: a retraction onto
the objects over `⟨1⟩` that makes the Cartesian maps over the fold maps invertible.

## Main results

* `ComplementaryLemmas.TensorOfTuples.exists_functor`
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial SSet Opposite

namespace ComplementaryLemmas

variable {𝒳 : Type u} [Category.{u} 𝒳] {P : 𝒳 ⥤ (AsSmall.{u} FinBasedSet.Skel)ᵒᵖ}

/-- A tensor product of tuples for a category over finite pointed sets is a functor, a retraction
onto the objects over `⟨1⟩` that makes the Cartesian maps over the fold maps invertible. -/
theorem TensorOfTuples.exists_functor (T : TensorOfTuples (nerveOver P)) :
    ∃ F : 𝒳 ⥤ Functor.Fiber P opOne.{u}, nerveMap F ≫ (fiberNerveIso P).hom = T.toMap ∧
      Functor.Fiber.fiberInclusion ⋙ F = 𝟭 _ ∧
      ∀ {x y : 𝒳} (n : ℕ) (f : x ⟶ y), (nerveOver P).app _ (nerve.edgeMk f).edge =
        foldOpEdge.{u} n → IsCartesianEdge (nerveOver P) (nerve.edgeMk f).edge →
          IsIso (F.map f) := by
  let F := InfinityCat.functorOfNerveMap (T.toMap ≫ (fiberNerveIso P).inv)
  have hF : nerveMap F = T.toMap ≫ (fiberNerveIso P).inv :=
    InfinityCat.nerveMap_functorOfNerveMap _
  refine ⟨F, ?_, ?_, fun {x y} n f h h' => ?_⟩
  · rw [hF, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · have h : nerveMap (Functor.Fiber.fiberInclusion : Functor.Fiber P opOne ⥤ 𝒳) ≫ nerveMap F =
        𝟙 _ := by
      rw [hF, ← fiberNerveIso_hom_fst, Category.assoc, ← Category.assoc (pullback.fst _ _),
        T.restrict, Category.id_comp, Iso.hom_inv_id]
    exact InfinityCat.NerveCone.nerveMap_injective h
  · refine InfinityCat.isIso_of_isInvertibleEdge_edgeMk _ ?_
    refine InfinityCat.isInvertibleEdge_of_edge_eq ?_
      ((T.isInvertible n _ h h').map (fiberNerveIso P).inv)
    refine Eq.trans ?_ (nerveMap_app_mk₁ F f)
    rw [hF]
    rfl

end ComplementaryLemmas

end
