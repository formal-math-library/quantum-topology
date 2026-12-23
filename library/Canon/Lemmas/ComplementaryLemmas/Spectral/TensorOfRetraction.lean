import Canon.AlgebraicGeometry.Spectral.AffineLine.TensorPowers
import Canon.Lemmas.ComplementaryLemmas.Spectral.FiberNerve
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.NerveQCat

/-!
# Tensor products of tuples for a symmetric monoidal category

For a category over finite pointed sets, a retraction onto the objects over `⟨1⟩` that makes the
Cartesian maps over the fold maps invertible is the functor `(A₁, …, Aₙ) ↦ A₁ ⊗ ⋯ ⊗ Aₙ`.

## Main definitions

* `ComplementaryLemmas.TensorOfTuples.ofFunctor`
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial SSet Opposite

namespace ComplementaryLemmas

variable {𝒳 : Type u} [Category.{u} 𝒳] (P : 𝒳 ⥤ (AsSmall.{u} FinBasedSet.Skel)ᵒᵖ)

/-- The object `⟨1⟩` of the opposite of the category of finite pointed sets. -/
abbrev opOne : (AsSmall.{u} FinBasedSet.Skel)ᵒᵖ :=
  op (AsSmall.up.obj (show FinBasedSet.Skel from (1 : ℕ)))

/-- The map of nerves of a functor to the opposite of the category of finite pointed sets. -/
abbrev nerveOver : nerve 𝒳 ⟶ nerve (AsSmall.{u} FinBasedSet.Skel)ᵒᵖ :=
  nerveMap P

/-- The nerve of the category of objects over `⟨1⟩` is the fibre over `⟨1⟩`. -/
def fiberNerveIso : nerve (Functor.Fiber P opOne.{u}) ≅ fiber (nerveOver P) (finPointedOpVertex 1) :=
  (isPullback_fiberNerve P opOne).isoPullback

theorem fiberNerveIso_hom_fst :
    (fiberNerveIso P).hom ≫ pullback.fst _ _ = nerveMap Functor.Fiber.fiberInclusion :=
  IsPullback.isoPullback_hom_fst _

/-- A retraction onto the objects over `⟨1⟩`, as a tensor product of tuples. -/
def TensorOfTuples.ofFunctor (T : 𝒳 ⥤ Functor.Fiber P opOne.{u})
    (hT : Functor.Fiber.fiberInclusion ⋙ T = 𝟭 _)
    (h : ∀ {x y : 𝒳} (n : ℕ) (f : x ⟶ y), (nerveOver P).app _ (nerve.edgeMk f).edge =
      foldOpEdge.{u} n → IsCartesianEdge (nerveOver P) (nerve.edgeMk f).edge → IsIso (T.map f)) :
    TensorOfTuples (nerveOver P) where
  toMap := nerveMap T ≫ (fiberNerveIso P).hom
  restrict := by
    rw [← cancel_epi (fiberNerveIso P).hom, ← Category.assoc, fiberNerveIso_hom_fst]
    have e : nerveMap (Functor.Fiber.fiberInclusion : Functor.Fiber P opOne ⥤ 𝒳) ≫ nerveMap T =
        𝟙 _ := congrArg nerveMap hT
    rw [reassoc_of% e, Category.comp_id]
  isInvertible {x y} n e h1 h2 := by
    obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
    obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
    obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
    have := h n f h1 h2
    refine InfinityCat.isInvertibleEdge_of_edge_eq ?_
      ((InfinityCat.isInvertibleEdge_edgeMk_of_isIso (T.map f)).map (fiberNerveIso P).hom)
    exact (congrArg ((fiberNerveIso P).hom.app _) (nerveMap_app_mk₁ T f)).symm

end ComplementaryLemmas

end
