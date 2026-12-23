import Canon.InfinityCat.ClassifyingFibration
import Canon.Lemmas.InfinityCat.CatElements.TransportLifts
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityTwo.HoVertex
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Basic

/-!
# A diagram determines the total space of the fibrations that it classifies

A diagram of infinity-categories records how transports compose, and not only the values and the
transport along each edge.  Over the nerve of `ℤ/2` the projections from the nerves of `ℤ/4` and of
`ℤ/2 × ℤ/2` both have the nerve of `ℤ/2` as fibre, and transport along every edge is the identity
of the fibre up to equivalence.  No diagram classifies both.
-/

namespace AdditionalLemmas

universe u

open CategoryTheory SSet Simplicial InfinityCat

/-- If one diagram classifies maps out of the nerves of two categories, the two categories are
equivalent. -/
theorem nonempty_equivalence_of_isClassifyingEquivalence {C C' : Type u} [SmallCategory C]
    [SmallCategory C'] {K : SSet.{u}} [Quasicategory K]
    {p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}} {q : nerve C ⟶ K} {q' : nerve C' ⟶ K}
    {e : catElements p ⟶ nerve C} {e' : catElements p ⟶ nerve C'}
    (h : IsClassifyingEquivalence p q e) (h' : IsClassifyingEquivalence p q' e') :
    Nonempty (C ≌ C') := by
  have := (isCoCartesianFibration_catElementsProj p).1
  have : Quasicategory (catElements p) := quasicategory_of_innerFibration (catElements.proj p)
  have := isEquivalence_hoFunctor_map h.2.isEquivalence
  have := isEquivalence_hoFunctor_map h'.2.isEquivalence
  exact ⟨(hoNerveTo C).asEquivalence.symm.trans <|
    (hoFunctor.map e).toFunctor.asEquivalence.symm.trans <|
      (hoFunctor.map e').toFunctor.asEquivalence.trans (hoNerveTo C').asEquivalence⟩

/-- No diagram on the nerve of `ℤ/2` classifies both the projection from the nerve of `ℤ/4` and the
projection from the nerve of `ℤ/2 × ℤ/2`. -/
theorem not_isClassifyingEquivalence_cyclic_and_klein :
    ¬ ∃ p : SSet.uliftFunctor.{1, 0}.obj (nerve (SingleObj (Multiplicative (ZMod 2)))) ⟶
        CatInfty.{0},
      (∃ e, IsClassifyingEquivalence p (nerveMap (SingleObj.mapHom _ _
        (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)).toAddMonoidHom.toMultiplicative)) e) ∧
      ∃ e, IsClassifyingEquivalence p (nerveMap (SingleObj.mapHom _ _
        (AddMonoidHom.fst (ZMod 2) (ZMod 2)).toMultiplicative)) e := by
  rintro ⟨p, ⟨_, h⟩, ⟨_, h'⟩⟩
  obtain ⟨e⟩ := nonempty_equivalence_of_isClassifyingEquivalence h h'
  let g : SingleObj.star (Multiplicative (ZMod 4)) ⟶ SingleObj.star _ :=
    Multiplicative.ofAdd (1 : ZMod 4)
  have h₂ : ∀ x : Multiplicative (ZMod 2 × ZMod 2), x * x = 1 := by decide
  have hg : e.functor.map (g ≫ g) = e.functor.map (𝟙 _) := by
    rw [e.functor.map_comp, e.functor.map_id]
    exact h₂ _
  have h₄ : Multiplicative.ofAdd (1 : ZMod 4) * Multiplicative.ofAdd (1 : ZMod 4) = 1 :=
    e.functor.map_injective hg
  exact absurd h₄ (by decide)

end AdditionalLemmas
