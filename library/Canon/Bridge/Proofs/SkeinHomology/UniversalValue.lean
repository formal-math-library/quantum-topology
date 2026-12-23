/-
The free cocompletion as the vertex of a universal cocone.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Value.UniversalValues
import Canon.Lemmas.CategoryTheory.Linear.CauchyCompactProjective

/-!
# Free cocompletions as vertices of universal cocones

If one universal cocone at an object has the free cocompletion of a small linear category as its
vertex, up to a linear equivalence, then the vertex of every universal cocone there is linearly
equivalent to it, and its compact projective objects form the Cauchy completion.

## Main results

* `DiskFunctor.LinearStructure.IsUniversal.exists_leftModule_equivalences`: the two equivalences.
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor.LinearStructure

universe w vC uC

variable {k : Type w} [CommRing k] {C : Type uC} [Category.{vC} C]
  [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {hC : ContinuousComp C} {P : C → Prop}
  {F : DiskFunctor.{w, w + 1} hC P} {L : F.LinearStructure k}

/-- A linear equivalence of the free cocompletion of a small linear category with the vertex of
one universal cocone gives one with the vertex of every universal cocone at the same object, and
one of the Cauchy completion with its compact projective objects. -/
theorem IsUniversal.exists_leftModule_equivalences {M : C}
    {D D' : Canon.PresentableLinearCategory.{w, w, w + 1} k} {G : F.PathCocone M D.carrier}
    {G' : F.PathCocone M D'.carrier} (hG : L.IsUniversal G) (hG' : L.IsUniversal G')
    {Q : Type w} [SmallCategory Q] [Preadditive Q] [Linear k Q]
    (e : Linear.LeftModule k Q ≌ D'.carrier) [e.functor.Additive] [e.functor.Linear k] :
    (∃ (e' : Linear.LeftModule k Q ≌ D.carrier) (_ : e'.functor.Additive), e'.functor.Linear k) ∧
      ∃ (e' : cauchyCompletion k Q ≌
          (Linear.IsCompactProjective k (X := D.carrier)).FullSubcategory)
        (_ : e'.functor.Additive), e'.functor.Linear k := by
  obtain ⟨Φ, hΦ, -⟩ := hG'.exists_equivalence_iso hG
  have := Φ.additive
  have := Φ.linear
  let e' : Linear.LeftModule k Q ≌ D.carrier := (e.functor ⋙ Φ.functor).asEquivalence
  have : e'.functor.Additive := inferInstanceAs (e.functor ⋙ Φ.functor).Additive
  have : e'.functor.Linear k := inferInstanceAs ((e.functor ⋙ Φ.functor).Linear k)
  exact ⟨⟨e', inferInstance, inferInstance⟩,
    cauchyCompletion.exists_equivalence_compactProjective k e'⟩

end FactorizationHomology.Bridge.DiskFunctor.LinearStructure

end
