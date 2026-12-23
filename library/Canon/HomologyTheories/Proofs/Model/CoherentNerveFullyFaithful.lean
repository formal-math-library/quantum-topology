/-
Coherent nerves along fully faithful simplicial functors.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Finality.UnderlyingNerve
import Canon.Lemmas.InfinityCat.CoherentNerveMap
import Canon.Lemmas.InfinityCat.OfOrderFunctorComp

/-!
# Coherent nerves along fully faithful simplicial functors

Let `F` be a simplicial functor that is an isomorphism on every mapping object.

* `HomologyTheories.isIso_mapOfEnriched`: if `F` is bijective on objects, its map of coherent
  nerves is an isomorphism.
* `HomologyTheories.toNerveApp_comp_enriched`, `HomologyTheories.ofNerve_comp_mapOfEnriched`:
  compatibility with the comparisons with nerves.
-/

universe v u u'

open CategoryTheory Simplicial MonoidalCategory SimplicialCategory Opposite CoherentNerve

namespace HomologyTheories

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  {D : Type u} [Category.{v} D] [SimplicialCategory D]
  (F : EnrichedFunctor SSet.{v} C D)

/-- The map of coherent nerves of a simplicial functor that is bijective on objects and an
isomorphism on the mapping objects is an isomorphism. -/
theorem isIso_mapOfEnriched (hobj : Function.Bijective F.obj) [∀ X Y, IsIso (F.map X Y)] :
    IsIso (mapOfEnriched F) := by
  have hmap : ∀ X Y L, Function.Bijective ((F.map X Y).app L) := fun _ _ _ =>
    (isIso_iff_bijective _).1 inferInstance
  have : ∀ d, IsIso ((mapOfEnriched F).app d) := fun d => by
    refine (isIso_iff_bijective _).2 ⟨CoherentNerve.mapOfEnriched_app_injective F hobj.1
      (fun X Y L => (hmap X Y L).1) d, fun τ => ?_⟩
    choose M hM using fun a : Fin (d.unop.len + 1) => hobj.2 (τ.obj ⟨⟨a⟩⟩)
    exact CoherentNerve.exists_mapOfEnriched_eq F (fun X Y L => (hmap X Y L).1) τ M hM
      fun a b L p => (hmap (M a) (M b) L).2 _
  exact NatIso.isIso_of_isIso_app _

/-- The map of coherent nerves of `F` restricts on chains of composable maps to the functor
underlying `F`. -/
theorem ofNerve_comp_mapOfEnriched :
    ofNerve C ≫ mapOfEnriched F = nerveMap (underlying F) ≫ ofNerve D := by
  ext d x
  exact ofOrderFunctor_comp_enriched F _

/-- The chain of images of a simplex composed with `F` under a functor `G'` is the chain of
images of the simplex under `G`, when `G` is the composite of the functor underlying `F` with
`G'`. -/
theorem toNerveApp_comp_enriched {B : Type u'} [Category B] {G : C ⥤ B} {G' : D ⥤ B}
    (hG : IsConstantOnEdges G) (hG' : IsConstantOnEdges G') (h : underlying F ⋙ G' = G) (m : ℕ)
    (S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (m + 1)))) C) :
    toNerveApp hG' m (S.comp SSet F) = toNerveApp hG m S := by
  subst h
  unfold toNerveApp
  congr 1
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j f => heq_of_eq ?_
  exact congrArg G'.map (underlying_comp_map S F _)

end HomologyTheories
