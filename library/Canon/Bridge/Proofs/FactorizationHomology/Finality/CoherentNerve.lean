import Canon.Bridge.Proofs.FactorizationHomology.Finality.HomEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.LandingFibre
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.UliftMap

/-!
# Simplicial functors which are weak equivalences on spaces of maps

The fibre of the slice over a vertex of a coherent nerve is the cube space of the space of maps,
naturally in simplicial functors.  So a functor of Kan enriched categories which is a weak
equivalence on spaces of maps gives a map of coherent nerves which is one as well.

## Main results

* `SSet.isWeakEquivalence_fibreMap_of_enrichedFunctor`
* `SSet.isHomEquivalence_of_enrichedFunctor`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CategoryTheory.SimplicialNerve.HornFilling (pt)

universe u

namespace SSet

open Canon.coherentNerve in
/-- Composition with a simplicial functor which is a weak equivalence of Kan complexes on one
space of maps is a weak equivalence on that space of maps of coherent nerves. -/
theorem isWeakEquivalence_fibreMap_of_enrichedFunctor {C D : Type u} [Category.{0} C]
    [SimplicialCategory C] [Category.{0} D] [SimplicialCategory D]
    (F : EnrichedFunctor SSet.{0} C D)
    (hC : ∀ a b : C, KanComplex (a ⟶[SSet.{0}] b)) (hD : ∀ a b : D, KanComplex (a ⟶[SSet.{0}] b))
    (f : SimplicialNerve C ⟶ SimplicialNerve D)
    (hf : ∀ n (S : (SimplicialNerve C).obj n), f.app n S = EnrichedFunctor.comp SSet.{0} S F)
    (w y : (SimplicialNerve C) _⦋0⦌)
    (hF : Canon.IsWeakEquivalence (F.map (point (C := C) w) (point (C := C) y))) :
    Canon.IsWeakEquivalence (fibreMap f (yonedaEquiv.symm w) y) := by
  obtain rfl : f = { app := fun n ↦ ↾fun S ↦ EnrichedFunctor.comp SSet.{0} S F
                     naturality := fun _ _ _ ↦ rfl } :=
    SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ (hf n)
  let g : SimplicialNerve C ⟶ SimplicialNerve D :=
    { app := fun n ↦ ↾fun S ↦ EnrichedFunctor.comp SSet.{0} S F
      naturality := fun _ _ _ ↦ rfl }
  have e : yonedaEquiv.symm w ≫ g = yonedaEquiv.symm (g.app _ w) := yonedaEquiv_symm_comp _ _
  let P := overVertex.forget (g.app _ y)
  let k : (vertexFibre P (yonedaEquiv.symm w ≫ g) : SSet.{u}) ⟶
      (vertexFibre P (yonedaEquiv.symm (g.app _ w)) : SSet.{u}) :=
    Subcomplex.homOfLE (le_of_eq (congrArg (vertexFibre P) e))
  have : IsIso k :=
    ⟨Subcomplex.homOfLE (le_of_eq (congrArg (vertexFibre P) e.symm)), rfl, rfl⟩
  let a := point (C := C) w
  let b := point (C := C) y
  let h : uliftFunctor.{u, 0}.obj (a ⟶[SSet.{0}] b) ⟶
      uliftFunctor.{u, 0}.obj (F.obj a ⟶[SSet.{0}] F.obj b) := uliftFunctor.map (F.map a b)
  have := kanComplex_uliftFunctor.{u} (a ⟶[SSet.{0}] b)
  have := kanComplex_uliftFunctor.{u} (F.obj a ⟶[SSet.{0}] F.obj b)
  have hh : Canon.IsWeakEquivalence (cubeSpaceMap h) :=
    Canon.coherentNerve.IsWeakEquivalence.cubeSpaceMap hF.uliftFunctor_map
  have hi : ∀ {A B : SSet.{u}} (i : A ≅ B), Canon.IsWeakEquivalence i.hom := fun i ↦ .of_isIso _
  -- the values on chains of the composite
  have key : ∀ {A A' B B' : C} (_ : A = A') (_ : B = B') {L : SimplexCategoryᵒᵖ}
      {s : (A ⟶[SSet.{0}] B).obj L} {s' : (A' ⟶[SSet.{0}] B').obj L}, s ≍ s' →
      (F.map A B).app L s ≍ (F.map A' B').app L s' := by
    intro A A' B B' hA hB L s s' hs
    subst hA hB
    obtain rfl := eq_of_heq hs
    rfl
  have w₁ : (fibreMap g (yonedaEquiv.symm w) y ≫ k) ≫
      (vertexFibreIso (C := D) (g.app _ y) (g.app _ w)).hom =
        (vertexFibreIso (C := C) y w).hom ≫ cubeSpaceMap h := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    refine SSet.hom_ext fun L ↦ ?_
    ext T
    refine ULift.ext _ _ (eq_of_heq ?_)
    refine (castHom_heq _ _ _).trans ?_
    exact key (fibre_obj ((mem_fibre_iff z.1).2 z.2) _)
      (point_eq z.1 (pt.{0} (Fin.last _)) rfl).symm (castHom_heq _ _ _).symm
  have hw : Canon.IsWeakEquivalence ((fibreMap g (yonedaEquiv.symm w) y ≫ k) ≫
      (vertexFibreIso (C := D) (g.app _ y) (g.app _ w)).hom) :=
    (congrArg Canon.IsWeakEquivalence w₁).mpr ((hi _).comp hh)
  exact (Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_isIso k)).1
    ((Canon.IsWeakEquivalence.comp_iff_left (hi _)).1 hw)

/-- Composition with a simplicial functor which is a weak equivalence of Kan complexes on spaces
of maps is a weak equivalence on the spaces of maps of coherent nerves. -/
theorem isHomEquivalence_of_enrichedFunctor {C D : Type u} [Category.{0} C] [SimplicialCategory C]
    [Category.{0} D] [SimplicialCategory D] (F : EnrichedFunctor SSet.{0} C D)
    (hC : ∀ a b : C, KanComplex (a ⟶[SSet.{0}] b)) (hD : ∀ a b : D, KanComplex (a ⟶[SSet.{0}] b))
    (hF : ∀ a b, Canon.IsWeakEquivalence (F.map a b))
    (f : SimplicialNerve C ⟶ SimplicialNerve D)
    (hf : ∀ n (S : (SimplicialNerve C).obj n), f.app n S = EnrichedFunctor.comp SSet.{0} S F) :
    IsHomEquivalence f := fun x y ↦ by
  obtain ⟨w, rfl⟩ : ∃ w, yonedaEquiv.symm w = x := ⟨_, yonedaEquiv.symm_apply_apply x⟩
  exact isWeakEquivalence_fibreMap_of_enrichedFunctor F hC hD f hf w y (hF _ _)

end SSet
