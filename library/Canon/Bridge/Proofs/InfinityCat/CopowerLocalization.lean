import Canon.Bridge.Proofs.InfinityCat.PathObjectLocalization
import Canon.Lemmas.InfinityCat.CoherentNerveOp
import Canon.Lemmas.InfinityCat.CoherentQuasicategory
import Canon.Lemmas.InfinityCat.LocalizationEquivalence
import Canon.Lemmas.InfinityCat.Monadicity.Comonadic
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.SSet.NerveOppositeCategory
import Canon.Bridge.Proofs.InfinityCat.LocalizationIso

/-!
# Simplicial categories with copowers as localisations

A map of quasicategories is a localisation as soon as its opposite is one.  Copowers in a
simplicial category are powers in the opposite category, whose coherent nerve is the opposite of
the coherent nerve.  So the coherent nerve of a simplicial category with Kan mapping objects and
copowers by simplices is the localisation of the underlying category at a class of maps that
contains the maps into the copowers and becomes invertible in the coherent nerve.

See more: Lurie, *Higher algebra*, 1.3.4.7; *Higher topos theory*, 1.2.1.

## Main results

* `InfinityCat.isLocalizationAt_of_opFunctor`
* `CoherentNerve.isLocalizationAt_ofNerve_of_copowers`
-/

universe v u

open CategoryTheory SSet Simplicial SimplicialCategory Opposite

noncomputable section

namespace InfinityCat

open CobordismGeneral.Localisation LocalizationExistence

variable {X L E : SSet.{u}}

/-- Natural equivalence is detected on opposites. -/
theorem natEquiv_of_opFunctor_map [Quasicategory X] [Quasicategory E] {f g : X ⟶ E}
    (h : NatEquiv (opFunctor.map f) (opFunctor.map g)) : NatEquiv f g := by
  have : Quasicategory X.op := JoyalHorn.quasicategory_op
  have : Quasicategory E.op := JoyalHorn.quasicategory_op
  have h₂ := natEquiv_comp_left (opFunctorCompOpFunctorIso.app X).inv
    (natEquiv_comp_right (natEquiv_opFunctor_map h) (opFunctorCompOpFunctorIso.app E).hom)
  rwa [map_map_doubleOp, map_map_doubleOp, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc] at h₂

/-- Invertible edges read in the opposite. -/
theorem isInvertibleEdge_opObjEquiv_symm_iff [Quasicategory X] (e : X _⦋1⦌) :
    X.op.IsInvertibleEdge (opObjEquiv.symm e) ↔ X.IsInvertibleEdge e := by
  have : Quasicategory X.op := JoyalHorn.quasicategory_op
  exact ((isInvertibleEdge_iff_edge (opEdge (Edge.mk' e))).symm.trans
    (isInvertibleEdge_opEdge_iff _)).trans (isInvertibleEdge_iff_edge (Edge.mk' e))

/-- A map of quasicategories is a localisation as soon as its opposite is one. -/
theorem isLocalizationAt_of_opFunctor [Quasicategory X] [Quasicategory L]
    {S : X _⦋1⦌ → Prop} {i : X ⟶ L}
    (hi : IsLocalizationAt (fun e : X.op _⦋1⦌ => S (opObjEquiv e)) (opFunctor.map i)) :
    IsLocalizationAt S i := by
  have : Quasicategory X.op := JoyalHorn.quasicategory_op
  have : Quasicategory L.op := JoyalHorn.quasicategory_op
  have : opFunctor.{u}.Full := SSet.opEquivalence.fullyFaithfulFunctor.full
  refine isLocalizationAt_of_extension
    (fun e he => (isInvertibleEdge_opObjEquiv_symm_iff _).1 (hi.1 (opObjEquiv.symm e) he))
    (fun E _ f hf => ?_) fun E _ f g h => ?_
  · have : Quasicategory E.op := JoyalHorn.quasicategory_op
    obtain ⟨g, hg⟩ := CobordismGeneral.Localisation.exists_extension hi
      ‹Quasicategory E.op› (opFunctor.map f)
      fun e he => (isInvertibleEdge_opObjEquiv_symm_iff _).2 (hf (opObjEquiv e) he)
    obtain ⟨g, rfl⟩ := opFunctor.map_surjective g
    exact ⟨g, natEquiv_of_opFunctor_map (by rwa [Functor.map_comp])⟩
  · have : Quasicategory E.op := JoyalHorn.quasicategory_op
    refine natEquiv_of_opFunctor_map (natEquiv_of_comp hi ‹Quasicategory E.op› ?_)
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact natEquiv_opFunctor_map h

end InfinityCat

namespace CoherentNerve

open InfinityCat CobordismGeneral.Localisation

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The comparisons from the nerve correspond under the passage to opposites. -/
theorem ofNerve_comp_opNerveIso_hom :
    ofNerve Cᵒᵖ ≫ (opNerveIso C).hom =
      (SSet.nerveOppositeIso C).hom ≫ opFunctor.map (ofNerve C) := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine congrArg opObjEquiv.symm ?_
  exact enrichedFunctor_ext_of_sigma fun ⟨i⟩ ⟨j⟩ k w => rfl

/-- The map from the nerve of a simplicial category with copowers, given as powers of the
opposite category, to the coherent nerve is the localisation at a class of maps that contains
the maps into the copowers and becomes invertible in the coherent nerve. -/
theorem isLocalizationAt_ofNerve_of_copowers [∀ X Y : C, KanComplex (sHom X Y)]
    (P : Powers Cᵒᵖ) (W : MorphismProperty C)
    (hW : ∀ (Y : Cᵒᵖ) (m : SimplexCategory) (t : Fin (m.len + 1)), W (P.proj Y m t).unop)
    (hinv : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f →
      IsInvertibleEdge (Edge.mk' ((ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ f)))) :
    IsLocalizationAt (InfinityCat.nerveEdges W) (ofNerve C) := by
  have : ∀ X Y : Cᵒᵖ, KanComplex (sHom X Y) := fun X Y =>
    inferInstanceAs (KanComplex (sHom Y.unop X.unop))
  have : Quasicategory (SimplicialNerve C).op := JoyalHorn.quasicategory_op
  -- the opposite category has powers
  have key : IsLocalizationAt (InfinityCat.nerveEdges W.op) (ofNerve Cᵒᵖ) := by
    refine isLocalizationAt_ofNerve_of_powers P W.op hW fun X Y f hf => ?_
    refine (isInvertibleEdge_iff_edge _).2 ?_
    rw [← (opNerveIso C).hom_inv_id_app_apply (op ⦋1⦌)
      ((Edge.mk' ((ofNerve Cᵒᵖ).app (op ⦋1⦌) (ComposableArrows.mk₁ f))).edge)]
    refine LocalizationExistence.isInvertibleEdge_app (opNerveIso C).inv ?_
    change (SimplicialNerve C).op.IsInvertibleEdge
      ((ofNerve Cᵒᵖ ≫ (opNerveIso C).hom).app _ (ComposableArrows.mk₁ f))
    rw [ofNerve_comp_opNerveIso_hom]
    refine (isInvertibleEdge_opObjEquiv_symm_iff _).2 ?_
    refine Eq.mp (congrArg (fun z => (SimplicialNerve C).IsInvertibleEdge ((ofNerve C).app _ z))
      ?_) ((isInvertibleEdge_iff_edge _).1 (hinv f.unop hf))
    exact ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  -- transported to the opposite simplicial set
  have key' := isLocalizationAt_comp_of_isEquivalence key
    (isEquivalence_of_isIso (opNerveIso C).hom)
  rw [ofNerve_comp_opNerveIso_hom] at key'
  have key'' := isLocalizationAt_iso_precomp (SSet.nerveOppositeIso C).symm key'
  rw [Iso.symm_hom, Iso.inv_hom_id_assoc] at key''
  refine isLocalizationAt_of_opFunctor (Eq.mp ?_ key'')
  refine congrArg (fun S => IsLocalizationAt S (opFunctor.map (ofNerve C))) (funext fun e => ?_)
  rfl

end CoherentNerve
