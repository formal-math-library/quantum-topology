import Canon.AlgebraicTopology.SimplicialCategory.DwyerKan.Fibration
import Canon.Lemmas.InfinityCat.SingularKan
import Canon.Topology.Stratified.VariFramed
import Mathlib.CategoryTheory.Localization.Predicate

/-!
# Fibrations of simplicial categories

The identity is a fibration and a localization, and every functor of topological categories whose
target is a partially ordered set is a fibration. These functors occur in the examples of exit paths
of stratified spaces.
-/

namespace ComplementaryLemmas.ExitTangent

open CategoryTheory MonoidalCategory SimplicialCategory HomotopicalAlgebra
open SSet.modelCategoryQuillen

/-- The identity of a simplicial category is a fibration. -/
theorem isDwyerKanFibration_id (C : Type) [EnrichedCategory SSet.{0} C] :
    (EnrichedFunctor.id SSet.{0} C).IsDwyerKanFibration := by
  refine ⟨fun a b e => ⟨b, e, rfl, ?_⟩, fun X Y => ?_⟩
  · obtain ⟨x, hx⟩ := SSet.π₀.mk_surjective
      (X := ((show C from a) ⟶[SSet.{0}] (show C from b))) e.hom
    rw [← hx]
    exact (Category.comp_id _).trans rfl
  · change Fibration (𝟙 _)
    infer_instance

/-- The identity of a simplicial category is a localization at any class of isomorphisms. -/
theorem isLocalization_id (C : Type) [EnrichedCategory SSet.{0} C]
    {W : MorphismProperty (HomotopyCategory C)} (hW : W ≤ MorphismProperty.isomorphisms _) :
    (EnrichedFunctor.id SSet.{0} C).homotopyCategoryMap.IsLocalization W := by
  have := Functor.IsLocalization.for_id W hW
  refine Functor.IsLocalization.of_iso W (NatIso.ofComponents (fun _ => Iso.refl _) fun f => ?_ :
    𝟭 (HomotopyCategory C) ≅ (EnrichedFunctor.id SSet.{0} C).homotopyCategoryMap)
  induction f using SSet.π₀.rec
  exact (Category.comp_id _).trans ((Category.id_comp _).trans rfl).symm

/-- Two maps into the singular complex of a space with at most one point are equal. -/
theorem hom_toSSet_ext {A : SSet.{0}} {X : TopCat.{0}} (hX : Subsingleton X)
    (f g : A ⟶ TopCat.toSSet.obj X) : f = g := by
  ext n a
  exact (TopCat.toSSetObjEquiv X n).injective (by ext t; exact Subsingleton.elim _ _)

/-- A map of singular complexes is a Kan fibration if the target has at most one point. -/
theorem fibration_toSSet_map {X Y : TopCat.{0}} (f : X ⟶ Y) (hY : Subsingleton Y) :
    Fibration (TopCat.toSSet.map f) := by
  have := TopCat.kanComplex_toSSet_obj X
  rw [fibration_iff]
  intro A B i hi
  simp only [J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨j⟩⟩ := hi
  refine ⟨fun {t b} sq => ?_⟩
  obtain ⟨l, hl⟩ := SSet.KanComplex.hornFilling t
  exact ⟨⟨{ l := l, fac_left := hl.symm, fac_right := hom_toSSet_ext hY _ _ }⟩⟩

/-- A functor of topological categories is a fibration if the mapping spaces of the target have at
most one point and objects with maps in both directions are equal. -/
theorem isDwyerKanFibration_transport {C D : Type} [EnrichedCategory TopCat.{0} C]
    [EnrichedCategory TopCat.{0} D] (F : EnrichedFunctor TopCat.{0} C D)
    (hD : ∀ X Y : D, Subsingleton (X ⟶[TopCat.{0}] Y))
    (h : ∀ X Y : D, Nonempty (X ⟶[TopCat.{0}] Y) → Nonempty (Y ⟶[TopCat.{0}] X) → X = Y) :
    (EnrichedFunctor.transport TopCat.toSSet F).IsDwyerKanFibration := by
  have hπ (X Y : TransportEnrichment TopCat.toSSet.{0} D)
      (f g : (show HomotopyCategory (TransportEnrichment TopCat.toSSet.{0} D) from X) ⟶
        (show HomotopyCategory (TransportEnrichment TopCat.toSSet.{0} D) from Y)) : f = g := by
    induction f using SSet.π₀.rec with
    | mk u =>
    induction g using SSet.π₀.rec with
    | mk w =>
    refine congrArg SSet.π₀.mk ((TopCat.toSSetObjEquiv _ _).injective ?_)
    exact ContinuousMap.ext fun _ => (hD X Y).elim _ _
  refine ⟨fun a b e => ?_, fun X Y => fibration_toSSet_map _ (hD _ _)⟩
  obtain ⟨x, -⟩ := SSet.π₀.mk_surjective
    (X := TopCat.toSSet.obj (EnrichedCategory.Hom (V := TopCat.{0}) (C := D) (F.obj a) b)) e.hom
  obtain ⟨y, -⟩ := SSet.π₀.mk_surjective
    (X := TopCat.toSSet.obj (EnrichedCategory.Hom (V := TopCat.{0}) (C := D) b (F.obj a))) e.inv
  have hab : F.obj a = b :=
    h _ _ ⟨TopCat.toSSetObjEquiv _ _ x default⟩ ⟨TopCat.toSSetObjEquiv _ _ y default⟩
  exact ⟨a, Iso.refl a, hab, hπ _ _ _ _⟩

end ComplementaryLemmas.ExitTangent
