/-
Tests of postcomposition of mapping spaces.
-/
import Canon.Export.Higher.MappingSpacePostcomp
import Canon.AlgebraicTopology.SimplicialSet.Smooth.Sanity

/-!
# Tests for `Export.mappingSpacePostcomp`

It is a functor in the map; on a
vertex it composes the natural transformation with the map, in every component it composes with
that component of the map, and it commutes with precomposition.  It tells different maps apart,
and it is not injective along a map that identifies two maps into its source.
-/


namespace Export.MappingSpacePostcompTest

universe u

open CategoryTheory MonoidalCategory Opposite Simplicial
open CategoryTheory.SimplicialPresheaf CategoryTheory.SimplicialPresheaf.MappingSanity

noncomputable section

variable {J : Type u} [SmallCategory J] {W W' Y Y' Y'' : J ⥤ SSet.{u}}

/-- Written out, it is the enriched composition with the vertex of the map. -/
theorem eq_enrichedComp (g : Y ⟶ Y') :
    mappingSpacePostcomp W g =
      (ρ_ (mappingSpace W Y)).inv ≫
        mappingSpace W Y ◁ Enriched.FunctorCategory.homEquiv SSet.{u} g ≫
          Enriched.FunctorCategory.enrichedComp SSet.{u} W Y Y' :=
  rfl

/-- Postcomposition with the identity is the identity. -/
theorem postcomp_id (W Y : J ⥤ SSet.{u}) :
    mappingSpacePostcomp W (𝟙 Y) = 𝟙 (mappingSpace W Y) := by
  let _ := Enriched.FunctorCategory.enrichedOrdinaryCategory SSet.{u} SSet.{u} J
  exact eHomWhiskerLeft_id SSet.{u} W Y

/-- Postcomposition is covariant. -/
theorem postcomp_comp (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    mappingSpacePostcomp W (g ≫ g') = mappingSpacePostcomp W g ≫ mappingSpacePostcomp W g' := by
  let _ := Enriched.FunctorCategory.enrichedOrdinaryCategory SSet.{u} SSet.{u} J
  exact eHomWhiskerLeft_comp SSet.{u} W g g'

/-- Postcomposition commutes with precomposition. -/
theorem precomp_postcomp (i : W ⟶ W') (g : Y ⟶ Y') :
    mappingSpacePrecomp i Y ≫ mappingSpacePostcomp W g =
      mappingSpacePostcomp W' g ≫ mappingSpacePrecomp i Y' := by
  let _ := Enriched.FunctorCategory.enrichedOrdinaryCategory SSet.{u} SSet.{u} J
  exact (eHom_whisker_exchange SSet.{u} i g).symm

/-- On vertices it sends `f : W ⟶ Y` to `f ≫ g`. -/
theorem postcomp_vertex (f : W ⟶ Y) (g : Y ⟶ Y') :
    (mappingSpacePostcomp W g).app _ (mappingSpaceVertexEquiv W Y f) =
      mappingSpaceVertexEquiv W Y' (f ≫ g) := by
  have h : Enriched.FunctorCategory.homEquiv SSet.{u} f ≫ mappingSpacePostcomp W g =
      Enriched.FunctorCategory.homEquiv SSet.{u} (f ≫ g) := by
    rw [Enriched.FunctorCategory.homEquiv_comp, eq_enrichedComp, tensorHom_def,
      rightUnitor_inv_naturality_assoc, ← unitors_inv_equal]
    simp only [Category.assoc]
  change (mappingSpacePostcomp W g).app _ (SSet.unitHomEquiv _
    (Enriched.FunctorCategory.homEquiv SSet.{u} f)) =
      SSet.unitHomEquiv _ (Enriched.FunctorCategory.homEquiv SSet.{u} (f ≫ g))
  rw [← h]
  rfl

/-- In the component of `j` it composes with `g j`. -/
theorem postcomp_π (g : Y ⟶ Y') (j : J) :
    mappingSpacePostcomp W g ≫ Enriched.FunctorCategory.enrichedHomπ SSet.{u} W Y' j =
      Enriched.FunctorCategory.enrichedHomπ SSet.{u} W Y j ≫
        eHomWhiskerLeft SSet.{u} (W.obj j) (g.app j) := by
  rw [eq_enrichedComp]
  erw [Category.assoc, Category.assoc, Enriched.FunctorCategory.enrichedComp_π]
  erw [tensorHom_def', Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Enriched.FunctorCategory.homEquiv_apply_π, whisker_exchange_assoc,
    ← rightUnitor_inv_naturality_assoc]

/-- Different maps give different postcompositions out of the mapping space of their source to
itself: the map is faithful on vertices. -/
theorem postcomp_injective (g g' : Y ⟶ Y')
    (h : mappingSpacePostcomp Y g = mappingSpacePostcomp Y g') : g = g' := by
  have e := congrArg (fun φ => φ.app (op ⦋0⦌) (mappingSpaceVertexEquiv Y Y (𝟙 Y))) h
  simp only [postcomp_vertex, Category.id_comp] at e
  exact (mappingSpaceVertexEquiv Y Y').injective e

/-- Non-example: along a map that identifies two maps into its source it is not injective. -/
theorem postcomp_not_injective (g : Y ⟶ Y') (f f' : W ⟶ Y) (hne : f ≠ f')
    (h : f ≫ g = f' ≫ g) :
    ¬ Function.Injective ((mappingSpacePostcomp W g).app (op ⦋0⦌)) := fun hi =>
  hne ((mappingSpaceVertexEquiv W Y).injective (hi (by rw [postcomp_vertex, postcomp_vertex, h])))

/-- An isomorphism of targets gives an isomorphism of mapping spaces. -/
theorem postcomp_isIso (g : Y ⟶ Y') [IsIso g] : IsIso (mappingSpacePostcomp W g) :=
  ⟨mappingSpacePostcomp W (inv g), by rw [← postcomp_comp, IsIso.hom_inv_id, postcomp_id],
    by rw [← postcomp_comp, IsIso.inv_hom_id, postcomp_id]⟩

/-- On the constant two-point diagram the exchange of the points acts differently from the
identity. -/
theorem exists_endomorphism_postcomp_ne_id :
    ∃ (Y : Discrete PUnit.{1} ⥤ SSet.{0}) (g : Y ⟶ Y),
      mappingSpacePostcomp Y g ≠ 𝟙 (mappingSpace Y Y) := by
  refine ⟨(Functor.const _).obj ((Functor.const _).obj Bool),
    (Functor.const _).map ((Functor.const _).map (TypeCat.ofHom not)), fun h => ?_⟩
  rw [← postcomp_id] at h
  have e := congrArg (fun φ => (φ.app ⟨PUnit.unit⟩).app (op ⦋0⦌) true) (postcomp_injective _ _ h)
  exact Bool.false_ne_true e

/-- The map of the two-point diagram to the point is not injective on mapping spaces. -/
theorem exists_postcomp_not_injective :
    ∃ (Y Y' : Discrete PUnit.{1} ⥤ SSet.{0}) (g : Y ⟶ Y'),
      ¬ Function.Injective ((mappingSpacePostcomp Y g).app (op ⦋0⦌)) := by
  refine ⟨(Functor.const _).obj ((Functor.const _).obj Bool),
    (Functor.const _).obj ((Functor.const _).obj PUnit),
    (Functor.const _).map ((Functor.const _).map (TypeCat.ofHom fun _ => PUnit.unit)),
    postcomp_not_injective _ (𝟙 _) ((Functor.const _).map ((Functor.const _).map (TypeCat.ofHom not)))
      (fun h => ?_) rfl⟩
  exact Bool.false_ne_true (congrArg (fun φ => (φ.app ⟨PUnit.unit⟩).app (op ⦋0⦌) true) h).symm

end

end Export.MappingSpacePostcompTest
