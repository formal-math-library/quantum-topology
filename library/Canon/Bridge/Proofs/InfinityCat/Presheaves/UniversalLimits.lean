import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.Bridge.Proofs.InfinityCat.Presheaves.PrecomposedEdgeUniversal
import Canon.Lemmas.InfinityCat.AdjointCriteria
import Canon.Lemmas.InfinityCat.RightAdjointLimits
import Canon.Lemmas.SSet.UliftWeakEquivalence

/-!
# Simplicial functors with universal morphisms preserve limits

Let `F` be a simplicial functor between simplicial categories whose mapping objects are Kan
complexes.  If every object `W` of the target has a morphism `ξ : W ⟶ F Z` such that `φ ↦ ξ ≫ F φ`
is a weak equivalence on all mapping objects out of `Z`, then the coherent nerve of `F` has a left
adjoint, so it preserves small limits.

See more: Lurie, *Higher topos theory*, Propositions 5.2.2.12 and 5.2.3.5.

## Main results

* `InfinityCat.preservesSmallLimits_mapOfEnriched_of_universal`
-/

universe w v u

open CategoryTheory Simplicial SimplicialCategory SSet CoherentNerve Opposite

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The edge of a morphism goes from its source to its target. -/
theorem exists_edge_precomposedEdge {W m : C} (ξ : W ⟶ m) :
    ∃ η : SSet.Edge (CoherentNerve.vertexOf W) (CoherentNerve.vertexOf m),
      η.edge = precomposedEdge ξ := by
  have hid : ∀ v : (SimplicialNerve C) _⦋0⦌,
      (SimplicialNerve C).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op v = v := fun v => by
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
      CategoryTheory.Functor.map_id_apply]
  refine ⟨SSet.Edge.mk (precomposedEdge ξ) ?_ ?_, rfl⟩
  · rw [precomposedEdge, ← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp]
    refine (BottomAction.nerveMap_app_of_zero _ _ _ fun a => ?_).trans (hid _)
    obtain ⟨a⟩ := a
    fin_cases a
    rfl
  · rw [precomposedEdge, ← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp]
    refine (BottomAction.nerveMap_app_of_one _ _ _ fun a => ?_).trans (hid _)
    obtain ⟨a⟩ := a
    fin_cases a
    rfl

end CoherentNerve

namespace InfinityCat

variable {C D : Type u} [Category.{v} C] [SimplicialCategory C] [Category.{v} D]
  [SimplicialCategory D] [∀ P Q : C, KanComplex (sHom P Q)] [∀ P Q : D, KanComplex (sHom P Q)]

/-- **A simplicial functor with universal morphisms out of all objects preserves small limits.** -/
theorem preservesSmallLimits_mapOfEnriched_of_universal (F : EnrichedFunctor SSet.{v} C D)
    (h : ∀ W : D, ∃ (Z : C) (ξ : W ⟶ F.obj Z), ∀ S : C,
      HigherCat.IsWeakEquivalence (F.map Z S ≫ sPrecomp ξ (F.obj S))) :
    PreservesSmallLimits.{w} (mapOfEnriched F) := by
  have hC : Quasicategory (SimplicialNerve C) := quasicategory_simplicialNerve
  have hD : Quasicategory (SimplicialNerve D) := quasicategory_simplicialNerve
  let A : SSet.QCat.{max u v} := ⟨SimplicialNerve C, hC⟩
  let B : SSet.QCat.{max u v} := ⟨SimplicialNerve D, hD⟩
  let G : A ⟶ B := ObjectProperty.homMk (mapOfEnriched F)
  obtain ⟨L, hL⟩ := exists_isLeftAdjoint_of_underObjects G fun d => by
    obtain ⟨W, rfl⟩ := exists_eq_vertexOf d
    obtain ⟨Z, ξ, hξ⟩ := h W
    obtain ⟨η, hη⟩ := exists_edge_precomposedEdge ξ
    have hu : IsUniversalArrow (mapOfEnriched F) (d := CoherentNerve.vertexOf Z) (η.ofEq rfl
        (eq_vertexOf_obj ((mapOfEnriched F).app _ (CoherentNerve.vertexOf Z))).symm) :=
      isUniversalArrow_mapOfEnriched F ξ _ hη fun S => by
        rw [← Functor.map_comp, HigherCat.Bridge.isWeakEquivalence_iff,
          ← SSet.Ulift.isWeakEquivalence_iff_higherCat, SSet.Ulift.isWeakEquivalence_map_iff,
          SSet.Ulift.isWeakEquivalence_iff_higherCat]
        exact hξ S
    exact ⟨_, underObjects.isStronglyInitial_of_isUniversalArrow hu⟩
  obtain ⟨adj⟩ := hL.nonempty_adjunction
  exact adj.preservesSmallLimits

end InfinityCat
