import Canon.Lemmas.CategoryTheory.CounitOfGenerators
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Equivalence

/-!
# Adjunctions twisted by a family of invertible objects

Let `F ⊣ G` have a monoidal left adjoint, let the projection maps be invertible and let the unit
be invertible at the tensor unit.  Then the unit is invertible everywhere.  Twisting by a family of
invertible objects indexed by a group gives a family of adjunctions with invertible units, and
their images are orthogonal as soon as `G` kills the objects of non-zero index.

## Main results

* `CategoryTheory.Adjunction.isIso_unit_app_of_isIso_projectionMap`
* `CategoryTheory.Adjunction.exists_twisted`
-/

namespace CategoryTheory.Adjunction

open Limits MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C : Type*} [Category C] [MonoidalCategory C] {D : Type*} [Category D]
  [MonoidalCategory D] {F : C ⥤ D} [F.Monoidal] {G : D ⥤ C} (adj : F ⊣ G)

/-- The unit is invertible where the projection map is, if it is at the tensor unit. -/
theorem isIso_unit_app_of_isIso_projectionMap (M : C) [IsIso (adj.projectionMap M (𝟙_ D))]
    [IsIso (adj.unit.app (𝟙_ C))] : IsIso (adj.unit.app M) := by
  let u := adj.homEquiv (𝟙_ C) (𝟙_ D) (Functor.Monoidal.εIso F).inv
  have hu : IsIso u := by
    simp only [u, homEquiv_unit]
    infer_instance
  have h : adj.unit.app M = ((ρ_ M).inv ≫ M ◁ u ≫ adj.projectionMap M (𝟙_ D)) ≫
      G.map (ρ_ (F.obj M)).hom := by
    refine (adj.homEquiv _ _).symm.injective ?_
    rw [homEquiv_naturality_right_symm, homEquiv_naturality_left_symm,
      homEquiv_naturality_left_symm, projectionMap, Equiv.symm_apply_apply,
      homEquiv_counit]
    refine (adj.left_triangle_components M).trans ?_
    have hu' : F.map u ≫ adj.counit.app (𝟙_ D) = (Functor.Monoidal.εIso F).inv :=
      (adj.homEquiv_counit _ _ u).symm.trans (Equiv.symm_apply_apply _ _)
    simp only [Category.assoc]
    rw [← δ_natural_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hu',
      Functor.Monoidal.εIso_inv]
    rw [← Functor.Monoidal.map_rightUnitor, ← F.map_comp, Iso.inv_hom_id, F.map_id]
    rfl
  rw [h]
  infer_instance

/-- Tensoring with objects inverse to each other are inverse equivalences. -/
theorem exists_tensorRight_adjunction {a b : D} (e : a ⊗ b ≅ 𝟙_ D) (e' : b ⊗ a ≅ 𝟙_ D) :
    ∃ t : tensorRight a ⊣ tensorRight b, ∀ X, IsIso (t.unit.app X) :=
  let E : D ≌ D := CategoryTheory.Equivalence.mk (tensorRight a) (tensorRight b)
    ((rightUnitorNatIso D).symm ≪≫ (curriedTensor D).flip.mapIso e.symm ≪≫ tensorRightTensor a b)
    ((tensorRightTensor b a).symm ≪≫ (curriedTensor D).flip.mapIso e' ≪≫ rightUnitorNatIso D)
  ⟨E.toAdjunction, fun X => inferInstanceAs (IsIso (E.unit.app X))⟩

/-- **Twists of an adjunction by a family of invertible objects.** -/
theorem exists_twisted {X : Type*} [AddCommGroup X] (o : X → D)
    (hadd : ∀ i j, Nonempty (o i ⊗ o j ≅ o (i + j))) (h0 : Nonempty (o 0 ≅ 𝟙_ D))
    [IsIso (adj.unit.app (𝟙_ C))]
    (hproj : ∀ M N, IsIso (adj.projectionMap M N))
    (htensor : ∀ (M : C) {z : C}, IsZero z → IsZero (M ⊗ z))
    (horth : ∀ i, i ≠ 0 → IsZero (G.obj (o i))) :
    ∃ t : ∀ i, F ⋙ tensorRight (o i) ⊣ tensorRight (o (-i)) ⋙ G,
      (∀ i, IsIso (t i).unit) ∧
        ∀ i j, i ≠ j → ∀ M, IsZero (G.obj ((F.obj M ⊗ o i) ⊗ o (-j))) := by
  have he : ∀ i j, i + j = 0 → Nonempty (o i ⊗ o j ≅ 𝟙_ D) := fun i j h =>
    ⟨(hadd i j).some ≪≫ eqToIso (congrArg o h) ≪≫ h0.some⟩
  choose t ht using fun i => exists_tensorRight_adjunction (he i (-i) (add_neg_cancel i)).some
    (he (-i) i (neg_add_cancel i)).some
  refine ⟨fun i => adj.comp (t i), fun i => ?_, fun i j hij M => ?_⟩
  · have : ∀ M, IsIso ((adj.comp (t i)).unit.app M) := fun M => by
      have := hproj M (𝟙_ D)
      have := isIso_unit_app_of_isIso_projectionMap adj M
      have := ht i (F.obj M)
      rw [comp_unit_app]
      infer_instance
    exact NatIso.isIso_of_isIso_app _
  · have := hproj M (o (i + -j))
    exact (htensor M (horth _ fun h => hij (add_neg_eq_zero.1 h))).of_iso
      (G.mapIso (α_ _ _ _ ≪≫ whiskerLeftIso _ (hadd i (-j)).some) ≪≫
        (asIso (adj.projectionMap M (o (i + -j)))).symm)

end CategoryTheory.Adjunction
