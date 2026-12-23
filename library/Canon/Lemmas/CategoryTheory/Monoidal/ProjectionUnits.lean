import Canon.Lemmas.CategoryTheory.Monoidal.ProjectionFormula

/-!
# Projection maps at the unit, and right adjoints of symmetric functors

For an adjunction `F ⊣ G` with a monoidal left adjoint the projection map `X ⊗ G 𝟙 ⟶ G (F X ⊗ 𝟙)`
is the unit of the adjunction on `X ⊗ 𝟙`.  If `F` is symmetric, the lax structure of `G` commutes
with braidings.

## Main results

* `CategoryTheory.Adjunction.homEquiv_projectionMap_unit`: the unit.
* `CategoryTheory.Adjunction.μ_comp_map_braiding`: braidings.
-/

namespace CategoryTheory.Adjunction

open Category MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)

/-- The projection map on the unit of `G 𝟙` is the unit of the adjunction. -/
theorem homEquiv_projectionMap_unit [F.Monoidal] (X : C) :
    X ◁ adj.homEquiv _ _ (η F) ≫ adj.projectionMap X (𝟙_ D) ≫ G.map (ρ_ (F.obj X)).hom =
      (ρ_ X).hom ≫ adj.unit.app X := by
  have h : F.map (adj.homEquiv _ _ (η F)) ≫ adj.counit.app (𝟙_ D) = η F :=
    (adj.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)
  apply (adj.homEquiv _ _).symm.injective
  rw [← assoc, adj.homEquiv_naturality_right_symm, homEquiv_symm_comp_projectionMap, assoc,
    assoc, ← δ_natural_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, h,
    adj.homEquiv_naturality_left_symm, Functor.Monoidal.map_rightUnitor]
  simp

include adj in
/-- **Right adjoints of symmetric functors** commute with braidings. -/
theorem μ_comp_map_braiding [BraidedCategory C] [BraidedCategory D] [F.Braided] [G.LaxMonoidal]
    [adj.IsMonoidal] (A B : D) :
    μ G A B ≫ G.map (β_ A B).hom = (β_ (G.obj A) (G.obj B)).hom ≫ μ G B A := by
  have h (A B : D) : (adj.homEquiv _ _).symm (μ G A B) =
      δ F _ _ ≫ (adj.counit.app A ⊗ₘ adj.counit.app B) :=
    (adj.homEquiv_counit _ _ _).trans (adj.map_μ_comp_counit_app_tensor A B)
  apply (adj.homEquiv _ _).symm.injective
  rw [adj.homEquiv_naturality_right_symm, adj.homEquiv_naturality_left_symm, h, h,
    Functor.map_braiding, assoc, assoc, assoc, Functor.Monoidal.μ_δ_assoc]
  exact congrArg (δ F _ _ ≫ ·) (BraidedCategory.braiding_naturality _ _)

end CategoryTheory.Adjunction
