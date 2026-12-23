import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Adjunctions with a given left adjoint and isomorphisms of right adjoints

For a functor `F` with a right adjoint `G'`, an adjunction between `F` and a functor `G` is the
same as a natural isomorphism `G ≅ G'`.

* `CategoryTheory.Adjunction.rightAdjointEquivIso`: the bijection, which sends an adjunction
  `F ⊣ G` to the comparison isomorphism `Adjunction.rightAdjointUniq` of the two right
  adjoints.
-/

namespace CategoryTheory.Adjunction

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- For an adjunction `adj' : F ⊣ G'`, the bijection between the adjunctions `F ⊣ G` and the
natural isomorphisms `G ≅ G'`: an adjunction goes to the comparison isomorphism of the two right
adjoints of `F`, and an isomorphism `e` to the adjunction `adj'` transported along `e`. -/
noncomputable def rightAdjointEquivIso {F : C ⥤ D} {G G' : D ⥤ C} (adj' : F ⊣ G') :
    (F ⊣ G) ≃ (G ≅ G') where
  toFun adj := adj.rightAdjointUniq adj'
  invFun e := adj'.ofNatIsoRight e.symm
  left_inv adj := by
    refine Adjunction.ext ?_
    ext X
    have h := unit_rightAdjointUniq_hom_app adj' adj X
    rw [← h]
    simp [ofNatIsoRight, rightAdjointUniq_inv_app]
  right_inv e := by
    ext Y
    apply (adj'.homEquiv _ _).symm.injective
    rw [homEquiv_symm_rightAdjointUniq_hom_app]
    simp [ofNatIsoRight, homEquiv_counit]

/-- The bijection `rightAdjointEquivIso` sends an adjunction to the comparison isomorphism of the
right adjoints. -/
theorem rightAdjointEquivIso_apply {F : C ⥤ D} {G G' : D ⥤ C} (adj' : F ⊣ G') (adj : F ⊣ G) :
    rightAdjointEquivIso adj' adj = adj.rightAdjointUniq adj' :=
  rfl

end CategoryTheory.Adjunction
