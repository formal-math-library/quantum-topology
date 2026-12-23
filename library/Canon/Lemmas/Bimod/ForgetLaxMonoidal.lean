import Canon.Lemmas.Bimod.Underlying

/-!
# The forgetful functor from bimodules is lax monoidal

For an algebra `A` of a monoidal category `C`, the forgetful functor from the monoidal category
of `A`-`A`-bimodules to `C` is lax monoidal: its unit morphism is the unit of the algebra and
its tensorator is the projection `M.X ⊗ N.X ⟶ (M ⊗_A N).X`.

* `BimodCatB.forgetLaxMonoidal`: the lax monoidal structure.
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace BimodCatB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : Mon C)
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The forgetful functor from bimodules to the ambient category is lax monoidal: the unit of
the algebra and the projections onto the tensor products over the algebra. -/
@[instance_reducible]
noncomputable def forgetLaxMonoidal : (forget A).LaxMonoidal where
  ε := (MonObj.one : 𝟙_ C ⟶ A.X)
  μ M N := π M N
  μ_natural_left f N := (π_whiskerRight f N).symm
  μ_natural_right M f := (π_whiskerLeft M f).symm
  associativity M N P := π_π_associator M N P
  left_unitality M := by
    change (λ_ M.X).hom = (MonObj.one : 𝟙_ C ⟶ A.X) ▷ M.X ≫ πUnitLeft M ≫ (λ_ M).hom.hom
    rw [πUnitLeft_leftUnitor, BimodCatB.one_actLeft]
  right_unitality M := by
    change (ρ_ M.X).hom = M.X ◁ (MonObj.one : 𝟙_ C ⟶ A.X) ≫ πUnitRight M ≫ (ρ_ M).hom.hom
    rw [πUnitRight_rightUnitor, BimodCatB.actRight_one]

end BimodCatB
