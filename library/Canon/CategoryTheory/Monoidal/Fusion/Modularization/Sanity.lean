import Canon.CategoryTheory.Monoidal.Fusion.Modularization

noncomputable section

universe w w' v u v' u'

namespace CategoryTheory.FusionModularizationSanity

open MonoidalCategory Limits

section Closure

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [RibbonCategory C] [Preadditive C] [Linear ℂ C]
  [IsAbsolutelySimple ℂ (𝟙_ C)] (A : C) [MonObj A] (hA : RibbonCategory.IsModularizationAlgebra A)

/-- `Hom_{C̄}(F X, F Y) ≃ Hom_C(X, Y ⊗ A)`, under which `F f` is `f ⊗ η : X ≅ X ⊗ 𝟙 → Y ⊗ A`. -/
theorem exists_homEquiv_modularClosureFunctor (X Y : C) :
    ∃ e : ((RibbonCategory.modularClosureFunctor A hA).obj X ⟶
        (RibbonCategory.modularClosureFunctor A hA).obj Y) ≃ (X ⟶ Y ⊗ A),
      ∀ f : X ⟶ Y, e ((RibbonCategory.modularClosureFunctor A hA).map f) =
        f ≫ (ρ_ Y).inv ≫ Y ◁ (MonObj.one : 𝟙_ C ⟶ A) :=
  ⟨(Idempotents.fullyFaithfulToKaroubi _).homEquiv.symm.trans
      ({ toFun := fun g => g.of
         invFun := fun g => Kleisli.Hom.mk g
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl } :
        (Kleisli.mk (MonObj.tensorRightMonad A) X ⟶ Kleisli.mk _ Y) ≃ (X ⟶ Y ⊗ A)),
    fun _ => rfl⟩

/-- In `C̄` the unit is a retract of `F A`: `η : 𝟙 → A` followed by the adjoined morphism
`A → 𝟙 ⊗ A`, `λ⁻¹`, is the identity. -/
theorem nonempty_retract_modularClosureFunctor_tensorUnit :
    Nonempty (Retract ((RibbonCategory.modularClosureFunctor A hA).obj (𝟙_ C))
      ((RibbonCategory.modularClosureFunctor A hA).obj A)) := by
  refine ⟨⟨(RibbonCategory.modularClosureFunctor A hA).map MonObj.one,
    (Idempotents.toKaroubi _).map (Kleisli.Hom.mk (λ_ A).inv), ?_⟩⟩
  change (Idempotents.toKaroubi _).map
      ((Kleisli.Adjunction.toKleisli (MonObj.tensorRightMonad A)).map MonObj.one) ≫
    (Idempotents.toKaroubi _).map (Kleisli.Hom.mk (λ_ A).inv) = (Idempotents.toKaroubi _).map (𝟙 _)
  rw [← Functor.map_comp]
  congr 1
  ext
  change (MonObj.one ≫ (ρ_ A).inv ≫ A ◁ MonObj.one) ≫ (λ_ A).inv ▷ A ≫
      (α_ (𝟙_ C) A A).hom ≫ 𝟙_ C ◁ MonObj.mul = (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ MonObj.one
  calc _ = MonObj.one ≫ (ρ_ A).inv ≫ (A ◁ MonObj.one ≫ MonObj.mul) ≫ (λ_ A).inv := by monoidal
    _ = _ := by rw [MonObj.mul_one]; monoidal

/-- Degenerate case `A = 𝟙` (trivial Müger centre): the quotient functor `C ⥤ C̄` is full and
faithful, since `F f = f ⊗ η` with `η = 𝟙`. -/
theorem full_faithful_modularClosureFunctor_tensorUnit
    (h : RibbonCategory.IsModularizationAlgebra (𝟙_ C)) :
    (RibbonCategory.modularClosureFunctor (𝟙_ C) h).Full ∧
      (RibbonCategory.modularClosureFunctor (𝟙_ C) h).Faithful := by
  have key : ∀ X Y : C, Function.Bijective
      ((RibbonCategory.modularClosureFunctor (𝟙_ C) h).map : (X ⟶ Y) → _) := by
    intro X Y
    obtain ⟨e, he⟩ := exists_homEquiv_modularClosureFunctor (𝟙_ C) h X Y
    have hg : Function.Bijective fun f : X ⟶ Y =>
        f ≫ (ρ_ Y).inv ≫ Y ◁ (MonObj.one : 𝟙_ C ⟶ 𝟙_ C) := by
      refine ⟨fun f g hfg => ?_, fun g => ⟨g ≫ (ρ_ Y).hom, ?_⟩⟩
      · simpa only [MonObj.one_def, MonoidalCategory.whiskerLeft_id, Category.comp_id,
          cancel_mono] using hfg
      · simp only [MonObj.one_def, MonoidalCategory.whiskerLeft_id, Category.comp_id,
          Category.assoc, Iso.hom_inv_id]
    have hcomp : (e ∘ (RibbonCategory.modularClosureFunctor (𝟙_ C) h).map) =
        fun f : X ⟶ Y => f ≫ (ρ_ Y).inv ≫ Y ◁ (MonObj.one : 𝟙_ C ⟶ 𝟙_ C) := funext he
    exact (Function.Bijective.of_comp_iff' e.bijective _).mp (hcomp ▸ hg)
  exact ⟨⟨fun {X Y} g => (key X Y).2 g⟩, ⟨fun {X Y} _ _ hfg => (key X Y).1 hfg⟩⟩

end Closure

end CategoryTheory.FusionModularizationSanity
