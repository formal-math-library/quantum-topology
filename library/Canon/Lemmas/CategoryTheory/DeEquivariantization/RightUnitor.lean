import Canon.Lemmas.CategoryTheory.DeEquivariantization.Bridge

/-!
# De-equivariantization: the right unit isomorphism is the right action

For a monoidal structure on the modules over the image `A` of the regular algebra whose tensor
product is the tensor product over `A`, the unit isomorphism from `M ⊗_A A` to `M` is the action
of `A` on `M` from the right, through the half-braiding of `A`.  This is the mirror of
`IsRelativeTensorData.μ_regular_comp_leftUnitor`.
-/

universe v₁ u₁ u

open CategoryTheory MonoidalCategory MonObj Limits

namespace CategoryTheory.BraidedCategory.CentralFunctor

/-- A map `g` from `X ⊗ A` to `X`, for an algebra `A`, whose restriction along the unit of `A`
is the right unitor and which takes the same value on a map `r` from `X ⊗ A` to `X` applied to
the first two factors of `(X ⊗ A) ⊗ A` and on the multiplication of the last two, is `r`. -/
theorem eq_of_whiskerLeft_one_comp {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
    {A X : D} [MonObj A] (r g : X ⊗ A ⟶ X) (hη : X ◁ η[A] ≫ g = (ρ_ X).hom)
    (hg : r ▷ A ≫ g = (α_ X A A).hom ≫ X ◁ μ[A] ≫ g) : g = r := by
  refine (cancel_epi (ρ_ (X ⊗ A)).hom).1 ?_
  calc (ρ_ (X ⊗ A)).hom ≫ g
      = (α_ X A (𝟙_ D)).hom ≫ X ◁ (A ◁ η[A] ≫ μ[A]) ≫ g := by
        rw [MonObj.mul_one, rightUnitor_tensor_hom, Category.assoc]
    _ = (X ⊗ A) ◁ η[A] ≫ (α_ X A A).hom ≫ X ◁ μ[A] ≫ g := by
        rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, associator_naturality_right_assoc]
    _ = r ▷ 𝟙_ D ≫ X ◁ η[A] ≫ g := by
        rw [← hg, ← whisker_exchange_assoc]
    _ = (ρ_ (X ⊗ A)).hom ≫ r := by
        rw [hη, rightUnitor_naturality]

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] {T : CentralFunctor (Rep.FinDim k G) D}

/-- The right unit isomorphism of a structure whose product is the product over the regular
algebra is the right action: the map from `M ⊗ A` to the product of `M` and `A`, followed by the
isomorphism from `A` to the unit object and the right unitor, is the action of `A` on `M` from
the right, that is, the inverse of the half-braiding of `A` at `M` followed by the action. -/
theorem IsRelativeTensorData.μ_regular_comp_rightUnitor
    {m : MonoidalCategory (Mod D T.regularAlgebra)}
    {L : (Mod.forget (D := D) T.regularAlgebra).LaxMonoidal}
    {u : Mod.regular T.regularAlgebra ≅ 𝟙_ (Mod D T.regularAlgebra)}
    (h : T.IsRelativeTensorData m L u) (M : Mod D T.regularAlgebra) :
    Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra)
        M (Mod.regular T.regularAlgebra) ≫ (M ◁ u.hom ≫ (ρ_ M).hom).hom =
      ((T.toCenter.obj (Rep.FinDim.regularAlgebra k G)).2.β M.X).inv ≫
        ModObj.smul (M := T.regularAlgebra) (X := M.X) := by
  have hnat : M.X ◁ u.hom.hom ≫ Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra)
        M (𝟙_ (Mod D T.regularAlgebra)) =
      Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra)
        M (Mod.regular T.regularAlgebra) ≫ (M ◁ u.hom).hom :=
    Functor.LaxMonoidal.μ_natural_right (Mod.forget (D := D) T.regularAlgebra) M u.hom
  have h1 : (ρ_ M.X).hom =
      M.X ◁ Functor.LaxMonoidal.ε (Mod.forget (D := D) T.regularAlgebra) ≫
        Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra)
          M (𝟙_ (Mod D T.regularAlgebra)) ≫ (ρ_ M).hom.hom :=
    Functor.LaxMonoidal.right_unitality (Mod.forget (D := D) T.regularAlgebra) M
  have h2 : (((T.toCenter.obj (Rep.FinDim.regularAlgebra k G)).2.β M.X).inv ≫
          ModObj.smul (M := T.regularAlgebra) (X := M.X)) ▷ T.regularAlgebra ≫
        Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra)
          M (Mod.regular T.regularAlgebra) =
      ((α_ M.X T.regularAlgebra T.regularAlgebra).hom ≫ M.X ◁ μ[T.regularAlgebra]) ≫
        Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra)
          M (Mod.regular T.regularAlgebra) :=
    (h.2 M (Mod.regular T.regularAlgebra)).1.choose
  refine eq_of_whiskerLeft_one_comp (A := T.regularAlgebra) (X := M.X) _ _ ?_ ?_
  · refine Eq.trans ?_ h1.symm
    refine Eq.trans ?_ (congrArg (fun x => M.X ◁ x ≫
      Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra)
        M (𝟙_ (Mod D T.regularAlgebra)) ≫ (ρ_ M).hom.hom) h.1)
    refine Eq.trans ?_ (congrArg (· ≫ Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra)
        M (𝟙_ (Mod D T.regularAlgebra)) ≫ (ρ_ M).hom.hom)
      (MonoidalCategory.whiskerLeft_comp M.X η[T.regularAlgebra] u.hom.hom).symm)
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (M.X ◁ η[T.regularAlgebra] ≫ ·) ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (ρ_ M).hom.hom) hnat.symm)
  · refine Eq.trans (Category.assoc _ _ _).symm ?_
    refine Eq.trans (congrArg (· ≫ (M ◁ u.hom ≫ (ρ_ M).hom).hom) h2) ?_
    exact (Category.assoc _ _ _).trans (Category.assoc _ _ _)

end CategoryTheory.BraidedCategory.CentralFunctor
