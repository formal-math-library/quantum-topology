import Canon.Lemmas.AGS.BoundaryCorner
import Canon.Lemmas.FurtherTheory.AGS.InheritedStar

/-!
# The moduli algebra of a closed surface in a modular category

In a modular category the loop algebra of the standard graph of genus `g` has a monodromy of the
loop around the cilium, whose quantum characters cut out the algebra of endomorphisms of the
maps from the unit object to the `g`-th tensor power of the coend.

## Main results

* `AGS.exists_boundary_moduliAlgebra`: the boundary monodromy and its moduli algebra.
-/

open CategoryTheory Limits MonoidalCategory CategoryTheory.BraidedCategory TensorCat

universe w v u v'

namespace AGS

/-- A fusion category is locally finite.  This instance is tried before any module category with the
given underlying category is searched. -/
instance (priority := 2000) isLocallyFinite_of_isFusion {k : Type w} [Field k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [h : IsFusion k C] :
    IsLocallyFinite k C :=
  h.toIsLocallyFinite

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [IsAlgClosed k] [Preadditive C] [Linear k C]
  [IsFusion k C] [HasFiniteBiproducts C] [Fintype (TensorCat.SimpleClass C)]

/-- **The moduli algebra of a closed surface in a modular category.** -/
theorem exists_boundary_moduliAlgebra {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ)
    {κ : 𝟭 C ≅ 𝟭 C} (hκ : κ ≪≫ κ = θ.symm) (F : CoendAlgebra C)
    [∀ X : C, (tensorLeft X).IsLeftAdjoint] (g : ℕ) {𝕍 : Type v'} [AddCommGroup 𝕍] [Module k 𝕍]
    (ψ : (𝟙_ C ⟶ GluingPattern.tensorPow F.X g) ≃ₗ[k] 𝕍) :
    ∃ M : Monodromy (graphAlgebra F g).X, IsBoundaryMonodromy κ F g 0 M ∧
      (∀ (a : TensorCat.SimpleClass C) x,
        invariantMul (quantumCharacter κ M a.out) x =
          invariantMul x (quantumCharacter κ M a.out)) ∧
      (∀ a b : TensorCat.SimpleClass C,
        invariantMul (quantumCharacter κ M a.out) (quantumCharacter κ M b.out) =
          ∑ᶠ c : TensorCat.SimpleClass C,
            (fusionCoeff k a.out b.out c.out : k) • quantumCharacter κ M c.out) ∧
      (∀ a : TensorCat.SimpleClass C,
        invariantMul (quantumCharacter κ M a.out) (flatnessProjection k κ M) =
          ribbonScalarDim k θ a.out • flatnessProjection k κ M) ∧
      IsModuliAlgebra k κ F g Fin.elim0 (Module.End k 𝕍) := by
  obtain ⟨M, hM, h₁, h₂, h₃, h₄⟩ := exists_boundary_cornerAlgebra h hκ F g ψ
  exact ⟨M, hM, h₁, h₂, h₃, FurtherTheory.AGS.isModuliAlgebra_iff_isCornerAlgebra.2
    ⟨by rw [hκ, Iso.symm_symm_eq]; exact h, M, hM, h₄⟩⟩

end AGS
