/-
The trade law of a graph theory with the closed values of the invariant.
-/
import Canon.Homfly.GraphBasis.Proofs.Manifold.SurgeryStep
import Canon.Homfly.GraphBasis.Proofs.Trade.Law

/-!
# The trade law of a graph theory

A graph theory of a modular category with the closed values of the graph invariant has, beside
every colour, the law of the trade that undoes surgeries in its fillings.

## Main results

* `SkeinStructure.GraphBasis.exists_hasTradeLaw`
-/

open CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning

noncomputable section

namespace SkeinStructure.GraphBasis

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}
  {obj : DecoratedSurface C → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {u : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}

/-- Some colour of the core has the law of the trade beside the colour `A`. -/
theorem exists_hasTradeLaw (hmod : TensorCat.IsModular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X) (hD : D ^ 2 = TensorCat.premodularDim k θ)
    (hfun : IsGraphFunctor obj map μ u)
    (huniv : ReshetikhinTuraev.IsUniversalConstruction k (fun X => u.inv.hom ((u.hom ≫ map X).hom (1 : k))) obj map u)
    (hval : ∀ X : Closed C,
      u.hom ≫ map X ≫ u.inv = closedValue k θ D X • 𝟙 (𝟙_ (ModuleCat.{w} k))) (A : C) :
    ∃ G : C, HasTradeLaw map u G A := by
  obtain ⟨G, f, hf⟩ := exists_fillingVector_trade hmod hS hD (A, true) hfun huniv hval
  exact ⟨G, f, fun _ _ _ _ _ _ _ _ _ h hleft => hf h hleft⟩

end SkeinStructure.GraphBasis

end
