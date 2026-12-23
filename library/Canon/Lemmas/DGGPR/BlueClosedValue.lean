import Canon.DGGPR.CobordismFunctor
import Canon.Lyubashenko.RenormalizedInvariant

/-!
# The values of closed cobordisms with blue graphs

## Main definitions

* `DGGPR.IsBlueClosedValue`: the renormalised invariant of closed cobordisms with blue graphs.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace DGGPR

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}

/-- The values of the renormalised invariant of closed admissible cobordisms with blue graphs:
`δ^n L'(M, T)` for a connected `(M, T, n)`, the product of the values of the parts for a disjoint
union, and `δ^n` for the empty cobordism of weight `n`. -/
inductive IsBlueClosedValue (θ : 𝟭 C ≅ 𝟭 C) (hF : TensorCat.IsDualCoend (𝟭 C) F i) (Λ : 𝟙_ C ⟶ F)
    (t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k) (D δ : k) :
    DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty →
      k → Prop
  | empty X (h : IsEmpty X.toBordismB.carrier) : IsBlueClosedValue θ hF Λ t D δ X (δ ^ X.weight)
  | connected X (h : ConnectedSpace X.toBordismB.carrier)
      (T : RibbonGraphB.InManifold C X.toBordismB.orientation) (hT : X.HasClosedGraph T) (V : C)
      (z : k) (hz : Lyubashenko.IsRenormalizedValueAt k θ hF Λ t D δ T V z) :
      IsBlueClosedValue θ hF Λ t D δ X (δ ^ X.weight * z)
  | union M N X (y z : k) (hM : IsBlueClosedValue θ hF Λ t D δ M y)
      (hN : IsBlueClosedValue θ hF Λ t D δ N z) (h : M.IsGluing N X) :
      IsBlueClosedValue θ hF Λ t D δ X (y * z)

end DGGPR
