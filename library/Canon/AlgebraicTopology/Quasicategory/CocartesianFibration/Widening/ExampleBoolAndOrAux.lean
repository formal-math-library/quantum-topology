import Canon.AlgebraicTopology.Quasicategory.CocartesianFibration

universe u

namespace SymmMonoidalCocartesianAuxCheck

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial SSet

/-- The discrete simplicial set on a type: constant, every face and degeneracy the identity. -/
abbrev constSSet (S : Type) : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj S

/-- The ends of the edge of an equivalence `H : μ_D ∘ (π × π) ≃ π ∘ μ_C` at vertices `x`, `y`:
from `μ_D(π x, π y)` to `π(μ_C(x, y))`. -/
theorem ends_of_equivalence {C D : SSet.{u}} {μC : C ⊗ C ⟶ C} {μD : D ⊗ D ⟶ D} {π : C ⟶ D}
    (H : (C ⊗ C) ⊗ coherentIso.{u} ⟶ D)
    (h0 : lift (𝟙 _) (const coherentIso.x₀) ≫ H = (π ⊗ₘ π) ≫ μD)
    (h1 : lift (𝟙 _) (const coherentIso.x₁) ≫ H = μC ≫ π) (x y : C _⦋0⦌) :
    D.δ 1 (H.app _ (((C.σ 0 x, C.σ 0 y), coherentIso.hom.edge) :
        ((C ⊗ C) ⊗ coherentIso.{u}) _⦋1⦌)) = μD.app _ (π.app _ x, π.app _ y) ∧
      D.δ 0 (H.app _ (((C.σ 0 x, C.σ 0 y), coherentIso.hom.edge) :
        ((C ⊗ C) ⊗ coherentIso.{u}) _⦋1⦌)) = π.app _ (μC.app _ (x, y)) := by
  let e : ((C ⊗ C) ⊗ coherentIso.{u}) _⦋1⦌ := ((C.σ 0 x, C.σ 0 y), coherentIso.hom.edge)
  have hx1 : C.δ 1 (C.σ 0 x) = x :=
    ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_succ C (i := 0)) x
  have hy1 : C.δ 1 (C.σ 0 y) = y :=
    ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_succ C (i := 0)) y
  have hx0 : C.δ 0 (C.σ 0 x) = x :=
    ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_self C (i := 0)) x
  have hy0 : C.δ 0 (C.σ 0 y) = y :=
    ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_self C (i := 0)) y
  have hsrc : D.δ 1 (H.app _ e) = μD.app _ (π.app _ x, π.app _ y) := by
    refine (ConcreteCategory.congr_hom
      (H.naturality (SimplexCategory.δ (n := 0) 1).op) e).symm.trans ?_
    have hw : (coherentIso.{u}.δ 1 coherentIso.hom.edge) =
        (const coherentIso.x₀ : C ⊗ C ⟶ coherentIso.{u}).app _ ((x, y) : (C ⊗ C) _⦋0⦌) :=
      ComposableArrows.ext₀ rfl
    have hv : (((C ⊗ C) ⊗ coherentIso.{u}).map (SimplexCategory.δ (n := 0) 1).op e) =
        (lift (𝟙 (C ⊗ C)) (const coherentIso.x₀)).app _ ((x, y) : (C ⊗ C) _⦋0⦌) := by
      change ((C.δ 1 (C.σ 0 x), C.δ 1 (C.σ 0 y)), coherentIso.{u}.δ 1 coherentIso.hom.edge) = _
      rw [hx1, hy1, hw]
      rfl
    exact (congrArg (H.app _) hv).trans
      (ConcreteCategory.congr_hom (congr_app h0 _) ((x, y) : (C ⊗ C) _⦋0⦌))
  have htgt : D.δ 0 (H.app _ e) = π.app _ (μC.app _ (x, y)) := by
    refine (ConcreteCategory.congr_hom
      (H.naturality (SimplexCategory.δ (n := 0) 0).op) e).symm.trans ?_
    have hw : (coherentIso.{u}.δ 0 coherentIso.hom.edge) =
        (const coherentIso.x₁ : C ⊗ C ⟶ coherentIso.{u}).app _ ((x, y) : (C ⊗ C) _⦋0⦌) :=
      ComposableArrows.ext₀ rfl
    have hv : (((C ⊗ C) ⊗ coherentIso.{u}).map (SimplexCategory.δ (n := 0) 0).op e) =
        (lift (𝟙 (C ⊗ C)) (const coherentIso.x₁)).app _ ((x, y) : (C ⊗ C) _⦋0⦌) := by
      change ((C.δ 0 (C.σ 0 x), C.δ 0 (C.σ 0 y)), coherentIso.{u}.δ 0 coherentIso.hom.edge) = _
      rw [hx0, hy0, hw]
      rfl
    exact (congrArg (H.app _) hv).trans
      (ConcreteCategory.congr_hom (congr_app h1 _) ((x, y) : (C ⊗ C) _⦋0⦌))
  exact ⟨hsrc, htgt⟩

end SymmMonoidalCocartesianAuxCheck
