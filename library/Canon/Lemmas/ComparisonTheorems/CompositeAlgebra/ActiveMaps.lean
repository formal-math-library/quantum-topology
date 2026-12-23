import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.ActivePushforwardUnique

/-!
# Maps to the base over active edges

The corolla is the terminal object of the category of objects of the opposite of `Δⁿ` and active
morphisms.  So maps to `N((Δⁿ)ᵒᵖ)` over active edges are determined by little data.

## Main results

* `ComparisonTheorems.CompositeAlgebra.isActiveEdge_δ_one`: active edges are closed under composition.
* `ComparisonTheorems.CompositeAlgebra.cylinder_ext_of_isActiveEdge`: homotopies to the corolla.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace ComparisonTheorems.CompositeAlgebra

open InfinityCat

variable {n : ℕ} {K : SSet.{u}}

/-- Active edges are closed under composition. -/
theorem isActiveEdge_δ_one (t : (NDelta.{u} n) _⦋2⦌)
    (h₂ : NDelta.IsActiveEdge ((NDelta.{u} n).δ 2 t))
    (h₀ : NDelta.IsActiveEdge ((NDelta.{u} n).δ 0 t)) :
    NDelta.IsActiveEdge ((NDelta.{u} n).δ 1 t) := by
  obtain ⟨X₀, X₁, X₂, f, g, rfl⟩ := ComposableArrows.mk₂_surjective t
  intro k
  obtain ⟨a, b⟩ : IsActiveMap (f.unop k) := h₂ k
  obtain ⟨a', b'⟩ : IsActiveMap (g.unop k) := h₀ k
  exact ⟨(congrArg (f.unop k).toOrderHom a').trans a, (congrArg (f.unop k).toOrderHom b').trans b⟩

/-- A map to the base over active edges with all its vertices at the corolla is constant. -/
theorem eq_const_corolla {f : K ⟶ NDelta.{u} n} (hf : ∀ e, NDelta.IsActiveEdge (f.app _ e))
    (hv : ∀ k, f.app _ k = NDelta.corolla n) : f = const (NDelta.corolla n) := by
  have : (NDelta.{u} n).IsStrictSegal := inferInstanceAs (nerve _).IsStrictSegal
  refine hom_ext_of_app_one fun e => activeEdge_ext (hf e) ?_ ?_ ?_ ?_
  · exact fun _ => ⟨rfl, rfl⟩
  · rw [← δ_naturality_apply, ← δ_naturality_apply, hv, InfinityCat.const_app_vertex]
  · rw [← δ_naturality_apply, hv]
  · rw [← δ_naturality_apply, InfinityCat.const_app_vertex]

/-- Two homotopies over active edges from one map to maps with all their vertices at the corolla are
equal. -/
theorem cylinder_ext_of_isActiveEdge {f g : K ⊗ Δ[1] ⟶ NDelta.{u} n}
    (hf : ∀ e, NDelta.IsActiveEdge (f.app _ e)) (hg : ∀ e, NDelta.IsActiveEdge (g.app _ e))
    (h₀ : ι₀ ≫ f = ι₀ ≫ g) (hf₁ : ∀ k, (ι₁ ≫ f).app _ k = NDelta.corolla n)
    (hg₁ : ∀ k, (ι₁ ≫ g).app _ k = NDelta.corolla n) : f = g := by
  have : (NDelta.{u} n).IsStrictSegal := inferInstanceAs (nerve _).IsStrictSegal
  refine cylinder_hom_ext h₀ ?_ fun k => ?_
  · rw [eq_const_corolla (f := ι₁ ≫ f) (fun e => hf _) hf₁,
      eq_const_corolla (f := ι₁ ≫ g) (fun e => hg _) hg₁]
  · rw [← component_eq_app_σ, ← component_eq_app_σ]
    refine activeEdge_ext ?_ ?_ ?_ ?_ ?_
    · rw [component_eq_app_σ]; exact hf _
    · rw [component_eq_app_σ]; exact hg _
    · rw [δ_one_component, δ_one_component, h₀]
    · rw [δ_zero_component, hf₁]
    · rw [δ_zero_component, hg₁]

end ComparisonTheorems.CompositeAlgebra
