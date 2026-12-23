/-
Vertices of the slice over an object.
-/
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.OverSliceCocone
import Canon.Lemmas.InfinityCat.OverSliceLifting

/-!
# Vertices of the slice over an object

The vertices of the alternative slice over an object `x` are the edges that end at `x`.

## Main results

* `ComparisonTheorems.CompositeAlgebra.exists_edge_of_vertex`: the edge of a vertex.
* `ComparisonTheorems.CompositeAlgebra.exists_vertex_of_edge`: the vertex of an edge.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat

namespace ComparisonTheorems.CompositeAlgebra

variable {X : SSet.{u}}

/-- A vertex of the slice over `x` gives an edge that ends at `x`. -/
theorem exists_edge_of_vertex {x : X _⦋0⦌} (s : (altSliceOver (yonedaEquiv.symm x)) _⦋0⦌) :
    ∃ e : X _⦋1⦌, X.δ 1 e = (altSliceOver.forget _).app _ s ∧ X.δ 0 e = x :=
  ⟨yonedaEquiv (lift (const s) (𝟙 Δ[1]) ≫ altSliceOver.cocone x), by
    rw [δ_one_component, altSliceOver.ι₀_cocone], by
    rw [δ_zero_component, altSliceOver.ι₁_cocone, InfinityCat.const_app_vertex]⟩

/-- An edge that ends at `x` gives a vertex of the slice over `x`. -/
theorem exists_vertex_of_edge {x : X _⦋0⦌} {e : X _⦋1⦌} (he : X.δ 0 e = x) :
    ∃ s : (altSliceOver (yonedaEquiv.symm x)) _⦋0⦌,
      (altSliceOver.forget _).app _ s = X.δ 1 e := by
  subst he
  have h₀ : ι₀ ≫ snd (Δ[0] ⊗ Δ[0]) Δ[1] ≫ yonedaEquiv.symm e =
      fst Δ[0] Δ[0] ≫ yonedaEquiv.symm (X.δ 1 e) := by
    rw [ι₀_snd_yonedaEquiv_symm, yonedaEquiv_symm_zero, comp_const]
  have h₁ : ι₁ ≫ snd (Δ[0] ⊗ Δ[0]) Δ[1] ≫ yonedaEquiv.symm e =
      snd Δ[0] Δ[0] ≫ yonedaEquiv.symm (X.δ 0 e) := by
    rw [ι₁_snd_yonedaEquiv_symm, yonedaEquiv_symm_zero, comp_const]
  refine ⟨yonedaEquiv (altSliceOver.lift _ _ h₀ h₁), ?_⟩
  rw [← SSet.yonedaEquiv_comp, altSliceOver.lift_forget, Equiv.apply_symm_apply]

end ComparisonTheorems.CompositeAlgebra
