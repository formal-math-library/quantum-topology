/-
The abelianised group of the product of the torus and the interval.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.Torus
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# The product of the torus and the interval is no homology circle

## Main results

* `Manifold3.not_isCyclic_abelianization_of_homeomorph_torusProduct`
-/

open scoped unitInterval

namespace Manifold3

variable {M : Type*} [TopologicalSpace M]

/-- The abelianised group of the product of the torus and the interval is not cyclic. -/
theorem not_isCyclic_abelianization_of_homeomorph_torusProduct
    (h : M ≃ₜ (Circle × Circle) × I) (x : M) :
    ¬ IsCyclic (Abelianization (FundamentalGroup M x)) := by
  intro hc
  let p : C(M, Circle × Circle) := ⟨fun m => (h m).1, by fun_prop⟩
  let s : C(Circle × Circle, M) := ⟨fun t => h.symm (t, (h x).2), by fun_prop⟩
  have hps : p.comp s = ContinuousMap.id _ := ContinuousMap.ext fun t => by
    simp [p, s]
  let ψ : FundamentalGroup M x →* Multiplicative ℤ × Multiplicative ℤ :=
    (FundamentalGroup.torusEquiv (h x).1.1 (h x).1.2).toMonoidHom.comp
      (FundamentalGroup.map p x)
  have hp : Function.Surjective (FundamentalGroup.map p x) := by
    have key : ∀ x', x' = x → Function.Surjective (FundamentalGroup.map p x') →
        Function.Surjective (FundamentalGroup.map p x) := by
      rintro _ rfl h
      exact h
    exact key _ (h.symm_apply_apply x)
      (FundamentalGroup.map_surjective_of_comp_eq_id p s hps (p x))
  refine not_isCyclic_prod_of_infinite_nontrivial (Multiplicative ℤ) (Multiplicative ℤ)
    (isCyclic_of_surjective (Abelianization.lift ψ) fun y => ?_)
  obtain ⟨g, rfl⟩ := (FundamentalGroup.torusEquiv _ _).surjective.comp hp y
  exact ⟨_, Abelianization.lift_apply_of ψ g⟩

end Manifold3
