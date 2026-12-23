/-
Spheres through generators, from spheres through divisors of crossing points.
-/
import Canon.HeegaardFloer.Holomorphic.SymmetricProduct
import Canon.Lemmas.SymmetricProduct.Basic

/-!
# Spheres through generators

A point of `T_α ∩ T_β` is a divisor of distinct crossing points of the curves.  So if no sphere
passes through a divisor of distinct crossing points, none passes through a generator: this is
the clause of genericity of the complex structure of a diagram with analytic data.

## Main results

* `FloerAnalysis.Diag.forall_eq_apply_zero_of_mem_torus_inter`.
-/

open Set Function HeegaardFloer

open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Diag

/-- A generator is a divisor of distinct crossing points, when the curves of one family are
pairwise disjoint. -/
theorem exists_injective_of_mem_torus_inter {S : Type*} [TopologicalSpace S] {d : ℕ}
    {A B : Fin d → Set S} (hA : Pairwise (Disjoint on A)) {x : SymmetricProductSpace S d}
    (hx : x ∈ torus A ∩ torus B) :
    ∃ p : Fin d → S, SymmetricProductSpace.mk p = x ∧ Injective p ∧
      ∀ i, ∃ j, p i ∈ A i ∩ B j := by
  obtain ⟨⟨p, hp, rfl⟩, p', hp', he⟩ := hx
  obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff p' p).1 he
  refine ⟨p, rfl, fun i j hij => by_contra fun hne => ?_, fun i => ⟨σ i, hp i, ?_⟩⟩
  · exact disjoint_left.1 (hA hne) (hp i) (hij ▸ hp j)
  · rw [hσ]
    exact hp' (σ i)

/-- If every holomorphic sphere through a divisor of distinct points of `Q` is constant and `Q`
contains the crossing points of the curves, then every holomorphic sphere through a generator is
constant. -/
theorem forall_eq_apply_zero_of_mem_torus_inter {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {A B : Fin d → Set S} (hA : Pairwise (Disjoint on A))
    {Q : Set S} (hQ : ∀ i j, A i ∩ B j ⊆ Q)
    (h : ∀ a : Fin d → S, Injective a → (∀ i, a i ∈ Q) →
      ∀ f f' : ℂ → SymmetricProductSpace S d,
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) f → MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) f' →
        (∀ z : ℂ, z ≠ 0 → f z = f' z⁻¹) → f 0 = SymmetricProductSpace.mk a → ∀ z, f z = f 0)
    (u v : ℂ → SymmetricProductSpace S d) (hu : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) u)
    (hv : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) v) (huv : ∀ z : ℂ, z ≠ 0 → u z = v z⁻¹)
    (h0 : u 0 ∈ torus A ∩ torus B) : ∀ z, u z = u 0 := by
  obtain ⟨p, hp, hinj, hmem⟩ := exists_injective_of_mem_torus_inter hA h0
  exact h p hinj (fun i => (hmem i).elim fun j hj => hQ i j hj) u v hu hv huv hp.symm

end FloerAnalysis.Diag

end
