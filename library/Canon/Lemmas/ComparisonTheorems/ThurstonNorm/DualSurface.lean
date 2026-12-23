/-
Proper submanifolds as manifolds, and the empty dual surface.
-/
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.SubmanifoldBoundary
import Canon.Lemmas.Topology.CircleFibre
import Canon.Manifold3.ThurstonNormOfHom

/-!
# Proper submanifolds and the empty dual surface

## Main results

* `ComparisonTheorems.ThurstonNorm.isTopologicalManifold_of_isProperSubmanifold`: a proper submanifold of
  a manifold is a manifold.
* `ComparisonTheorems.ThurstonNorm.isDualSurface_empty_iff`: the empty set is a fibre of a map to the
  circle that induces a given class of degree one exactly when the class is trivial.
-/

open Manifold3 Set TopManifold

namespace ComparisonTheorems.ThurstonNorm

/-- A proper submanifold of a manifold is a manifold. -/
theorem isTopologicalManifold_of_isProperSubmanifold {n k : ℕ} [NeZero n] [NeZero k] {M : Type*}
    [TopologicalSpace M] (hM : IsTopologicalManifold n M) {S : Set M}
    (hS : IsProperSubmanifold n k S) : IsTopologicalManifold k ↥S := by
  have := hM.secondCountableTopology
  have := hM.t2Space
  exact isTopologicalManifold_iff.2 ⟨inferInstance, inferInstance, fun x =>
    (hS.2.2 x x.2).imp (·.exists_chart_subtype hS.1 x.2) (·.exists_chart_subtype hS.1 x.2)⟩

/-- The empty set is a fibre of a map to the circle that induces a class of degree one exactly when
the class is trivial. -/
theorem isDualSurface_empty_iff {M : Type*} [TopologicalSpace M] {x₀ : M}
    {φ : FundamentalGroup M x₀ →* Multiplicative ℤ} : IsDualSurface φ ∅ ↔ φ = 1 := by
  constructor
  · rintro ⟨f, p, U, -, -, -, hS, -, hφ⟩
    refine MonoidHom.ext fun γ => ?_
    rw [← hφ γ, Circle.map_eq_one_of_forall_ne f p fun x hx => eq_empty_iff_forall_notMem.1 hS x hx,
      map_one, MonoidHom.one_apply]
  · rintro rfl
    have hne : (-1 : Circle) ≠ 1 := fun h => by
      have h1 := congrArg ((↑) : Circle → ℂ) h
      norm_num at h1
    have h₁ : IsEmpty ↥(ContinuousMap.const M (1 : Circle) ⁻¹' {z | z ≠ 1}) := ⟨fun x => x.2 rfl⟩
    have h₂ : IsEmpty (↥{z : Circle | z ≠ 1} × ↥(∅ : Set M)) := ⟨fun x => x.2.2⟩
    exact ⟨ContinuousMap.const M 1, -1, {z | z ≠ 1}, Homeomorph.empty, isOpen_ne, hne,
      eq_empty_of_forall_notMem fun x hx => hne hx.symm, fun x => (h₁.false x).elim,
      fun γ => by
        rw [Circle.map_eq_one_of_forall_eq _ 1 fun _ => rfl, map_one, MonoidHom.one_apply]⟩

end ComparisonTheorems.ThurstonNorm
