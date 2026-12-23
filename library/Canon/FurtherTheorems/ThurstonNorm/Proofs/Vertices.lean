import Canon.Lemmas.FurtherTheorems.ThurstonNorm.Proofs.NormBall
import Canon.Manifold3.ThurstonSeminorm.Proofs.SeminormExists
import Canon.FurtherTheorems.ThurstonNorm.Statements

/-!
# The Thurston seminorm without conditions on the boundary: proofs

## Main results

* `FurtherTheorems.ThurstonNorm.existsUnique_isThurstonSeminorm_proved`
* `FurtherTheorems.ThurstonNorm.exists_vertices_dualUnitBall_proved`
-/

open Manifold3
open scoped Manifold ContDiff

namespace FurtherTheorems.ThurstonNorm

/-- **The Thurston seminorm.**

Route: Thurston's proof, carried out in `Manifold3.existsUnique_thurstonSeminorm_proved`: every
class has a dual surface, the norm is linear on rays because a surface dual to a multiple falls into
parallel parts, and cut and paste along double curves gives the triangle inequality; so the norm
extends to rational classes and, by continuity, to real ones. -/
theorem existsUnique_isThurstonSeminorm_proved
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (o : Manifold.Orientation (𝓡∂ 3) M) (x₀ : M) :
    ∃! p : Seminorm ℝ (RealFirstCohomology M x₀), IsThurstonSeminorm p :=
  have ⟨_, _, _, p, hp, huniq, _⟩ := existsUnique_thurstonSeminorm_proved o x₀
  ⟨p, hp, huniq⟩

/-- **The vertices of the dual Thurston norm ball.**

Route: a norm with integral values on a lattice is a maximum of finitely many integral functionals
(`Manifold3.exists_rational_ball_of_subadditive`), so the dual ball is a polytope with integral
vertices, and the norm ball is its polar
(`FurtherTheorems.ThurstonNorm.exists_finset_extremePoints_dualUnitBall`).  A vertex of the norm ball
is determined by the functionals that have the value `1` or `-1` there, which leaves finitely many
vertices, all rational (`FurtherTheorems.ThurstonNorm.finite_extremePoints_closedBall`). -/
theorem exists_vertices_dualUnitBall_proved
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (o : Manifold.Orientation (𝓡∂ 3) M) (x₀ : M) :
    ∃ p : Seminorm ℝ (RealFirstCohomology M x₀), IsThurstonSeminorm p ∧
      (∀ q : Seminorm ℝ (RealFirstCohomology M x₀), IsThurstonSeminorm q → q = p) ∧
      ∃ (k : ℕ) (α : Fin k → RealFirstHomology M x₀),
        (∀ i, α i ∈ integralLattice M x₀) ∧
        (∀ i v, p v = 0 → kroneckerPairing v (α i) = 0) ∧
        (dualUnitBall p).extremePoints ℝ = Set.range α ∪ Set.range (-α) ∧
        dualUnitBall p = convexHull ℝ (Set.range α ∪ Set.range (-α)) ∧
        p.closedBall 0 1 = {v | ∀ i, |kroneckerPairing v (α i)| ≤ 1} ∧
        ((p.closedBall 0 1).extremePoints ℝ).Finite ∧
        (p.closedBall 0 1).extremePoints ℝ ⊆
          Submodule.span ℚ (Set.range fun φ : IntegralFirstCohomology M x₀ => realClass φ) := by
  obtain ⟨p, hp, huniq⟩ := existsUnique_isThurstonSeminorm_proved o x₀
  obtain ⟨S, -, hint, hneg, hext, hhull, hball⟩ := exists_finset_extremePoints_dualUnitBall o hp
  let α : Fin S.card → RealFirstHomology M x₀ := fun i => S.equivFin.symm i
  have hα : ∀ i, α i ∈ S := fun i => (S.equivFin.symm i).2
  have hrange : Set.range α ∪ Set.range (-α) = S := by
    refine Set.Subset.antisymm (Set.union_subset ?_ ?_) fun β hβ => Or.inl ⟨S.equivFin ⟨β, hβ⟩, ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact hα i
    · rintro _ ⟨i, rfl⟩
      exact hneg _ (hα i)
    · simp [α]
  refine ⟨p, hp, huniq, S.card, α, fun i => hint _ (hα i), fun i v hv => ?_, ?_, ?_, ?_,
    finite_extremePoints_closedBall o hp⟩
  · -- all multiples of `v` lie in the norm ball
    by_contra h
    have hmem : (2 / kroneckerPairing v (α i)) • v ∈ p.closedBall 0 1 := by
      rw [Seminorm.mem_closedBall, sub_zero, map_smul_eq_mul, hv, mul_zero]
      exact zero_le_one
    rw [hball] at hmem
    have h2 := hmem _ (hα i)
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, div_mul_cancel₀ _ h] at h2
    norm_num at h2
  · rw [hrange, hext]
  · rw [hrange, ← hhull]
  · rw [hball]
    exact Set.ext fun v => ⟨fun h i => h _ (hα i), fun h β hβ => by
      simpa [α] using h (S.equivFin ⟨β, hβ⟩)⟩

end FurtherTheorems.ThurstonNorm
