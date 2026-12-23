/-
Plane charts of the disc and of the sphere along arcs which miss finite sets.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Whitney.Arc
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Whitney.PlaneChart
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Charts along crossing arcs

Two points inside the disc, or two points of the sphere, are the images of `-1` and `1` under a
chart of the whole plane which sends the segment between them off any given finite set.

## Main results

* `DiscEmbedding.exists_discChart`: the chart inside the disc.
* `DiscEmbedding.exists_sphereChart`: the chart in the sphere.
-/

open Set Function Metric Manifold HandleCalculus.Wall
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

/-- **An arc in the disc.** A chart of the plane in the open disc along an arc between two given
points which misses a finite set. -/
theorem exists_discChart {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : P.Finite)
    {x₁ x₂ : EuclideanSpace ℝ (Fin 2)} (h₁ : x₁ ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (h₂ : x₂ ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (hne : x₁ ≠ x₂) :
    ∃ σ : ℂ → EuclideanSpace ℝ (Fin 2), IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ σ ∧ Injective σ ∧
      (∀ w, σ w ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧ σ (-1) = x₁ ∧ σ 1 = x₂ ∧
      ∀ t : ℝ, t ∈ Icc (-1) 1 → σ t ∈ P → t = -1 ∨ t = 1 := by
  set L : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  set U := (OpenPartialHomeomorph.univUnitBall (E := EuclideanSpace ℝ (Fin 2)))
  set β : ℂ → EuclideanSpace ℝ (Fin 2) := fun w => U (L w) with hβ
  have hball : ∀ w, β w ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun w =>
    U.map_source (mem_univ _)
  have hinj : Injective β := fun a b h =>
    L.injective (U.injOn (mem_univ _) (mem_univ _) h)
  have hβd : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ β := fun w => by
    refine IsLocalDiffeomorphAt.comp (𝓡 2) (EuclideanSpace ℝ (Fin 2))
      (L.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph w) ?_
    exact ⟨{ toPartialEquiv := U.toPartialEquiv
             open_source := U.open_source
             open_target := U.open_target
             contMDiffOn_toFun :=
               OpenPartialHomeomorph.contDiff_univUnitBall.contDiffOn.contMDiffOn
             contMDiffOn_invFun := by
               refine ContDiffOn.contMDiffOn ?_
               exact OpenPartialHomeomorph.contDiffOn_univUnitBall_symm },
      mem_univ _, eqOn_refl _ _⟩
  obtain ⟨z₁, rfl⟩ : ∃ z, β z = x₁ := ⟨L.symm (U.symm x₁), by
    rw [hβ]; simp only [LinearIsometryEquiv.apply_symm_apply]; exact U.right_inv h₁⟩
  obtain ⟨z₂, rfl⟩ : ∃ z, β z = x₂ := ⟨L.symm (U.symm x₂), by
    rw [hβ]; simp only [LinearIsometryEquiv.apply_symm_apply]; exact U.right_inv h₂⟩
  obtain ⟨ψ, hψ₁, hψ₂, hψP, -⟩ :=
    exists_arc (hP.preimage hinj.injOn) (z₁ := z₁) (z₂ := z₂) (fun h => hne (congrArg β h))
  exact ⟨fun w => β (ψ w), fun w => IsLocalDiffeomorphAt.comp _ _
    (ψ.isLocalDiffeomorph w) (hβd _), hinj.comp ψ.injective, fun w => hball _,
    congrArg β hψ₁, congrArg β hψ₂, hψP⟩

/-- **An arc in the sphere.** A chart of the plane in the sphere along an arc between two given
points which misses a finite set. -/
theorem exists_sphereChart {P : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)} (hP : P.Finite)
    {y₁ y₂ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hne : y₁ ≠ y₂) :
    ∃ τ : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ τ ∧ Injective τ ∧ τ (-1) = y₁ ∧ τ 1 = y₂ ∧
      ∀ t : ℝ, t ∈ Icc (-1) 1 → τ t ∈ P → t = -1 ∨ t = 1 := by
  obtain ⟨o, ho₁, ho₂⟩ : ∃ o, y₁ ≠ -o ∧ y₂ ≠ -o := by
    let e : Fin 3 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun i =>
      ⟨EuclideanSpace.single i 1, by simp⟩
    have he : Injective e := fun i j h => by
      by_contra hij
      have h' := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        (x : EuclideanSpace ℝ (Fin 3)) i) h
      simp [e, hij] at h'
    by_contra! hno
    have hsub : ∀ i, e i = -y₁ ∨ e i = -y₂ := fun i => by
      by_cases h : y₁ = -e i
      · exact Or.inl (by rw [h, neg_neg])
      · exact Or.inr (by rw [hno (e i) h, neg_neg])
    rcases hsub 0 with h0 | h0 <;> rcases hsub 1 with h1 | h1 <;> rcases hsub 2 with h2 | h2
    all_goals first
      | exact absurd (he (h0.trans h1.symm)) (by decide)
      | exact absurd (he (h0.trans h2.symm)) (by decide)
      | exact absurd (he (h1.trans h2.symm)) (by decide)
  obtain ⟨ψ, hψ₁, hψ₂, hψP, -⟩ :=
    exists_arc (hP.preimage (injective_planeChart o).injOn)
      (z₁ := planeCoord o y₁) (z₂ := planeCoord o y₂) fun h => hne (by
        rw [← planeChart_planeCoord ho₁, ← planeChart_planeCoord ho₂, h])
  exact ⟨fun w => planeChart o (ψ w), fun w => IsLocalDiffeomorphAt.comp _ _
    (ψ.isLocalDiffeomorph w) (isLocalDiffeomorph_planeChart o _),
    (injective_planeChart o).comp ψ.injective,
    (congrArg (planeChart o) hψ₁).trans (planeChart_planeCoord ho₁),
    (congrArg (planeChart o) hψ₂).trans (planeChart_planeCoord ho₂), hψP⟩

end DiscEmbedding
