/-
Largest functions on a smooth manifold in the sense of Mathlib.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.ArgmaxStrata.Basic
import Canon.Lemmas.OrientedStratified.ManifoldAtlas

/-!
# Largest functions on a manifold

The strata of the largest functions are defined for manifolds with an atlas of signed charts. On a
smooth manifold in the sense of Mathlib the condition on the functions is that the differentials of
the largest ones are affinely independent.

## Main result

* `OrientedStratified.isTransverseAt_ofOrientation`
-/

open Set Filter Topology SignedModel MaximalAtlas
open scoped ContDiff Manifold

noncomputable section

universe u v

namespace OrientedStratified

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {V : Type v} [Fintype V] {l : M → V → ℝ} {x : M}

/-- Smooth functions such that the differentials of the largest ones are affinely independent. -/
theorem isTransverseAt_ofOrientation [Nonempty V] (o : Manifold.Orientation (𝓡 n) M)
    (hl : ∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡 n) 𝓘(ℝ, V → ℝ) ∞ l y)
    (h : AffineIndependent ℝ (P := EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) fun v : largest (l x) =>
      mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun y => l y v) x) : IsTransverseAt (ofOrientation o) l x := by
  obtain ⟨c, hc, hxc⟩ := exists_mem_manifoldCharts o x
  obtain ⟨Φ, hx, hΦ⟩ := (hc x hxc).1
  let B : EuclideanSpace ℝ (Fin n) ≃L[ℝ] Fin n → ℝ := EuclideanSpace.equiv (Fin n) ℝ
  let k : (Fin n → ℝ) → M := fun z => Φ.symm (B.symm z)
  have hk : ∀ y ∈ Φ.source, k (c y).2 = y := fun y hy => by
    have h1 : B.symm (c y).2 = Φ y := hΦ hy
    exact (congrArg Φ.symm h1).trans (Φ.left_inv hy)
  have hkd : ∀ᶠ z in 𝓝 ((c x).2 : Fin n → ℝ),
      IsLocalDiffeomorphAt 𝓘(ℝ, Fin n → ℝ) (𝓡 n) ∞ k z := by
    have h1 : B.symm (c x).2 ∈ Φ.target := by
      rw [show B.symm (c x).2 = Φ x from hΦ hx]
      exact Φ.map_source hx
    filter_upwards [B.symm.continuous.continuousAt.preimage_mem_nhds
      (Φ.open_target.mem_nhds h1)] with z hz
    exact (B.symm.toDiffeomorph.isLocalDiffeomorph z).comp (𝓡 n) _ ⟨Φ.symm, hz, fun _ _ => rfl⟩
  have hkx : k (c x).2 = x := hk x hx
  have hkc := hkd.self_of_nhds.contMDiffAt.continuousAt
  refine ⟨inferInstance, c, subset_generate _ _ hc, hxc, l ∘ k, ?_, ?_, ?_⟩
  · filter_upwards [hkd, hkc.eventually (hkx.symm ▸ hl)] with z hz hz'
    exact (hz'.comp z hz.contMDiffAt).contDiffAt
  · filter_upwards [Φ.open_source.mem_nhds hx] with y hy
    rw [Function.comp_apply, hk y hy]
  · have hA := (hkd.self_of_nhds.mfderivToContinuousLinearEquiv (by simp)).surjective
    let A : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡 n) k (c x).2
    let T : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →ₗ[ℝ] (Fin n → ℝ) →L[ℝ] ℝ :=
      { toFun φ := φ.comp A
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
    have hT : Function.Injective T := fun φ φ' h => ContinuousLinearMap.ext fun w => by
      obtain ⟨u, rfl⟩ := hA w
      exact congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L u) h
    refine (congrArg (AffineIndependent ℝ) (funext fun v => ?_)).mpr (h.map' T.toAffineMap hT)
    have h1 : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) (fun y => l y v) (k (c x).2) := by
      rw [hkx]
      exact ((contMDiffAt_pi_space.1 hl.self_of_nhds v).mdifferentiableAt (by simp))
    have h2 := mfderiv_comp (c x).2.1 h1
      (hkd.self_of_nhds.contMDiffAt.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h2
    have h3 : ∀ y, y = x → @Eq (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
        (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun y => l y v) y) (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun y => l y v) x) := by
      rintro _ rfl
      rfl
    exact h2.trans (congrArg (fun D : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => D.comp A) (h3 _ hkx))

end OrientedStratified

end
