/-
Twists of the sphere, as diffeomorphisms of a closed bordism.
-/
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.SphereAxisTwist

/-!
# Twists of the sphere as diffeomorphisms of a bordism

The unit sphere of three-space is a bordism between empty manifolds.  A smooth angle function turns
each of its circles of latitude.

## Main definition

* `BordismB.sphereTwist θ hθ`: this diffeomorphism of the bordism `BordismB.sphere 1`.

## Main results

* `BordismB.preserves_sphereTwist`: a twist that vanishes near the pole preserves orientation.
-/

open Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace BordismB

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The identity from the unit sphere to the closed bordism made of it. -/
def toSphere : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 ≃ₘ^∞⟮𝓡 2, 𝓡∂ (1 + 1)⟯
    (sphere 1).carrier :=
  Manifold.OverHalfSpace.diffeomorph 2 _ ∞

/-- The twist of the sphere that turns the circle of latitude at height `t` by the angle `θ t`. -/
def sphereTwist (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) :
    (sphere 1).carrier ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯ (sphere 1).carrier :=
  (toSphere.symm.trans (Manifold.sphereAxisTwist θ hθ)).trans toSphere

/-- A twist that is the identity near the pole preserves orientation. -/
theorem preserves_sphereTwist {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (h : ∀ᶠ t in 𝓝 1, θ t = 0) :
    (sphere 1).orientation.Preserves (sphere 1).orientation (sphereTwist θ hθ) := by
  have h1 : (sphere 1).orientation.Preserves (Manifold.sphereOrientation 2) toSphere.symm :=
    (Manifold.ModelChange.preserves_equiv_symm
      (h := Manifold.chartAt_mem_source_expChart 2 _)
      (Manifold.contMDiffOn_expChart 2 1) (Manifold.contMDiffOn_expChart_symm 2 1)
      (Manifold.sphereOrientation 2) :)
  have h2 : (Manifold.sphereOrientation 2).Preserves (sphere 1).orientation toSphere :=
    (Manifold.ModelChange.preserves_equiv (h := Manifold.chartAt_mem_source_expChart 2 _)
      (Manifold.contMDiffOn_expChart 2 1) (Manifold.contMDiffOn_expChart_symm 2 1)
      (Manifold.sphereOrientation 2) :)
  have h3 : (Manifold.sphereOrientation 2).Preserves (Manifold.sphereOrientation 2)
      (Manifold.sphereAxisTwist θ hθ) :=
    Manifold.preserves_sphereAxisTwist hθ (x₀ := ⟨EuclideanSpace.single 0 1, by simp⟩)
      (by simpa using h.mono fun t ht => by rw [ht, Real.cos_zero])
  exact (h1.diffeomorph_trans h3).diffeomorph_trans h2

/-- Twists whose angles depend continuously on a parameter and the height are jointly continuous. -/
theorem continuous_sphereTwist {S : Type*} [TopologicalSpace S] {θ : S → ℝ → ℝ}
    (hθ : ∀ s, ContDiff ℝ ∞ (θ s)) (h : Continuous fun p : S × ℝ => θ p.1 p.2) :
    Continuous fun p : S × (sphere 1).carrier => sphereTwist (θ p.1) (hθ p.1) p.2 := by
  have hc (i : Fin 3) : Continuous fun p : S × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      p.2.1 i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (continuous_subtype_val.comp continuous_snd)
  have h0 : Continuous fun p : S × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      θ p.1 (p.2.1 0) := h.comp (continuous_fst.prodMk (hc 0))
  have h1 : Continuous fun p : S × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      Manifold.sphereAxisTwist (θ p.1) (hθ p.1) p.2 := by
    refine continuous_induced_rng.2 ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
    fin_cases i
    · exact hc 0
    · exact ((Real.continuous_cos.comp h0).mul (hc 1)).sub ((Real.continuous_sin.comp h0).mul (hc 2))
    · exact ((Real.continuous_sin.comp h0).mul (hc 1)).add ((Real.continuous_cos.comp h0).mul (hc 2))
  exact toSphere.continuous.comp (h1.comp
    (continuous_fst.prodMk (toSphere.symm.continuous.comp continuous_snd)))

/-- Twists whose angles depend smoothly on a parameter and the height are jointly smooth. -/
theorem contMDiff_sphereTwist {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {θ : V → ℝ → ℝ}
    (hθ : ∀ s, ContDiff ℝ ∞ (θ s)) (h : ContDiff ℝ ∞ fun p : V × ℝ => θ p.1 p.2) :
    ContMDiff (𝓘(ℝ, V).prod (𝓡∂ (1 + 1))) (𝓡∂ (1 + 1)) ∞
      fun p : V × (sphere 1).carrier => sphereTwist (θ p.1) (hθ p.1) p.2 := by
  have hp (i : Fin 3) : ContDiff ℝ ∞ fun p : V × EuclideanSpace ℝ (Fin 3) => p.2 i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
  have h0 : ContDiff ℝ ∞ fun p : V × EuclideanSpace ℝ (Fin 3) => θ p.1 (p.2 0) :=
    h.comp (contDiff_fst.prodMk (hp 0))
  have h1 : ContDiff ℝ ∞ fun p : V × EuclideanSpace ℝ (Fin 3) => Surface.axisTwist (θ p.1) p.2 := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · exact hp 0
    · exact (h0.cos.mul (hp 1)).sub (h0.sin.mul (hp 2))
    · exact (h0.sin.mul (hp 1)).add (h0.cos.mul (hp 2))
  have h2 : ContMDiff (𝓘(ℝ, V).prod (𝓡 2)) 𝓘(ℝ, V × EuclideanSpace ℝ (Fin 3)) ∞
      fun p : V × Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 => (p.1, p.2.1) :=
    contMDiff_fst.prodMk_space (contMDiff_coe_sphere.comp contMDiff_snd)
  have h3 : ContMDiff (𝓘(ℝ, V).prod (𝓡 2)) (𝓡 2) ∞
      fun p : V × Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 =>
        Manifold.sphereAxisTwist (θ p.1) (hθ p.1) p.2 :=
    (h1.contMDiff.comp h2).codRestrict_sphere fun p =>
      (Manifold.sphereAxisTwist (θ p.1) (hθ p.1) p.2).2
  have h4 : ContMDiff (𝓘(ℝ, V).prod (𝓡∂ (1 + 1))) (𝓘(ℝ, V).prod (𝓡 2)) ∞
      fun p : V × (sphere 1).carrier => (p.1, toSphere.symm p.2) :=
    contMDiff_fst.prodMk (toSphere.symm.contMDiff.comp contMDiff_snd)
  exact (toSphere.contMDiff.comp (h3.comp h4) :)

end BordismB
