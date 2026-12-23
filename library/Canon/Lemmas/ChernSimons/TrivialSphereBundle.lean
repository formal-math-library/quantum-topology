/-
The bundle of the trivial group on the sphere, with a cylinder of phase `i`.
-/
import Canon.ChernSimons.Classical.SurfaceBundle
import Canon.ChernSimons.Classical.Line
import Canon.Lemmas.ChernSimons.EdgeCochain
import Canon.Lemmas.ChernSimons.TrivialFields
import Canon.Lemmas.Manifold.SphereConnected

/-!
# The trivial group on the sphere

## Main results

* `ChernSimons.SphereBundle.exists_path_phase_I`: for suitable universal data a path of
  classifying maps over the sphere has phase `i`.
-/

open Bundle MulOpposite Set
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.SphereBundle

open ChernSimons.TrivialGroup

attribute [local instance] charts lieGroup Manifold.connectedSpace_sphere

variable [MulAction Unit Unit]

/-- The two-sphere. -/
abbrev sphere : BordismB.ClosedOrientedManifold 2 where
  carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  orientation := Manifold.sphereOrientation 2

/-- The bundle of the trivial group on the sphere. -/
@[reducible] def sphereBundle : SurfaceBundle (𝓡 0) Unit :=
  { surface := sphere
    EQ := EuclideanSpace ℝ (Fin 2)
    HQ := EuclideanSpace ℝ (Fin 2)
    IQ := 𝓡 2
    bundle := bundle sphere.carrier
    isSmooth := isSmooth sphere.carrier (𝓡 2) }

/-- Its connection. -/
def sphereConnection : sphereBundle.Connection :=
  ⟨0, isConnection sphere.carrier (𝓡 2)⟩

/-- For suitable universal data a path of classifying maps over the sphere
has phase `i`. -/
theorem exists_path_phase_I :
    ∃ (a : ℝ) (K : ℝ × sphereBundle.bundle.E → ℝ)
      (hk : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ K)
      (y : Manifold.SmoothFundamentalCycle sphereBundle.surface.orientation 2),
      PrincipalBundle.IsConnectionFamily 𝓘(ℝ, ℝ) (data a).connection sphereConnection.1 K ∧
        (data a).cylinderPhase (k := K) hk y.chain = Complex.I := by
  obtain ⟨c, hc⟩ := Manifold.exists_smooth_fundamentalCycle_sphere_two
  obtain ⟨τ, h0, h1⟩ := Manifold.exists_smoothSimplex_antipodal
  have : IsManifold (𝓡 2) 1 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    IsManifold.of_le (n := ∞) (by decide)
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ := fun q => q.1 0
  have hg : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ g :=
    ((EuclideanSpace.proj (0 : Fin 3)).contDiff.contMDiff).comp contMDiff_coe_sphere
  have hd : vertexSum g (Manifold.chainBoundary 2 (Finsupp.single τ 1)) ≠ 0 := by
    have hv : ∀ i : Fin 4, (τ.comap i.succAbove).1 (stdSimplex.vertex 0) =
        τ.1 (stdSimplex.vertex (i.succAbove 0)) := fun i =>
      congrArg τ.1 (stdSimplex.map_vertex _ _)
    rw [Manifold.chainBoundary_single]
    simp only [map_sum, map_smul, Finsupp.linearCombination_single, one_smul, hv]
    simp [Fin.succAbove, Fin.sum_univ_succ, g, h0, h1]
    norm_num
  obtain ⟨y, hy⟩ : ∃ y : Manifold.SmoothFundamentalCycle (Manifold.sphereOrientation 2) 2,
      vertexSum g y.chain ≠ 0 := by
    by_cases hz : vertexSum g c = 0
    · refine ⟨⟨_, Manifold.isFundamentalCycle_add_chainBoundary (n := 1) hc
        (Finsupp.single τ 1)⟩, ?_⟩
      rwa [map_add, hz, zero_add]
    · exact ⟨⟨c, hc⟩, hz⟩
  have hk : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
      fun z : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => z.1 * g z.2 :=
    contMDiff_fst.mul (hg.comp contMDiff_snd)
  refine ⟨1 / 4 / vertexSum g y.chain, fun z => z.1 * g z.2, hk, y,
    ⟨hk, fun _ _ _ => rfl,
      fun _ => ContinuousLinearMap.ext fun _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0))
        _ _⟩, ?_⟩
  show ((AddCircle.toCircle ((edgeCochain _ _ : ℝ) : AddCircle (1 : ℝ)) : Circle) : ℂ) = _
  erw [edgeCochain_cylinder _ hk y.chain]
  rw [AddCircle.toCircle_apply_mk, div_one,
    show (fun q => (1 : ℝ) * g q) = g by funext q; rw [one_mul],
    show vertexSum (fun q => (0 : ℝ) * g q) y.chain = 0 by
      simp [Finsupp.linearCombination_apply],
    sub_zero, div_mul_cancel₀ _ hy, Circle.coe_exp,
    show (((2 * Real.pi * (1 / 4) : ℝ) : ℂ) * Complex.I) = (Real.pi / 2 : ℂ) * Complex.I by
      push_cast; ring]
  exact Complex.exp_pi_div_two_mul_I

end ChernSimons.SphereBundle
