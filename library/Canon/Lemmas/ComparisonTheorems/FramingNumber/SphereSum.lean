/-
The tangent bundle of the sphere and its normal line.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.ChernSum
import Canon.Topology.VectorBundle.Trivialization
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The tangent bundle of the sphere is stably trivial

The tangent vectors at a point `x` of the unit sphere of a Euclidean space `V` and the multiples of
`x` make up `V`.  So the sum of the tangent bundle and a trivial line is trivial.

## Main result

* `ComparisonTheorems.FramingNumber.sphereSum`: the sum as a bundle pulled back from a point.
-/

open Bundle Metric Module
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.FramingNumber

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}
  [Fact (finrank ℝ V = n + 1)]

/-- The sum of a tangent vector of the sphere at `x` and a multiple of `x`. -/
def sphereSumFibre (x : sphere (0 : V) 1) : TangentSpace (𝓡 n) x × ℝ →ₗ[ℝ] V :=
  (mvfderiv (𝓡 n) (Subtype.val : sphere (0 : V) 1 → V) x).toLinearMap.coprod
    (LinearMap.toSpanSingleton ℝ V x.1)

/-- The tangent vectors at `x` and the multiples of `x` make up the Euclidean space. -/
theorem bijective_sphereSumFibre (x : sphere (0 : V) 1) :
    Function.Bijective (sphereSumFibre (n := n) x) := by
  have hi : Function.Injective (sphereSumFibre (n := n) x) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    let d := mvfderiv (𝓡 n) (Subtype.val : sphere (0 : V) 1 → V) x
    have h₀ : d v.1 + v.2 • x.1 = 0 := hv
    have h₁ : d v.1 ∈ (ℝ ∙ x.1)ᗮ := range_mvfderiv_subtypeVal (n := n) x ▸ ⟨v.1, rfl⟩
    have h₂ : v.2 = 0 := by
      have h := congrArg (inner ℝ x.1) h₀
      rw [inner_add_right, Submodule.mem_orthogonal_singleton_iff_inner_right.1 h₁, zero_add,
        inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, inner_zero_right] at h
      simpa using h
    rw [h₂, zero_smul, add_zero] at h₀
    exact Prod.ext (injective_mvfderiv_subtypeVal_sphere x (h₀.trans (map_zero _).symm)) h₂
  have : FiniteDimensional ℝ (TangentSpace (𝓡 n) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ n
  have h : finrank ℝ (TangentSpace (𝓡 n) x) = n := finrank_euclideanSpace_fin
  refine ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hi⟩
  rw [finrank_prod, h, finrank_self, Fact.out (p := finrank ℝ V = n + 1)]

variable (V n) in
/-- **The tangent bundle of the sphere** and a trivial line have a trivial sum. -/
def sphereSum : BundleMap ℝ (EuclideanSpace ℝ (Fin n) × ℝ)
    ((fun x : sphere (0 : V) 1 => TangentSpace (𝓡 n) x) ×ᵇ Trivial (sphere (0 : V) 1) ℝ)
    V (Trivial Unit V) where
  baseMap _ := ()
  fiberEquiv x := LinearEquiv.ofBijective (sphereSumFibre x) (bijective_sphereSumFibre x)
  continuous_toFun := by
    refine (Trivial.isInducing_toProd Unit _).continuous_iff.2 (continuous_const.prodMk ?_)
    have h : Continuous fun v : TangentBundle (𝓡 n) (sphere (0 : V) 1) =>
        mvfderiv (𝓡 n) (Subtype.val : sphere (0 : V) 1 → V) v.proj v.snd :=
      continuous_snd.comp ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, V)).continuous.comp
        ((contMDiff_coe_sphere (m := 1)).continuous_tangentMap le_rfl))
    exact (h.comp (sumFst _ _ _ _).continuous).add
      ((continuous_snd.comp ((Trivial.homeomorphProd _ ℝ).continuous.comp
        (sumSnd _ _ _ _).continuous)).smul
          (continuous_subtype_val.comp (FiberBundle.continuous_proj _ _)))

end ComparisonTheorems.FramingNumber
