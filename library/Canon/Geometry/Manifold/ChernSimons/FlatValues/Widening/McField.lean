import Canon.Geometry.Manifold.ChernSimons.FlatValues.Widening.QuatTrace
import Canon.Topology.ThreeManifold.SphereOrientation
import Mathlib.Analysis.Quaternion

open scoped Quaternion Manifold ContDiff
open ThreeSphere

namespace ChernSimons.FlatValuesS3

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The conjugation `q ↦ q̄` of `ℍ`, as a continuous `ℝ`-linear map. -/
noncomputable def starQ : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap
    { toFun := star
      map_add' := star_add
      map_smul' := fun c q ↦ by ext <;> simp }

/-- `ℝ⁴ → ℍ`, `v ↦ v₀ + v₁ i + v₂ j + v₃ k`, as a continuous linear map. -/
noncomputable def toQuat : E4 →L[ℝ] ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap
    ((QuaternionAlgebra.linearEquivTuple (-1 : ℝ) 0 (-1)).symm.toLinearMap ∘ₗ
      (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).toLinearMap)

/-- The coordinates of a quaternion in `1, i, j, k` over `√2`, as a continuous linear map `ℍ → ℝ⁴`. -/
noncomputable def quatCoords : ℍ[ℝ] →L[ℝ] (Fin 4 → ℝ) :=
  LinearMap.toContinuousLinearMap quatGaugeTrace.basis.equivFun.toLinearMap

/-- A quaternion is the sum of its coordinates times the generators of `quatGaugeTrace`. -/
theorem sum_quatCoords (q : ℍ[ℝ]) : ∑ a, quatCoords q a • quatGaugeTrace.basis a = q :=
  quatGaugeTrace.basis.sum_equivFun q

/-- The Maurer–Cartan field `g⁻¹ dg` on `S³`: at `x`, `u ↦` the coordinates of
`x̄ · dι_x(u)` in `1, i, j, k` over `√2`, where `dι_x = ThreeSphere.J x` is the derivative of the inclusion of
the sphere in `ℝ⁴`, read in the chart at `x`. -/
noncomputable def mcField : ∀ x : S3, TangentSpace (𝓡 3) x →L[ℝ] (Fin 4 → ℝ) := fun x ↦
  quatCoords ∘L (ContinuousLinearMap.mul ℝ ℍ[ℝ] (star (toQuat x))) ∘L toQuat ∘L J x

/-- The value of `mcField` in `ℍ`: `Σ_a A_x(u)_a e_a = x̄ · dι_x(u)`. -/
theorem sum_mcField (x : S3) (u : TangentSpace (𝓡 3) x) :
    ∑ a, mcField x u a • quatGaugeTrace.basis a = star (toQuat x) * toQuat (J x u) :=
  sum_quatCoords _

/-- The map `(p, w) ↦ coordinates of p̄ w` on `ℝ⁴ × ℝ⁴` is smooth. -/
theorem contDiff_mcAux :
    ContDiff ℝ ∞ (fun p : E4 × E4 ↦ quatCoords (star (toQuat p.1) * toQuat p.2)) := by
  have h1 : ContDiff ℝ ∞ (fun p : E4 × E4 ↦ star (toQuat p.1)) :=
    (starQ.contDiff.comp (toQuat.contDiff.comp contDiff_fst))
  have h2 : ContDiff ℝ ∞ (fun p : E4 × E4 ↦ toQuat p.2) := toQuat.contDiff.comp contDiff_snd
  exact quatCoords.contDiff.comp (h1.mul h2)

/-- The Maurer–Cartan field is smooth on the tangent bundle of `S³` (the first clause of
`IsFlatField`). -/
theorem contMDiff_mcField :
    ContMDiff (𝓡 3).tangent 𝓘(ℝ, Fin 4 → ℝ) ∞
      (fun v : TangentBundle (𝓡 3) S3 ↦ mcField v.1 v.2) := by
  have hc : ContMDiff (𝓡 3) 𝓘(ℝ, E4) ω (Subtype.val : S3 → E4) := contMDiff_coe_sphere
  have ht : ContMDiff (𝓡 3).tangent 𝓘(ℝ, E4).tangent ∞
      (tangentMap (𝓡 3) 𝓘(ℝ, E4) (Subtype.val : S3 → E4)) :=
    hc.contMDiff_tangentMap le_top
  have hh : ContMDiff 𝓘(ℝ, E4).tangent (𝓘(ℝ, E4).prod 𝓘(ℝ, E4)) ∞
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E4)) :=
    contMDiff_tangentBundleModelSpaceHomeomorph
  have hp : ContMDiff (𝓘(ℝ, E4).prod 𝓘(ℝ, E4)) 𝓘(ℝ, E4 × E4) ∞
      (𝓘(ℝ, E4).prod 𝓘(ℝ, E4) : E4 × E4 → E4 × E4) :=
    (𝓘(ℝ, E4).prod 𝓘(ℝ, E4)).contMDiff
  have hF : ContMDiff 𝓘(ℝ, E4 × E4) 𝓘(ℝ, Fin 4 → ℝ) ∞
      (fun p : E4 × E4 ↦ quatCoords (star (toQuat p.1) * toQuat p.2)) :=
    contMDiff_iff_contDiff.mpr contDiff_mcAux
  have heq : ∀ v : TangentBundle (𝓡 3) S3,
      (fun p : E4 × E4 ↦ quatCoords (star (toQuat p.1) * toQuat p.2))
        ((𝓘(ℝ, E4).prod 𝓘(ℝ, E4) : E4 × E4 → E4 × E4)
          (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E4)
            (tangentMap (𝓡 3) 𝓘(ℝ, E4) (Subtype.val : S3 → E4) v))) =
      mcField v.1 v.2 := fun v ↦ rfl
  exact (hF.comp (hp.comp (hh.comp ht))).congr heq

end ChernSimons.FlatValuesS3
