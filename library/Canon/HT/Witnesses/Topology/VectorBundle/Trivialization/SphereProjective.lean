import Canon.Topology.VectorBundle.Trivialization
import Canon.Topology.VectorBundle.Classical.Examples

open Bundle Projectivization
open scoped InnerProductSpace

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)
local notation "𝕊" n:max => Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 : ℝ)

noncomputable section

namespace HT.Witnesses.SphereProj

def fiberLin (n : ℕ) (x : 𝕊 n) :
    SphereTangent n x →ₗ[ℝ]
      ProjectiveTangent n (mk ℝ (x : 𝔼 (n + 1)) (ne_zero_of_mem_unit_sphere x)) where
  toFun v := ⟨(innerₛₗ ℝ (x : 𝔼 (n + 1))).smulRight (Subtype.val v : 𝔼 (n + 1)),
    fun w => ⟨Submodule.smul_mem _ _ (Subtype.property (v : sphereTangentSpace n x)), fun hw => by
      simp only [LinearMap.smulRight_apply, innerₛₗ_apply_apply,
        Submodule.mem_orthogonal_singleton_iff_inner_right.1 hw, zero_smul]⟩⟩
  map_add' a b := by
    apply Subtype.ext
    apply LinearMap.ext
    intro w
    exact smul_add _ _ _
  map_smul' c a := by
    apply Subtype.ext
    apply LinearMap.ext
    intro w
    exact smul_comm _ _ _

theorem fiberLin_injective (n : ℕ) (x : 𝕊 n) : Function.Injective (fiberLin n x) := by
  intro a b hab
  have h := LinearMap.congr_fun (congrArg Subtype.val hab) (x : 𝔼 (n + 1))
  change ⟪(x : 𝔼 (n + 1)), (x : 𝔼 (n + 1))⟫_ℝ • (Subtype.val a : 𝔼 (n + 1)) =
    ⟪(x : 𝔼 (n + 1)), (x : 𝔼 (n + 1))⟫_ℝ • (Subtype.val b : 𝔼 (n + 1)) at h
  rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, one_smul, one_smul] at h
  exact Subtype.ext h

theorem fiberLin_surjective (n : ℕ) (x : 𝕊 n) : Function.Surjective (fiberLin n x) := by
  intro f
  have hx : ⟪(x : 𝔼 (n + 1)), (x : 𝔼 (n + 1))⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
  have hf : ∀ w, (f : 𝔼 (n + 1) →ₗ[ℝ] 𝔼 (n + 1)) w ∈
      (mk ℝ (x : 𝔼 (n + 1)) (ne_zero_of_mem_unit_sphere x)).submoduleᗮ ∧
      (w ∈ (mk ℝ (x : 𝔼 (n + 1)) (ne_zero_of_mem_unit_sphere x)).submoduleᗮ →
        (f : 𝔼 (n + 1) →ₗ[ℝ] 𝔼 (n + 1)) w = 0) := f.2
  refine ⟨(⟨(f : 𝔼 (n + 1) →ₗ[ℝ] 𝔼 (n + 1)) x, (hf x).1⟩ : sphereTangentSpace n x), ?_⟩
  apply Subtype.ext
  apply LinearMap.ext
  intro w
  have hw : w - ⟪(x : 𝔼 (n + 1)), w⟫_ℝ • (x : 𝔼 (n + 1)) ∈
      (mk ℝ (x : 𝔼 (n + 1)) (ne_zero_of_mem_unit_sphere x)).submoduleᗮ := by
    rw [submodule_mk, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
      real_inner_smul_right, hx, mul_one, sub_self]
  have h0 := (hf _).2 hw
  rw [map_sub, map_smul, sub_eq_zero] at h0
  change ⟪(x : 𝔼 (n + 1)), w⟫_ℝ • (f : 𝔼 (n + 1) →ₗ[ℝ] 𝔼 (n + 1)) x =
    (f : 𝔼 (n + 1) →ₗ[ℝ] 𝔼 (n + 1)) w
  exact h0.symm

def tangentMap (n : ℕ) :
    BundleMap ℝ (𝔼 n) (SphereTangent n) (𝔼 n) (ProjectiveTangent n) where
  baseMap x := mk ℝ (x : 𝔼 (n + 1)) (ne_zero_of_mem_unit_sphere x)
  fiberEquiv x :=
    LinearEquiv.ofBijective (fiberLin n x) ⟨fiberLin_injective n x, fiberLin_surjective n x⟩
  continuous_toFun := by
    refine Continuous.congr (continuous_coinduced_rng (f := sphereTangentToProjective n))
      fun p => ?_
    obtain ⟨x, v⟩ := p
    have hv : ⟪(x : 𝔼 (n + 1)), (Subtype.val v : 𝔼 (n + 1))⟫_ℝ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.1
        (Subtype.property (v : sphereTangentSpace n x))
    have hsnd : (sphereTangentToProjective n ⟨x, v⟩).snd = fiberLin n x v := by
      apply Subtype.ext
      apply LinearMap.ext
      intro w
      show ⟪(x : 𝔼 (n + 1)), w⟫_ℝ • ((Subtype.val v : 𝔼 (n + 1)) -
          ⟪(x : 𝔼 (n + 1)), (Subtype.val v : 𝔼 (n + 1))⟫_ℝ • (x : 𝔼 (n + 1))) =
        ⟪(x : 𝔼 (n + 1)), w⟫_ℝ • (Subtype.val v : 𝔼 (n + 1))
      rw [hv, zero_smul, sub_zero]
    exact congrArg (TotalSpace.mk' (𝔼 n) (E := ProjectiveTangent n)
      (mk ℝ (x : 𝔼 (n + 1)) (ne_zero_of_mem_unit_sphere x))) hsnd

def tangentMapTwo : BundleMap ℝ (𝔼 2) (SphereTangent 2) (𝔼 2) (ProjectiveTangent 2) :=
  tangentMap 2

end HT.Witnesses.SphereProj
