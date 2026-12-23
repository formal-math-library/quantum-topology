import Canon.Topology.VectorBundle.Trivialization
import Canon.Topology.VectorBundle.Classical.Examples

open Bundle
open scoped InnerProductSpace

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)
local notation "𝕊" n:max => Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 : ℝ)

noncomputable section

namespace HT.Witnesses.S3Frame

def quatField (i : Fin 3) (x : 𝔼 (3 + 1)) : 𝔼 (3 + 1) :=
  ![!₂[-x 1, x 0, -x 3, x 2], !₂[-x 2, x 3, x 0, -x 1], !₂[-x 3, -x 2, x 1, x 0]] i

theorem continuous_quatField (i : Fin 3) : Continuous (quatField i) := by
  unfold quatField
  fun_prop

theorem quatField_mem (i : Fin 3) (x : 𝕊 3) :
    quatField i (x : 𝔼 (3 + 1)) ∈ sphereTangentSpace 3 x := by
  show _ ∈ (ℝ ∙ (x : 𝔼 (3 + 1)))ᗮ
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, EuclideanSpace.inner_eq_star_dotProduct]
  fin_cases i <;> simp [quatField, dotProduct, Fin.sum_univ_succ] <;> ring

theorem quatField_orthonormal (x : 𝕊 3) :
    Orthonormal ℝ fun i => quatField i (x : 𝔼 (3 + 1)) := by
  have h1 : ⟪(x : 𝔼 (3 + 1)), (x : 𝔼 (3 + 1))⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
  simp [dotProduct, Fin.sum_univ_succ] at h1
  rw [orthonormal_iff_ite]
  intro i j
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  fin_cases i <;> fin_cases j <;> simp [quatField, dotProduct, Fin.sum_univ_succ] <;>
    first
      | ring1
      | linear_combination h1

def quatSection (i : Fin 3) (x : 𝕊 3) : SphereTangent 3 x :=
  (⟨quatField i (x : 𝔼 (3 + 1)), quatField_mem i x⟩ : sphereTangentSpace 3 x)

theorem threeSphere_frame : IsNowhereDependent ℝ (𝔼 3) (E := SphereTangent 3) quatSection where
  continuous_section i := by
    refine continuous_induced_rng.2 ?_
    exact (Trivial.homeomorphProd (𝕊 3) (𝔼 (3 + 1))).symm.continuous.comp
      (continuous_id.prodMk ((continuous_quatField i).comp continuous_subtype_val))
  linearIndependent x :=
    LinearIndependent.of_comp (sphereTangentSpace 3 x).subtype
      (quatField_orthonormal x).linearIndependent

end HT.Witnesses.S3Frame
