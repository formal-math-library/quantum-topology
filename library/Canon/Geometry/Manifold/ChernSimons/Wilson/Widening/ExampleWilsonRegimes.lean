import Canon.Geometry.Manifold.ChernSimons.Wilson
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

open MeasureTheory Set Complex
open scoped Manifold ContDiff Real

noncomputable section

namespace ChernSimons.WilsonRegimes

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem geometricAction_nilpotent_shear :
    (∃ g : ℝ → (⊤ : Subgroup (GL (Fin 2) ℂ)),
      ∀ t : ℝ, ((g t : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = !![1, (t : ℂ); 1, 1 + (t : ℂ)]) ∧
    ∀ g : ℝ → (⊤ : Subgroup (GL (Fin 2) ℂ)),
      (∀ t : ℝ, ((g t : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
        !![1, (t : ℂ); 1, 1 + (t : ℂ)]) →
        geometricAction !![0, 1; 0, 0] g 0 1 = -1 := by
  refine ⟨⟨fun t ↦ ⟨⟨!![1, (t : ℂ); 1, 1 + (t : ℂ)], !![1 + (t : ℂ), -(t : ℂ); -1, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; ring⟩,
    Subgroup.mem_top _⟩, fun t ↦ rfl⟩, ?_⟩
  intro g hg
  have hd : ∀ t : ℝ, deriv (fun s ↦ ((g s : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)) t =
      !![0, 1; 0, 1] := by
    intro t
    have hf : (fun s ↦ ((g s : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)) =
        fun s : ℝ ↦ !![(1 : ℂ), 0; 1, 1] + s • !![(0 : ℂ), 1; 0, 1] := by
      funext s
      rw [hg s]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [hf]
    exact (HasDerivAt.const_add _ (HasDerivAt.smul_const (hasDerivAt_id t) _)).deriv.trans
      (one_smul ℝ _)
  have hi : ∀ t : ℝ, ((((g t)⁻¹ : (⊤ : Subgroup (GL (Fin 2) ℂ))) : GL (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) = !![1 + (t : ℂ), -(t : ℂ); -1, 1] := by
    intro t
    rw [Subgroup.coe_inv]
    apply Units.inv_eq_of_mul_eq_one_right
    rw [hg t]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have ht : ∀ t : ℝ,
      (!![(0 : ℂ), 1; 0, 0] * !![0, 1; 0, 1] * !![1 + (t : ℂ), -(t : ℂ); -1, 1]).trace = -1 := by
    intro t
    simp [Matrix.trace_fin_two]
  simp only [geometricAction, hd, hi, ht]
  simp

section Loop
variable {n : Type*} [Fintype n] [DecidableEq n]
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] (σ : HQFT.ManifoldOrientation (𝓡 2) S)

end Loop
