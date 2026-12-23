import Canon.Lemmas.ComplementaryLemmas.TransitiveSphere.Morphisms
import Mathlib.Analysis.Complex.Isometry

/-!
# The circle acting on the complex plane

The circle acts on the unit circle of `ℂ` simply transitively: the stabilizers are trivial.
-/

open OrthogonalEmbeddingSpace

noncomputable section

namespace ComplementaryLemmas.TransitiveSphere

/-- The representation of the circle on `ℂ` by multiplication. -/
abbrev rotationRep : GInnerProductSpace.{0, 0} Circle where
  carrier := ℂ
  act := rotation
  continuous_act _ := continuous_subtype_val.mul continuous_const

variable (v : Metric.sphere (0 : ℂ) 1)

/-- The circle acts transitively on the unit circle. -/
theorem exists_rotationRep_act_eq (w : rotationRep) (hw : ‖w‖ = 1) :
    ∃ g, rotationRep.act g v = w := by
  have hv : ‖(v : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.1 v.2
  refine ⟨⟨w / (v : ℂ), mem_sphere_zero_iff_norm.2 ?_⟩, div_mul_cancel₀ w ?_⟩
  · exact (norm_div _ _).trans ((congrArg₂ (· / ·) hw hv).trans (div_one 1))
  · exact norm_ne_zero_iff.1 (hv.trans_ne one_ne_zero)

variable {v}

/-- Only `1` fixes a unit vector. -/
theorem eq_one_of_mem_stabilizer (h : stabilizer rotationRep v) : h = 1 := by
  have hv : ‖(v : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.1 v.2
  have h1 : ((h : Circle) : ℂ) * (v : ℂ) = v := h.2
  exact Subtype.ext (Circle.ext ((mul_eq_right₀
    (norm_ne_zero_iff.1 (hv.trans_ne one_ne_zero))).1 h1))

/-- The stabilizer identifies no points of `O(L, W)`. -/
theorem eq_of_orbitRel_rotationRep {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {x y : OrthogonalEmbeddingSpace (complement rotationRep v) W}
    (h : orbitRel W (complementRep rotationRep v).act x y) : x = y := by
  obtain ⟨g, rfl⟩ := h
  rw [eq_one_of_mem_stabilizer g, map_one]
  induction x using OnePoint.rec <;> rfl

end ComplementaryLemmas.TransitiveSphere
