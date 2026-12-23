/-
The extension of a continuous seminorm to the completion of a topological vector space.
-/
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Algebra.GroupCompletion
import Mathlib.Topology.Algebra.UniformMulAction

/-!
# Seminorms on the completion of a topological vector space

A continuous seminorm `p` on a topological vector space `X` extends by continuity to a seminorm
on the completion of `X`.  If the topology of `X` is defined by a family of seminorms, the
topology of the completion is defined by the family of their extensions: the completion of a
locally convex space is a locally convex space.
-/

namespace Seminorm

open UniformSpace

variable {𝕜 X : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X] [UniformSpace X]
  [IsUniformAddGroup X] [UniformContinuousConstSMul 𝕜 X]

/-- The extension by continuity of a continuous seminorm to the completion. -/
noncomputable def completion (p : Seminorm 𝕜 X) (hp : Continuous p) :
    Seminorm 𝕜 (Completion X) :=
  have hu : UniformContinuous p := Seminorm.uniformContinuous_of_continuousAt_zero hp.continuousAt
  Seminorm.of (Completion.extension p)
    (fun a b => Completion.induction_on₂ a b
      (isClosed_le (Completion.continuous_extension.comp continuous_add)
        ((Completion.continuous_extension.comp continuous_fst).add
          (Completion.continuous_extension.comp continuous_snd)))
      fun x y => by
        rw [← Completion.coe_add, Completion.extension_coe hu, Completion.extension_coe hu,
          Completion.extension_coe hu]
        exact map_add_le_add p x y)
    (fun c a => Completion.induction_on a
      (isClosed_eq (Completion.continuous_extension.comp (continuous_const_smul c))
        (continuous_const.mul Completion.continuous_extension))
      fun x => by
        rw [← Completion.coe_smul, Completion.extension_coe hu, Completion.extension_coe hu,
          map_smul_eq_mul])

/-- The extension of a continuous seminorm takes its values on the image of the space. -/
theorem completion_coe (p : Seminorm 𝕜 X) (hp : Continuous p) (x : X) :
    p.completion hp (x : Completion X) = p x :=
  Completion.extension_coe
    (Seminorm.uniformContinuous_of_continuousAt_zero hp.continuousAt) x

/-- The extension of a continuous seminorm is continuous. -/
theorem continuous_completion (p : Seminorm 𝕜 X) (hp : Continuous p) :
    Continuous (p.completion hp) :=
  Completion.continuous_extension

end Seminorm

namespace WithSeminorms

open scoped Topology

open UniformSpace

/-- If a family of seminorms defines the topology of a topological vector space, the family of
their extensions defines the topology of its completion. -/
theorem completion {𝕜 X ι : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [UniformSpace X] [IsUniformAddGroup X] [UniformContinuousConstSMul 𝕜 X]
    {p : SeminormFamily 𝕜 X ι} (hp : WithSeminorms p) :
    WithSeminorms (fun i => (p i).completion (hp.continuous_seminorm i) :
      SeminormFamily 𝕜 (Completion X) ι) := by
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf]
  refine le_antisymm (le_iInf fun i => ?_) ?_
  · have h := ((p i).continuous_completion (hp.continuous_seminorm i)).tendsto 0
    rw [map_zero] at h
    exact h.le_comap
  · intro W hW
    rw [← Completion.coe_zero] at hW
    obtain ⟨⟨s, r⟩, hr, hsW⟩ :=
      (hp.hasBasis_zero_ball.hasBasis_of_isDenseInducing
        Completion.isDenseInducing_coe).mem_iff.mp hW
    simp only at hr hsW
    have hmem : (⋂ i ∈ s, {y : Completion X |
        (p i).completion (hp.continuous_seminorm i) y < r}) ∈
        ⨅ i, (𝓝 (0 : ℝ)).comap ((p i).completion (hp.continuous_seminorm i)) := by
      refine (Filter.biInter_finset_mem s).mpr fun i _ => Filter.mem_iInf_of_mem i ?_
      exact ⟨Set.Iio r, Iio_mem_nhds hr, fun y hy => hy⟩
    refine Filter.mem_of_superset hmem (Set.Subset.trans ?_ hsW)
    have hopen : IsOpen (⋂ i ∈ s, {y : Completion X |
        (p i).completion (hp.continuous_seminorm i) y < r}) :=
      isOpen_biInter_finset fun i _ =>
        isOpen_lt ((p i).continuous_completion (hp.continuous_seminorm i)) continuous_const
    refine (Completion.denseRange_coe.open_subset_closure_inter hopen).trans
      (closure_mono ?_)
    rintro _ ⟨hy, x, rfl⟩
    refine ⟨x, ?_, rfl⟩
    rw [Seminorm.ball_finset_sup_eq_iInter _ _ _ hr]
    simp only [Set.mem_iInter, Seminorm.mem_ball_zero] at hy ⊢
    intro i hi
    simpa [Seminorm.completion_coe] using hy i hi

end WithSeminorms
