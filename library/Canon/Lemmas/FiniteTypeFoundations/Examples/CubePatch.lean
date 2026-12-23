/-
The open box under the patch of the top as an oriented piece of the cube.
-/
import Canon.Lemmas.FiniteTypeFoundations.Examples.CubeCobordism
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.TrivialYGraph

/-!
# The open box in the cube

Moving each point of three-space to the nearest point of the cube restricts to the inclusion of
the half-open box under the patch, which is therefore a patch of the cube; so the inclusion of
the open box is an open embedding into the interior which keeps the orientations.

## Main definitions and results

* `FiniteTypeFoundations.cubeClamp`, `FiniteTypeFoundations.cubeRetraction`.
* `FiniteTypeFoundations.isPatch_cubeRetraction`.
* `FiniteTypeFoundations.openBox_oriented_cubeRetraction`.
-/

open AlgebraicTopology Set Topology TopManifold
open scoped Manifold

noncomputable section

namespace FiniteTypeFoundations

open LocalDegree

/-- The nearest point of the cube. -/
def cubeClamp (q : Space) : Space := WithLp.toLp 2 fun i => max (-1) (min 1 (q i))

/-- The nearest point is continuous. -/
theorem continuous_cubeClamp : Continuous cubeClamp := by
  unfold cubeClamp
  fun_prop

/-- It lies in the cube. -/
theorem cubeClamp_mem (q : Space) : cubeClamp q ∈ standardCube := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [cubeClamp, abs_le]

/-- It fixes the cube. -/
theorem cubeClamp_of_mem {q : Space} (h : q ∈ standardCube) : cubeClamp q = q := by
  ext i
  have h1 : |q i| ≤ 1 := by
    fin_cases i
    exacts [h.1, h.2.1, h.2.2]
  rw [abs_le] at h1
  simp [cubeClamp, h1.1, h1.2]

/-- The inclusion of three-space in the cube, with a value outside. -/
def cubeRetraction (q : Space) : standardCube :=
  ⟨cubeClamp q, cubeClamp_mem q⟩

/-- It is the inclusion on the half-open box, an open embedding there, and extends the
parametrisation. -/
theorem isPatch_cubeRetraction : IsPatch cubeParam cubeRetraction := by
  have hsub : patchBox ⊆ standardCube := fun q hq =>
    ⟨(abs_lt.2 ⟨hq.1.1, hq.1.2⟩).le, (abs_lt.2 ⟨by linarith [hq.2.1.1], hq.2.1.2⟩).le,
      abs_le.2 ⟨by linarith [hq.2.2.1], hq.2.2.2⟩⟩
  have heq : patchBox.domRestrict cubeRetraction = inclusion hsub :=
    funext fun q => Subtype.ext (cubeClamp_of_mem (hsub q.2))
  refine ⟨(continuous_cubeClamp.subtype_mk _).continuousOn, ?_, fun p q _ hpq => ?_⟩
  · rw [heq]
    refine ⟨IsEmbedding.inclusion hsub, ?_⟩
    have : range (inclusion hsub) = Subtype.val ⁻¹'
        {q : Space | q 0 ∈ Ioo (-1) 1 ∧ q 1 ∈ Ioo (1 / 2) 1 ∧ 0 < q 2} := by
      rw [range_inclusion]
      ext x
      exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩,
        fun h => ⟨h.1, h.2.1, h.2.2, (abs_le.1 x.2.2.2).2⟩⟩
    rw [this]
    exact ((isOpen_Ioo.preimage (continuous_coord 0)).inter
      ((isOpen_Ioo.preimage (continuous_coord 1)).inter
        (isOpen_lt continuous_const (continuous_coord 2)))).preimage continuous_subtype_val
  · exact Subtype.ext (hpq.trans (cubeClamp_of_mem (hsub q.2)).symm)

/-- The open box lies in the interior of the cube, with the orientation of the cube. -/
theorem openBox_oriented_cubeRetraction :
    IsOpenEmbedding (fun w : openBox => cubeRetraction (w : Space)) ∧ ∀ w : openBox,
      ∃ (hg : ContinuousOn ((fun w : openBox => cubeRetraction (w : Space)) ∘
          (extChartAt (𝓡 3) w).symm) (extChartAt (𝓡 3) w).target)
        (h : cubeRetraction (w : Space) ∈
          TopManifold.manifoldInterior 3 cubeCobordism.carrier),
        HasSimplexClass hg (cubeRetraction (w : Space))
          (Orientation.reindex ℝ Space (finCongr finrank_euclideanSpace_fin)
            (boxOrientation.toFun w))
          ((homologyAlong.map ℤ
            (Subtype.val :
              TopManifold.manifoldInterior 3 cubeCobordism.carrier → cubeCobordism.carrier)
            continuous_subtype_val Subtype.val_injective ⟨cubeRetraction (w : Space), h⟩ 3).hom
              (cubeCobordism.orientation.toFun ⟨cubeRetraction (w : Space), h⟩).val) := by
  obtain ⟨ψ, hψ, hc⟩ :=
    preservesBoundaryOrientation_iff.1 cubeCobordism.preservesBoundaryOrientation
  have hM := cubeCobordism.isTopologicalManifold
  obtain ⟨hemb, hor⟩ := cubeCobordism.box_of_patch (hψ := isPatch_cubeRetraction.continuousOn)
    isPatch_cubeRetraction.isOpenEmbedding fun q hq h2 => by
      have hqi : q ∈ patchInterior := ⟨hq.1, hq.2.1, hq.2.2.1, h2⟩
      have hint := isPatch_cubeRetraction.mapsTo_interior hqi
      refine ⟨hint, ?_⟩
      rw [localClass_eq cubeCobordism.orientation ⟨_, hint⟩]
      exact (hasSimplexClass_iff_carries isPatch_cubeRetraction.continuousOn
        isPatch_cubeRetraction.injOn isOpen_patchInterior patchInterior_subset hqi _).2
        (isPatch_cubeRetraction.carries_of_carries hψ hM
          (isFamilyOn_localClass cubeCobordism.orientation hM) hc hqi)
  exact ⟨hemb, hor⟩

end FiniteTypeFoundations

end
