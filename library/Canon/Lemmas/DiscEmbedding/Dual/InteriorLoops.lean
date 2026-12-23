/-
Closed curves in the interior of a manifold with boundary.
-/
import Canon.Lemmas.Manifold.InteriorPath
import Canon.Lemmas.Port.Topology.CircleMapLoop

/-!
# Loops in the interior of a manifold with boundary

A closed curve in the interior of a manifold with boundary which is null-homotopic in the manifold
is null-homotopic in the interior, since compact sets are pushed off the boundary.

## Main results

* `DiscEmbedding.nullhomotopic_circle_interior`: null curves are null in the interior.
-/

open scoped Manifold
open Set Manifold

namespace DiscEmbedding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I 1 M]

/-- A closed curve in the interior which is null-homotopic in the manifold is null-homotopic in
the interior. -/
theorem nullhomotopic_circle_interior (γ : C(Circle, ↥(I.interior M)))
    (hγ : ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥(I.interior M), M)).comp γ).Nullhomotopic) :
    γ.Nullhomotopic := by
  obtain ⟨P, P', hP, hP', h⟩ := exists_path_interior_homotopic (γ 1).2
    (p := Port.turnLoop.map (continuous_subtype_val.comp γ.continuous))
    (p' := (Path.refl (1 : Circle)).map (continuous_subtype_val.comp γ.continuous))
    (fun t => (γ (Port.turnLoop t)).2) (fun _ => (γ 1).2)
    (hγ.path_map_homotopic' Port.turnLoop (Path.refl 1))
  refine ⟨γ 1, ?_⟩
  convert Port.homotopic_circleCurve h using 1 <;> refine ContinuousMap.ext fun z => ?_ <;>
    obtain ⟨t, rfl⟩ := Port.surjective_exp_two_pi z <;> rw [Path.circleCurve_exp']
  · exact Subtype.ext (hP t).symm
  · exact Subtype.ext (hP' t).symm

end DiscEmbedding
