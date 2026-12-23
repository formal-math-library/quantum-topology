/-
The words of generators of a splitting and the loops they stand for.
-/
import Canon.Bridge.Proofs.Gauge.SplittingTorsion.Basics
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.MarkingGroup

/-!
# Words of generators of a splitting

The words of the surface generators stand in the group of the manifold for the surface loops,
and they generate the two free groups.

* `Gauge.SplittingTorsion.SplittingGenerators.loop`: the surface generators in the manifold.
* `Gauge.SplittingTorsion.SplittingGenerators.surjective_lift_leftWord`,
  `Gauge.SplittingTorsion.SplittingGenerators.surjective_lift_rightWord`.
-/

open Set Topology Function FundamentalGroup
open scoped Manifold

noncomputable section

namespace Gauge.SplittingTorsion.SplittingGenerators

variable {M : Type*} [TopologicalSpace M] {g : ℕ} {U V : Set M} (S : SplittingGenerators g U V)

/-- A surface generator as a loop of the manifold. -/
def loop (j : Fin g × Fin 2) : FundamentalGroup M S.base :=
  FundamentalGroup.map (inclSurface U V) S.base (S.generator j)

/-- The left word of a surface generator stands for its loop. -/
theorem leftLoops_leftWord (j : Fin g × Fin 2) : S.leftLoops (S.leftWord j) = S.loop j := by
  have h := DFunLike.congr_fun S.leftLoops_comp_lift_leftWord (FreeGroup.of j)
  simpa [loop] using h

/-- The right word of a surface generator stands for its loop. -/
theorem rightLoops_rightWord (j : Fin g × Fin 2) : S.rightLoops (S.rightWord j) = S.loop j := by
  have h := DFunLike.congr_fun S.rightLoops_comp_lift_rightWord (FreeGroup.of j)
  simpa [loop] using h

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The left words generate. -/
theorem surjective_lift_leftWord : Surjective (FreeGroup.lift S.leftWord) := by
  rw [lift_leftWord]
  exact (S.freeLeft.symm.surjective.comp (S.splitting.map_inclusion_surjective S.base)).comp
    S.generators.surjective

/-- The right words generate. -/
theorem surjective_lift_rightWord : Surjective (FreeGroup.lift S.rightWord) := by
  rw [lift_rightWord]
  refine (S.freeRight.symm.surjective.comp fun z => ?_).comp S.generators.surjective
  obtain ⟨z', hz⟩ := S.splitting.symm.map_inclusion_surjective
    ⟨(S.base : M), S.base.2.2, S.base.2.1⟩ z
  induction z' using Path.Homotopic.Quotient.ind with | mk γ =>
  exact ⟨fromPath (Path.Homotopic.Quotient.mk
    (γ.map (continuous_inclusion (inter_comm V U).le))), hz ▸ rfl⟩

end Gauge.SplittingTorsion.SplittingGenerators
