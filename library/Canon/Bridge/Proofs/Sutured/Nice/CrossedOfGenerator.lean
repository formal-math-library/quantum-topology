/-
The circles of a stage with a generator are crossed.
-/
import Canon.Bridge.Proofs.Sutured.Nice.Polygonal.Pushed
import Canon.Sutured.GeneratorSpinc

/-!
# A generator crosses every circle

A generator puts a point of an upper circle on each lower circle and the other way round, and the
fixed points put one on each completed edge.

## Main results

* `Sutured.Nice.Stage.isCrossed_of_generator`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Sutured.Nice.Stage

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {F : Frame M} {Q : DecomposingSurface γ → Prop}

/-- **A generator crosses every circle and completed edge.** -/
theorem isCrossed_of_generator (s : Stage F Q) [Nonempty s.diagram.Generator] : s.IsCrossed := by
  obtain ⟨x⟩ := ‹Nonempty s.diagram.Generator›
  obtain ⟨p, hp, hpx⟩ := x.2.1
  obtain ⟨q, hq, hqx⟩ := x.2.2
  obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff p q).1 (hpx.trans hqx.symm)
  intro c i
  rw [s.exists_crossing_iff]
  induction i using Fin.addCases with
  | left i =>
    cases c
    · obtain ⟨a, ha⟩ := hp i
      obtain ⟨b, hb⟩ := hq (σ.symm i)
      refine ⟨_, ⟨a, rfl⟩, mem_iUnion.2 ⟨Fin.castAdd _ (σ.symm i), b, ?_⟩⟩
      show s.fine.curve true _ b = _
      rw [s.fine_upper, s.fine_lower, hb, ha, congrFun hσ (σ.symm i), Function.comp_apply,
        Equiv.apply_symm_apply]
    · obtain ⟨a, ha⟩ := hp (σ i)
      obtain ⟨b, hb⟩ := hq i
      refine ⟨_, ⟨b, rfl⟩, mem_iUnion.2 ⟨Fin.castAdd _ (σ i), a, ?_⟩⟩
      show s.fine.curve false _ a = _
      rw [s.fine_upper, s.fine_lower, hb, ha, congrFun hσ i, Function.comp_apply]
  | right l =>
    refine ⟨F.pad l, ?_, mem_iUnion.2 ⟨Fin.natAdd _ l, ?_⟩⟩
    · rw [s.fine_added]
      exact F.pad_mem c l
    · show F.pad l ∈ range (s.fine.curve (!c) _)
      rw [s.fine_added]
      exact F.pad_mem (!c) l

end Sutured.Nice.Stage
