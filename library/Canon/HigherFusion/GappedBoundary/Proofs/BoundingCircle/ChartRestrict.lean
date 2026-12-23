import Canon.Bridge.Proofs.HigherBord.Natural.Framed
import Canon.Lemmas.HigherFusion.GappedBoundary.CircleArms
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.IsNormalCell

/-!
# Chart bordisms over the topological simplex

The restriction to the topological `0`-simplex of the bordism of a chart over constant intervals:
its intervals, its points and the vectors of its framing.

## Main definitions

* `HigherFusion.BdryChart.restrict`: the restriction.

## Main results

* `HigherFusion.BdryChart.mem_total_restrict_iff`, `HigherFusion.BdryChart.vec_restrict`
-/

open CategoryTheory Bundle Simplicial
open scoped ContDiff

noncomputable section

namespace HigherFusion.BdryChart

open HigherBord CobordismProgram CobordismProgram.Fold Canon Canon.Bordism

variable {n r : ℕ} {k : Fin (n + 1) → ℕ} {χ : BdryChart n r} {J : ∀ i, IntSimplex (k i) 0}

/-- The restriction to the topological simplex of the bordism of a chart. -/
def restrict (h : χ.IsBordism J J) : StructuredFamily (framingStructure (n + 1)) 1 k ⦋0⦌ :=
  FramedTuple.toOfDim (a := ⦋0⦌) (bordism h fun _ : Fin 1 => 0)

theorem restrict_lo (h : χ.IsBordism J J) (i : Fin (n + 1)) (j : Fin (k i + 1))
    (s : TopologicalSimplex 0) :
    ((restrict h).family.intervals i).lo j s = (J i).a j (ExtSimplex.vertex 0) :=
  (moving_a J J (fun _ : Fin 1 => 0) i j (stdToExt s)).trans (intA_self J _ i j)

theorem restrict_hi (h : χ.IsBordism J J) (i : Fin (n + 1)) (j : Fin (k i + 1))
    (s : TopologicalSimplex 0) :
    ((restrict h).family.intervals i).hi j s = (J i).b j (ExtSimplex.vertex 0) :=
  (moving_b J J (fun _ : Fin 1 => 0) i j (stdToExt s)).trans (intB_self J _ i j)

/-- The points of the restriction are the points of the chart in the box. -/
theorem mem_total_restrict_iff (h : χ.IsBordism J J) (p : Point (n + 1) 0) :
    p ∈ (restrict h).family.total ↔
      p.1.2 ∈ box J J 0 ∧ ∃ q, p.1 = extendZeroProd (r + 1) (n + 1) (χ.pos (0, q)) := by
  have hτ : ExtSimplex.stepTime (fun _ : Fin 1 => (0 : ℝ)) (stdToExt p.2) = 0 :=
    ExtSimplex.stepTime_zero _
  constructor
  · intro hp
    obtain ⟨β, z, ⟨hbox, q, hq, -⟩, hz⟩ := Set.mem_iUnion.1 hp
    have hz' : z.1.1 = (p.1.1, p.1.2, stdToExt p.2) := hz
    rw [hz', hτ] at hbox hq
    exact ⟨hbox, q, hq⟩
  · rintro ⟨hbox, q, hq⟩
    refine Set.mem_iUnion.2 ⟨0, (((p.1.1, p.1.2, stdToExt p.2),
        extendZeroProd (r + 1) (n + 1) (∑ i, (0 : ℝ) • χ.frame (0, q) i)),
        TotalSpace.mk' _ PUnit.unit 0), ⟨?_, q, ?_, ?_⟩, rfl⟩
    · simpa only [hτ] using hbox
    · simpa only [hτ] using hq
    · simp only [hτ]
      rfl

/-- The vectors of the restriction are the images of the bases of the chart. -/
theorem vec_restrict (h : χ.IsBordism J J) (p : (restrict h).family.total)
    (q : Fin (n + 1) → ℝ)
    (hq : p.1.1 = extendZeroProd (r + 1) (n + 1) (χ.pos (0, q))) (i : Fin (n + 1)) :
    ((restrict h).str : Framing _).vec p i =
      extendZeroProd (r + 1) (n + 1) (χ.frame (0, q) i) := by
  have hτ : ExtSimplex.stepTime (fun _ : Fin 1 => (0 : ℝ)) (stdIncl 0 p.1.2) = 0 :=
    ExtSimplex.stepTime_zero _
  have hmem := (mem_total_restrict_iff h p.1).1 p.2
  refine FramedTuple.vec_eq_of_mem (bordism h fun _ : Fin 1 => 0) _ (β := 0) ?_
  refine ⟨by simpa only [hτ] using hmem.1, q, by simpa only [hτ] using hq, ?_⟩
  simp only [hτ]
  refine congrArg _ ?_
  simp [frameCoord]

end HigherFusion.BdryChart

end
