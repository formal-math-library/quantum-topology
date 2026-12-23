import Canon.Lemmas.Cluster.MutationFinite.Extension.Certificate.OneA

/-!
# No critical matrix has least weight 1

The chunks of the certificate for weight 1 are chained; its last window is the starting one.
-/

namespace Cluster.Quiv.Certificate

universe u

/-- All windows of the certificate for weight 1 are excluded. -/
theorem allExcluded1 : AllExcluded.{u} 1 known1_2 := by
  have h : AllExcluded.{u} 1 [] := fun _ h => absurd h List.not_mem_nil
  replace h : AllExcluded.{u} 1 known1_0 := allExcluded_of_chunkOK
    noCriticalParts h check1_0
  replace h : AllExcluded.{u} 1 known1_1 := allExcluded_of_chunkOK
    noCriticalParts h check1_1
  replace h : AllExcluded.{u} 1 known1_2 := allExcluded_of_chunkOK
    noCriticalParts h check1_2
  exact h

/-- No critical matrix has least weight 1. -/
theorem excluded_start1 : Excluded.{u} 1 State.start := by
  refine allExcluded1 (lines1_2.map Line.state) (by simp [known1_2]) _ ?_
  exact start_mem_of_getLast? (by decide +kernel)

end Cluster.Quiv.Certificate
