import Canon.Lemmas.Cluster.MutationFinite.Extension.Certificate.FiveB

/-!
# No critical matrix has least weight 5

The chunks of the certificate for weight 5 are chained; its last window is the starting one.
-/

namespace Cluster.Quiv.Certificate

universe u

/-- All windows of the certificate for weight 5 are excluded. -/
theorem allExcluded5 : AllExcluded.{u} 5 known5_19 := by
  have h : AllExcluded.{u} 5 [] := fun _ h => absurd h List.not_mem_nil
  replace h : AllExcluded.{u} 5 known5_0 := allExcluded_of_chunkOK
    noCriticalParts h check5_0
  replace h : AllExcluded.{u} 5 known5_1 := allExcluded_of_chunkOK
    noCriticalParts h check5_1
  replace h : AllExcluded.{u} 5 known5_2 := allExcluded_of_chunkOK
    noCriticalParts h check5_2
  replace h : AllExcluded.{u} 5 known5_3 := allExcluded_of_chunkOK
    noCriticalParts h check5_3
  replace h : AllExcluded.{u} 5 known5_4 := allExcluded_of_chunkOK
    noCriticalParts h check5_4
  replace h : AllExcluded.{u} 5 known5_5 := allExcluded_of_chunkOK
    noCriticalParts h check5_5
  replace h : AllExcluded.{u} 5 known5_6 := allExcluded_of_chunkOK
    noCriticalParts h check5_6
  replace h : AllExcluded.{u} 5 known5_7 := allExcluded_of_chunkOK
    noCriticalParts h check5_7
  replace h : AllExcluded.{u} 5 known5_8 := allExcluded_of_chunkOK
    noCriticalParts h check5_8
  replace h : AllExcluded.{u} 5 known5_9 := allExcluded_of_chunkOK
    noCriticalParts h check5_9
  replace h : AllExcluded.{u} 5 known5_10 := allExcluded_of_chunkOK
    noCriticalParts h check5_10
  replace h : AllExcluded.{u} 5 known5_11 := allExcluded_of_chunkOK
    noCriticalParts h check5_11
  replace h : AllExcluded.{u} 5 known5_12 := allExcluded_of_chunkOK
    noCriticalParts h check5_12
  replace h : AllExcluded.{u} 5 known5_13 := allExcluded_of_chunkOK
    noCriticalParts h check5_13
  replace h : AllExcluded.{u} 5 known5_14 := allExcluded_of_chunkOK
    noCriticalParts h check5_14
  replace h : AllExcluded.{u} 5 known5_15 := allExcluded_of_chunkOK
    noCriticalParts h check5_15
  replace h : AllExcluded.{u} 5 known5_16 := allExcluded_of_chunkOK
    noCriticalParts h check5_16
  replace h : AllExcluded.{u} 5 known5_17 := allExcluded_of_chunkOK
    noCriticalParts h check5_17
  replace h : AllExcluded.{u} 5 known5_18 := allExcluded_of_chunkOK
    noCriticalParts h check5_18
  replace h : AllExcluded.{u} 5 known5_19 := allExcluded_of_chunkOK
    noCriticalParts h check5_19
  exact h

/-- No critical matrix has least weight 5. -/
theorem excluded_start5 : Excluded.{u} 5 State.start := by
  refine allExcluded5 (lines5_19.map Line.state) (by simp [known5_19]) _ ?_
  exact start_mem_of_getLast? (by decide +kernel)

end Cluster.Quiv.Certificate
