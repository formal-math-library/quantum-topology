import Canon.Lemmas.Cluster.MutationFinite.Extension.Certificate.TwoC

/-!
# No critical matrix has least weight 2

The chunks of the certificate for weight 2 are chained; its last window is the starting one.
-/

namespace Cluster.Quiv.Certificate

universe u

/-- All windows of the certificate for weight 2 are excluded. -/
theorem allExcluded2 : AllExcluded.{u} 2 known2_24 := by
  have h : AllExcluded.{u} 2 [] := fun _ h => absurd h List.not_mem_nil
  replace h : AllExcluded.{u} 2 known2_0 := allExcluded_of_chunkOK
    noCriticalParts h check2_0
  replace h : AllExcluded.{u} 2 known2_1 := allExcluded_of_chunkOK
    noCriticalParts h check2_1
  replace h : AllExcluded.{u} 2 known2_2 := allExcluded_of_chunkOK
    noCriticalParts h check2_2
  replace h : AllExcluded.{u} 2 known2_3 := allExcluded_of_chunkOK
    noCriticalParts h check2_3
  replace h : AllExcluded.{u} 2 known2_4 := allExcluded_of_chunkOK
    noCriticalParts h check2_4
  replace h : AllExcluded.{u} 2 known2_5 := allExcluded_of_chunkOK
    noCriticalParts h check2_5
  replace h : AllExcluded.{u} 2 known2_6 := allExcluded_of_chunkOK
    noCriticalParts h check2_6
  replace h : AllExcluded.{u} 2 known2_7 := allExcluded_of_chunkOK
    noCriticalParts h check2_7
  replace h : AllExcluded.{u} 2 known2_8 := allExcluded_of_chunkOK
    noCriticalParts h check2_8
  replace h : AllExcluded.{u} 2 known2_9 := allExcluded_of_chunkOK
    noCriticalParts h check2_9
  replace h : AllExcluded.{u} 2 known2_10 := allExcluded_of_chunkOK
    noCriticalParts h check2_10
  replace h : AllExcluded.{u} 2 known2_11 := allExcluded_of_chunkOK
    noCriticalParts h check2_11
  replace h : AllExcluded.{u} 2 known2_12 := allExcluded_of_chunkOK
    noCriticalParts h check2_12
  replace h : AllExcluded.{u} 2 known2_13 := allExcluded_of_chunkOK
    noCriticalParts h check2_13
  replace h : AllExcluded.{u} 2 known2_14 := allExcluded_of_chunkOK
    noCriticalParts h check2_14
  replace h : AllExcluded.{u} 2 known2_15 := allExcluded_of_chunkOK
    noCriticalParts h check2_15
  replace h : AllExcluded.{u} 2 known2_16 := allExcluded_of_chunkOK
    noCriticalParts h check2_16
  replace h : AllExcluded.{u} 2 known2_17 := allExcluded_of_chunkOK
    noCriticalParts h check2_17
  replace h : AllExcluded.{u} 2 known2_18 := allExcluded_of_chunkOK
    noCriticalParts h check2_18
  replace h : AllExcluded.{u} 2 known2_19 := allExcluded_of_chunkOK
    noCriticalParts h check2_19
  replace h : AllExcluded.{u} 2 known2_20 := allExcluded_of_chunkOK
    noCriticalParts h check2_20
  replace h : AllExcluded.{u} 2 known2_21 := allExcluded_of_chunkOK
    noCriticalParts h check2_21
  replace h : AllExcluded.{u} 2 known2_22 := allExcluded_of_chunkOK
    noCriticalParts h check2_22
  replace h : AllExcluded.{u} 2 known2_23 := allExcluded_of_chunkOK
    noCriticalParts h check2_23
  replace h : AllExcluded.{u} 2 known2_24 := allExcluded_of_chunkOK
    noCriticalParts h check2_24
  exact h

/-- No critical matrix has least weight 2. -/
theorem excluded_start2 : Excluded.{u} 2 State.start := by
  refine allExcluded2 (lines2_24.map Line.state) (by simp [known2_24]) _ ?_
  exact start_mem_of_getLast? (by decide +kernel)

end Cluster.Quiv.Certificate
