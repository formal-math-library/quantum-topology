import Canon.Lemmas.Cluster.MutationFinite.Extension.Certificate.ThreeB

/-!
# No critical matrix has least weight 3

The chunks of the certificate for weight 3 are chained; its last window is the starting one.
-/

namespace Cluster.Quiv.Certificate

universe u

/-- All windows of the certificate for weight 3 are excluded. -/
theorem allExcluded3 : AllExcluded.{u} 3 known3_20 := by
  have h : AllExcluded.{u} 3 [] := fun _ h => absurd h List.not_mem_nil
  replace h : AllExcluded.{u} 3 known3_0 := allExcluded_of_chunkOK
    noCriticalParts h check3_0
  replace h : AllExcluded.{u} 3 known3_1 := allExcluded_of_chunkOK
    noCriticalParts h check3_1
  replace h : AllExcluded.{u} 3 known3_2 := allExcluded_of_chunkOK
    noCriticalParts h check3_2
  replace h : AllExcluded.{u} 3 known3_3 := allExcluded_of_chunkOK
    noCriticalParts h check3_3
  replace h : AllExcluded.{u} 3 known3_4 := allExcluded_of_chunkOK
    noCriticalParts h check3_4
  replace h : AllExcluded.{u} 3 known3_5 := allExcluded_of_chunkOK
    noCriticalParts h check3_5
  replace h : AllExcluded.{u} 3 known3_6 := allExcluded_of_chunkOK
    noCriticalParts h check3_6
  replace h : AllExcluded.{u} 3 known3_7 := allExcluded_of_chunkOK
    noCriticalParts h check3_7
  replace h : AllExcluded.{u} 3 known3_8 := allExcluded_of_chunkOK
    noCriticalParts h check3_8
  replace h : AllExcluded.{u} 3 known3_9 := allExcluded_of_chunkOK
    noCriticalParts h check3_9
  replace h : AllExcluded.{u} 3 known3_10 := allExcluded_of_chunkOK
    noCriticalParts h check3_10
  replace h : AllExcluded.{u} 3 known3_11 := allExcluded_of_chunkOK
    noCriticalParts h check3_11
  replace h : AllExcluded.{u} 3 known3_12 := allExcluded_of_chunkOK
    noCriticalParts h check3_12
  replace h : AllExcluded.{u} 3 known3_13 := allExcluded_of_chunkOK
    noCriticalParts h check3_13
  replace h : AllExcluded.{u} 3 known3_14 := allExcluded_of_chunkOK
    noCriticalParts h check3_14
  replace h : AllExcluded.{u} 3 known3_15 := allExcluded_of_chunkOK
    noCriticalParts h check3_15
  replace h : AllExcluded.{u} 3 known3_16 := allExcluded_of_chunkOK
    noCriticalParts h check3_16
  replace h : AllExcluded.{u} 3 known3_17 := allExcluded_of_chunkOK
    noCriticalParts h check3_17
  replace h : AllExcluded.{u} 3 known3_18 := allExcluded_of_chunkOK
    noCriticalParts h check3_18
  replace h : AllExcluded.{u} 3 known3_19 := allExcluded_of_chunkOK
    noCriticalParts h check3_19
  replace h : AllExcluded.{u} 3 known3_20 := allExcluded_of_chunkOK
    noCriticalParts h check3_20
  exact h

/-- No critical matrix has least weight 3. -/
theorem excluded_start3 : Excluded.{u} 3 State.start := by
  refine allExcluded3 (lines3_20.map Line.state) (by simp [known3_20]) _ ?_
  exact start_mem_of_getLast? (by decide +kernel)

end Cluster.Quiv.Certificate
