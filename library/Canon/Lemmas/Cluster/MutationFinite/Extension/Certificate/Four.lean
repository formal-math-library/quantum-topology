import Canon.Lemmas.Cluster.MutationFinite.Extension.Certificate.FourB

/-!
# No critical matrix has least weight 4

The chunks of the certificate for weight 4 are chained; its last window is the starting one.
-/

namespace Cluster.Quiv.Certificate

universe u

/-- All windows of the certificate for weight 4 are excluded. -/
theorem allExcluded4 : AllExcluded.{u} 4 known4_23 := by
  have h : AllExcluded.{u} 4 [] := fun _ h => absurd h List.not_mem_nil
  replace h : AllExcluded.{u} 4 known4_0 := allExcluded_of_chunkOK
    noCriticalParts h check4_0
  replace h : AllExcluded.{u} 4 known4_1 := allExcluded_of_chunkOK
    noCriticalParts h check4_1
  replace h : AllExcluded.{u} 4 known4_2 := allExcluded_of_chunkOK
    noCriticalParts h check4_2
  replace h : AllExcluded.{u} 4 known4_3 := allExcluded_of_chunkOK
    noCriticalParts h check4_3
  replace h : AllExcluded.{u} 4 known4_4 := allExcluded_of_chunkOK
    noCriticalParts h check4_4
  replace h : AllExcluded.{u} 4 known4_5 := allExcluded_of_chunkOK
    noCriticalParts h check4_5
  replace h : AllExcluded.{u} 4 known4_6 := allExcluded_of_chunkOK
    noCriticalParts h check4_6
  replace h : AllExcluded.{u} 4 known4_7 := allExcluded_of_chunkOK
    noCriticalParts h check4_7
  replace h : AllExcluded.{u} 4 known4_8 := allExcluded_of_chunkOK
    noCriticalParts h check4_8
  replace h : AllExcluded.{u} 4 known4_9 := allExcluded_of_chunkOK
    noCriticalParts h check4_9
  replace h : AllExcluded.{u} 4 known4_10 := allExcluded_of_chunkOK
    noCriticalParts h check4_10
  replace h : AllExcluded.{u} 4 known4_11 := allExcluded_of_chunkOK
    noCriticalParts h check4_11
  replace h : AllExcluded.{u} 4 known4_12 := allExcluded_of_chunkOK
    noCriticalParts h check4_12
  replace h : AllExcluded.{u} 4 known4_13 := allExcluded_of_chunkOK
    noCriticalParts h check4_13
  replace h : AllExcluded.{u} 4 known4_14 := allExcluded_of_chunkOK
    noCriticalParts h check4_14
  replace h : AllExcluded.{u} 4 known4_15 := allExcluded_of_chunkOK
    noCriticalParts h check4_15
  replace h : AllExcluded.{u} 4 known4_16 := allExcluded_of_chunkOK
    noCriticalParts h check4_16
  replace h : AllExcluded.{u} 4 known4_17 := allExcluded_of_chunkOK
    noCriticalParts h check4_17
  replace h : AllExcluded.{u} 4 known4_18 := allExcluded_of_chunkOK
    noCriticalParts h check4_18
  replace h : AllExcluded.{u} 4 known4_19 := allExcluded_of_chunkOK
    noCriticalParts h check4_19
  replace h : AllExcluded.{u} 4 known4_20 := allExcluded_of_chunkOK
    noCriticalParts h check4_20
  replace h : AllExcluded.{u} 4 known4_21 := allExcluded_of_chunkOK
    noCriticalParts h check4_21
  replace h : AllExcluded.{u} 4 known4_22 := allExcluded_of_chunkOK
    noCriticalParts h check4_22
  replace h : AllExcluded.{u} 4 known4_23 := allExcluded_of_chunkOK
    noCriticalParts h check4_23
  exact h

/-- No critical matrix has least weight 4. -/
theorem excluded_start4 : Excluded.{u} 4 State.start := by
  refine allExcluded4 (lines4_23.map Line.state) (by simp [known4_23]) _ ?_
  exact start_mem_of_getLast? (by decide +kernel)

end Cluster.Quiv.Certificate
