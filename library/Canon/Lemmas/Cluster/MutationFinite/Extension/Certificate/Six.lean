import Canon.Lemmas.Cluster.MutationFinite.Extension.Certificate.SixD

/-!
# No critical matrix has least weight 6

The chunks of the certificate for weight 6 are chained; its last window is the starting one.
-/

namespace Cluster.Quiv.Certificate

universe u

/-- All windows of the certificate for weight 6 are excluded. -/
theorem allExcluded6 : AllExcluded.{u} 6 known6_41 := by
  have h : AllExcluded.{u} 6 [] := fun _ h => absurd h List.not_mem_nil
  replace h : AllExcluded.{u} 6 known6_0 := allExcluded_of_chunkOK
    noCriticalParts h check6_0
  replace h : AllExcluded.{u} 6 known6_1 := allExcluded_of_chunkOK
    noCriticalParts h check6_1
  replace h : AllExcluded.{u} 6 known6_2 := allExcluded_of_chunkOK
    noCriticalParts h check6_2
  replace h : AllExcluded.{u} 6 known6_3 := allExcluded_of_chunkOK
    noCriticalParts h check6_3
  replace h : AllExcluded.{u} 6 known6_4 := allExcluded_of_chunkOK
    noCriticalParts h check6_4
  replace h : AllExcluded.{u} 6 known6_5 := allExcluded_of_chunkOK
    noCriticalParts h check6_5
  replace h : AllExcluded.{u} 6 known6_6 := allExcluded_of_chunkOK
    noCriticalParts h check6_6
  replace h : AllExcluded.{u} 6 known6_7 := allExcluded_of_chunkOK
    noCriticalParts h check6_7
  replace h : AllExcluded.{u} 6 known6_8 := allExcluded_of_chunkOK
    noCriticalParts h check6_8
  replace h : AllExcluded.{u} 6 known6_9 := allExcluded_of_chunkOK
    noCriticalParts h check6_9
  replace h : AllExcluded.{u} 6 known6_10 := allExcluded_of_chunkOK
    noCriticalParts h check6_10
  replace h : AllExcluded.{u} 6 known6_11 := allExcluded_of_chunkOK
    noCriticalParts h check6_11
  replace h : AllExcluded.{u} 6 known6_12 := allExcluded_of_chunkOK
    noCriticalParts h check6_12
  replace h : AllExcluded.{u} 6 known6_13 := allExcluded_of_chunkOK
    noCriticalParts h check6_13
  replace h : AllExcluded.{u} 6 known6_14 := allExcluded_of_chunkOK
    noCriticalParts h check6_14
  replace h : AllExcluded.{u} 6 known6_15 := allExcluded_of_chunkOK
    noCriticalParts h check6_15
  replace h : AllExcluded.{u} 6 known6_16 := allExcluded_of_chunkOK
    noCriticalParts h check6_16
  replace h : AllExcluded.{u} 6 known6_17 := allExcluded_of_chunkOK
    noCriticalParts h check6_17
  replace h : AllExcluded.{u} 6 known6_18 := allExcluded_of_chunkOK
    noCriticalParts h check6_18
  replace h : AllExcluded.{u} 6 known6_19 := allExcluded_of_chunkOK
    noCriticalParts h check6_19
  replace h : AllExcluded.{u} 6 known6_20 := allExcluded_of_chunkOK
    noCriticalParts h check6_20
  replace h : AllExcluded.{u} 6 known6_21 := allExcluded_of_chunkOK
    noCriticalParts h check6_21
  replace h : AllExcluded.{u} 6 known6_22 := allExcluded_of_chunkOK
    noCriticalParts h check6_22
  replace h : AllExcluded.{u} 6 known6_23 := allExcluded_of_chunkOK
    noCriticalParts h check6_23
  replace h : AllExcluded.{u} 6 known6_24 := allExcluded_of_chunkOK
    noCriticalParts h check6_24
  replace h : AllExcluded.{u} 6 known6_25 := allExcluded_of_chunkOK
    noCriticalParts h check6_25
  replace h : AllExcluded.{u} 6 known6_26 := allExcluded_of_chunkOK
    noCriticalParts h check6_26
  replace h : AllExcluded.{u} 6 known6_27 := allExcluded_of_chunkOK
    noCriticalParts h check6_27
  replace h : AllExcluded.{u} 6 known6_28 := allExcluded_of_chunkOK
    noCriticalParts h check6_28
  replace h : AllExcluded.{u} 6 known6_29 := allExcluded_of_chunkOK
    noCriticalParts h check6_29
  replace h : AllExcluded.{u} 6 known6_30 := allExcluded_of_chunkOK
    noCriticalParts h check6_30
  replace h : AllExcluded.{u} 6 known6_31 := allExcluded_of_chunkOK
    noCriticalParts h check6_31
  replace h : AllExcluded.{u} 6 known6_32 := allExcluded_of_chunkOK
    noCriticalParts h check6_32
  replace h : AllExcluded.{u} 6 known6_33 := allExcluded_of_chunkOK
    noCriticalParts h check6_33
  replace h : AllExcluded.{u} 6 known6_34 := allExcluded_of_chunkOK
    noCriticalParts h check6_34
  replace h : AllExcluded.{u} 6 known6_35 := allExcluded_of_chunkOK
    noCriticalParts h check6_35
  replace h : AllExcluded.{u} 6 known6_36 := allExcluded_of_chunkOK
    noCriticalParts h check6_36
  replace h : AllExcluded.{u} 6 known6_37 := allExcluded_of_chunkOK
    noCriticalParts h check6_37
  replace h : AllExcluded.{u} 6 known6_38 := allExcluded_of_chunkOK
    noCriticalParts h check6_38
  replace h : AllExcluded.{u} 6 known6_39 := allExcluded_of_chunkOK
    noCriticalParts h check6_39
  replace h : AllExcluded.{u} 6 known6_40 := allExcluded_of_chunkOK
    noCriticalParts h check6_40
  replace h : AllExcluded.{u} 6 known6_41 := allExcluded_of_chunkOK
    noCriticalParts h check6_41
  exact h

/-- No critical matrix has least weight 6. -/
theorem excluded_start6 : Excluded.{u} 6 State.start := by
  refine allExcluded6 (lines6_41.map Line.state) (by simp [known6_41]) _ ?_
  exact start_mem_of_getLast? (by decide +kernel)

end Cluster.Quiv.Certificate
