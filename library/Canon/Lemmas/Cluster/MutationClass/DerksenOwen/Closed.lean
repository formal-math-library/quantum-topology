import Canon.Lemmas.Cluster.MutationClass.DerksenOwen.Quivers
import Canon.Lemmas.Cluster.MutationClass.Soundness

/-!
# Closedness of the class of `X₇`

The certificates that every mutation of a representative is again a representative, up to
relabelling and reversal, and their verification.
-/

namespace Cluster.MutationClass.DerksenOwen

/-- The certificates of the quivers in `quivers`. -/
def certificates0 : Trie :=
  (.node
   (.leaf 0x950d8400000000590d4800000000194d0840000001158840c0010000950d8400000000590d4800000000194d084000)
   (.leaf 0x8c19504001000040d95080010000049950c0010000c499410001000084d9014001000048d501800100011580c84000))

/-- Every quiver in `quivers` passes its test. -/
theorem certified : Certified 7 quivers quivers :=
  certified_of_checkTrie (S' := certificates0) (by decide +kernel)

end Cluster.MutationClass.DerksenOwen
