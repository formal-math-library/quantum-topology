import Canon.Lemmas.Cluster.MutationClass.Certificate

/-!
# Representatives of the mutation class of `X₇`

The 2 quivers of the mutation class of the 7-vertex quiver `X₇`, up to relabelling of
the vertices and reversal of all arrows, coded as in `Cluster.MutationClass.arcs`.
-/

namespace Cluster.MutationClass.DerksenOwen

/-- The representatives of the class of `X₇`. -/
def quivers : Trie :=
  (.node
   (.leaf 0x9a158126354d434c9314c1)
   (.leaf 0x5906495054d10458d5358942545414c120441))

end Cluster.MutationClass.DerksenOwen
