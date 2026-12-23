/-
Coherent signs over a line in frames which depend on the ends.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.FrameEnds
import Canon.Lemmas.FloerAnalysis.SquareStrip.StaticTurns
import Canon.Lemmas.FloerAnalysis.SquareStrip.StillFrames

/-!
# Coherent signs over a line in other frames

The operators on the strip with constant potentials at the ends have coherent signs.  Each end gets
a path of frames which do not depend on the time.  The signs are carried along these paths, and so
are their symmetries: `FloerAnalysis.Orientation.exists_isGreenLine_frameEnd`, which is proved in
`SquareStrip/FrameEnds.lean` together with the lemmas that it needs.
-/
