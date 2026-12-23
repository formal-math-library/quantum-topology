/-
Coherent signs over the strip in frames that move, with their symmetries.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.CoherentSigns
import Canon.Lemmas.FloerAnalysis.SquareStrip.FrameEnds
import Canon.Lemmas.FloerAnalysis.SquareStrip.StaticTurns
import Canon.Lemmas.FloerAnalysis.SquareStrip.StillFrames

/-!
# Coherent signs in frames that move

The normal forms of the Cauchy-Riemann operators over the strip have coherent signs. Frames that
move, with limits at the ends that depend on the ends alone, carry the signs along. Static changes
of frame that carry the signs at the beginning carry them at the end, too. This is
`FloerAnalysis.Orientation.exists_isGreenLine_frameEnd`, which is proved in
`SquareStrip/FrameEnds.lean` together with the lemmas that it needs.
-/
