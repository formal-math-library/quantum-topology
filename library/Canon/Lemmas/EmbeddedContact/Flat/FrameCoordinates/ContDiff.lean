/-
Functions near the axis of a tube extend.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.EmbeddedContact.Ends.PulledStructure
import Canon.Lemmas.EmbeddedContact.Flat.FrameCoordinates
import Canon.Lemmas.EmbeddedContact.Flat.Gluing
import Canon.Lemmas.EmbeddedContact.Flat.Linearised.Basic
import Canon.Lemmas.EmbeddedContact.Flat.TubeFrame
import Canon.Lemmas.EmbeddedContact.Nearby.Basic
import Canon.Lemmas.Manifold.LocalFramePull

/-!
# Functions near the axis of a tube extend

## Main results

* `EmbeddedContact.Flat.tubeStructure_eq_frameMul`: the almost complex structure.
* `EmbeddedContact.Flat.IsContactTube.exists_isTubeFrame`: the frame near the axis.
-/
