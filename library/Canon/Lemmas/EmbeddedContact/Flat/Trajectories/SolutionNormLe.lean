/-
A field in the plane that grows at most linearly near zero has solutions for a long time if they
start close to zero.
-/
import Canon.Lemmas.Analysis.BoundedLinearEquation
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.EmbeddedContact.Flat.ReebVector
import Canon.Lemmas.EmbeddedContact.Flat.Trajectories
import Canon.Lemmas.Manifold3.ReebField.Basic

/-!
# Reeb trajectories near a closed orbit

## Main results

* `EmbeddedContact.Flat.exists_solution_norm_le`: solutions for a long time.
* `EmbeddedContact.Flat.IsContactTube.exists_solution`: the trajectories in the coordinates.
-/
