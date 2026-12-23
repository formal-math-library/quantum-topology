/-
The action of the translations of the strip on maps of the closed unit disk.
-/
import Canon.Lemmas.HeegaardFloer.Translation
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Translations of disks

The closed unit disk without `±i` is identified with the strip `[0, 1] × ℝ`, the point `-i` being
the end `t = -∞`, as for the moduli spaces `HeegaardFloer.moduliSpace`.  The real numbers act on
the maps of the disk by the translations of the strip: a real number `τ` sends `u` to the map
`(s, t) ↦ u (s, t + τ)`.

## Main definition

* `FloerAnalysis.translate τ u`: the map `u` translated by `τ`.
-/

open Metric

namespace FloerAnalysis

/-- The map `u` of the closed unit disk *translated by* the real number `τ`: in the coordinates
`s + i t` of the strip `[0, 1] × ℝ`, with which the disk without `±i` is identified, it is the map
`(s, t) ↦ u (s, t + τ)`, and at `±i` it takes the values of `u`.  It is the composite of `u` with
the automorphism `z ↦ (z - i c) / (1 + i c z)` of the disk for `c = -tanh (π τ / 2)`.  As `τ`
runs over the real numbers this is the action of `ℝ` on the maps of the disk, and so on the
moduli spaces of holomorphic disks, whose orbits are the unparametrised disks.

See more: ozsvath-szabo-holomorphic-disks p.20
Convention: `τ` sends `u (s, t)` to `u (s, t + τ)`, moving a disk towards the end `-i` of the strip for `τ > 0`; the maps may take values in any topological space. -/
noncomputable def translate {X : Type*} [TopologicalSpace X] (τ : ℝ)
    (u : C(closedBall (0 : ℂ) 1, X)) : C(closedBall (0 : ℂ) 1, X) :=
  u.comp (HeegaardFloer.diskTranslation (-Real.tanh (Real.pi * τ / 2))
    (by rw [abs_neg]; exact Real.abs_tanh_lt_one _))

end FloerAnalysis
