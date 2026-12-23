/-
Rasmussen's invariant of the twice twisted positive Whitehead double of the trefoil: proof.
-/
import Canon.Knot.ConwayKnot.Proofs.Rasmussen
import Canon.Knot.WhiteheadDouble.Statements
import Canon.Lemmas.Knot.TorusKnotTubeOrientation
import Canon.Lemmas.Knot.TrefoilDouble.Cycle
import Canon.Lemmas.Knot.TrefoilDouble.Drawing
import Canon.Lemmas.Knot.TrefoilDouble.MirrorCycle

/-!
# The invariant `s` of the twice twisted positive double of the trefoil

A diagram of sixteen crossings is drawn for every such double, and Lee cycles on it and on its
mirror bound the invariant from both sides by `2`.

* `Knot.rasmussenInvariant_whiteheadDouble_trefoil_proved`.
-/

open scoped Manifold

namespace Knot

open Diagram TrefoilDouble

/-- **Rasmussen's invariant of the 2-twisted positive Whitehead double of the trefoil is `2`.**

Route: Hedden and Ording compute the Khovanov homology of the double with the programs of Bar-Natan
and Shumakovitch, read off that `s` is `2` or `4`, and exclude `4` by Rasmussen's bound of `|s|` by
twice the slice genus. Departure: neither the homology nor the genus bound is used. Every double is
shown to have the sixteen-crossing diagram `Knot.TrefoilDouble.code`
(`Knot.TrefoilDouble.isDiagramOfSphere_code`), Lee cycles on it and on its mirror bound Rasmussen's
number (`Knot.TrefoilDouble.two_le_rasmussenS`, `Knot.TrefoilDouble.neg_two_le_rasmussenS_mirror`),
and the two bounds meet because the mirror image has the opposite invariant
(`Knot.rasmussenInvariant_sphereMirror`). -/
theorem rasmussenInvariant_whiteheadDouble_trefoil_proved (h : Int.gcd 2 3 = 1) :
    (∃ D : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      IsWhiteheadDouble (Manifold.sphereOrientation 3) (torusKnot 2 3 h) 2 true D) ∧
    ∀ D : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      IsWhiteheadDouble (Manifold.sphereOrientation 3) (torusKnot 2 3 h) 2 true D →
      rasmussenInvariant D = 2 := by
  obtain ⟨T, hT, ho⟩ := TorusKnotTube.exists_isZeroFramed_preservesOrientation 2 3 h
  refine ⟨exists_tube_isWhiteheadDouble T hT ho, fun D hD => ?_⟩
  obtain ⟨L, hK, hL⟩ := isDiagramOfSphere_code h hD
  have hlow : 2 ≤ rasmussenInvariant D := by
    rw [rasmussenInvariant_eq_of_isDiagramOfSphere (D := code) (o := direction) ⟨L, hK, hL⟩]
    exact two_le_rasmussenS
  have hhigh : -2 ≤ rasmussenInvariant D.sphereMirror := by
    rw [rasmussenInvariant_eq_of_isDiagramOfSphere (D := code.mirror) (o := mirrorDirection)
      (K := D.sphereMirror)
      ⟨L.mirror, by rw [Link.sphereMirror_eq_reflected, Braid.mirror_toSphere_eq_mapDiffeo]
                    exact hK.mapDiffeo _, hL.mirror⟩]
    exact neg_two_le_rasmussenS_mirror
  rw [rasmussenInvariant_sphereMirror] at hhigh
  omega

end Knot
