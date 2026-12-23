import Canon.Export.CGP.TwistWall
import Canon.QuantumGroup.UnrolledTensor

/-!
# The drawing of a circle round a bundle

Statement that a bundle of strands with a circle round it is isotopic to a graph that shows the
elementary tangle of the circle in the model cube and is unchanged in the standard chart outside.
-/

open Set
open scoped Manifold
open QuantumGroup UnrolledSl2

namespace Export

/-- **Encircled drawing.** Let the ribbon graph `R` in `ℝ³`, coloured by weight modules, be in
the cylinder of radius 2 and heights `|z| ≤ 2` a straight bundle with ends `s` framed
along the first axis, all strands facing one side, and let `C` be the horizontal unit circle with radial framing and orientation `o`,
disjoint from `R` and coloured `U`.  Then `R ∪ C` exists and every such union is isotopic to a
graph `S` that agrees outside the open model cube with `R` in the standard chart, shows in the
closed cube the tangle of the strands through the circle, and in every column over the square
with heights `[a, b] ⊆ [-4/3, 4/3]`, `b ≤ -1` or `1 ≤ a`, consists of straight vertical strands
in the lanes for `s`.

Catalogue: qt-thm-w-export-exists-encircled-drawing
Convention: framing `± e₁` is read as one normal `e₁` for all strands, the flat bundle; lanes are on the second axis; `o = true` is counterclockwise seen from above; the chart is `(x, y, z) ↦ (3x/4, 3y/4, 2z/3)`, so lanes there have scale `3/4` and straight rows are asked over the square `[-1, 1]²`. -/
theorem exists_encircled_drawing {r : ℕ} [NeZero r] (o : Bool) (U : WeightModuleB r)
    (R : RibbonGraphB.InManifold (WeightModuleB r) (Manifold.Orientation.euclidean 3))
    (s : List (WeightModuleB r × Bool))
    (hR : IsStraightBundle R s {p | p.1 ^ 2 + p.2 ^ 2 ≤ 2 ^ 2} 1 (-2) 2)
    (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1)
    (hcurve : ∀ t, L.toFun 0 t =
      !₂[Real.cos t, (if o then (1 : ℝ) else -1) * Real.sin t, 0])
    (hframing : ∀ t, L.framing 0 t = L.toFun 0 t)
    (hdisj : ∀ t, L.toFun 0 t ∉ R.support) :
    (∃ RC, IsUnionWithLink R L (fun _ => U) RC) ∧
      ∀ RC, IsUnionWithLink R L (fun _ => U) RC →
        ∃ S, RibbonSkein.EmbeddedRibbonGraph.Isotopic RC S ∧ IsEncirclingPicture o U s R S ∧
          ∀ a b : ℝ, -(4 / 3) ≤ a → b ≤ 4 / 3 → b ≤ -1 ∨ 1 ≤ a →
            IsStraightBundle S s (Icc (-1) 1 ×ˢ Icc (-1) 1) (3 / 4) a b := sorry

end Export
