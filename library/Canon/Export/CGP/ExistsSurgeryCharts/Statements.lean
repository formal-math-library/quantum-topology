import Canon.CGP.CompatibleTriple
import Canon.Export.CGP.BallChart
import Canon.Knot.Sphere
import Canon.Knot.Stereographic
import Canon.Export.CGP.SurgeryCore
import Canon.Export.CGP.SurgeryData
import Canon.Manifold.Orientation.Sphere
import Mathlib.Analysis.Complex.Circle

/-!
# Surgery presentations adapted to ball charts

Statement that a connected compatible triple with a class that is not integral is surgery on a
framed link that sees given ball charts in given balls of the 3-sphere.
-/

universe u

open Filter Metric Set
open scoped Manifold ContDiff Topology
open AlgebraicTopology QuantumGroup UnrolledSl2

namespace Export

/-- **Surgery adapted to ball charts.** Let `(M, T, ω)` be a connected compatible triple with
`ω` outside `ℤ/2ℤ` on some loop of `M ∖ T`, let `φ j` be finitely many ball charts of it with
disjoint radius-4 balls, and `k j` orientation-preserving embeddings of `ℝ³` in `S³` with
disjoint radius-4 balls.  Then `M` is surgery by a map `g` on a framed link `L` of `S³` that
misses the balls `k j (B₄)` and has `g ∘ k j = φ j` there, with new cores `c i` off the graph on
which `ω` is outside `ℤ/2ℤ`, and the pole `P`, the point missed by the inverse
stereographic projection, is off the link and lies off the graph unless it is in one of the balls.

Catalogue: qt-thm-w-export-exists-surgery-charts
Convention: the cut-off hypotheses on `k j` are that the radius-4 balls have disjoint images; the premise that triples have surgery presentations is a theorem and is left out; the cores are named by `Export.IsSurgeryCore`. -/
theorem exists_surgery_charts (r : ℕ) [NeZero r] (hr : 2 ≤ r) {M : Type u}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M}
    (T : RibbonGraphB.InManifold (WeightModuleB r) o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    (hc : CGP.IsCompatible r T w)
    (hw : IsNotIntegral w)
    {l : ℕ} (φ : Fin l → EuclideanSpace ℝ (Fin 3) → M) (hφ : ∀ j, IsBallChart T (φ j))
    (hφd : Pairwise fun i j => Disjoint (φ i '' closedBall 0 4) (φ j '' closedBall 0 4))
    (k : Fin l → EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hk : ∀ j, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (k j) ∧ Function.Injective (k j) ∧
      (Manifold.Orientation.euclidean 3).Preserves (Manifold.sphereOrientation 3) (k j))
    (hkd : Pairwise fun i j => Disjoint (k i '' closedBall 0 4) (k j '' closedBall 0 4)) :
    ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (Tb : Knot.Tube L.toLink) (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
      (c : Fin n → C(Circle, ↥(T.support)ᶜ)),
      IsSurgeryAlong L Tb o g ∧
      (∀ j, ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 4,
        k j v ∈ L.toLink.complement ∧ g (k j v) = φ j v) ∧
      (∀ i, IsSurgeryCore Tb g i fun z => (c i z : M)) ∧
      (∀ i (m : ℤ), loopValue w (c i) ≠ ((m : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) ∧
      (∀ P ∉ range Knot.stereoInv, P ∈ L.toLink.complement ∧
        ((∀ j, P ∉ k j '' closedBall 0 4) → g P ∉ T.support)) := sorry

end Export
