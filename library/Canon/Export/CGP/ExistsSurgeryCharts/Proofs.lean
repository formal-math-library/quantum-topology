import Canon.Export.CGP.ExistsSurgeryCharts.Statements
import Canon.Bridge.Proofs.Export.CGP.SurgeryCharts
import Canon.Bridge.Proofs.CGP.State.Value.ExistsPart

/-!
# Surgery presentations adapted to ball charts: the proof

The presentation comes from the bridge to the older part of the library's theorem; the framings are the
linking numbers of the parallels of its tube.
-/

open Filter Metric Set
open scoped Manifold ContDiff Topology
open AlgebraicTopology QuantumGroup UnrolledSl2

universe u

namespace Export

/-- A connected compatible triple with a class that is not integral is surgery on a framed link
that sees given ball charts in given balls of the 3-sphere.

Route: a surgery presentation is moved by the disc theorem so that the given balls of the sphere
go onto the given balls about points of the graph, and is changed to one whose new cores carry
non-integral values; this is the theorem `Canon.ColouredTriple.exists_surgery_charts`,
carried over in `Export.exists_surgery_of_ballCharts`.  Here the framing of a component is the
linking number with its parallel, a loop with non-integral value is replaced by a closed curve,
and the point outside the range of the inverse stereographic projection is the pole. -/
theorem exists_surgery_charts_proved (r : ℕ) [NeZero r] (hr : 2 ≤ r) {M : Type u}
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
        ((∀ j, P ∉ k j '' closedBall 0 4) → g P ∉ T.support)) := by
  have : r.AtLeastTwo := ⟨hr⟩
  have hγ : ∃ γ : C(Circle, ↥(T.support)ᶜ), ∀ m : ℤ,
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop γ) w ≠ ((m : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
    obtain ⟨y, γ, h⟩ := hw
    by_contra hne
    push Not at hne
    obtain ⟨m, hm⟩ := singularCohomologyB.exists_int_eq_evalLoop_of_circle hne y γ
    exact h m hm
  obtain ⟨n, L, Tb, g, c, hg, hlim, hval, hballs, hmem, hpole⟩ :=
    exists_surgery_of_ballCharts (φ := φ) (k := k) hc hγ
      (fun j => ⟨(hφ j).1, (hφ j).2.1, (hφ j).2.2.1⟩) (fun j => (hφ j).2.2.2.1)
      (fun j v hv hT t ht => (hφ j).2.2.2.2 v hv hT t ht.1 (by
        rw [mem_closedBall_zero_iff] at hv ⊢
        rw [norm_smul, Real.norm_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg v) ht.2).trans hv)) hφd hk hkd
  refine ⟨n, ⟨L, fun i => (Tb.corePair i).sphereLinkingNumber 0 1⟩, Tb, g, c,
    ⟨fun _ => rfl, hg⟩, hballs, hlim, hval, fun P hP => ?_⟩
  obtain rfl : P = Knot.spherePole := by
    simpa [Knot.range_stereoInv_eq_compl_pole] using hP
  exact ⟨hmem, hpole⟩

end Export
