/-
Boundaries of fundamental cycles of manifolds with boundary.
-/
import Canon.Lemmas.Bordism.EndsEmbedding
import Canon.Lemmas.Bordism.FundamentalCycleRel
import Canon.Lemmas.ChernSimons.BorderedCycles
import Canon.Lemmas.Manifold.FundamentalCycleRigid

/-!
# The boundary of a fundamental cycle

The boundary of a fundamental cycle of a compact manifold with oriented boundary is a fundamental
cycle of the boundary, with its orientation.  So a smooth fundamental cycle of a surface with
non-empty boundary is never a cycle.

## Main results

* `Manifold.Orientation.IsBoundary.exists_isFundamentalCycle_boundary_eq`
* `Manifold.SmoothFundamentalCycle.exists_isFundamentalCycle_chainBoundary_curve`
* `Manifold.SmoothFundamentalCycle.chainBoundary_ne_zero_curve`
* `BordismB.exists_smoothFundamentalCycle_chainBoundary_ne_zero`
-/

open scoped Manifold ContDiff
open AlgebraicTopology

noncomputable section

namespace Manifold

section General

variable {m : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]
  {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y] [IsManifold (𝓡 m) ∞ Y]
  {o : Orientation (𝓡∂ (m + 1)) X} {oY : Orientation (𝓡 m) Y} {j : Y → X} [NeZero m]

/-- The boundary of a fundamental cycle of a manifold with oriented boundary is the image of a
fundamental cycle of the boundary. -/
theorem Orientation.IsBoundary.exists_isFundamentalCycle_boundary_eq (hbd : oY.IsBoundary j o)
    (hj : ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ j) {w : singularChain X (m + 1)}
    (hw : IsFundamentalCycle o w) :
    ∃ y : singularChain Y m, IsFundamentalCycle oY y ∧
      singularChainBoundary X (m + 1) w = singularChainPush m ⟨j, hj.continuous⟩ y := by
  obtain ⟨c, hc, hci, hc0, hrev⟩ := hbd.exists_collar_reverses hj
  let W := bordismOfCollar hc hci hc0 hbd.2.2.1 hrev
  obtain ⟨y₀, y, -, hy, hb⟩ := W.exists_isFundamentalCycle_ends hw
  refine ⟨y, hy, ?_⟩
  rw [show y₀ = 0 from Finsupp.ext fun σ =>
    isEmptyElim (SingularSimplex.toMap σ (stdSimplex.vertex 0)), map_zero, sub_zero] at hb
  exact hb.trans (congrArg (singularChainPush m · y) (ContinuousMap.ext hc0))

end General

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 1)) S] [IsManifold (𝓡 1) ∞ S]
  {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanHalfSpace 2) Y] [IsManifold (𝓡∂ 2) ∞ Y]
  {o : Orientation (𝓡∂ 2) Y} {oS : Orientation (𝓡 1) S} {j : S → Y}

/-- The boundary of a smooth fundamental cycle of a bordered surface is the image of a
fundamental cycle of the boundary curve. -/
theorem SmoothFundamentalCycle.exists_isFundamentalCycle_chainBoundary_curve
    (hj : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ j) (hbd : oS.IsBoundary j o)
    (y : SmoothFundamentalCycle o 2) :
    ∃ z : singularChain S 1, IsFundamentalCycle oS z ∧
      toSingularChain 1 (chainBoundary 1 y.chain) = singularChainPush 1 ⟨j, hj.continuous⟩ z := by
  obtain ⟨z, hz, hb⟩ := hbd.exists_isFundamentalCycle_boundary_eq hj y.isFundamentalCycle
  exact ⟨z, hz, by rw [← hb, singularChainBoundary_toSingularChain]⟩

/-- A smooth fundamental cycle of a surface with non-empty boundary is not a cycle. -/
theorem SmoothFundamentalCycle.chainBoundary_ne_zero_curve [Nonempty S]
    (hj : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ j) (hbd : oS.IsBoundary j o)
    (y : SmoothFundamentalCycle o 2) : chainBoundary 1 y.chain ≠ 0 := by
  intro h
  obtain ⟨z, hz, hb⟩ := y.exists_isFundamentalCycle_chainBoundary_curve hj hbd
  rw [h, map_zero, eq_comm, ← map_zero (singularChainPush 1 ⟨j, hj.continuous⟩)] at hb
  have : IsManifold (𝓡 1) 1 S := IsManifold.of_le (n := ∞) (by decide)
  exact hz.ne_zero (d := 0) (BoundarylessManifold.isInteriorPoint (x := Classical.arbitrary S))
    (singularChainPush_injective 1 hbd.2.1.injective hb)

end Manifold

open Manifold in
/-- A two-dimensional bordism from the empty manifold to a non-empty curve, for example the disc,
has a smooth fundamental cycle, and none is a cycle: the boundary of each is the image of a
fundamental cycle of the curve. -/
theorem BordismB.exists_smoothFundamentalCycle_chainBoundary_ne_zero
    {S : BordismB.ClosedOrientedManifold 1} [Nonempty S.carrier]
    (W : BordismB (BordismB.ClosedOrientedManifold.empty 1) S) :
    Nonempty (SmoothFundamentalCycle W.orientation 2) ∧
      ∀ y : SmoothFundamentalCycle W.orientation 2, chainBoundary 1 y.chain ≠ 0 ∧
        ∃ z : singularChain S.carrier 1, IsFundamentalCycle S.orientation z ∧
          toSingularChain 1 (chainBoundary 1 y.chain) = singularChainPush 1 W.outEnd z := by
  have hempty : ∀ y₀ : singularChain (BordismB.ClosedOrientedManifold.empty 1).carrier 1,
      y₀ = 0 := fun y₀ =>
    Finsupp.ext fun σ => isEmptyElim (SingularSimplex.toMap σ (stdSimplex.vertex 0))
  refine ⟨?_, fun y => ?_⟩
  · obtain ⟨z⟩ := SmoothFundamentalCycle.nonempty_curve S.orientation
    obtain ⟨y₀, hy₀⟩ := (BordismB.ClosedOrientedManifold.empty 1).exists_isFundamentalCycle
    obtain ⟨w, hw, hbw⟩ := W.exists_isFundamentalCycle_boundary_eq hy₀ z.isFundamentalCycle
    rw [hempty y₀, map_zero, sub_zero] at hbw
    replace hbw := hbw.trans (toSingularChain_pushChain W.contMDiff_outEnd 1 z.chain).symm
    obtain ⟨v, hv⟩ := exists_chainBoundary_eq_one_of_boundary
      (by rw [chainBoundary_pushChain W.contMDiff_outEnd, z.chainBoundary_eq_zero, map_zero]) hbw
    obtain ⟨e, -, b, hb⟩ := exists_toSingularChain_homologous_of_boundary
      (z := w - toSingularChain 2 v) (k := 1) (n := 2)
      (by rw [map_sub, hbw, singularChainBoundary_toSingularChain, hv, sub_self])
    refine ⟨⟨v + e, ?_⟩⟩
    have h : toSingularChain 2 (v + e) = w + singularChainBoundary W.carrier 3 b := by
      rw [map_add, hb]
      abel
    rw [h]
    exact hw.add_singularChainBoundary b rfl
  · obtain ⟨y₀, z, -, hz, hb⟩ := W.exists_isFundamentalCycle_ends y.isFundamentalCycle
    rw [hempty y₀, map_zero, sub_zero, singularChainBoundary_toSingularChain] at hb
    refine ⟨fun h => ?_, z, hz, hb⟩
    rw [h, map_zero, eq_comm, ← map_zero (singularChainPush 1 W.outEnd)] at hb
    have : IsManifold (𝓡 1) 1 S.carrier := IsManifold.of_le (n := ∞) (by decide)
    exact hz.ne_zero (d := 0)
      (BoundarylessManifold.isInteriorPoint (x := Classical.arbitrary S.carrier))
      (singularChainPush_injective 1
        (fun a b hab => (Prod.ext_iff.1 (W.injective_outCollar hab)).2) hb)
