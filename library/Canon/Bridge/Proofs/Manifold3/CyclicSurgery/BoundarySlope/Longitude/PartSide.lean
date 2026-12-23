/-
A part of the surface of a stage as the surface of a side with the group of the stage.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Band.Far
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Band.StrandSide
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Band.StrandStage
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Stages.ComponentSide

/-!
# The side of a part of the surface of some strands

Let a set of the first piece be, outside the open discs, a part that is open and closed in the
surface of the stage with the strands `L` and `K` filled.  Taking out the bands of `K` makes the
stage of `L` the side of this part punctured at the centres of the discs of `K`, with the same
group, and the loops of the set map to it as they do through the first piece.

## Main results

* `CyclicSurgery.Split.exists_part_side`
-/

open Set Function Metric Topology Real FundamentalGroup Canon
open scoped Manifold ContDiff NNReal

noncomputable section

namespace CyclicSurgery.Split

open TubedPosition.SolidParam

variable {M W : Type} [TopologicalSpace M] [T2Space M] [TopologicalSpace W] [T2Space W]
  [CompactSpace W] [SecondCountableTopology W] {S : Split M} {P : TubedPosition W}
  (E : P.SolidParam) (hW : Canon.manifoldInterior 3 W = univ)
  (hor : Canon.IsOrientableManifold 3 W)
  (hflat : ∀ x ∈ P.surface, x ∉ range P.chart →
    ∃ Φ : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin 2) × ℝ), x ∈ Φ.source ∧
      ∀ y ∈ Φ.source, (y ∈ P.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ P.outer ↔ (Φ y).2 ≤ 0))
  {j : M → W} (hnum : P.num = S.num) (hj : IsEmbedding j)
  (hone : P.pieceOne = j '' S.pieceOne)
  (hpos : ∀ q (r : ℝ≥0), P.chart (q, r) = j (S.collar (q, r)))
  [PathConnectedSpace S.pieceOne]

omit [T2Space W] [CompactSpace W] [SecondCountableTopology W] in
/-- A part off whose open discs the set is path connected is path connected. -/
theorem isPathConnected_of_diff_balls {U : Set Circle} {C : Set W} (hCc : IsClosed C)
    (hrest : IsClosed (E.stageSurface U \ C)) (hpc : IsPathConnected (C \ E.hat ''
      (ball 0 1 ×ˢ caps P U))) : IsPathConnected C := by
  obtain ⟨x, hx, hjoin⟩ := hpc
  refine ⟨x, hx.1, fun {y} hy => ?_⟩
  by_cases hb : y ∈ E.hat '' (ball 0 1 ×ˢ caps P U)
  swap
  · exact (hjoin ⟨hy, hb⟩).mono sdiff_subset
  obtain ⟨⟨z, θ⟩, ⟨hz, hθ⟩, rfl⟩ := hb
  have hdisc := E.hat_mem_of_clopen hCc hrest hθ hy
  refine ((hjoin ⟨hdisc 1, ?_⟩).mono sdiff_subset).trans ?_
  · rintro ⟨⟨w, η⟩, ⟨hw, -⟩, e⟩
    obtain rfl : w = 1 := congrArg Prod.fst (E.isOpenEmbedding_hat.injective e)
    simp at hw
  refine ((((convex_closedBall (0 : ℂ) 1).isPathConnected
    ⟨0, mem_closedBall_self zero_le_one⟩).image
      (E.isOpenEmbedding_hat.continuous.comp (show Continuous fun w : ℂ => (w, θ) by
        fun_prop))).joinedIn _ (mem_image_of_mem _ (show (1 : ℂ) ∈ closedBall (0 : ℂ) 1 by simp))
    _ (mem_image_of_mem _ (ball_subset_closedBall hz))).mono ?_
  rintro _ ⟨w, -, rfl⟩
  exact hdisc w

include hW hor hflat hnum hj hone hpos in
/-- **The side of a part.** -/
theorem exists_part_side {L K : Finset ℕ} (hL : L ⊆ Finset.range P.num)
    (hK : K ⊆ Finset.range P.num) (hLK : Disjoint L K) {C : Set W}
    (hC : C ⊆ E.stageSurface (strandArcs P.num L ∪ strandArcs P.num K)) (hCc : IsClosed C)
    (hrest : IsClosed (E.stageSurface (strandArcs P.num L ∪ strandArcs P.num K) \ C))
    {Y : Set M} [PathConnectedSpace Y] (hY1 : Y ⊆ S.pieceOne)
    (hY : j '' Y = C \ E.hat '' (ball 0 1 ×ˢ caps P (strandArcs P.num L ∪ strandArcs P.num K)))
    {Z : Set Circle} (hZ : IsClosed Z) (hKZ : Disjoint (strandArcs P.num K) Z)
    (hray : ∀ q : (Circle × Circle) × ℝ≥0, S.collar q ∈ Y → q.1.2 ∉ Z → ∀ r,
      S.collar (q.1, r) ∈ Y)
    (y₀ : Y) (hy₀ : ∀ q, S.collar q = (y₀ : M) → q.1.2 ∈ Z ∨ 2 ≤ q.2)
    (k : C(S.pieceOne, E.stage (strandArcs P.num L))) (hk : ∀ z, (k z : W) = j z) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : SigmaCompactSpace N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N) (ν : N ≃ₜ W)
      (T : ClosedOrientedManifold 2) (Φ : T.carrier ≃ₜ C) (Q : Set T.carrier)
      (Ls : LevelSide T Q N) (s : C(Y, (Qᶜ : Set T.carrier)))
      (ι : C(Ls.side, E.stage (strandArcs P.num L)))
      (hb : ι (Ls.inclusion (s y₀)) = k (Set.inclusion hY1 y₀)),
      ConnectedSpace T.carrier ∧ (∀ p, p ∈ Q ↔ (Φ p : W) ∈ E.centres (strandArcs P.num K)) ∧
      (∀ y, (Φ (s y) : W) = j y) ∧ Surjective (FundamentalGroup.map s y₀) ∧
      (FundamentalGroup.map s y₀).ker = S.circleKernel y₀ (filledCircles L) ∧
      (∀ y, (ι y : W) = ν y) ∧ Bijective (mapOfEq ι hb) ∧
      (∀ c, mapOfEq ι hb (FundamentalGroup.map Ls.inclusion _ (FundamentalGroup.map s y₀ c)) =
        FundamentalGroup.map k _
          (FundamentalGroup.map ⟨Set.inclusion hY1, continuous_inclusion hY1⟩ y₀ c)) ∧
      (∀ p ∉ Q, (Φ p : W) ∉ E.hat '' (closedBall 0 2 ×ˢ caps P (strandArcs P.num K)) →
        ν (Ls.incl p) = Φ p) ∧
      (∀ p ∉ Q, ν (Ls.incl p) ∈
        E.stageSurface (strandArcs P.num L) \ E.band (strandArcs P.num K)) ∧
      Ls.domain = ({x | ν x ∈ E.stageSurface (strandArcs P.num L)} \ Ls.incl '' Qᶜ)ᶜ ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ Ls.height ∧
      (∀ x, Ls.height x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) Ls.height x ≠ 0) ∧
      (∀ x, Ls.height x = 0 ↔ ν x ∈ E.stageSurface (strandArcs P.num L)) ∧
      ∀ x, 0 ≤ Ls.height x ↔ ν x ∈ E.stage (strandArcs P.num L) := by
  have hpY : IsPathConnected (j '' Y) :=
    (isPathConnected_iff_pathConnectedSpace.2 ‹_›).image hj.continuous
  obtain ⟨cs, hmf, T, Φ, Q, Ls, ι, hT, hQ, hι, hιb, hfix, hmem, hdom, hsm, hreg, hzero, hside⟩ :=
    E.exists_component_side (isArcs_strandArcs P.num_pos L) (isArcs_strandArcs P.num_pos K)
      (disjoint_strandArcs P.num_pos hL hK hLK) hW hor hflat
      (hone ▸ (isPathConnected_iff_pathConnectedSpace.2 inferInstance).image hj.continuous)
      hC (isPathConnected_of_diff_balls E hCc hrest (hY ▸ hpY)) hCc hrest
  have hmemY : ∀ y : Y, j y ∈ C \ E.hat '' (ball 0 1 ×ˢ
      caps P (strandArcs P.num L ∪ strandArcs P.num K)) := fun y =>
    hY.subset (mem_image_of_mem j y.2)
  let s : C(Y, (Qᶜ : Set T.carrier)) :=
    ⟨fun y => ⟨Φ.symm ⟨j y, (hmemY y).1⟩, fun h => (hmemY y).2 (by
      obtain ⟨⟨w, θ⟩, ⟨rfl : w = 0, hθ⟩, e⟩ := (hQ _).1 h
      exact ⟨(0, θ), ⟨mem_ball_self one_pos, .inr hθ.1, hθ.2⟩, by simpa using e⟩)⟩,
      (Φ.symm.continuous.comp
        ((hj.continuous.comp continuous_subtype_val).subtype_mk _)).subtype_mk _⟩
  have hs : ∀ y, (Φ (s y) : W) = j y := fun y => by simp [s]
  have hfar : ∀ y : Y, (∀ q, S.collar q = (y : M) → q.1.2 ∈ caps P (strandArcs P.num K) →
      1 < q.2) → (ι (Ls.inclusion (s y)) : W) = j y := fun y hy => by
    rw [hι]
    exact (hfix (s y) (s y).2
      (hs y ▸ notMem_discs_of_far E hpos hj (hY1 y.2) hone hy)).trans (hs y)
  have hb : ι (Ls.inclusion (s y₀)) = k (Set.inclusion hY1 y₀) := Subtype.ext
    ((hfar y₀ fun q hq hθ => (hy₀ q hq).elim (fun h => absurd h (disjoint_left.1 hKZ hθ.1))
      (lt_of_lt_of_le one_lt_two)).trans (hk (Set.inclusion hY1 y₀)).symm)
  obtain ⟨hsur, hker⟩ := exists_strands_group_of_clopen E hW hflat hnum hj hpos hL hK hLK hC hCc
    hrest hY Φ hQ s hs y₀
  refine ⟨W, inferInstance, inferInstance, inferInstance, cs, hmf, Homeomorph.refl W, T, Φ, Q, Ls,
    s, ι, hb, hT, hQ, hs, hsur, hker, hι, bijective_mapOfEq hb (hιb _), fun c => ?_, hfix, hmem,
    hdom, hsm, hreg, hzero, hside⟩
  let f : C(Y, E.stage (strandArcs P.num L)) := ι.comp (Ls.inclusion.comp s)
  let g : C(Y, E.stage (strandArcs P.num L)) :=
    k.comp ⟨Set.inclusion hY1, continuous_inclusion hY1⟩
  have h1 : mapOfEq f (y := k (Set.inclusion hY1 y₀)) hb = mapOfEq g rfl :=
    S.mapOfEq_eq_of_eqOn_far (f := f) (g := g) (Θ := caps P (strandArcs P.num K))
      (finite_caps (P := P) _).isClosed
      hZ (hKZ.mono_left fun θ h => h.1) hray
      (fun y hy => Subtype.ext ((hfar y hy).trans (hk (Set.inclusion hY1 y)).symm)) hy₀ hb rfl
  obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
  have h := DFunLike.congr_fun h1 (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))
  simp only [mapOfEq_apply] at h ⊢
  exact (congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)).trans
    (h.trans (congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)))

end CyclicSurgery.Split

end
