/-
The circle of a strand is aspherical in the piece with some strands filled.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Stages.Chain
import Canon.Lemmas.Manifold3.CyclicSurgery.Tower.Aspherical

/-!
# The circle of a strand is aspherical

In the tree of a surface tubed along a strand, with some strands filled, the image of the group of
the tubed surface keeps a part and the circle of the strand moves all of it.  So this circle is
aspherical in the group of the piece with these strands filled, if it is no proper power.

## Main results

* `CyclicSurgery.Split.isAsphericalRelator_pieceLoop_of_tree`
-/

open Set MulAction
open Manifold3.CyclicSurgery.Tower
open TreeSpelling TreeAction

noncomputable section

namespace CyclicSurgery.Split

variable {M : Type} [TopologicalSpace M] (S : Split M) [PathConnectedSpace S.surface]
  (x₀ : S.surface)

/-- **The circle of a strand is aspherical.**  The hypotheses are those of the tree of the
surface tubed along the strand `i` with the strands `L` filled. -/
theorem isAsphericalRelator_pieceLoop_of_tree (L : Finset ℕ) (i : ℕ) {V : Type}
    [MulAction (FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀) ⧸
      S.circleKernel (Set.inclusion inter_subset_left x₀) (filledCircles L)) V]
    {T : SimpleGraph V}
    (hT : IsFreeOnEdges
      (FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀) ⧸
        S.circleKernel (Set.inclusion inter_subset_left x₀) (filledCircles L)) T)
    {W : Set V} (hWc : (T.induce W).Preconnected)
    (hGW : ∀ γ ∈ ((QuotientGroup.mk' (S.circleKernel (Set.inclusion inter_subset_left x₀)
      (filledCircles L))).comp (S.tubedHomOne x₀ i)).range, ∀ v ∈ W, γ • v ∈ W)
    {u v : V} (hu : u ∈ W) (hv : v ∈ W)
    (hone : ∀ ⦃x y⦄, T.Adj x y → ∃ γ : FundamentalGroup S.pieceOne
      (Set.inclusion inter_subset_left x₀) ⧸ S.circleKernel (Set.inclusion inter_subset_left x₀)
        (filledCircles L), s(γ • u, γ • v) = s(x, y))
    (hW : ∀ ⦃x y⦄, T.Adj x y → x ∈ W → y ∈ W →
      ∀ γ : FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀) ⧸
          S.circleKernel (Set.inclusion inter_subset_left x₀) (filledCircles L),
        γ • x ∈ W → γ • y ∈ W →
        γ ∈ ((QuotientGroup.mk' (S.circleKernel (Set.inclusion inter_subset_left x₀)
          (filledCircles L))).comp (S.tubedHomOne x₀ i)).range)
    (hloc : ∀ z ∈ W, IsLocallyIndicable (stabilizer
      ((QuotientGroup.mk' (S.circleKernel (Set.inclusion inter_subset_left x₀)
        (filledCircles L))).comp (S.tubedHomOne x₀ i)).range z))
    (hmoves : ∀ z ∈ W, QuotientGroup.mk' (S.circleKernel (Set.inclusion inter_subset_left x₀)
        (filledCircles L)) (S.pieceLoop x₀ i) • z ≠ z)
    (hroot : ∀ r ∈ ((QuotientGroup.mk' (S.circleKernel (Set.inclusion inter_subset_left x₀)
        (filledCircles L))).comp (S.tubedHomOne x₀ i)).range, ∀ k : ℕ,
      QuotientGroup.mk' (S.circleKernel (Set.inclusion inter_subset_left x₀)
        (filledCircles L)) (S.pieceLoop x₀ i) = r ^ k → k ≤ 1) :
    IsAsphericalRelator (QuotientGroup.mk' (S.circleKernel
      (Set.inclusion (inter_subset_left : S.surface ⊆ S.pieceOne) x₀) (filledCircles L))
        (S.pieceLoop x₀ i)) := by
  set q := QuotientGroup.mk' (S.circleKernel
    (Set.inclusion (inter_subset_left : S.surface ⊆ S.pieceOne) x₀) (filledCircles L))
  have hmem : q (S.pieceLoop x₀ i) ∈ (q.comp (S.tubedHomOne x₀ i)).range :=
    ⟨FundamentalGroup.map (S.intoTubed (2 * i + 1)) x₀ (S.loop x₀ (2 * i)),
      congrArg q (DFunLike.congr_fun (S.tubedHomOne_comp_intoTubed x₀ i) (S.loop x₀ (2 * i)))⟩
  refine isAsphericalRelator_of_invariant (w := ⟨_, hmem⟩) hT hGW ⟨u, hu⟩ hWc (fun x y h => ?_) hW
    hloc hmoves fun r k h => hroot r r.2 k (congrArg Subtype.val h)
  obtain ⟨γ, hγ⟩ := hone h
  refine ⟨γ⁻¹, ?_⟩
  rcases Sym2.eq_iff.1 hγ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [inv_smul_smul, hu, hv]

end CyclicSurgery.Split

end
