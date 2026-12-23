/-
The blocks of a bundle component of a normal fibred submanifold.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Vertical.BlocksOfPieces
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Vertical.CuttingExists
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Vertical.RegionCharts
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Vertical.UprightWalls
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalMinimal

/-!
# The blocks of a bundle component with squares in it

A bundle component of a normal fibred submanifold is made of blocks glued along rectangles, in
which normal squares inside it are upright: the blocks are products over its regions in the balls
and over its strips in thin slabs.

## Main results

* `SkeinStructure.Guts.exists_blocks_of_squares`.
-/

open Set Topology Metric Manifold3
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type} [TopologicalSpace X] [T2Space X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

/-- **A bundle component with normal squares in it consists of blocks.** -/
theorem exists_blocks_of_squares (hX : IsPared P) (hor : Canon.IsOrientableManifold 3 X)
    (hD : D.IsPrime) (hm : 0 < m) {C : Set X} (hC : D.IsNormalFibred C) {l : ℕ}
    {q : Fin l → C(I × I, X)} (hq : IsBandFamily P (fun i : Fin 0 => i.elim0) q)
    (hn : ∀ j, IsNormalSquare D (q j)) (hqC : ∀ j, range (q j) ⊆ interior C)
    (hqA : ∀ j, ∀ e : I, e = 0 ∨ e = 1 →
      ¬ JoinedIn (P ∩ parabolic P) (q j (e, 0)) (q j (e, 1)))
    {x : X} (hx : x ∈ intervalBundlePart P C) :
    ∃ b k, ∃ B : Blocks P (connectedComponentIn C x) b k, ∀ r,
      ∃ (n : ℕ) (γ : Fin n → C(I, closedBall (0 : ℂ) 1)), (∀ i, IsProperArc (γ i)) ∧
        Pairwise (fun i i' => Disjoint (range (γ i)) (range (γ i'))) ∧
        (∀ i t, t = 0 ∨ t = 1 → ∀ j, B.owner j = r → γ i t ≠ B.arc j 0 ∧ γ i t ≠ B.arc j 1) ∧
        B.block r ⁻¹' (⋃ j, range (q j)) = (⋃ i, range (γ i)) ×ˢ univ := by
  classical
  have := hX.compactSpace
  obtain ⟨ε, h0, h1, hprod', K, ⟨𝒲⟩⟩ := hC.exists_cutting hX hD hq hn hqC hqA
  have hD' : (D.thin h0 h1).IsPrime := DiscSystem.IsPrime.thin h0 h1 hD
  have hR : IsClosed (⋃ j, range (q j)) :=
    isClosed_iUnion_of_finite fun j => (isCompact_range (q j).continuous).isClosed
  have hRC : (⋃ j, range (q j)) ⊆ interior C := iUnion_subset hqC
  have hCR : Disjoint (frontier C) (⋃ j, range (q j)) :=
    disjoint_left.2 fun y hy hyR => hy.2 (hRC hyR)
  obtain ⟨hCcl, hcl, -⟩ := hC.isFibred
  have hFA : Disjoint (frontier C) (parabolic P) := by
    obtain ⟨k₀, a, H, hfr⟩ := exists_isBandFamily_frontier hX.subset_boundary hC.isFibred hq hqC
    refine disjoint_left.2 fun y hy hyA => ?_
    obtain ⟨i, p, rfl⟩ := mem_iUnion.1 (hfr.symm.subset hy)
    exact H.annulus_notMem_parabolic hX i p hyA
  have hprod : ∀ i z (t : ℝ), |t| ≤ 2 →
      ((D.thin h0 h1).slab i (z, t) ∈ C ↔ (D.thin h0 h1).slab i (z, 0) ∈ C) := fun i z t ht =>
    (hprod' i z t ht).trans (hprod' i z 0 (by norm_num)).symm
  have hWc : IsCompact (connectedComponentIn C x) :=
    hCcl.isCompact.of_isClosed_subset (closure_subset_iff_isClosed.1
      (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure (mem_connectedComponentIn hx.1))
        (closure_minimal (connectedComponentIn_subset C x) hCcl)))
      (connectedComponentIn_subset C x)
  obtain ⟨N, di, G, hGi, hGd, hGW, hGe, hGj, hGn, hGf, hGs, hGc⟩ :=
    K.exists_strips hR hCR hcl hprod hX.isClosed hD' hx.2 hWc (connectedComponentIn_subset C x)
      fun L hL hLp hne => subset_connectedComponentIn_of_nonempty hL hLp hne
  obtain ⟨ρ, g, hgi, hgd, hgW, hgP, hgin, hgrim, hgside, hgline⟩ :=
    𝒲.exists_region_charts hX hD' hm hR hRC hcl hFA hprod hx.2 hWc di G hGi hGd hGW hGe hGj hGn
      hGf hGs hGc
  obtain ⟨g', hg'i, hg'r, hg'rim, hg'P, hg'in, hg'R⟩ :=
    𝒲.exists_upright_charts hR hRC di G g hgi hgd hgW hgP hgin hgrim hgline
  refine exists_blocks_of_pieces hX hor hR hRC hFA hprod K di G hGi hGd hGW hGe hGn hGf hGs hGc g'
    hg'i (fun r r' h => by show Disjoint _ _; rw [hg'r, hg'r]; exact hgd h)
    ((iUnion_congr hg'r).trans hgW) hg'P hg'in
    (fun r z hz => ?_) (fun s b => ?_) hg'R
  · have hrim : ∀ u, g' r (z, u) = g r (z, u) := fun u => hg'rim r (z, u) hz
    rcases hgrim r z hz with h | h | ⟨s, b, a, ha0, ha1, h⟩
    · exact Or.inl fun u => by rw [hrim]; exact h u
    · exact Or.inr (Or.inl fun u => by rw [hrim]; exact h u)
    · exact Or.inr (Or.inr ⟨s, b, a, ha0, ha1, by rw [hrim]; exact h 0⟩)
  · obtain ⟨r, θ, θ', f, hne, hlt, h⟩ := hgside s b
    exact ⟨r, θ, θ', f, hne, hlt, fun a u =>
      (hg'rim r _ (Circle.norm_coe _)).trans (h a u)⟩

end SkeinStructure.Guts

end
