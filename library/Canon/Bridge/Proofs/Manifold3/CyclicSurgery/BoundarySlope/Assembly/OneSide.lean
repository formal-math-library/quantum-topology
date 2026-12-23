/-
Each side of a split has a band or is a second side of the tower.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Assembly.FreeSideData
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Band.Aspherical
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Band.BasePoint
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Band.Compressible
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Band.Induction
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Band.Injective

/-!
# One side

A side of a split has a band, with sections along the other strands in every order, or it is a
second side of the tower and the capped surface is injective in it.

## Main results

* `CyclicSurgery.Split.exists_bandSide_or_freeSide`
-/

open Set Function MulAction Topology
open TreeSpelling TreeAction FundamentalGroup
open scoped Manifold ContDiff
open Manifold3.CyclicSurgery (Tower.HasSections Tower.SideData Tower.IsAsphericalRelator)

noncomputable section

namespace CyclicSurgery.Split

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] (S : Split M)
  (hor : Canon.IsOrientableManifold 3 M) (hbd : range S.torus = TopManifold.boundary 3 M)
  [PathConnectedSpace S.surface] (x₀ : S.surface)
  (h₁ : IsPathConnected S.pieceOne) (h₂ : IsPathConnected S.pieceTwo)
  (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
    ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
      ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0))
  {τ : Circle × Circle → M} (hτ : IsEmbedding τ) {Ψ : Circle × Circle ≃ₜ Circle × Circle}
  (hP : ∀ q, S.torus q = τ (Ψ q)) {a b : ℤ}
  (hΨ : ((Ψ : C(Circle × Circle, Circle × Circle)).comp ⟨fun u => (u, 1), by fun_prop⟩).Homotopic
      ⟨fun z => (z ^ a, z ^ b), by fun_prop⟩ ∨
    ((Ψ : C(Circle × Circle, Circle × Circle)).comp ⟨fun u => (u, 1), by fun_prop⟩).Homotopic
      ⟨fun z => (z ^ (-a), z ^ (-b)), by fun_prop⟩)
  (hmin : ∀ G' : Set M, Canon.IsSmoothTwoSidedSurface G' → IsConnected G' →
    (G' ∩ range τ).Nonempty → HasSlope τ a b G' → Manifold3.IsPi1Injective G' →
    IsCompressedWithin τ a b G' S.pieceOne (2 * S.num) →
    Nat.card (ConnectedComponents (τ ⁻¹' G')) < 2 * S.num →
      Manifold3.IsBoundaryParallel G')
  (hinj : Function.Injective
    (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S.surface, M)) x₀))
  (hs : ∀ k, 0 < k → S.sideStrand x₀ k ∉ (S.sideIncl x₀ (decide (Odd k))).range)
  (hmal : ∀ h, h * S.periodHom x₀ (.ofAdd (1, 0)) * h⁻¹ ∈ (S.periodHom x₀).range →
    h ∈ (S.periodHom x₀).range)
  (htwo : S.periodHom x₀ (.ofAdd (2, 0)) ≠ 1)
  (hgenus : ¬ Surface.IsOfType S.surface 0 (2 * S.num) 0)

include hor hbd h₁ h₂ hflat hτ hP hΨ hmin hinj hs hmal htwo hgenus in
/-- **One side.** A band with sections along the other strands, or a second side of the tower
with the capped surface injective. -/
theorem exists_bandSide_or_freeSide :
    (∃ i < S.num, (S.circleKernel (Set.inclusion inter_subset_left x₀)
        (filledCircles ((Finset.range S.num).erase i))).comap (S.tubedHomOne x₀ i) ≤
      S.circleKernel (S.intoTubed (2 * i + 1) x₀) (filledCircles ((Finset.range S.num).erase i)) ∧
      ∀ {n : ℕ} {ord : Fin n → ℕ}, Injective ord →
        Finset.univ.image ord = (Finset.range S.num).erase i →
        Tower.HasSections (QuotientGroup.mk' (S.circleKernel
            (Set.inclusion (inter_subset_left : S.surface ⊆ S.pieceOne) x₀)
            (filledCircles (Finset.univ.image ord)))) fun j => S.pieceLoop x₀ (ord j)) ∨
    (Nonempty (Tower.SideData (S.surfaceHomOne x₀) (S.strandOne x₀)
      (fun i : Fin S.num => S.loop x₀ (2 * (i : ℕ)))
      (QuotientGroup.mk' (S.circleKernel x₀ univ))) ∧
     (S.circleKernel (Set.inclusion inter_subset_left x₀) univ).comap (S.surfaceHomOne x₀) ≤
      S.circleKernel x₀ univ) := by
  have hess := S.not_nullhomotopic_circle_zero x₀ htwo
  have htree := fun L hL i hi hiL hF hn =>
    S.exists_tubeTree hor hbd x₀ h₁ hflat (L := L) hL (i := i) hi hiL hF hn
  have hFy : ∀ (i : ℕ) (y : FundamentalGroup S.surface x₀),
      S.tubedHomOne x₀ i (FundamentalGroup.map (S.intoTubed (2 * i + 1)) x₀ y) =
        S.surfaceHomOne x₀ y :=
    fun i => DFunLike.congr_fun (S.tubedHomOne_comp_intoTubed x₀ i)
  have hleft : ∀ L ⊆ Finset.range S.num, ∀ i < S.num, ∀ j < S.num, i ∉ L → j ∉ L → i ≠ j →
      ¬ (S.circleKernel (Set.inclusion inter_subset_left x₀) (filledCircles L)).comap
        (S.tubedHomOne x₀ i) ≤ S.circleKernel (S.intoTubed (2 * i + 1) x₀) (filledCircles L) :=
    fun L hL i hi j hj hiL hjL hij =>
      S.not_tubedInjective_of_strand_left hor hbd x₀ h₁ h₂ hflat hτ hP hΨ hmin hinj hess hL hi hj
        hiL hjL hij
  have hstep : ∀ L ⊆ Finset.range S.num, ∀ i < S.num, i ∉ L →
      (S.circleKernel (Set.inclusion inter_subset_left x₀) (filledCircles L)).comap
        (S.surfaceHomOne x₀) ≤ S.circleKernel x₀ (filledCircles L) →
      ¬ (S.circleKernel (Set.inclusion inter_subset_left x₀) (filledCircles L)).comap
        (S.tubedHomOne x₀ i) ≤ S.circleKernel (S.intoTubed (2 * i + 1) x₀) (filledCircles L) →
      (S.circleKernel (Set.inclusion inter_subset_left x₀) (filledCircles (insert i L))).comap
        (S.surfaceHomOne x₀) ≤ S.circleKernel x₀ (filledCircles (insert i L)) :=
    fun L hL i hi hiL hF hn => by
      obtain ⟨V, _, T, W, u, v, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
        htree L hL i hi hiL hF hn
      exact h
  -- every step whose tube compresses gives an aspherical circle
  have hasph : ∀ L ⊆ Finset.range S.num, ∀ i < S.num, i ∉ L →
      ¬ (S.circleKernel (Set.inclusion inter_subset_left x₀) (filledCircles L)).comap
        (S.tubedHomOne x₀ i) ≤ S.circleKernel (S.intoTubed (2 * i + 1) x₀) (filledCircles L) →
      Tower.IsAsphericalRelator (QuotientGroup.mk' (S.circleKernel
        (Set.inclusion (inter_subset_left : S.surface ⊆ S.pieceOne) x₀) (filledCircles L))
          (S.pieceLoop x₀ i)) := fun L hL i hi hiL hn => by
    obtain ⟨V, _, T, W, u, v, hT, hWc, hGW, -, hu, hv, hone, hW, hloc, hmov, hroot, -⟩ :=
      htree L hL i hi hiL (S.surfaceInjective_of_ne_range x₀ hinj hstep hleft hL
        fun h => hiL (h ▸ Finset.mem_range.2 hi)) hn
    have hy : RepresentsLoop (S.loop x₀ (2 * i)) (S.surfaceCircle (2 * i + 1)) :=
      S.representsLoop_loop x₀ (2 * i)
    refine S.isAsphericalRelator_pieceLoop_of_tree x₀ L i hT hWc hGW hu hv hone hW hloc
      (fun z hz h => hmov _ hy z hz ?_) fun r hr k h => hroot hgenus _ hy r hr k h
    rw [MonoidHom.comp_apply, hFy]
    exact h
  by_cases hband : ∃ i < S.num, (S.circleKernel (Set.inclusion inter_subset_left x₀)
      (filledCircles ((Finset.range S.num).erase i))).comap (S.tubedHomOne x₀ i) ≤
      S.circleKernel (S.intoTubed (2 * i + 1) x₀) (filledCircles ((Finset.range S.num).erase i))
  · obtain ⟨i, hi, hband⟩ := hband
    refine .inl ⟨i, hi, hband, fun {n ord} hord himg =>
      S.hasSections_of_forall_filled x₀ hord fun L hL j hj hjL => ?_⟩
    rw [himg] at hL hj
    obtain ⟨hji, hjm⟩ := Finset.mem_erase.1 hj
    have hL' := hL.trans (Finset.erase_subset _ _)
    exact hasph L hL' j (Finset.mem_range.1 hjm) hjL (hleft L hL' j (Finset.mem_range.1 hjm) i hi
      hjL (fun h => Finset.notMem_erase i _ (hL h)) hji)
  · push Not at hband
    have hlast : ∀ L ⊆ Finset.range S.num, ∀ i < S.num, i ∉ L →
        ¬ (S.circleKernel (Set.inclusion inter_subset_left x₀) (filledCircles L)).comap
          (S.tubedHomOne x₀ i) ≤
          S.circleKernel (S.intoTubed (2 * i + 1) x₀) (filledCircles L) := fun L hL i hi hiL => by
      by_cases h : L = (Finset.range S.num).erase i
      · exact h ▸ hband i hi
      · obtain ⟨j, hj, hjL⟩ : ∃ j ∈ (Finset.range S.num).erase i, j ∉ L :=
          Finset.not_subset.1 fun hsub => h (subset_antisymm (Finset.subset_erase.2 ⟨hL, hiL⟩) hsub)
        obtain ⟨hji, hjm⟩ := Finset.mem_erase.1 hj
        exact hleft L hL i hi j (Finset.mem_range.1 hjm) hiL hjL (Ne.symm hji)
    have hn := S.num_pos
    have hC := S.capped_injective_of_not_tubedInjective x₀ hinj hstep hleft hn (hband 0 hn)
    have hsec := S.hasSections_capped x₀ fun L hL i hi hiL =>
      hasph L hL i hi hiL (hlast L hL i hi hiL)
    refine .inr ⟨?_, hC⟩
    have hL : (Finset.range S.num).erase 0 ⊆ Finset.range S.num := Finset.erase_subset _ _
    have hne : (Finset.range S.num).erase 0 ≠ Finset.range S.num := fun h =>
      Finset.notMem_erase 0 _ (h.symm ▸ Finset.mem_range.2 hn)
    have hF := S.surfaceInjective_of_ne_range x₀ hinj hstep hleft hL hne
    obtain ⟨V, act, T, W, u, v, hT, hWc, hGW, huv, hu, hv, hone, hW, hloc, hmov, hroot, -⟩ :=
      htree _ hL 0 hn (Finset.notMem_erase 0 _) hF (hband 0 hn)
    have hy : RepresentsLoop (S.loop x₀ (2 * 0)) (S.surfaceCircle (2 * 0 + 1)) :=
      S.representsLoop_loop x₀ (2 * 0)
    have hmoves : ∀ z ∈ W, QuotientGroup.mk' (S.circleKernel (Set.inclusion inter_subset_left x₀)
        (filledCircles ((Finset.range S.num).erase 0))) (S.surfaceHomOne x₀ (S.loop x₀ (2 * 0)))
          • z ≠ z := fun z hz h => hmov _ hy z hz (by
      rw [MonoidHom.comp_apply, hFy]
      exact h)
    obtain ⟨A₀, hLI, hle, hstr⟩ := S.exists_bandFree hor hbd x₀ h₁ h₂ hflat hτ hP hΨ hmin hinj hs
      hmal htwo hgenus hn hF hC hT hWc hGW huv hu hv hone hW hloc hmoves (hroot hgenus _ hy)
    exact S.nonempty_freeSideData x₀ hC hLI hle hstr hsec

end CyclicSurgery.Split

end
