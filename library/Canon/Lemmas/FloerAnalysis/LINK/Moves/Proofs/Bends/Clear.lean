/-
A diagram at a bend with axes out of the chart and off the old systems.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Bends.PushedOut
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.OffBend
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.SquareRegion

/-!
# Clearing the chart of a bend

Two crossing systems of a side go, with the ovals in front, to systems of a bend.  Steps make the
axes of a diagram placed at the bend miss these, and a push carries them out of the chart.

## Main results

* `FloerAnalysis.Link.LinkPointed.IsPlacedFor.exists_clearedAxes`.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

open Canon Canon.BirthModel MOV Bridge.Stable

variable {M : Canon.ClosedOrientedManifold 3} {r k : ℕ} {P : LinkPointed k}
  {L : Knot.Link (𝓡 3) M.carrier r} {comp : Fin k → Fin r} {V : Set M.carrier}
  {e : P.D.Surface → M.carrier} {A : SplittingNode M}
  {ψ : OpenPartialHomeomorph M.carrier Space}
  {S₀ : Type} [TopologicalSpace S₀] [ChartedSpace ℂ S₀] [RiemannSurface S₀] [CompactSpace S₀]
  [ConnectedSpace S₀] {e₀ : S₀ → M.carrier}

/-- **Clearing.**  Steps lead from a diagram placed at a bend of the side of a node to one whose
axes are out of the chart and off given systems of the side. -/
theorem LinkPointed.IsPlacedFor.exists_clearedAxes [ConnectedSpace M.carrier]
    (h : P.IsPlacedFor L comp V e) (hψ : IsBendChart ∅ A.middle.lowSide V ψ)
    (h₀ : IsFrontierSurface A.middle.lowSide e₀)
    {G H : Fin A.genus → Circle → S₀} (hG : IsSystem ∅ G) (hH : IsSystem ∅ H)
    (hGH : HeegaardFloer.CurveFamily.Crosses G H)
    (hGnull : ∀ i, ∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ closure A.middle.lowSide ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e₀ (G i u))
    (hHnull : ∀ i, ∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ A.middle.lowSideᶜ ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e₀ (H i u))
    {δ : ℂ → S₀} {O : Set ℂ} (hδ : BP.IsDisc δ O) (hO : closedBall (0 : ℂ) 2 ⊆ O)
    (hδ0 : e₀ (δ 0) = ψ.symm 0)
    (hδG : Disjoint (δ '' closedBall (0 : ℂ) 2) ((⋃ i, range (G i)) ∪ ⋃ i, range (H i)))
    {C : Set M.carrier} (hC : ψ.source ⊆ C)
    (hCδ : ∀ x, e₀ x ∈ C → x ∈ δ '' ball (0 : ℂ) 1) :
    ∃ (k' : ℕ) (Q : LinkPointed k') (comp' : Fin k' → Fin r) (L' : Knot.Link (𝓡 3) M.carrier r)
      (e' : Q.D.Surface → M.carrier) (π : Equiv.Perm (Fin k')) (ξ η : Fin k' → ℂ → Q.D.Surface),
      LeadsTo ⟨k, P, comp⟩ ⟨k', Q, comp'⟩ ∧ L.IsotopicB L' ∧ Q.IsPlacedFor L' comp' V e' ∧
      Q.D.genus = A.genus + 1 ∧
      IsAxes Q.z Q.w (⋃ i, range (Q.D.lower i)) ξ ∧
      IsAxes Q.w (Q.z ∘ π) (⋃ i, range (Q.D.upper i)) η ∧
      Disjoint (e' '' (axisSet ξ ∪ axisSet η)) C ∧
      Disjoint (e' '' axisSet ξ) (e₀ '' ⋃ i, range (G i)) ∧
      Disjoint (e' '' axisSet η) (e₀ '' ⋃ i, range (H i)) := by
  have hflat : IsFlatSide A.middle.lowSide := isFlatSide_lowSide A
  obtain ⟨N', hN', hVN⟩ := IsBend.exists_node (Relation.ReflTransGen.refl)
    (⟨ψ, hψ.1, hψ.2.1, hψ.2.2.1, hψ.2.2.2.1⟩ : IsBend A.middle.lowSide V)
  have hgen : P.D.genus = A.genus + 1 :=
    ((IsFrontierSurface.of_isPlaced h.toIsPlaced).genus_eq hVN.symm).trans hN'
  -- the circles are off the chart
  have hoff : ∀ x ∈ (⋃ i, range (G i)) ∪ ⋃ i, range (H i),
      x ∉ δ '' closedBall (0 : ℂ) 2 ∧ e₀ x ∉ ψ.source := fun x hx =>
    ⟨fun hm => disjoint_left.1 hδG hm hx, fun hs =>
      disjoint_left.1 hδG (image_mono (ball_subset_closedBall.trans
        (closedBall_subset_closedBall one_le_two)) (hCδ x (hC hs))) hx⟩
  obtain ⟨q, φ, a, b, hm⟩ := exists_isBendMap hflat hψ h₀ (.of_isPlaced h.toIsPlaced)
  have hq : ∀ {q' : S₀}, e₀ q' = ψ.symm 0 → q' = δ 0 := fun hq' =>
    h₀.isEmbedding.injective (hq'.trans hδ0.symm)
  have hqG : δ 0 ∉ (⋃ i, range (G i)) ∪ ⋃ i, range (H i) := fun hx =>
    (hoff _ hx).1 (mem_image_of_mem δ (mem_closedBall_self zero_le_two))
  obtain rfl := hq hm.apply_eq
  set j₀ : Fin P.D.genus := Fin.cast hgen.symm 0
  have hGs := hm.isSystem_bendFamily hgen hG fun hx => hqG (.inl hx)
  have hHs := hm.isSystem_bendFamily hgen hH fun hx => hqG (.inr hx)
  have hcl : ∀ {G : Fin A.genus → Circle → S₀}, IsSystem ∅ G → IsClosed (⋃ i, range (G i)) :=
    fun hG => isClosed_iUnion_of_finite fun i =>
      (isCompact_range (hG.isSmoothEmbedding i).contMDiff.continuous).isClosed
  obtain ⟨k', Q, comp', L₁, e₁, π, ξ, η, hst, hL₁, hQ, hQg, hξ, hη, hξd, hηd⟩ :=
    h.exists_offBend hGs.1 hHs.2
      (fun j => by
        obtain ⟨F, hF, hFb⟩ := hm.null_left hψ hgen
          (fun i u => (hoff _ (.inl (mem_iUnion.2 ⟨i, u, rfl⟩))).2) (by simpa using hGnull) j
        exact ⟨F, hF.trans sdiff_subset, hFb⟩)
      (fun j => by
        obtain ⟨F, hF, hFb⟩ := hm.null_right hψ hgen
          (fun i u => (hoff _ (.inr (mem_iUnion.2 ⟨i, u, rfl⟩))).2) (by simpa using hHnull) j
        exact ⟨F, hF.trans sdiff_subset, hFb⟩)
      (hm.crosses_bendFamily hgen (fun i => (hG.isSmoothEmbedding i).contMDiff)
        (fun i => (hH.isSmoothEmbedding i).contMDiff) (fun hx => hqG (.inl hx))
        (fun hx => hqG (.inr hx)) hGH)
      (j₀ := j₀)
      (by rw [bendFamily_zero]
          exact (hm.isPreconnected_compl_bendFamily hgen hG (fun hx => hqG (.inl hx)) (hcl hG)).1)
      (by rw [bendFamily_zero]
          exact (hm.isPreconnected_compl_bendFamily hgen hH (fun hx => hqG (.inr hx)) (hcl hH)).2)
  rw [bendFamily_zero, iUnion_bendFamily, union_assoc] at hξd hηd
  obtain ⟨q₁, φ₁, a₁, b₁, hm₁⟩ :=
    exists_isBendMap hflat hψ h₀ (IsFrontierSurface.of_isPlaced hQ.toIsPlaced)
  obtain rfl := hq hm₁.apply_eq
  have hov : e₁ '' (range a₁ ∪ range b₁) ⊆ e '' (range a ∪ range b) := by
    rintro _ ⟨y, ⟨u, rfl⟩ | ⟨u, rfl⟩, rfl⟩
    · exact ⟨a u, .inl ⟨u, rfl⟩, (hm.left_eq u).trans (hm₁.left_eq u).symm⟩
    · exact ⟨b u, .inr ⟨u, rfl⟩, (hm.right_eq u).trans (hm₁.right_eq u).symm⟩
  have hab : Disjoint (axisSet ξ ∪ axisSet η) (range a₁ ∪ range b₁) := by
    rw [disjoint_left]
    intro y hy hy'
    have hmem := hov (mem_image_of_mem e₁ hy')
    rcases hy with hy | hy
    · exact disjoint_left.1 hξd (mem_image_of_mem e₁ hy) (image_mono subset_union_right hmem)
    · exact disjoint_left.1 hηd (mem_image_of_mem e₁ hy)
        (image_mono subset_union_right (union_comm (range a) (range b) ▸ hmem))
  obtain ⟨f, L₂, hL₂, hQ₂, hfC, -, hfφ⟩ := hQ.exists_pushedOut hm₁ hδ hO rfl hC hCδ
    (hξ.isCompact_axisSet.union hη.isCompact_axisSet) hab
  have hkey : ∀ {ζ : Fin k' → ℂ → Q.D.Surface} {G : Fin A.genus → Circle → S₀}
      {R : Set P.D.Surface},
      (∀ x ∈ ⋃ i, range (G i), x ∉ δ '' closedBall (0 : ℂ) 2 ∧ e₀ x ∉ ψ.source) →
      Disjoint (e₁ '' axisSet ζ) (e '' (φ '' (⋃ i, range (G i)) ∪ R)) →
      Disjoint ((e₁ ∘ f) '' axisSet ζ) (e₀ '' ⋃ i, range (G i)) := by
    intro ζ G R hG hd
    rw [disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ ⟨x, hx, hxy⟩
    obtain ⟨hxd, hxs⟩ := hG x hx
    obtain ⟨hx₁, hfix₁⟩ := hm₁.fix x hxs
    have hyx : f y = f (φ₁ x) := by
      rw [hfφ x hxd hx₁]
      exact hQ.isEmbedding.injective (hxy.symm.trans hfix₁.symm)
    refine disjoint_left.1 hd (mem_image_of_mem e₁ hy) ⟨φ x, .inl ⟨x, hx, rfl⟩, ?_⟩
    rw [f.injective hyx, hfix₁, (hm.fix x hxs).2]
  exact ⟨k', Q, comp', L₂, e₁ ∘ f, π, ξ, η, hst, hL₁.trans hL₂, hQ₂, hQg.trans hgen, hξ, hη, hfC,
    hkey (fun x hx => hoff x (.inl hx)) hξd,
    hkey (fun x hx => hoff x (.inr hx)) hηd⟩

end FloerAnalysis.Link

end
