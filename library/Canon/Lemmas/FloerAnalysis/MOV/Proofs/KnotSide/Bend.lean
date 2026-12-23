/-
A bend of a knot side off the knot is a knot side.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotBends
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotCut
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotSide.Coord
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotSide.Node

/-!
# Bends of knot sides

A knot side is moved to a knot splitting set of an adapted Morse function. The centre of a bend
off the knot is moved, keeping the knot, to a crossed point off the knot, the function is made the
model without critical points there, and the birth inserted in the shrunk chart changes nothing
along the knot: so the moved bend is a knot splitting set of an adapted Morse function.

## Main results

* `FloerAnalysis.MOV.IsKnotSide.of_isBendOff`.
-/

noncomputable section

open Set Metric Filter Function
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.MOV

open Canon Canon.BirthModel Bridge.Stable FloerAnalysis.KnotSplit

variable {M : ClosedOrientedManifold 3} {K : Circle → M.carrier}

/-- A bend off the knot of a knot splitting set of an adapted Morse function is moved, keeping
the knot, to a knot splitting set of another one. -/
theorem exists_isKnotSplittingSet_of_isBendOff [ConnectedSpace M.carrier]
    (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K) {f : M.carrier → ℝ}
    (hf : IsKnotHeight K f) (hm : IsMorseFunction (𝓡 3) f) {U V : Set M.carrier}
    (hU : IsKnotSplittingSet K f U) (hb : IsBendOff (range K) U V) :
    ∃ (G : M.carrier → ℝ) (V' : Set M.carrier), IsMorseFunction (𝓡 3) G ∧ IsKnotHeight K G ∧
      IsKnotSplittingSet K G V' ∧ IsFlowMovableKeeping (range K) V V' := by
  classical
  have hKc := (isCompact_range hK.isEmbedding.continuous).isClosed
  obtain ⟨-, -, x₁, -, hx₁⟩ := (isKnotSide_of_isKnotSplittingSet hK hf hm hU).isFlatSide
  obtain ⟨X₀, h₀, hs₀, hT₀, rfl⟩ := hU
  obtain ⟨X, φ, hs₁, hTX, hφ, hdense⟩ := hf.exists_dense_crossed hK hm hs₀ hT₀
  obtain ⟨p, hpK, hp⟩ := hdense.inter_open_nonempty _ hKc.isOpen_compl ⟨x₁, hx₁⟩
  obtain ⟨h, hs, hmv, hlevel⟩ := hf.exists_eq_sub_nhds hm hs₁ hTX hφ hp
  have hUU := hmv.isFlowMovableKeeping hK
  obtain ⟨V₁, hb₁, hVV₁⟩ := hb.follow hUU
  set U := {x | h x < 0}
  obtain ⟨hflat, hfin, -⟩ :=
    (isKnotSide_of_isKnotSplittingSet hK hf hm ⟨X, h, hs, hTX, rfl⟩).isFlatSide
  have hp0 : h p = 0 := hlevel.eq_of_nhds.trans (sub_self _)
  have hpU : p ∈ frontier U := by
    refine ⟨?_, fun hi => hp0.not_lt (interior_subset (s := U) hi)⟩
    refine mem_closure_of_tendsto (f := fun t => φ t p) (b := 𝓝[<] (0 : ℝ))
      (tendsto_nhdsWithin_of_tendsto_nhds
        ((hφ.continuous.comp (continuous_id.prodMk continuous_const)).tendsto' 0 p
          (hφ.map_zero p))) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    show h (φ t p) < 0
    by_contra hge
    have := hs.cut.pos_of_lt hφ (not_lt.1 hge) ht
    rw [hφ.map_zero, hp0] at this
    exact lt_irrefl _ this
  -- the chart of the bend, centred at the point
  obtain ⟨ψ₁, hψ₁⟩ := isBendOff_iff_exists_isBendChart.1 hb₁
  have h0₁ : (0 : Space) ∈ ψ₁.target := hψ₁.2.1 (mem_closedBall_self (by norm_num))
  have hq : ψ₁.symm 0 ∈ frontier U \ range K :=
    ⟨(mem_frontier_iff_flat hψ₁.1 (fun x hx => (hψ₁.2.2.1 x hx).1) (ψ₁.map_target h0₁)).2
      (by rw [ψ₁.right_inv h0₁]; simp [flat]),
    disjoint_left.1 hψ₁.2.2.2.2 (ψ₁.map_target h0₁)⟩
  obtain ⟨g, hg, hgp⟩ :=
    exists_isMoveKeeping_apply_eq hKc hflat hfin hq ⟨hpU, hpK⟩
  have hbend := hψ₁.image g hg.image_eq
  rw [hg.1] at hbend
  set ψ := g.symm.toHomeomorph.toOpenPartialHomeomorph.trans ψ₁
  obtain ⟨hψ, hball, hin, hout, hdis⟩ := hbend
  set V₂ := g '' V₁
  have h0 : (0 : Space) ∈ ψ.target := hball (mem_closedBall_self (by norm_num))
  have hψ0 : ψ.symm 0 = p := hgp
  have hpψ : p ∈ ψ.source := hψ0 ▸ ψ.map_target h0
  -- the function made linear about the point
  set e := ψ.transHomeomorph (flatCoord 1 (-1))
  have he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier :=
    transHomeomorph_mem_maximalAtlas_of_contDiff hψ _ (contDiff_flatCoord 1 (-1))
      (contDiff_flatCoord_symm 1 (-1))
  obtain ⟨G, k, a, N, hG, hsG, hkU, ha, hN, hGf, hlin⟩ :=
    exists_isSplitting_eq_coord_germ (c := f p) hs hm he (show p ∈ e.source from hpψ)
      (by show flatCoord 1 (-1) (ψ p) = 0
          rw [← hψ0, ψ.right_inv h0, flatCoord_zero])
      hp0 (fun x hx => (hin x hx).1) hlevel
  have hGK : IsKnotHeight K G := hf.congr_germ hK.isEmbedding.continuous hG.1 fun z =>
    hGf _ fun hz => disjoint_left.1 hdis hz ⟨z, rfl⟩
  -- the ball moved next to the point
  obtain ⟨δ, hδ, hδt⟩ :=
    (isCompact_closedBall (0 : Space) 128).exists_cthickening_subset_open ψ.open_target hball
  rw [cthickening_closedBall hδ.le (by norm_num)] at hδt
  obtain ⟨g₂, hg₂, hsub, l, hl, hflat'⟩ := exists_isMoveKeeping_shrink hψ hdis
    (show (0 : ℝ) ≤ δ + 128 by linarith) hδt (fun x hx => (hin x hx).1) (hψ0.symm ▸ hN)
  have hbend₂ : IsBendChart (range K) U V₂ ψ := ⟨hψ, hball, hin, hout, hdis⟩
  set χ₀ := g₂.symm.toHomeomorph.toOpenPartialHomeomorph.trans ψ
  have hχ₀ := hbend₂.image g₂ hg₂.image_eq
  rw [hg₂.1] at hχ₀
  set O := χ₀.source ∩ χ₀ ⁻¹' ball 0 (δ + 128)
  have hO : IsOpen O := χ₀.isOpen_inter_preimage isOpen_ball
  have hbend₃ : IsBendChart (range K) U (g₂ '' V₂) (χ₀.restrOpen O hO) :=
    hχ₀.restrOpen hO (by
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨χ₀.map_target (hχ₀.2.1 hy), ?_⟩
      rw [mem_preimage, χ₀.right_inv (hχ₀.2.1 hy)]
      exact closedBall_subset_ball (by linarith) hy)
  set χ := χ₀.restrOpen O hO
  obtain ⟨hχ, hχball, hχin, hχout, hχK⟩ := hbend₃
  -- in this chart the function is the model
  have hin₂ : ∀ x ∈ χ.source, k x = G x - f p ∧ k x = a * l * flat 1 (-1) (χ x) := by
    rintro x ⟨-, hxs, hxb⟩
    set z := g₂.symm x
    have hz : z ∈ ψ.source := by simpa [χ₀] using hxs
    have hχx : χ x = ψ z := rfl
    have hy : ψ z ∈ closedBall (0 : Space) (δ + 128) := ball_subset_closedBall hxb
    obtain ⟨hgs, hfl⟩ := hflat' _ hy
    have hxN : g₂ (ψ.symm (ψ z)) ∈ N := hsub ⟨_, ⟨_, hy, rfl⟩, rfl⟩
    rw [ψ.left_inv hz, g₂.apply_symm_apply] at hxN hgs hfl
    obtain ⟨h1, h2⟩ := hlin x hxN
    refine ⟨h1, ?_⟩
    rw [h2, show e x 0 = flat 1 (-1) (ψ x) from rfl, hfl, hχx]
    ring
  -- the birth
  set E : Space → ℝ := fun y => a * l * (height 1 (-1) 0 y - flat 1 (-1) y)
  have hE0 : ∀ y ∉ closedBall (0 : Space) 46, E y = 0 := fun y hy => by
    rw [mem_closedBall_zero_iff, not_le] at hy
    simp [E, height_zero_eq_flat 1 (-1) (show 2048 ≤ ‖y‖ ^ 2 by nlinarith)]
  set D : M.carrier → ℝ := χ.source.indicator fun x => E (χ x)
  have h46 : closedBall (0 : Space) 46 ⊆ χ.target :=
    (closedBall_subset_closedBall (by norm_num)).trans hχball
  have hD : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ D :=
    (contMDiff_indicator_chart hχ (X := fun q => E q.2)
      ((contDiff_const.mul ((contDiff_height 1 (-1) 0).sub (contDiff_flat 1 (-1)))).comp
        contDiff_snd).contDiffOn
      (isCompact_closedBall _ _) h46 fun _ z _ hz => hE0 z hz).comp
        ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)
  set G' : M.carrier → ℝ := fun x => G x + D x
  have hbirth : IsBirth G G' 1 (-1) (a * l) (f p) χ :=
    { sq := by norm_num
      sq' := by norm_num
      scale_pos := mul_pos ha hl
      mem_atlas := hχ
      closedBall_subset := hχball
      eq_flat := fun x hx => by
        obtain ⟨h1, h2⟩ := hin₂ x hx
        linarith
      eq_height := fun x hx => by
        obtain ⟨h1, h2⟩ := hin₂ x hx
        simp only [G', D, indicator_of_mem hx, E]
        linear_combination h2 - h1
      eq_outside := fun x hx => by simp [G', D, indicator_of_notMem hx] }
  have hev : ∀ x ∉ χ.source, G' =ᶠ[𝓝 x] G := fun x hx =>
    hbirth.eventuallyEq (x := x) fun ⟨y, hy, hyx⟩ => hx (hyx ▸ χ.map_target (h46 hy))
  have hG'm : IsMorseFunction (𝓡 3) G' := isMorseFunction_of_height hbirth.sq hbirth.sq'
    hbirth.scale_pos.ne' hχ (hG.1.add hD) hG hbirth.eq_height hev
  have hVG : {x | k x + (G' x - G x) < 0} = g₂ '' V₂ := by
    ext x
    rw [mem_ofPred_eq]
    simp only [G', add_sub_cancel_left]
    by_cases hx : x ∈ χ.source
    · obtain ⟨-, h2⟩ := hin₂ x hx
      rw [(hχin x hx).2]
      simp only [D, indicator_of_mem hx, E, h2]
      constructor <;> intro h' <;> nlinarith [mul_pos ha hl]
    · rw [hχout x hx]
      simp only [D, indicator_of_notMem hx, add_zero]
      exact Set.ext_iff.1 hkU x
  refine ⟨G', g₂ '' V₂, hG'm, hGK.congr_germ hK.isEmbedding.continuous hG'm.1 fun z =>
      hev _ fun hz => disjoint_left.1 hχK hz ⟨z, rfl⟩, ?_,
    (hVV₁.trans (hg.2 V₁)).trans (hg₂.2 V₂)⟩
  rw [← hVG]
  exact exists_knotSplitting_of_ne hbirth hχK hG.1 hG'm.1 hsG hTX (by norm_num)
    fun x hx => (hin₂ x hx).1

/-- A bend off the knot of a side relative to a knot is a side relative to it. -/
theorem IsKnotSide.of_isBendOff [ConnectedSpace M.carrier]
    (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K) {U V : Set M.carrier}
    (hU : IsKnotSide K U) (hb : IsBendOff (range K) U V) : IsKnotSide K V := by
  obtain ⟨f, U₀, hm, hf, hU₀, hmv⟩ := hU.exists_isKnotSplittingSet hK
  obtain ⟨V₀, hb₀, hV₀⟩ := hb.follow hmv.symm
  obtain ⟨G, V', hGm, hG, hV', hmv'⟩ :=
    exists_isKnotSplittingSet_of_isBendOff hK hf hm hU₀ hb₀
  exact (isKnotSide_of_isKnotSplittingSet hK hG hGm hV').of_isFlowMovableKeeping
    (hV₀.trans hmv').symm

end FloerAnalysis.MOV

end
