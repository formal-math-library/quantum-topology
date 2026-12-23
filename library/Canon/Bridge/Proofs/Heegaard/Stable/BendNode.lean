/-
Bends of low sides of nodes are low sides of nodes of the next genus.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.Confluence
import Canon.Bridge.Proofs.Heegaard.Stable.Blend
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.BirthMove

/-!
# A bend is a node of the next genus

A bend of the low side of a node is, up to moves along flows, that of a node whose genus is one
more: the Morse function is made the model without critical points in a chart of the bend, and
the birth is inserted there.

## Main results

* `Bridge.Stable.IsBend.exists_node`.
-/

noncomputable section

open Set Metric Filter Function
open scoped Manifold ContDiff Topology

namespace Bridge.Stable

open Canon Canon.BirthModel

variable {M : ClosedOrientedManifold 3}

/-- A bend of a splitting set of a Morse function is moved to a splitting set of one of the next
genus. -/
theorem IsBend.exists_isSplittingSet [ConnectedSpace M.carrier] {f : M.carrier → ℝ}
    (hf : IsMorseFunction (𝓡 3) f) {U V : Set M.carrier} (hU : IsSplittingSet f U)
    (hfl : IsFlatSide U) (hb : IsBend U V) :
    ∃ (G : M.carrier → ℝ) (V' : Set M.carrier), IsMorseFunction (𝓡 3) G ∧
      IsSplittingSet G V' ∧ IsFlowMovable 3 V V' ∧
      splittingGenus G = splittingGenus f + 1 := by
  classical
  obtain ⟨X₀, h₀, hs₀, hh₀⟩ := hU
  subst hh₀
  obtain ⟨X, φ, hs₁, hφ, hdense⟩ := hs₀.exists_dense_crossed hf
  obtain ⟨p, hp⟩ := hdense.nonempty
  obtain ⟨h, hs, hUU, hlevel⟩ := hs₁.exists_eq_sub_nhds hf hφ hp
  set U := {x | h x < 0}
  obtain ⟨V₁, hb₁, hVV₁⟩ := hb.exists_of_isFlowMovable hUU
  have hflU : IsFlatSide U := hfl.of_isFlowMovable hUU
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
  obtain ⟨ψ₁, hψ₁, hball₁, hin₁, hout₁⟩ := hb₁
  have h0₁ : (0 : Space) ∈ ψ₁.target := hball₁ (mem_closedBall_self (by norm_num))
  have hqU : ψ₁.symm 0 ∈ frontier U := (mem_frontier_iff_flat hψ₁ (fun x hx => (hin₁ x hx).1)
    (ψ₁.map_target h0₁)).2 (by rw [ψ₁.right_inv h0₁]; simp [flat])
  obtain ⟨g, hg, hgp⟩ := exists_isMove_apply_eq hflU hqU hpU
  set ψ := g.symm.toHomeomorph.toOpenPartialHomeomorph.trans ψ₁
  have hmem : ∀ (g : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier) (S : Set M.carrier) x,
      x ∈ g '' S ↔ g.symm x ∈ S := fun g S x =>
    ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ (g.symm_apply_apply y).symm ▸ hy,
      fun hx => ⟨_, hx, g.apply_symm_apply x⟩⟩
  have hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier :=
    ψ.mem_maximalAtlas_of_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas hψ₁).comp g.symm.contMDiff.contMDiffOn fun x hx => hx.2)
      (g.contMDiff.comp_contMDiffOn
        ((contMDiffOn_symm_of_mem_maximalAtlas hψ₁).mono fun y hy => hy.1))
  set V₂ := g '' V₁
  have hball : closedBall 0 128 ⊆ ψ.target := by simpa [ψ] using hball₁
  have hin : ∀ x ∈ ψ.source, (x ∈ U ↔ flat 1 (-1) (ψ x) < 0) ∧
      (x ∈ V₂ ↔ height 1 (-1) 0 (ψ x) < 0) := fun x hx => by
    have hx' : g.symm x ∈ ψ₁.source := by simpa [ψ] using hx
    refine ⟨?_, (hmem g V₁ x).trans (hin₁ _ hx').2⟩
    conv_lhs => rw [← hg.1, hmem]
    exact (hin₁ _ hx').1
  have hout : ∀ x ∉ ψ.source, (x ∈ V₂ ↔ x ∈ U) := fun x hx => by
    conv_rhs => rw [← hg.1, hmem]
    exact (hmem g V₁ x).trans (hout₁ _ (by simpa [ψ] using hx))
  have h0 : (0 : Space) ∈ ψ.target := hball (mem_closedBall_self (by norm_num))
  have hψ0 : ψ.symm 0 = p := hgp
  have hpψ : p ∈ ψ.source := hψ0 ▸ ψ.map_target h0
  -- the function made linear about the point
  set e := ψ.transHomeomorph (flatCoord 1 (-1))
  have he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier :=
    transHomeomorph_mem_maximalAtlas_of_contDiff hψ _ (contDiff_flatCoord 1 (-1))
      (contDiff_flatCoord_symm 1 (-1))
  obtain ⟨G, k, a, N, hG, hsG, hkU, hgenus, ha, hN, hNe, hlin⟩ :=
    exists_isSplitting_eq_coord (c := f p) hs hf he (show p ∈ e.source from hpψ)
      (by show flatCoord 1 (-1) (ψ p) = 0
          rw [← hψ0, ψ.right_inv h0, flatCoord_zero])
      (fun x hx => (hin x hx).1) hlevel
  -- the ball moved next to the point
  obtain ⟨δ, hδ, hδt⟩ :=
    (isCompact_closedBall (0 : Space) 128).exists_cthickening_subset_open ψ.open_target hball
  rw [cthickening_closedBall hδ.le (by norm_num)] at hδt
  obtain ⟨g₂, hg₂, hsub, -, l, hl, hflat⟩ := exists_isMove_shrink hψ
    (show (0 : ℝ) ≤ δ + 128 by linarith) hδt (fun x hx => (hin x hx).1) (hψ0.symm ▸ hN)
  set χ₀ := g₂.symm.toHomeomorph.toOpenPartialHomeomorph.trans ψ
  have hχ₀ : χ₀ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier :=
    χ₀.mem_maximalAtlas_of_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas hψ).comp g₂.symm.contMDiff.contMDiffOn fun x hx => hx.2)
      (g₂.contMDiff.comp_contMDiffOn
        ((contMDiffOn_symm_of_mem_maximalAtlas hψ).mono fun y hy => hy.1))
  set O := χ₀.source ∩ χ₀ ⁻¹' ball 0 (δ + 128)
  set χ := χ₀.restrOpen O (χ₀.isOpen_inter_preimage isOpen_ball)
  have hχ : χ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier := χ.mem_maximalAtlas_of_contMDiffOn
    ((contMDiffOn_of_mem_maximalAtlas hχ₀).mono inter_subset_left)
    ((contMDiffOn_symm_of_mem_maximalAtlas hχ₀).mono inter_subset_left)
  have hχball : closedBall 0 128 ⊆ χ.target := fun y hy => by
    have hyψ := hball hy
    have hy₀ : y ∈ χ₀.target := by simpa [χ₀] using hyψ
    refine ⟨hy₀, χ₀.map_target hy₀, ?_⟩
    rw [mem_preimage, χ₀.right_inv hy₀]
    exact closedBall_subset_ball (by linarith) hy
  -- in this chart the function is the model
  have hin₂ : ∀ x ∈ χ.source, g₂.symm x ∈ ψ.source ∧ k x = G x - f p ∧
      k x = a * l * flat 1 (-1) (χ x) := by
    rintro x ⟨-, hxs, hxb⟩
    set z := g₂.symm x
    have hz : z ∈ ψ.source := by simpa [χ₀] using hxs
    have hχx : χ x = ψ z := rfl
    have hy : ψ z ∈ closedBall (0 : Space) (δ + 128) := ball_subset_closedBall hxb
    obtain ⟨hgs, hfl⟩ := hflat _ hy
    have hxN : g₂ (ψ.symm (ψ z)) ∈ N := hsub ⟨_, ⟨_, hy, rfl⟩, rfl⟩
    rw [ψ.left_inv hz, g₂.apply_symm_apply] at hxN hgs hfl
    obtain ⟨h1, h2⟩ := hlin x hxN
    refine ⟨hz, h1, ?_⟩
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
    contMDiff_indicator_comp_chart hχ
      (contDiff_const.mul ((contDiff_height 1 (-1) 0).sub (contDiff_flat 1 (-1))))
      (isCompact_closedBall _ _) h46 hE0
  set G' : M.carrier → ℝ := fun x => G x + D x
  have hbirth : IsBirth G G' 1 (-1) (a * l) (f p) χ :=
    { sq := by norm_num
      sq' := by norm_num
      scale_pos := mul_pos ha hl
      mem_atlas := hχ
      closedBall_subset := hχball
      eq_flat := fun x hx => by
        obtain ⟨-, h1, h2⟩ := hin₂ x hx
        linarith
      eq_height := fun x hx => by
        obtain ⟨-, h1, h2⟩ := hin₂ x hx
        simp only [G', D, indicator_of_mem hx, E]
        linear_combination h2 - h1
      eq_outside := fun x hx => by simp [G', D, indicator_of_notMem hx] }
  have hG'm : IsMorseFunction (𝓡 3) G' := isMorseFunction_of_height hbirth.sq hbirth.sq'
    hbirth.scale_pos.ne' hχ (hG.1.add hD) hG hbirth.eq_height fun x hx =>
      hbirth.eventuallyEq (x := x) fun ⟨y, hy, hyx⟩ => hx (hyx ▸ χ.map_target (h46 hy))
  have hne : (1 : ℝ) ≠ -1 := by norm_num
  obtain ⟨Y, hY⟩ := hbirth.exists_isSplitting_of_ne hG.1 hG'm.1 hsG hne
    fun x hx => (hin₂ x hx).2.1
  -- its cut is the bend moved
  have hVG : {x | k x + (G' x - G x) < 0} = g₂ '' V₂ := by
    ext x
    rw [mem_ofPred_eq, hmem g₂ V₂ x]
    simp only [G', add_sub_cancel_left]
    by_cases hx : x ∈ χ.source
    · obtain ⟨hz, -, h2⟩ := hin₂ x hx
      rw [(hin _ hz).2, show ψ (g₂.symm x) = χ x from rfl]
      simp only [D, indicator_of_mem hx, E, h2]
      constructor <;> intro h' <;> nlinarith [mul_pos ha hl]
    · have hkx : k x < 0 ↔ g₂.symm x ∈ U := by
        rw [← hmem, hg₂.1]
        exact Set.ext_iff.1 hkU x
      simp only [D, indicator_of_notMem hx, add_zero, hkx]
      refine (mem_iff_of_notMem_core hin hout fun hzs => le_of_not_gt fun hlt => hx ?_).symm
      have hxs : x ∈ χ₀.source := by simpa [χ₀] using hzs
      refine ⟨hxs, hxs, mem_ball_zero_iff.2 ?_⟩
      show ‖ψ (g₂.symm x)‖ < δ + 128
      linarith
  refine ⟨G', g₂ '' V₂, hG'm, ⟨Y, _, hY, hVG⟩,
    (hVV₁.trans (hg.2 V₁).isFlowMovable).trans (hg₂.2 V₂).isFlowMovable, ?_⟩
  rw [hbirth.splittingGenus_eq hG.1 hG'm.1 hG, hgenus, if_neg hne]

/-- A bend of a set moved from the low side of a node is moved to the low side of a node of the
next genus. -/
theorem IsBend.exists_node [ConnectedSpace M.carrier] {N : SplittingNode M} {U V : Set M.carrier}
    (hU : IsFlowMovable 3 N.middle.lowSide U) (hb : IsBend U V) :
    ∃ N' : SplittingNode M, N'.genus = N.genus + 1 ∧ IsFlowMovable 3 V N'.middle.lowSide := by
  obtain ⟨V₀, hb₀, hV₀⟩ := hb.exists_of_isFlowMovable hU.symm
  obtain ⟨f, hf, hfU, hfg⟩ := N.middle.exists_isMorseFunction_isSplittingSet
  obtain ⟨G, V', hG, hGV, hVV, hGg⟩ := hb₀.exists_isSplittingSet hf hfU (isFlatSide_lowSide N)
  obtain ⟨H, m, hm, hHg⟩ := hGV.exists_middleSurface hG
  refine ⟨⟨H, m⟩, ?_, (hV₀.trans hVV).trans hm⟩
  have h1 := N.coe_genus
  have h2 : ((⟨H, m⟩ : SplittingNode M).genus : ℤ) = H.toLinearZeroFlow.genus :=
    SplittingNode.coe_genus _
  omega

end Bridge.Stable

end
