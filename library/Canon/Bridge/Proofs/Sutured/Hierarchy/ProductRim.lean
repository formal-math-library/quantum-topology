/-
Product sheets can be oriented so that their rims reach the sutures.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.ReachingRim
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.DiscClasses
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.EdgeLift
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.GoodSheetSwap

/-!
# The rim of a product sheet

A product disc has no circle off the sutures.  Of a product annulus in a simply connected manifold
the two circles cannot both be cut off from the sutures on the same side: the class would vanish on
the edge, so on the piece.  So the annulus or its conjugate has a reaching rim.

## Main results

* `Canon.Sutured.IsProductSheet.exists_hasReachingRim`
-/

noncomputable section

open Set Filter Function Topology Metric Real
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] {P : Piece N} {φ : N → ℂ}

namespace Piece

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- The conjugate map has the same rim. -/
theorem rim_conj_comp (P : Piece N) (φ : N → ℂ) : P.rim (starRingEnd ℂ ∘ φ) = P.rim φ :=
  Set.ext fun x => and_congr Iff.rfl
    (by rw [comp_apply, ← map_one (starRingEnd ℂ), (starRingEnd ℂ).injective.eq_iff, map_one])

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- The conjugate map has the same sheet. -/
theorem sheet_conj_comp (P : Piece N) (φ : N → ℂ) : P.sheet (starRingEnd ℂ ∘ φ) = P.sheet φ :=
  Set.ext fun x => and_congr Iff.rfl
    (by rw [comp_apply, ← map_one (starRingEnd ℂ), (starRingEnd ℂ).injective.eq_iff, map_one])

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- The conjugate of a sheet is a sheet of the same piece. -/
theorem IsSheet.conj (hφ : P.IsSheet φ) : P.IsSheet (starRingEnd ℂ ∘ φ) := by
  have h := hφ.neg
  have hc : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => ((starRingEnd ℂ ∘ φ) y).im :=
    Complex.imCLM.contMDiff.comp h.contMDiff
  refine ⟨h.contMDiff, h.norm_eq_one, h.regular, h.transverse, fun x hx hs h1 => ?_,
    h.ne_one_of_filled⟩
  have h3 := surjective_mfderiv_clm_comp
    ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((-(ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))
    (fun v => ⟨(v.1, -v.2.1, v.2.2), Prod.ext rfl (Prod.ext (neg_neg v.2.1) rfl)⟩)
    ((P.neg.isCompactSide.contMDiff.prodMk_space (P.neg.contMDiff_sign.prodMk_space hc) x
      ).mdifferentiableAt (by simp))
    (h.transverse_sutures x hx (show -P.sign x = 0 by rw [hs, neg_zero]) h1)
  rwa [show (fun y => (P.height y, P.sign y, ((starRingEnd ℂ ∘ φ) y).im)) =
    fun y => (P.neg.height y, -P.neg.sign y, ((starRingEnd ℂ ∘ φ) y).im) from
      funext fun y => by rw [show P.neg.sign y = -P.sign y from rfl, neg_neg]; rfl]

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- With nothing to fill no circle is parallel to a filled suture. -/
theorem not_isParallelToFilled (hf : P.filled = ∅) (x : N) : ¬ P.IsParallelToFilled φ x :=
  fun ⟨_, c, _, _, _, _, hfill, _⟩ => by simpa [hf] using hfill 1

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- With nothing to fill every rim runs in bands about the filled sutures. -/
theorem hasBandRim_of_filled_eq_empty (hf : P.filled = ∅) (φ : N → ℂ) : P.HasBandRim φ :=
  ⟨1, one_pos, le_rfl, fun x hx => absurd hx (by simp [hf]),
    fun x hx => absurd hx (not_isParallelToFilled hf x)⟩

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- With nothing to fill conjugation keeps a normal rim. -/
theorem HasNormalRim.conj (h : P.HasNormalRim φ) (hf : P.filled = ∅) :
    P.HasNormalRim (starRingEnd ℂ ∘ φ) :=
  ⟨by rw [rim_conj_comp]; exact h.1, by rw [rim_conj_comp]; exact h.2.1,
    fun x hx => absurd hx (not_isParallelToFilled hf x)⟩

end Piece

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- With nothing to fill the conjugate of a product sheet is one. -/
theorem IsProductSheet.conj (h : IsProductSheet P φ) (hf : P.filled = ∅) :
    IsProductSheet P (starRingEnd ℂ ∘ φ) := by
  have hnull : ¬ IsNullSheet P φ → ¬ IsNullSheet P (starRingEnd ℂ ∘ φ) := fun hn ⟨θ, hθ, he⟩ => by
    refine hn ⟨fun x => -θ x, hθ.neg, fun x hx => ?_⟩
    have h := congrArg (starRingEnd ℂ) (he x hx)
    simp only [comp_apply, Complex.conj_conj, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I, mul_neg] at h
    rw [← h, Complex.ofReal_neg, neg_mul]
  refine ⟨h.1.conj hf, ?_⟩
  rcases h.2 with ⟨hs, hc, hn, hA, hd, hp, hm, hess⟩ | ⟨hs, hc, hn, hD, hcard⟩
  · refine .inl ⟨hs.conj, ?_, hnull hn, ?_, ?_⟩
    · rwa [Piece.sheet_conj_comp]
    · rwa [Piece.sheet_conj_comp]
    · rw [Piece.rim_conj_comp]
      exact ⟨hd, hp, hm, hess⟩
  · refine .inr ⟨hs.conj, ?_, hnull hn, ?_, ?_⟩
    · rwa [Piece.sheet_conj_comp]
    · rwa [Piece.sheet_conj_comp]
    · rwa [Piece.rim_conj_comp]

/-- The rim of a connected sheet in a manifold is covered by as many connected sets as the type
of the sheet says. -/
private theorem exists_rim_cover (hN : IsOrientableManifold 3 N) (hφ : P.IsSheet φ)
    (hc : IsConnected (P.sheet φ)) (hne : (P.rim φ).Nonempty) {g b : ℕ}
    (hT : IsSurfaceOfType g b (P.sheet φ)) :
    ∃ C : Fin b → Set N, (∀ i, IsConnected (C i)) ∧ P.rim φ = ⋃ i, C i := by
  obtain ⟨z, hz⟩ := hne
  have hzs := (Piece.sheet_inter_edge.superset hz).1
  have hK : connectedComponentIn (P.sheet φ) z = P.sheet φ :=
    hc.isPreconnected.connectedComponentIn hzs
  obtain ⟨g', b', -, hT', -, -, C, hC, hU⟩ :=
    hφ.exists_isSurfaceOfType hN (x := z) ⟨z, hK.symm ▸ hzs, hz.1⟩
  rw [hK, Piece.sheet_inter_edge] at hU
  obtain ⟨rfl, rfl⟩ := hT.unique (hT'.of_homeomorph (Homeomorph.setCongr hK))
  exact ⟨C, hC, hU⟩

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- A connected part of the rim is in a union of components or misses it. -/
private theorem subset_or_disjoint_of_isRimPart {W C : Set N} (hW : P.IsRimPart φ W)
    (hC : IsPreconnected C) (hCr : C ⊆ P.rim φ) : C ⊆ W ∨ Disjoint C W := by
  refine or_iff_not_imp_left.2 fun hn => disjoint_left.2 fun y hy hyW => ?_
  obtain ⟨z, hz, hzW⟩ := not_subset.1 hn
  obtain ⟨w, -, hw, hw'⟩ := isPreconnected_closed_iff.1 hC W (P.rim φ \ W) hW.2.1 hW.2.2
    (fun v hv => (em (v ∈ W)).imp id fun h => ⟨hCr hv, h⟩) ⟨y, hy, hyW⟩ ⟨z, hz, hCr hz, hzW⟩
  exact hw'.2 hw

/-- **A product sheet or its conjugate has a reaching rim.** -/
theorem IsProductSheet.exists_hasReachingRim [SimplyConnectedSpace N]
    (hN : IsOrientableManifold 3 N) (h : IsProductSheet P φ) (hf : P.filled = ∅)
    (hE : IsPreconnected P.edge) (hs : P.sutures.Nonempty) :
    ∃ ψ, IsProductSheet P ψ ∧ P.HasReachingRim ψ := by
  rcases h.2 with ⟨hφ, hc, hnn, ⟨eA⟩, hd, hp, hm, -⟩ | ⟨hφ, hc, -, ⟨eD⟩, hcard⟩
  swap
  · refine ⟨φ, h, fun a _ W hW hne hpos => ?_⟩
    have hT := DiscSurface.isSurfaceOfType_of_homeomorph_closedDisc
      (eD.trans (Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun w => by simp))
    obtain ⟨x, hx⟩ : (P.rim φ ∩ P.sutures).Nonempty :=
      nonempty_of_ncard_ne_zero (hcard.trans_ne two_ne_zero)
    obtain ⟨C, hC, hU⟩ := exists_rim_cover hN hφ hc ⟨x, hx.1⟩ hT
    have hone : ⋃ i, C i = C 0 := by
      ext
      simp [Fin.exists_fin_one]
    obtain ⟨w, hw⟩ := hne
    rcases subset_or_disjoint_of_isRimPart hW (hC 0).isPreconnected
      (hone ▸ hU.symm.subset) with hCW | hCW
    · have hxW : x ∈ W := hCW (hone ▸ hU ▸ hx.1)
      exact absurd (hpos x hxW) (by rw [show P.sign x = 0 from hx.2.2, mul_zero]; exact lt_irrefl _)
    · exact absurd hw (disjoint_left.1 hCW (hone ▸ hU ▸ hW.1 hw))
  -- the circle of the rim of each sign
  obtain ⟨C, hC, hU⟩ := exists_rim_cover hN hφ hc (hp.mono inter_subset_left)
    (isSurfaceOfType_annulus.of_homeomorph eA.symm)
  have hne0 : ∀ x ∈ P.rim φ, P.sign x ≠ 0 := fun x hx h0 =>
    disjoint_left.1 hd hx ⟨hx.1, h0⟩
  set R : ℝ → Set N := fun a => {x ∈ P.rim φ | 0 < a * P.sign x}
  have hpre : ∀ a : ℝ, a = 1 ∨ a = -1 → IsPreconnected (R a) ∧ (R a).Nonempty := by
    intro a ha
    have hC1 : ∀ i, C i ⊆ R a ∨ Disjoint (C i) (R a) := fun i => by
      refine or_iff_not_imp_left.2 fun hn => disjoint_left.2 fun y hy hyR => ?_
      obtain ⟨z, hz, hzR⟩ := not_subset.1 hn
      have hzr : z ∈ P.rim φ := hU ▸ mem_iUnion_of_mem i hz
      have h0 : a * P.sign z ≤ 0 := not_lt.1 fun h => hzR ⟨hzr, h⟩
      obtain ⟨w, hw, hw0⟩ := (hC i).isPreconnected.intermediate_value hz hy
        (P.continuous_sign.const_mul a).continuousOn ⟨h0, hyR.2.le⟩
      refine hne0 w (hU ▸ mem_iUnion_of_mem i hw) ?_
      exact (mul_eq_zero.1 hw0).resolve_left (by rcases ha with rfl | rfl <;> norm_num)
    have hmem : ∀ b : ℝ, b = 1 ∨ b = -1 → (R b).Nonempty := by
      rintro b (rfl | rfl)
      · obtain ⟨x, hx, hx'⟩ := hp
        exact ⟨x, hx, by rw [one_mul]; exact lt_of_le_of_ne hx'.2 (hne0 x hx).symm⟩
      · obtain ⟨x, hx, hx'⟩ := hm
        exact ⟨x, hx, by linarith [lt_of_le_of_ne hx'.2 (hne0 x hx)]⟩
    obtain ⟨y, hy⟩ := hmem a ha
    obtain ⟨z, hz⟩ := hmem (-a) (by rcases ha with rfl | rfl <;> norm_num)
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hU ▸ hy.1)
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hU ▸ hz.1)
    have hzR : z ∉ R a := fun h => by linarith [hz.2, h.2]
    have hiR : C i ⊆ R a := (hC1 i).resolve_right fun h => disjoint_left.1 h hi hy
    have hjR : Disjoint (C j) (R a) := (hC1 j).resolve_left fun h => hzR (h hj)
    have hij : i ≠ j := fun h => hzR (hiR (h ▸ hj))
    refine ⟨?_, y, hy⟩
    rw [show R a = C i from Subset.antisymm (fun x hx => ?_) hiR]
    · exact (hC i).isPreconnected
    · obtain ⟨k, hk⟩ := mem_iUnion.1 (hU ▸ hx.1)
      rcases eq_or_ne k i with rfl | hki
      · exact hk
      · have hkj : k = j := by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
        exact absurd hx (disjoint_left.1 hjR (hkj ▸ hk))
  -- without a point of the circle whose side reaches, the side is not joined to the sutures
  have hfail : ∀ ψ : N → ℂ, P.rim ψ = P.rim φ → ¬ P.HasReachingRim ψ →
      ∃ a : ℝ, (a = 1 ∨ a = -1) ∧ ∀ x ∈ R a,
        ¬ ∀ᶠ y in 𝓝[{y ∈ P.edge | a * (ψ y).im < 0}] x, y ∈ P.joinedPart a (R a) := by
    intro ψ hrim hn
    simp only [Piece.HasReachingRim, not_forall] at hn
    obtain ⟨a, ha, W, hW, hne, hpos, hno⟩ := hn
    refine ⟨a, ha, ?_⟩
    rw [Piece.IsRimPart, hrim] at hW
    have hWR : W = R a := by
      refine Subset.antisymm (fun x hx => ⟨hW.1 hx, hpos x hx⟩) ?_
      obtain ⟨w, hw⟩ := hne
      rcases subset_or_disjoint_of_isRimPart hW (hpre a ha).1 (fun x hx => hx.1) with h | h
      · exact h
      · exact absurd hw (disjoint_left.1 h ⟨hW.1 hw, hpos w hw⟩)
    exact fun x hx hev => hno ⟨x, hWR ▸ hx, hWR ▸ hev⟩
  by_contra hno
  simp only [not_exists, not_and] at hno
  obtain ⟨a, ha, hfa⟩ := hfail φ rfl (hno φ h)
  obtain ⟨b, hb, hfb⟩ := hfail _ (P.rim_conj_comp φ) (hno _ (h.conj hf))
  -- the failing sides, seen from the map itself
  set s : ℝ := -a
  have hs0 : s ≠ 0 := by rcases ha with rfl | rfl <;> norm_num [s]
  have hna : ∀ x ∈ R a,
      ¬ ∀ᶠ y in 𝓝[{y ∈ P.edge | 0 < s * (φ y).im}] x, y ∈ P.joinedPart a (R a) := by
    intro x hx
    rw [show {y ∈ P.edge | 0 < s * (φ y).im} = {y ∈ P.edge | a * (φ y).im < 0} from
      Set.ext fun y => and_congr_right fun _ => by simp only [s, neg_mul, neg_pos]]
    exact hfa x hx
  have hnb : ∀ x ∈ R b,
      ¬ ∀ᶠ y in 𝓝[{y ∈ P.edge | 0 < b * (φ y).im}] x, y ∈ P.joinedPart b (R b) := by
    intro x hx
    rw [show {y ∈ P.edge | 0 < b * (φ y).im} =
      {y ∈ P.edge | b * ((starRingEnd ℂ ∘ φ) y).im < 0} from
        Set.ext fun y => and_congr_right fun _ => by simp]
    exact hfb x hx
  have hclR : ∀ c : ℝ, IsClosed {x ∈ P.rim φ | 0 ≤ c * P.sign x} := fun c =>
    ((isClosed_eq P.continuous_height continuous_const).inter
      (isClosed_eq hφ.contMDiff.continuous continuous_const)).inter
        (isClosed_le continuous_const (P.continuous_sign.const_mul c))
  have hRpart : ∀ c : ℝ, c = 1 ∨ c = -1 → P.IsRimPart φ (R c) := fun c hc => by
    have hc0 : c ≠ 0 := by rcases hc with rfl | rfl <;> norm_num
    have hsplit : ∀ x ∈ P.rim φ, c * P.sign x ≠ 0 := fun x hx =>
      mul_ne_zero hc0 (hne0 x hx)
    refine ⟨fun x hx => hx.1, ?_, ?_⟩
    · rw [show R c = {x ∈ P.rim φ | 0 ≤ c * P.sign x} from Set.ext fun x => and_congr_right fun hx =>
        ⟨le_of_lt, fun h => lt_of_le_of_ne h (hsplit x hx).symm⟩]
      exact hclR c
    · rw [show P.rim φ \ R c = {x ∈ P.rim φ | 0 ≤ -c * P.sign x} from Set.ext fun x =>
        ⟨fun hx => ⟨hx.1, by rw [neg_mul, neg_nonneg]; exact not_lt.1 fun h => hx.2 ⟨hx.1, h⟩⟩,
          fun hx => ⟨hx.1, fun h => by have := hx.2; linarith [h.2]⟩⟩]
      exact hclR (-c)
  -- the circle of a failing side is in the closure of the joined part
  have hclos : ∀ c : ℝ, c = 1 ∨ c = -1 → ∀ t : ℝ, t ≠ 0 →
      (∀ x ∈ R c, ¬ ∀ᶠ y in 𝓝[{y ∈ P.edge | 0 < t * (φ y).im}] x, y ∈ P.joinedPart c (R c)) →
      R c ⊆ closure (P.joinedPart c (R c)) := by
    intro c hc t ht hn
    have hW := hRpart c hc
    have hpos : ∀ x ∈ R c, 0 < c * P.sign x := fun x hx => hx.2
    set O := closure (P.joinedPart c (R c))
    by_cases hA : (R c ∩ O).Nonempty
    · intro x hx
      by_contra hxO
      have hopen : ∀ p ∈ R c ∩ O, ∀ᶠ y in 𝓝 p, y ∈ R c → y ∈ O := by
        intro p hp
        obtain ⟨B, hBo, hpB, hzero, -, -, hplus⟩ := hφ.exists_cutOffHalves hW hpos ht hp.1 (hn p hp.1)
        filter_upwards [hBo.mem_nhds hpB] with y hy hyR
        refine hplus hp.2 y ⟨hy, hyR.1.1⟩ (le_of_eq ?_)
        rw [(hzero y ⟨hy, hyR.1.1⟩).1 hyR, mul_zero]
      obtain ⟨U, hU, hUo, hUA⟩ : ∃ U : Set N, (∀ y ∈ U, y ∈ R c → y ∈ O) ∧ IsOpen U ∧
          R c ∩ O ⊆ U :=
        ⟨interior {y | y ∈ R c → y ∈ O}, fun y hy => interior_subset hy, isOpen_interior,
          fun p hp => mem_interior_iff_mem_nhds.2 (hopen p hp)⟩
      obtain ⟨y, hy, hyU, hyO⟩ := (hpre c hc).1 U Oᶜ hUo isClosed_closure.isOpen_compl
        (fun y hy => (em (y ∈ O)).imp (fun h => hUA ⟨hy, h⟩) id)
        (hA.imp fun p hp => ⟨hp.1, hUA hp⟩) ⟨x, hx, hxO⟩
      exact hyO (hU y hyU hy)
    · exfalso
      obtain ⟨p, hp⟩ := (hpre c hc).2
      obtain ⟨B, -, -, -, hminus, ⟨y, hy, hy'⟩, -⟩ := hφ.exists_cutOffHalves hW hpos ht hp (hn p hp)
      obtain ⟨q, hq⟩ := Piece.closure_cutOffPart_diff_nonempty hc hW hpos
        (fun x hx => (hE.connectedComponentIn hx).symm ▸ hs.mono fun z hz => ⟨hz.1, hz⟩)
        ⟨y, hminus y hy hy'⟩
      have hqR := Piece.closure_cutOffPart_diff_subset hc hW hpos hq
      exact hq.2 ⟨⟨hqR.1.1, hqR.2.le⟩, fun h => hA ⟨q, hqR, h⟩⟩
  have hba : b = -a := by
    by_contra hne
    obtain rfl : b = a := by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all
    obtain ⟨p, hp⟩ := (hpre b hb).2
    have hW := hRpart b hb
    obtain ⟨B, hBo, hpB, hzero, hminus, -, -⟩ :=
      hφ.exists_cutOffHalves hW (fun x hx => hx.2) hs0 hp (hna p hp)
    obtain ⟨B', hB'o, hpB', -, hminus', -, -⟩ :=
      hφ.exists_cutOffHalves hW (fun x hx => hx.2) (by rcases hb with rfl | rfl <;> norm_num) hp (hnb p hp)
    obtain ⟨y, hy, hyO⟩ := mem_closure_iff_nhds.1 (hclos b hb s hs0 hna hp) _
      ((hBo.inter hB'o).mem_nhds ⟨hpB, hpB'⟩)
    have hyE := (P.joinedPart_subset b (R b) hyO).1.1
    have hZ : y ∈ P.cutOffPart b (R b) := by
      rcases lt_trichotomy (b * (φ y).im) 0 with h | h | h
      · exact hminus y ⟨hy.1, hyE⟩ (by simp only [s, neg_mul, neg_pos]; exact h)
      · exact absurd ((hzero y ⟨hy.1, hyE⟩).2
          ((mul_eq_zero.1 h).resolve_left (by rcases hb with rfl | rfl <;> norm_num)))
          (P.joinedPart_subset b (R b) hyO).2
      · exact hminus' y ⟨hy.2, hyE⟩ h
    exact hZ.2 (subset_closure hyO)
  subst hba
  -- the cut-off parts lie on one side of both circles
  set Z := P.cutOffPart a (R a) ∪ P.cutOffPart (-a) (R (-a))
  have hR : ∀ x ∈ P.rim φ, x ∈ R a ∨ x ∈ R (-a) := fun x hx => by
    rcases (mul_ne_zero (show a ≠ 0 by rcases ha with rfl | rfl <;> norm_num)
      (hne0 x hx)).lt_or_gt with h | h
    · exact .inr ⟨hx, by rw [neg_mul]; linarith⟩
    · exact .inl ⟨hx, h⟩
  have hdisj : ∀ c : ℝ, c = 1 ∨ c = -1 → ∀ y ∈ P.cutOffPart (-c) (R (-c)), ¬ 0 < c * P.sign y :=
    fun c hc y hy h => by
      have h1 : 0 ≤ -c * P.sign y := hy.1.2
      linarith
  have hloc : ∀ p ∈ P.rim φ, ∃ B, IsOpen B ∧ p ∈ B ∧
      ∀ y ∈ B ∩ P.edge, (0 < s * (φ y).im → y ∈ Z) ∧ (s * (φ y).im < 0 → y ∉ Z) := by
    intro p hp
    have main : ∀ c : ℝ, c = 1 ∨ c = -1 → p ∈ R c →
        (∀ x ∈ R c, ¬ ∀ᶠ y in 𝓝[{y ∈ P.edge | 0 < s * (φ y).im}] x,
          y ∈ P.joinedPart c (R c)) → ∃ B, IsOpen B ∧ p ∈ B ∧ ∀ y ∈ B ∩ P.edge,
            0 < c * P.sign y ∧ (0 < s * (φ y).im → y ∈ P.cutOffPart c (R c)) ∧
              (s * (φ y).im < 0 → y ∉ P.cutOffPart c (R c)) := by
      intro c hc hpR hn
      obtain ⟨B, hBo, hpB, -, hminus, -, hplus⟩ :=
        hφ.exists_cutOffHalves (hRpart c hc) (fun x hx => hx.2) hs0 hpR (hn p hpR)
      refine ⟨B ∩ {y | 0 < c * P.sign y}, hBo.inter (isOpen_lt continuous_const
        (P.continuous_sign.const_mul c)), ⟨hpB, hpR.2⟩, fun y hy =>
        ⟨hy.1.2, hminus y ⟨hy.1.1, hy.2⟩, fun h hyZ =>
          hyZ.2 (hplus (hclos c hc s hs0 hn hpR) y ⟨hy.1.1, hy.2⟩ h.le)⟩⟩
    rcases hR p hp with hpR | hpR
    · obtain ⟨B, hBo, hpB, hB⟩ := main a ha hpR hna
      refine ⟨B, hBo, hpB, fun y hy => ⟨fun h => .inl ((hB y hy).2.1 h), fun h hyZ => ?_⟩⟩
      exact hyZ.elim ((hB y hy).2.2 h) fun hy' => hdisj a ha y hy' (hB y hy).1
    · obtain ⟨B, hBo, hpB, hB⟩ := main (-a) hb hpR hnb
      refine ⟨B, hBo, hpB, fun y hy => ⟨fun h => .inr ((hB y hy).2.1 h), fun h hyZ => ?_⟩⟩
      refine hyZ.elim (fun hy' => hdisj (-a) hb y ?_ (hB y hy).1) ((hB y hy).2.2 h)
      rwa [neg_neg]
  have hconst : ∀ y ∈ P.edge \ P.rim φ, ∀ᶠ w in 𝓝[P.edge] y, w ∈ Z ↔ y ∈ Z := by
    intro y hy
    by_cases hyZ : y ∈ Z
    · rcases hyZ with h | h
      · filter_upwards [Piece.cutOffPart_mem_nhdsWithin h
          (Piece.pos_of_mem_cutOffPart ha (hRpart a ha) (fun x hx => hx.2) h)] with w hw
        exact ⟨fun _ => .inl h, fun _ => .inl hw⟩
      · filter_upwards [Piece.cutOffPart_mem_nhdsWithin h
          (Piece.pos_of_mem_cutOffPart hb (hRpart (-a) hb) (fun x hx => hx.2) h)] with w hw
        exact ⟨fun _ => .inr h, fun _ => .inr hw⟩
    · have hnot : ∀ c : ℝ, c = 1 ∨ c = -1 → y ∉ P.cutOffPart c (R c) →
          ∀ᶠ w in 𝓝 y, w ∉ P.cutOffPart c (R c) := fun c hc h => by
        have hcl : y ∉ closure (P.cutOffPart c (R c)) := fun hcl => hy.2
          ((Piece.closure_cutOffPart_diff_subset hc (hRpart c hc) (fun x hx => hx.2) ⟨hcl, h⟩).1)
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hcl] with w hw h'
        exact hw (subset_closure h')
      filter_upwards [nhdsWithin_le_nhds (hnot a ha fun h => hyZ (.inl h)),
        nhdsWithin_le_nhds (hnot (-a) hb fun h => hyZ (.inr h))] with w h1 h2
      exact iff_of_false (fun h => h.elim h1 h2) hyZ
  classical
  -- an angle on the edge
  let K : Set N := if 0 < s then Z else Zᶜ
  let θ : N → ℝ := fun y => Complex.arg (-φ y) + π + if φ y ≠ 1 ∧ y ∈ K then 2 * π else 0
  have hexp : ∀ y ∈ P.edge, (Circle.exp (θ y) : ℂ) = φ y := by
    intro y hy
    have hn : ‖-φ y‖ = 1 := by rw [norm_neg, hφ.norm_eq_one y (Piece.edge_subset_side hy)]
    have h1 := Complex.norm_mul_exp_arg_mul_I (-φ y)
    rw [hn, Complex.ofReal_one, one_mul] at h1
    rw [Circle.coe_exp]
    simp only [θ]
    split_ifs <;> push_cast <;>
      simp [add_mul, Complex.exp_add, h1, Complex.exp_two_pi_mul_I]
  have hθ : ContinuousOn θ P.edge := by
    intro y hy
    by_cases h1 : φ y = 1
    · obtain ⟨B, hBo, hyB, hB⟩ := hloc y ⟨hy, h1⟩
      have hre : {w | 0 < (φ w).re} ∈ 𝓝 y := (isOpen_lt continuous_const
        (Complex.continuous_re.comp hφ.contMDiff.continuous)).mem_nhds
          (show 0 < (φ y).re by rw [h1]; exact zero_lt_one)
      have hval : ∀ w ∈ B ∩ P.edge, 0 < (φ w).re → θ w = Complex.arg (φ w) + 2 * π := by
        intro w hw hwre
        have hmem : (0 < (φ w).im → w ∈ K) ∧ ((φ w).im < 0 → w ∉ K) := by
          obtain ⟨hin, hout⟩ := hB w hw
          rcases ha with rfl | rfl
          · have hK : K = Zᶜ := if_neg (by norm_num [s])
            exact ⟨fun h => hK ▸ hout (by simp only [s]; linarith),
              fun h => hK ▸ not_not.2 (hin (by simp only [s]; linarith))⟩
          · have hK : K = Z := if_pos (by norm_num [s])
            exact ⟨fun h => hK ▸ hin (by simp only [s]; linarith),
              fun h => hK ▸ hout (by simp only [s]; linarith)⟩
        simp only [θ]
        rcases lt_trichotomy (φ w).im 0 with h | h | h
        · rw [if_neg fun h' => hmem.2 h h'.2, Complex.arg_neg_eq_arg_add_pi_of_im_neg h]
          ring
        · rw [hφ.eq_one_of_im_eq_zero (Piece.edge_subset_side hw.2) h hwre.le,
            if_neg fun h' => h'.1 rfl, Complex.arg_neg_one, Complex.arg_one]
          ring
        · rw [if_pos ⟨fun h' => by rw [h'] at h; simp at h, hmem.1 h⟩,
            Complex.arg_neg_eq_arg_sub_pi_of_im_pos h]
          ring
      have hc : ContinuousAt (fun w => Complex.arg (φ w) + 2 * π) y :=
        ((Complex.continuousAt_arg (by rw [h1]; exact Complex.one_mem_slitPlane)).comp
          hφ.contMDiff.continuous.continuousAt).add continuousAt_const
      refine hc.continuousWithinAt.congr_of_eventuallyEq ?_
        (hval y ⟨hyB, hy⟩ (by rw [h1]; exact zero_lt_one))
      filter_upwards [nhdsWithin_le_nhds (hBo.mem_nhds hyB), nhdsWithin_le_nhds hre,
        self_mem_nhdsWithin] with w hw hwre hwE
      exact hval w ⟨hw, hwE⟩ hwre
    · have hslit : -φ y ∈ Complex.slitPlane := by
        rcases le_or_gt 0 (φ y).re with hr | hr
        · exact .inr fun him => h1 (hφ.eq_one_of_im_eq_zero (Piece.edge_subset_side hy)
            (by simpa using him) hr)
        · exact .inl (by simp only [Complex.neg_re]; linarith)
      have hc : ContinuousAt (fun w => Complex.arg (-φ w) + π +
          if φ y ≠ 1 ∧ y ∈ K then 2 * π else 0) y :=
        (((Complex.continuousAt_arg hslit).comp
          (f := fun w => -φ w) hφ.contMDiff.continuous.neg.continuousAt).add continuousAt_const).add continuousAt_const
      refine hc.continuousWithinAt.congr_of_eventuallyEq ?_ rfl
      filter_upwards [hconst y ⟨hy, fun h => h1 h.2⟩, nhdsWithin_le_nhds
        ((isOpen_ne_fun hφ.contMDiff.continuous continuous_const).mem_nhds h1)] with w hw hw1
      have hwK : w ∈ K ↔ y ∈ K := by
        simp only [K]
        split_ifs
        · exact hw
        · exact not_congr hw
      simp only [θ, hwK, ne_eq, hw1, h1, not_false_eq_true, true_and]
  refine hnn (hφ.isNullSheet_iff.2 ?_)
  have : LocallyPathConnectedSpace N :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  exact HasLiftOn.side_of_edge P.continuous_height hφ.continuousOn_sheetClass
    ⟨θ, hθ, fun x hx => Circle.ext (by
      rw [hexp x hx, coe_sheetClass (hφ.norm_eq_one x (Piece.edge_subset_side hx))])⟩

end Canon.Sutured
