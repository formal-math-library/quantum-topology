/-
The saddles of index one are put below the middle level and those of index two above it.
-/
import Canon.Bridge.Proofs.Sutured.EndFlow.SaddleTube
import Canon.Lemmas.Manifold.EmbeddedPushforward
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# The order of the saddles

A pair without sources and sinks whose branches into saddles of index one come from the bottom
end, and those out of saddles of index two go to the top end, has another height for the same
field that is negative at the saddles of index one and positive at those of index two, and agrees
with the given one off a compact part of the interior.

## Main results

* `Sutured.EndFlow.IsEndPair.exists_lowered_saddle`: one saddle is moved below a given level.
* `Sutured.EndFlow.IsEndPair.exists_ordered_height_off`: all are ordered, and a protected set
  keeps its heights.
* `Sutured.EndFlow.IsEndPair.exists_ordered_height`: all are ordered.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.EndFlow

open Canon

universe u

/-- An increasing smooth map of the line that is the identity outside a compact part of `(l, r)`
carries a given point of this interval below another one. -/
theorem exists_increasing_lowering {l r c d : ℝ} (hl : l < d) (hdc : d ≤ c) (hc : c < r) :
    ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ s, 0 < deriv σ s) ∧ σ c < d ∧
      ∃ l' r', l < l' ∧ l' < r' ∧ r' < r ∧ ∀ s ∉ Icc l' r', σ s = s := by
  obtain ⟨e, hle, hed⟩ := exists_between hl
  set η := min ((e - l) / 2) ((r - c) / 2)
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  set β : ContDiffBump ((e + c) / 2) :=
    ⟨(c - e) / 2, (c - e) / 2 + η, by linarith, by linarith⟩
  obtain ⟨C, hC⟩ :=
    ((β.contDiff (n := ⊤)).continuous_deriv (by simp)).bounded_above_of_compact_support
    β.hasCompactSupport.deriv
  set δ := min (1 / (|C| + 1)) ((d - e) / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by linarith)
  have hin : β.rIn = (c - e) / 2 := rfl
  have hout : β.rOut = (c - e) / 2 + η := rfl
  let S : ℝ → ℝ := fun s => s - δ * β s
  have hS : ContDiff ℝ ∞ S := contDiff_id.sub (contDiff_const.mul β.contDiff)
  have hS' : ∀ s, 0 < deriv S s := fun s => by
    have hd : HasDerivAt S (1 - δ * deriv β s) s :=
      (hasDerivAt_id s).sub
        (((β.contDiff (n := 1)).differentiable (by simp) s).hasDerivAt.const_mul δ)
    rw [hd.deriv, sub_pos]
    have h1 : |deriv β s| ≤ |C| := (Real.norm_eq_abs _ ▸ hC s).trans (le_abs_self C)
    calc δ * deriv β s ≤ δ * |C| := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h1) hδ.le
      _ ≤ 1 / (|C| + 1) * |C| := mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)
      _ < 1 := by rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]; linarith
  have hSid : ∀ s ∉ Icc (e - η) (c + η), S s = s := fun s hs => by
    have : β s = 0 := β.zero_of_le_dist (le_of_lt <| lt_of_not_ge fun h => hs <| by
      rw [Real.dist_eq, abs_le] at h
      constructor <;> linarith)
    simp [S, this]
  have hSe : ∀ s ∈ Icc e c, S s = s - δ := fun s hs => by
    have : β s = 1 := β.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      constructor <;> linarith [hs.1, hs.2])
    simp [S, this]
  have hit : ∀ n : ℕ, ContDiff ℝ ∞ (S^[n]) ∧ (∀ s, 0 < deriv (S^[n]) s) ∧
      ∀ s ∉ Icc (e - η) (c + η), S^[n] s = s := by
    intro n
    induction n with
    | zero => exact ⟨by simpa using contDiff_id, fun s => by simp, fun s _ => rfl⟩
    | succ n ih =>
      rw [iterate_succ]
      refine ⟨ih.1.comp hS, fun s => ?_, fun s hs => ?_⟩
      · rw [deriv_comp s (ih.1.differentiable (by simp) _) (hS.differentiable (by simp) _)]
        exact mul_pos (ih.2.1 _) (hS' s)
      · rw [comp_apply, hSid s hs, ih.2.2 s hs]
  have hex : ∃ n : ℕ, S^[n] c < d := by
    by_contra hall
    push Not at hall
    have hn : ∀ n : ℕ, S^[n] c = c - n * δ := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [iterate_succ_apply', hSe _ ⟨hed.le.trans (hall n), ?_⟩, ih, Nat.cast_succ]
        · ring
        · rw [ih]
          linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hδ.le]
    obtain ⟨n, hn'⟩ := exists_nat_gt ((c - d) / δ)
    rw [div_lt_iff₀ hδ] at hn'
    linarith [hall n, hn n]
  obtain ⟨n, hn⟩ := hex
  refine ⟨S^[n], (hit n).1, (hit n).2.1, hn, e - η, c + η, ?_, by linarith, ?_, (hit n).2.2⟩
  · linarith [min_le_left ((e - l) / 2) ((r - c) / 2)]
  · linarith [min_le_right ((e - l) / 2) ((r - c) / 2)]

variable {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M] {P : Type u} [TopologicalSpace P]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) P] [IsManifold (𝓡 n) ∞ P] {ι : P → M}
  {v : M → EuclideanSpace ℝ (Fin n)} {f f' : M → ℝ}

/-- A change of the height alone keeps the branches that come from below. -/
theorem HasLowBranches.of_isChange (h : IsEndPair ι v f) (hc : IsChange ι v f v f')
    (hlow : HasLowBranches ι v f) : HasLowBranches ι v f' := by
  intro Θ φ hF q y hq hne hlim
  rcases hlow Θ φ hF q y hq hne hlim with hb | hs
  · refine Or.inl ?_
    obtain ⟨K, hK, hKe⟩ := hc.exists_compact
    obtain ⟨m, hm, hle⟩ := hK.exists_forall_le' (f := fun x => f (ι x))
      h.contMDiff_comp.continuous.continuousOn fun x _ => (abs_lt.1 (h.abs_lt x)).1
    refine hb.congr' ((hb.eventually (eventually_lt_nhds hm)).mono fun t ht => ?_)
    refine ((hKe (ι (φ t y)) fun ⟨x, hx, hxe⟩ => ?_).2).symm
    rw [h.isInteriorModel.isOpenEmbedding.injective hxe] at hx
    exact absurd (hle _ hx) (not_le.2 ht)
  · exact Or.inr hs

variable [T2Space M] [T2Space P] [CompactSpace M]

namespace IsEndPair

variable (h : IsEndPair ι v f)
include h

/-- One saddle of index one is moved below a given level by a change of the height alone, which
keeps the heights of the other zeros and those on a closed invariant set without this saddle. -/
theorem exists_lowered_saddle (hz : ∀ z, pullField ι v z = 0 →
      IsLinearZero (pullField ι v) z 1 ∨ IsLinearZero (pullField ι v) z 2)
    (hlow : HasLowBranches ι v f) {p : P} (hp : IsLinearZero (pullField ι v) p 1)
    {d : ℝ} (hd : -1 < d) (hpd : d ≤ f (ι p)) {G : Set P} (hG : IsClosed G)
    (hinv : ∀ Θ φ, IsPairFlow ι v Θ φ → ∀ t, ∀ y ∈ G, φ t y ∈ G) (hpG : p ∉ G) :
    ∃ f', IsEndPair ι v f' ∧ IsChange ι v f v f' ∧ f' (ι p) < d ∧ EqOn (f' ∘ ι) (f ∘ ι) G ∧
      ∀ r, pullField ι v r = 0 → r ≠ p → f' (ι r) = f (ι r) := by
  classical
  obtain ⟨Θ, φ, hF⟩ := h.exists_isPairFlow
  have hι := h.isInteriorModel
  set g : P → ℝ := fun y => f (ι y)
  have hg : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g := h.contMDiff_comp
  obtain ⟨m, hm, hmle⟩ := Set.exists_min_image _ id ((h.finite_zero.image g).insert d)
    (Set.insert_nonempty _ _)
  have hm1 : -1 < m := by
    rcases hm with hm | ⟨z, -, rfl⟩
    · rwa [hm]
    · exact (_root_.abs_lt.1 (h.abs_lt z)).1
  obtain ⟨a, ha, ham⟩ := exists_between hm1
  have had : a < d := ham.trans_le (hmle d (mem_insert _ _))
  have haz : ∀ z, pullField ι v z = 0 → a < g z := fun z h0 =>
    ham.trans_le (hmle _ (Or.inr ⟨z, h0, rfl⟩))
  obtain ⟨b, θ, K, hb, hb1, hKG, hθ, hθI, hK, hKz, hKhit, hKlim, hnear⟩ :=
    hF.exists_saddleTube h hz hlow hp ha haz hG (hinv Θ φ hF) hpG
  obtain ⟨σ, hσ, hσ', hσc, l, r, hl, hlr, hr, hσid⟩ := exists_increasing_lowering had hpd hb
  have hσm : StrictMono σ := strictMono_of_deriv_pos hσ'
  set κ : ℝ → ℝ := fun s => σ s - s
  have hκ : ContDiff ℝ ∞ κ := hσ.sub contDiff_id
  have hκ0 : ∀ s ∉ Icc l r, κ s = 0 := fun s hs => sub_eq_zero.2 (hσid s hs)
  set C := IsFlowCut.crossed φ fun z => g z - a
  have hcut := h.isFlowCut fun z h0 => (haz z h0).ne'
  let α : P → ℝ := fun y =>
    if y ∈ C then θ (levelHit φ g a y) else if Tendsto (fun t => φ t y) atBot (𝓝 p) then 1 else 0
  have hαI : ∀ y, α y ∈ Icc (0 : ℝ) 1 := fun y => by
    simp only [α]
    split_ifs
    exacts [hθI _, by norm_num, by norm_num]
  -- constant along the orbits
  have hshift : ∀ (s : ℝ) y z, Tendsto (fun t => φ t y) atBot (𝓝 z) →
      Tendsto (fun t => φ t (φ s y)) atBot (𝓝 z) := fun s y z hlim =>
    (hlim.comp (tendsto_atBot_add_const_right _ s tendsto_id)).congr fun t => by
      simp [hF.isFlowOf.map_add]
  have hαinv : ∀ (s : ℝ) y, α (φ s y) = α y := fun s y => by
    simp only [α]
    by_cases hy : y ∈ C
    · obtain ⟨hy', hτ⟩ := hcut.crossTime_flow hF.isFlowOf hy s
      rw [if_pos hy', if_pos hy, levelHit, hτ, ← hF.isFlowOf.map_add, levelHit]
      congr 2
      ring
    · have hy' : φ s y ∉ C := fun hc => hy <| by
        simpa [hF.isFlowOf.neg_apply] using (hcut.crossTime_flow hF.isFlowOf hc (-s)).1
      rw [if_neg hy', if_neg hy]
      refine if_congr ⟨fun hl => ?_, hshift s y p⟩ rfl rfl
      simpa [hF.isFlowOf.neg_apply] using hshift (-s) _ p hl
  have hαp : α p = 1 := by
    simp only [α]
    have hfix : ∀ t, φ t p = p := hF.flow_eq_self h (pullField_eq_zero_of_isLinearZero hp)
    rw [if_neg fun ⟨t, ht⟩ => (haz p (pullField_eq_zero_of_isLinearZero hp)).ne'
      (by simpa [hfix, sub_eq_zero] using ht), if_pos (by simp [hfix])]
  let u : P → ℝ := fun y => α y * κ (g y)
  have huK : ∀ y ∉ K, u y = 0 := fun y hy => by
    by_cases hs : g y ∈ Icc l r
    swap
    · simp [u, hκ0 _ hs]
    have hab : a ≤ g y ∧ g y ≤ b := ⟨hl.le.trans hs.1, hs.2.trans hr.le⟩
    suffices α y = 0 by simp [u, this]
    simp only [α]
    split_ifs with hc hlim
    · by_contra hne
      exact hy (hKhit y hc hab.1 hab.2 hne)
    · exact absurd (hKlim y hlim hab.2) hy
    · rfl
  have hαz : ∀ z, pullField ι v z = 0 → z ≠ p → a < g z → g z < b → ∀ᶠ y in 𝓝 z, α y = 0 := by
    intro z hz0 hne hza hzb
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun hzK => hne (hKz z hzK hz0),
      hg.continuous.continuousAt.eventually
      (Ioo_mem_nhds hza hzb)] with y hy hyab
    simp only [α]
    split_ifs with hc hlim
    · by_contra hne'
      exact hy (hKhit y hc hyab.1.le hyab.2.le hne')
    · exact absurd (hKlim y hlim hyab.2.le) hy
    · rfl
  have hus : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u := fun y => by
    by_cases hs : g y ∈ Icc l r
    swap
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hg.continuous.continuousAt.eventually
        (isClosed_Icc.isOpen_compl.mem_nhds hs)] with z hz'
      simp [u, hκ0 _ hz']
    refine ContMDiffAt.mul ?_ (hκ.contMDiff.contMDiffAt.comp y (hg y))
    have hab : a < g y ∧ g y < b := ⟨hl.trans_le hs.1, hs.2.trans_lt hr⟩
    by_cases hc : y ∈ C
    · refine (hθ.contMDiffAt.comp y (hF.isFlowOf.contMDiff.contMDiffAt.comp y
        ((hcut.contMDiffAt_crossTime hF.isFlowOf hc).2.neg.prodMk contMDiffAt_id))
        ).congr_of_eventuallyEq ?_
      filter_upwards [(hcut.contMDiffAt_crossTime hF.isFlowOf hc).1] with z hz'
      simp only [α, if_pos (show z ∈ C from hz'), levelHit, comp_apply, id_eq]
      rfl
    have hlt : ∀ t, a < g (φ t y) := fun t => by
      by_contra hle
      exact hc (hF.mem_crossed h (s := t) (t := 0) (not_lt.1 hle)
        (by rw [hF.isFlowOf.map_zero]; exact hab.1.le))
    rcases hF.exists_tendsto_atBot h y with hbot | ⟨z, hz0, hlim⟩
    · obtain ⟨t, ht⟩ := (hbot.eventually (eventually_lt_nhds ha)).exists
      exact absurd (hlt t) (not_lt.2 ht.le)
    have hzb : g z < b := lt_of_le_of_lt
      (le_of_tendsto ((hg.continuous.tendsto z).comp hlim) ((eventually_le_atBot 0).mono
        fun t ht => by simpa [hF.isFlowOf.map_zero] using hF.monotone_comp h y ht)) hab.2
    refine (contMDiffAt_const (c := if z = p then (1 : ℝ) else 0)).congr_of_eventuallyEq ?_
    have hN : ∀ᶠ x in 𝓝 z, α x = if z = p then (1 : ℝ) else 0 := by
      split_ifs with hzp
      · subst hzp
        filter_upwards [hnear] with x hx
        rcases hx with ⟨hx₁, hx₂⟩ | ⟨hx₁, hx₂⟩
        · simp only [α, if_pos (show x ∈ C from hx₁)]
          exact hx₂
        · simp only [α, if_neg (show x ∉ C from hx₁), if_pos hx₂]
      · exact hαz z hz0 hzp (haz z hz0) hzb
    obtain ⟨t, ht⟩ := (hlim.eventually hN.eventually_nhds).exists
    filter_upwards [((hF.isFlowOf.continuous.comp (Continuous.prodMk_right t)).continuousAt
      (x := y)).eventually ht] with x hx
    rw [← hαinv t x]
    exact hx
  -- the new height
  set f' : M → ℝ := fun q => f q + extend ι u 0 q
  have hf'ι : ∀ y, f' (ι y) = g y + u y := fun y => by
    show f (ι y) + _ = _
    rw [hι.isOpenEmbedding.injective.extend_apply]
  have hf'out : ∀ q ∉ ι '' K, f' q = f q := fun q hq => by
    show f q + _ = f q
    by_cases hqr : q ∈ range ι
    · obtain ⟨y, rfl⟩ := hqr
      rw [hι.isOpenEmbedding.injective.extend_apply,
        huK y fun hy => hq (mem_image_of_mem _ hy), add_zero]
    · rw [extend_apply' _ _ _ hqr]
      exact add_zero _
  have hf'b : ∀ q, (𝓡∂ n).IsBoundaryPoint q → f' q = f q := fun q hq =>
    hf'out q fun ⟨y, _, hy⟩ =>
      ((𝓡∂ n).isInteriorPoint_iff_not_isBoundaryPoint q).1 (hy ▸ hι.mem_interior y) hq
  have hf's : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ f' :=
    h.contMDiff_height.add (Manifold.contMDiff_extend_zero hι.isLocalDiffeomorph
      hι.isOpenEmbedding.injective hus hK huK)
  have hbound : ∀ y, |g y + u y| < 1 := fun y => by
    by_cases hs : g y ∈ Icc l r
    swap
    · simpa [u, hκ0 _ hs] using h.abs_lt y
    have hrb : σ r ≤ b := by
      by_contra hgt
      push Not at hgt
      have := hσm (hr.trans_le le_rfl)
      rw [hσid b (fun hb' => absurd hb'.2 (not_le.2 hr))] at this
      linarith
    have hla : a ≤ σ l := by
      by_contra hgt
      push Not at hgt
      have := hσm hl
      rw [hσid a (fun ha' => absurd ha'.1 (not_le.2 hl))] at this
      linarith
    have h1 := (hla.trans (hσm.monotone hs.1))
    have h2 := (hσm.monotone hs.2).trans hrb
    obtain ⟨h0, h0'⟩ := hαI y
    obtain ⟨hg1, hg2⟩ := _root_.abs_lt.1 (h.abs_lt y)
    rw [_root_.abs_lt]
    have e : g y + u y = (1 - α y) * g y + α y * σ (g y) := by simp only [u, κ]; ring
    rw [e]
    have h1' : -1 < σ (g y) := lt_of_lt_of_le ha h1
    have h2' : σ (g y) < 1 := lt_of_le_of_lt h2 hb1
    constructor
    · rcases h0.eq_or_lt with h00 | h00
      · rw [← h00]; simpa using hg1
      · nlinarith
    · rcases h0.eq_or_lt with h00 | h00
      · rw [← h00]; simpa using hg2
      · nlinarith
  have hf'h : IsEndPair ι v f' := by
    refine ⟨hι, h.contMDiff_field, hf's, fun q => ?_, fun y => (hf'ι y).symm ▸ hbound y, h.tangent,
      fun q hq => by rw [hf'b q hq]; exact h.eq_zero_iff q hq, h.linear, h.finite_zero,
      fun q hq => ?_⟩
    · by_cases hqr : q ∈ range ι
      · obtain ⟨y, rfl⟩ := hqr
        rw [hf'ι]
        exact (hbound y).le
      · rw [hf'out q fun ⟨y, _, hy⟩ => hqr ⟨y, hy⟩]
        exact h.abs_le q
    · by_cases hqr : q ∈ range ι
      swap
      · have hev : f' =ᶠ[𝓝 q] f := eventually_of_mem
          ((hK.image hι.contMDiff.continuous).isClosed.isOpen_compl.mem_nhds
            fun ⟨y, _, hy⟩ => hqr ⟨y, hy⟩) hf'out
        rw [hev.mfderiv_eq]
        exact h.increases q hq
      obtain ⟨y, rfl⟩ := hqr
      have hy : pullField ι v y ≠ 0 := fun h0 => hq ((hι.pullField_eq_zero_iff v y).1 h0)
      have hd : 0 < Canon.differential (𝓡 n) 𝓘(ℝ, ℝ) g y (pullField ι v y) :=
        h.differential_pos hy
      have hgd : HasDerivAt (fun t => g (φ t y))
          (Canon.differential (𝓡 n) 𝓘(ℝ, ℝ) g y (pullField ι v y)) 0 := by
        simpa [hF.isFlowOf.map_zero] using hF.isFlowOf.hasDerivAt_comp
          (hg.mdifferentiable (by simp)) y 0
      have hκd : HasDerivAt κ (deriv σ (g (φ 0 y)) - 1) (g (φ 0 y)) :=
        ((hσ.differentiable (by simp) _).hasDerivAt).sub (hasDerivAt_id _)
      have hsum := hgd.add ((hκd.comp 0 hgd).const_mul (α y))
      have hF' : HasDerivAt (fun t => f' (ι (φ t y)))
          (Canon.differential (𝓡 n) 𝓘(ℝ, ℝ) g y (pullField ι v y) + α y *
            ((deriv σ (g (φ 0 y)) - 1) * Canon.differential (𝓡 n) 𝓘(ℝ, ℝ) g y (pullField ι v y)))
          0 := hsum.congr_of_eventuallyEq (Eventually.of_forall fun t => by
        show f' (ι (φ t y)) = g (φ t y) + α y * κ (g (φ t y))
        rw [hf'ι]
        simp only [u, hαinv])
      have heq := hF.isFlowOf.differential_eq_of_hasDerivAt (hf's.comp hι.contMDiff) hF'
      have hrate : Canon.differential (𝓡 n) 𝓘(ℝ, ℝ) (f' ∘ ι) y (pullField ι v y) =
          mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f' (ι y) (v (ι y)) := by
        rw [Canon.differential, mfderiv_comp y (hf's.mdifferentiable (by simp) _)
          (hι.contMDiff.mdifferentiable (by simp) _)]
        show mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f' (ι y)
          (mfderiv (𝓡 n) (𝓡∂ n) ι y (pullField ι v y)) = _
        rw [hι.mfderiv_pullField]
      refine lt_of_lt_of_eq ?_ hrate
      rw [heq]
      obtain ⟨h0, h0'⟩ := hαI y
      have hs' := hσ' (g (φ 0 y))
      rcases h0'.eq_or_lt with h1 | h1
      · rw [h1]
        nlinarith [mul_pos hs' hd]
      · nlinarith [mul_nonneg (mul_nonneg h0 hs'.le) hd.le, mul_pos (sub_pos.2 h1) hd]
  refine ⟨f', hf'h, ⟨⟨K, hK, fun q hq => ⟨rfl, hf'out q hq⟩⟩,
    fun y hy => ⟨hy, Eventually.of_forall fun _ => rfl⟩⟩, ?_, fun y hy => ?_, fun z hz0 hzp => ?_⟩
  · rw [hf'ι]
    simp only [u, κ, hαp]
    linarith
  · show f' (ι y) = g y
    rw [hf'ι, huK y fun hyK => hKG.le_bot ⟨hyK, hy⟩, add_zero]
  · rw [hf'ι]
    show g z + u z = g z
    rw [huK z fun hzK => hzp (hKz z hzK hz0), add_zero]

/-- All saddles of index one are moved below zero by a change of the height alone, which keeps
the heights of the other zeros and those on a closed invariant set whose such saddles are below
zero already. -/
theorem exists_lowered_saddles (hz : ∀ z, pullField ι v z = 0 →
      IsLinearZero (pullField ι v) z 1 ∨ IsLinearZero (pullField ι v) z 2)
    (hlow : HasLowBranches ι v f) {G : Set P} (hG : IsClosed G)
    (hinv : ∀ Θ φ, IsPairFlow ι v Θ φ → ∀ t, ∀ y ∈ G, φ t y ∈ G)
    (hneg : ∀ p ∈ G, IsLinearZero (pullField ι v) p 1 → f (ι p) < 0) :
    ∃ f', IsEndPair ι v f' ∧ IsChange ι v f v f' ∧ EqOn (f' ∘ ι) (f ∘ ι) G ∧
      (∀ p, IsLinearZero (pullField ι v) p 1 → f' (ι p) < 0) ∧
      ∀ p, IsLinearZero (pullField ι v) p 2 → f' (ι p) = f (ι p) := by
  classical
  have hfin : {p | IsLinearZero (pullField ι v) p 1}.Finite :=
    h.finite_zero.subset fun p hp => pullField_eq_zero_of_isLinearZero hp
  suffices ∀ s : Finset P, (∀ p ∈ s, IsLinearZero (pullField ι v) p 1) →
      ∃ f', IsEndPair ι v f' ∧ IsChange ι v f v f' ∧ EqOn (f' ∘ ι) (f ∘ ι) G ∧
        (∀ p ∈ s, f' (ι p) < 0) ∧
        ∀ r, pullField ι v r = 0 → r ∉ s → f' (ι r) = f (ι r) by
    obtain ⟨f', h', hc', hG', hs, hr⟩ := this hfin.toFinset fun p hp => hfin.mem_toFinset.1 hp
    refine ⟨f', h', hc', hG', fun p hp => hs p (hfin.mem_toFinset.2 hp), fun p hp => hr p
      (pullField_eq_zero_of_isLinearZero hp) fun hps => ?_⟩
    exact absurd (IsLinearZero.unique (hfin.mem_toFinset.1 hps) hp) (by norm_num)
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ => ⟨f, h, IsChange.refl, fun _ _ => rfl, by simp, fun _ _ _ => rfl⟩
  | insert p s hps ih =>
    intro hs
    obtain ⟨f₁, h₁, hc₁, hG₁, hs₁, hr₁⟩ := ih fun q hq => hs q (Finset.mem_insert_of_mem hq)
    by_cases hp0 : f₁ (ι p) < 0
    · exact ⟨f₁, h₁, hc₁, hG₁, Finset.forall_mem_insert _ _ _ |>.2 ⟨hp0, hs₁⟩,
        fun r hr hrs => hr₁ r hr fun h' => hrs (Finset.mem_insert_of_mem h')⟩
    have hp1 := hs p (Finset.mem_insert_self _ _)
    obtain ⟨f₂, h₂, hc₂, hp₂, hG₂, hr₂⟩ :=
      h₁.exists_lowered_saddle hz (HasLowBranches.of_isChange h hc₁ hlow) hp1 neg_one_lt_zero
        (not_lt.1 hp0) hG hinv fun hpG => hp0 ((hG₁ hpG).trans_lt (hneg p hpG hp1))
    refine ⟨f₂, h₂, hc₁.trans hc₂, fun y hy => (hG₂ hy).trans (hG₁ hy),
      Finset.forall_mem_insert _ _ _ |>.2 ⟨hp₂, fun q hq => ?_⟩,
      fun r hr hrs => ?_⟩
    · rw [hr₂ q (pullField_eq_zero_of_isLinearZero (hs q (Finset.mem_insert_of_mem hq)))
        fun e => hps (e ▸ hq)]
      exact hs₁ q hq
    · rw [Finset.mem_insert, not_or] at hrs
      rw [hr₂ r hr hrs.1, hr₁ r hr hrs.2]

end IsEndPair

/-! ## Both sides in dimension three -/

section Three

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {P : Type u} [TopologicalSpace P]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P] {ι : P → M}
  {v : M → EuclideanSpace ℝ (Fin 3)} {f : M → ℝ} [T2Space M] [T2Space P] [CompactSpace M]

namespace IsEndPair

variable (h : IsEndPair ι v f)
include h

/-- The saddles of index one are put below the middle level and those of index two above it by a
change of the height alone, off a protected set. -/
theorem exists_ordered_height_off (hz : ∀ z, pullField ι v z = 0 →
      IsLinearZero (pullField ι v) z 1 ∨ IsLinearZero (pullField ι v) z 2)
    (hlow : HasLowBranches ι v f) (hhigh : HasLowBranches ι (fun q => -v q) fun q => -f q)
    {K : Set P} (hK : IsProtected ι v f K) :
    ∃ f', IsEndPair ι v f' ∧ IsChange ι v f v f' ∧ EqOn (f' ∘ ι) (f ∘ ι) K ∧
      (∀ p, IsLinearZero (pullField ι v) p 1 → f' (ι p) < 0) ∧
      ∀ p, IsLinearZero (pullField ι v) p 2 → 0 < f' (ι p) := by
  have hι := h.isInteriorModel
  have hn : pullField ι (fun q => -v q) = fun y => -pullField ι v y :=
    funext fun y => hι.pullField_neg v y
  obtain ⟨f₁, h₁, hc₁, hK₁, hone, -⟩ := h.exists_lowered_saddles hz hlow hK.isClosed hK.invariant
    fun p hp hp1 => (hK.index p hp (pullField_eq_zero_of_isLinearZero hp1)).elim (fun h' => h'.2)
      fun h' => absurd (h'.1.unique hp1) (by norm_num)
  have hKn := (hK.of_isChange h h₁ hc₁ (fun _ _ => rfl) hK₁).neg h₁
  have hz' : ∀ z, pullField ι (fun q => -v q) z = 0 →
      IsLinearZero (pullField ι fun q => -v q) z 1 ∨
        IsLinearZero (pullField ι fun q => -v q) z 2 := fun z h0 => by
    rw [hn] at h0 ⊢
    rcases hz z (neg_eq_zero.1 h0) with h' | h'
    · exact Or.inr (by simpa using h'.neg)
    · exact Or.inl (by simpa using h'.neg)
  obtain ⟨f₂, h₂, hc₂, hK₂, htwo, hkeep⟩ := h₁.neg.exists_lowered_saddles hz'
    (HasLowBranches.of_isChange h.neg (hc₁.neg hι) hhigh) hKn.isClosed hKn.invariant
    fun p hp hp1 => (hKn.index p hp (pullField_eq_zero_of_isLinearZero hp1)).elim (fun h' => h'.2)
      fun h' => absurd (h'.1.unique hp1) (by norm_num)
  refine ⟨fun q => -f₂ q, by simpa using h₂.neg, hc₁.trans (by simpa using hc₂.neg hι),
    fun y hy => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · show -f₂ (ι y) = f (ι y)
    rw [show f₂ (ι y) = -f₁ (ι y) from hK₂ hy, neg_neg]
    exact hK₁ hy
  · show -f₂ (ι p) < 0
    rw [hkeep p (by rw [hn]; simpa using hp.neg), neg_neg]
    exact hone p hp
  · exact neg_pos.2 (htwo p (by rw [hn]; simpa using hp.neg))

/-- The saddles of index one are put below the middle level and those of index two above it by a
change of the height alone. -/
theorem exists_ordered_height (hz : ∀ z, pullField ι v z = 0 →
      IsLinearZero (pullField ι v) z 1 ∨ IsLinearZero (pullField ι v) z 2)
    (hlow : HasLowBranches ι v f) (hhigh : HasLowBranches ι (fun q => -v q) fun q => -f q) :
    ∃ f', IsEndPair ι v f' ∧ IsChange ι v f v f' ∧
      (∀ p, IsLinearZero (pullField ι v) p 1 → f' (ι p) < 0) ∧
      ∀ p, IsLinearZero (pullField ι v) p 2 → 0 < f' (ι p) := by
  obtain ⟨f', h', hc, -, hone, htwo⟩ := h.exists_ordered_height_off hz hlow hhigh IsProtected.empty
  exact ⟨f', h', hc, hone, htwo⟩

end IsEndPair

end Three

end Sutured.EndFlow
