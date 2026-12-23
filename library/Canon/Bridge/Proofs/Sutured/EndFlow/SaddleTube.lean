/-
The orbits below a level that follow the branches into a saddle of index one.
-/
import Canon.Bridge.Proofs.Sutured.EndFlow.Branches
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Basic

/-!
# The tube of a saddle of index one

Let `p` be a saddle of index one of a pair and `a` a level below all zeros.  An orbit that starts
at the level near the branches into `p` stays near these branches and near `p` until the height
has passed the value at `p`, and the orbits that come near `p` start there or come from `p`.  So
a function that is one near the feet of the branches and zero elsewhere on the level gives, moved
by the flow, a function that is constant along the orbits, one near `p` and zero near every other
zero up to a height above that of `p`.

## Main definitions

* `Sutured.EndFlow.levelHit φ g a y`: the point of the level `a` on the orbit of `y`.

## Main results

* `Sutured.EndFlow.IsPairFlow.exists_saddleTube`
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.EndFlow

open Canon

universe u

variable {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M] {P : Type u} [TopologicalSpace P]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) P] [IsManifold (𝓡 n) ∞ P] {ι : P → M}
  {v : M → EuclideanSpace ℝ (Fin n)} {f : M → ℝ} {Θ : Flow ℝ M} {φ : ℝ → P → P}

/-- The point of the level `a` of `g` on the orbit of `y`. -/
def levelHit (φ : ℝ → P → P) (g : P → ℝ) (a : ℝ) (y : P) : P :=
  φ (-IsFlowCut.crossTime φ (fun z => g z - a) y) y

omit [IsManifold (𝓡 n) ∞ P] in
/-- A level below all zeros is a cut. -/
theorem IsEndPair.isFlowCut (h : IsEndPair ι v f) {a : ℝ}
    (ha : ∀ z, pullField ι v z = 0 → f (ι z) ≠ a) :
    IsFlowCut (pullField ι v) fun y => f (ι y) - a := by
  refine ⟨h.contMDiff_comp.sub contMDiff_const, fun y hy => ?_⟩
  have hne : pullField ι v y ≠ 0 := fun h0 => ha y h0 (sub_eq_zero.1 hy)
  have hd : Canon.differential (𝓡 n) 𝓘(ℝ, ℝ) (fun z => f (ι z) - a) y =
      Canon.differential (𝓡 n) 𝓘(ℝ, ℝ) (f ∘ ι) y := by
    refine ((((h.contMDiff_comp.mdifferentiable (by simp)) y).hasMFDerivAt).sub
      (hasMFDerivAt_const a y)).mfderiv.trans ?_
    exact sub_zero _
  rw [hd]
  exact h.differential_pos hne

variable [T2Space M] [T2Space P] [CompactSpace M]

namespace IsPairFlow

variable (h : IsEndPair ι v f) (hF : IsPairFlow ι v Θ φ)
include h hF

omit [T2Space P] in
/-- An orbit that stays backwards in a compact set tends backwards to a zero in it. -/
theorem exists_tendsto_atBot_of_mem {K : Set P} (hK : IsCompact K) {y : P}
    (hy : ∀ t ≤ 0, φ t y ∈ K) :
    ∃ z ∈ K, pullField ι v z = 0 ∧ Tendsto (fun t => φ t y) atBot (𝓝 z) := by
  rcases hF.exists_tendsto_atBot h y with hb | ⟨z, hz, hlim⟩
  · obtain ⟨m, hm, hle⟩ := hK.exists_forall_le' (f := fun x => f (ι x))
      h.contMDiff_comp.continuous.continuousOn fun x _ => (abs_lt.1 (h.abs_lt x)).1
    exact absurd (ge_of_tendsto hb ((eventually_le_atBot 0).mono fun t ht => hle _ (hy t ht)))
      (not_le.2 hm)
  · refine ⟨z, ?_, hz, hlim⟩
    have : T2Space P := h.isInteriorModel.isOpenEmbedding.isEmbedding.t2Space
    exact hK.isClosed.mem_of_tendsto hlim ((eventually_le_atBot 0).mono hy)

/-- An orbit that stays forwards in a compact set tends to a zero in it. -/
theorem exists_tendsto_atTop_of_mem {K : Set P} (hK : IsCompact K) {y : P}
    (hy : ∀ t, 0 ≤ t → φ t y ∈ K) :
    ∃ z ∈ K, pullField ι v z = 0 ∧ Tendsto (fun t => φ t y) atTop (𝓝 z) := by
  obtain ⟨z, hzK, hz, hlim⟩ := (hF.neg h).exists_tendsto_atBot_of_mem h.neg hK
    fun t (ht : t ≤ 0) => hy (-t) (neg_nonneg.2 ht)
  rw [h.isInteriorModel.pullField_neg, neg_eq_zero] at hz
  exact ⟨z, hzK, hz, by simpa [Function.comp_def] using hlim.comp tendsto_neg_atTop_atBot⟩

omit [T2Space P] [CompactSpace M] in
/-- Off the zeros the height at a backward limit is below the height. -/
theorem height_lt_of_tendsto_atBot {y z : P} (hy : pullField ι v y ≠ 0)
    (hlim : Tendsto (fun t => φ t y) atBot (𝓝 z)) : f (ι z) < f (ι y) := by
  have h1 : f (ι z) ≤ f (ι (φ (-1) y)) :=
    le_of_tendsto ((h.contMDiff_comp.continuous.tendsto z).comp hlim)
      ((eventually_le_atBot (-1)).mono fun t ht => hF.monotone_comp h y ht)
  refine h1.trans_lt ?_
  have := hF.strictMono_height h
    (fun h0 => hy ((h.isInteriorModel.pullField_eq_zero_iff v y).2 h0))
    (show (-1 : ℝ) < 0 by norm_num)
  simpa [hF.map_flow] using this

omit [T2Space M] [T2Space P] [CompactSpace M] in
/-- An orbit that is on both sides of a level meets it. -/
theorem mem_crossed {a : ℝ} {y : P} {s t : ℝ} (hs : f (ι (φ s y)) ≤ a)
    (ht : a ≤ f (ι (φ t y))) : y ∈ IsFlowCut.crossed φ fun z => f (ι z) - a := by
  obtain ⟨u, -, hu⟩ := intermediate_value_uIcc (a := s) (b := t)
    (f := fun u => f (ι (φ u y))) (h.contMDiff_comp.continuous.comp
      (hF.isFlowOf.continuous.comp (continuous_id.prodMk continuous_const))).continuousOn
    (mem_uIcc.2 (Or.inl ⟨hs, ht⟩))
  exact ⟨u, sub_eq_zero.2 hu⟩

/-- The tube of a saddle `p` of index one over a level `a` below all zeros: up to some height `b`
above that of `p`, the orbits through the support of `θ` on the level stay in a compact set `K`
with no other zero that misses a given closed invariant set not containing `p`, so do those that
come from `p`, and those near `p` are of these two kinds, with `θ` equal to one at the level. -/
theorem exists_saddleTube (hz : ∀ z, pullField ι v z = 0 →
      IsLinearZero (pullField ι v) z 1 ∨ IsLinearZero (pullField ι v) z 2)
    (hlow : HasLowBranches ι v f) {p : P} (hp : IsLinearZero (pullField ι v) p 1) {a : ℝ}
    (ha : -1 < a) (haz : ∀ z, pullField ι v z = 0 → a < f (ι z)) {G : Set P} (hG : IsClosed G)
    (hinv : ∀ t, ∀ y ∈ G, φ t y ∈ G) (hpG : p ∉ G) :
    ∃ (b : ℝ) (θ : P → ℝ) (K : Set P), f (ι p) < b ∧ b < 1 ∧ Disjoint K G ∧
      ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ θ ∧ (∀ x, θ x ∈ Icc (0 : ℝ) 1) ∧ IsCompact K ∧
      (∀ z ∈ K, pullField ι v z = 0 → z = p) ∧
      (∀ y ∈ IsFlowCut.crossed φ (fun z => f (ι z) - a), a ≤ f (ι y) → f (ι y) ≤ b →
        θ (levelHit φ (fun z => f (ι z)) a y) ≠ 0 → y ∈ K) ∧
      (∀ y, Tendsto (fun t => φ t y) atBot (𝓝 p) → f (ι y) ≤ b → y ∈ K) ∧
      ∀ᶠ y in 𝓝 p, (y ∈ IsFlowCut.crossed φ (fun z => f (ι z) - a) ∧
          θ (levelHit φ (fun z => f (ι z)) a y) = 1) ∨
        (y ∉ IsFlowCut.crossed φ (fun z => f (ι z) - a) ∧
          Tendsto (fun t => φ t y) atBot (𝓝 p)) := by
  classical
  have hι := h.isInteriorModel
  have : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) P
  have : SecondCountableTopology (EuclideanHalfSpace n) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace n) M
  have : SecondCountableTopology P := hι.isOpenEmbedding.isEmbedding.secondCountableTopology
  have : SigmaCompactSpace P := sigmaCompactSpace_of_locallyCompact_secondCountable
  have hφc : Continuous fun q : ℝ × P => φ q.1 q.2 := hF.isFlowOf.continuous
  have hφt : ∀ t, Continuous (φ t) := fun t => hφc.comp (Continuous.prodMk_right t)
  have hg : Continuous fun y => f (ι y) := h.contMDiff_comp.continuous
  set g : P → ℝ := fun y => f (ι y)
  set C := IsFlowCut.crossed φ fun z => g z - a
  have hcut := h.isFlowCut fun z h0 => (haz z h0).ne'
  have hCo : IsOpen C :=
    isOpen_iff_mem_nhds.2 fun y hy => (hcut.contMDiffAt_crossTime hF.isFlowOf hy).1
  have hhit : ContinuousOn (levelHit φ g a) C := fun y hy =>
    (hφc.continuousAt.comp
      ((hcut.contMDiffAt_crossTime hF.isFlowOf hy).2.continuousAt.neg.prodMk
        continuousAt_id)).continuousWithinAt
  have hp0 : pullField ι v p = 0 := pullField_eq_zero_of_isLinearZero hp
  -- a compact neighbourhood of the saddle above the level
  set Z : Set P := {z | pullField ι v z = 0}
  have hZp : IsClosed (Z \ {p}) := (h.finite_zero.subset sdiff_subset).isClosed
  obtain ⟨B, hB, hpB, hBsub⟩ := exists_compact_subset (x := p)
    ((hZp.isOpen_compl.inter (isOpen_lt continuous_const hg)).inter hG.isOpen_compl)
    (show p ∈ (Z \ {p})ᶜ ∩ {y | a < g y} ∩ Gᶜ from ⟨⟨fun hh => hh.2 rfl, haz p hp0⟩, hpG⟩)
  have hBz : ∀ z ∈ B, pullField ι v z = 0 → z = p := fun z hzB h0 =>
    by_contra fun hne => (hBsub hzB).1.1 ⟨h0, hne⟩
  have hBa : ∀ z ∈ B, a < g z := fun z hzB => (hBsub hzB).1.2
  set Γ := B \ interior B
  have hΓ : IsCompact Γ := hB.diff isOpen_interior
  have hΓne : ∀ w ∈ Γ, pullField ι v w ≠ 0 := fun w hw h0 => hw.2 (hBz w hw.1 h0 ▸ hpB)
  -- backwards the low part of the frontier leaves the neighbourhood in bounded time
  obtain ⟨S₁, hS₁⟩ := (hΓ.inter_right (isClosed_le hg continuous_const)).elim_finite_subcover
    (fun s : {s : ℝ // s ≤ 0} => φ s ⁻¹' Bᶜ)
    (fun s => hB.isClosed.isOpen_compl.preimage (hφt s))
    (show Γ ∩ {y | g y ≤ g p} ⊆ _ from fun w hw => mem_iUnion.2 <| by
      by_contra hh
      push Not at hh
      obtain ⟨z, hzB, hz0, hlim⟩ := hF.exists_tendsto_atBot_of_mem h hB (y := w)
        fun t ht => not_not.1 (hh ⟨t, ht⟩)
      have hlt := hF.height_lt_of_tendsto_atBot h (hΓne w hw.1) hlim
      rw [hBz z hzB hz0] at hlt
      exact absurd hlt (not_lt.2 hw.2))
  set T := ∑ s ∈ S₁, |(s : ℝ)|
  have hT : 0 ≤ T := Finset.sum_nonneg fun s _ => abs_nonneg _
  set O := ⋃ s ∈ S₁, φ (s : ℝ) ⁻¹' Bᶜ
  have hO : IsOpen O := isOpen_biUnion fun s _ => hB.isClosed.isOpen_compl.preimage (hφt s)
  obtain ⟨a', ha', hle⟩ := (hΓ.diff hO).exists_forall_le' hg.continuousOn (a := g p)
    fun w hw => not_le.1 fun hle => hw.2 (hS₁ ⟨hw.1, hle⟩)
  obtain ⟨b, hb, hb'⟩ := exists_between (lt_min ha' (abs_lt.1 (h.abs_lt p)).2)
  obtain ⟨hba, hb1⟩ := lt_min_iff.1 hb'
  -- an orbit in the interior for a time longer than the bound leaves it only high
  have claimB : ∀ z S, (∀ u ∈ Icc S (S + T), φ u z ∈ interior B) →
      ∀ t, S ≤ t → φ t z ∈ B ∨ b < g (φ t z) := by
    intro z S hwin t ht
    by_contra hh
    push Not at hh
    set A := {u ∈ Icc S t | φ u z ∉ interior B}
    have hA : IsCompact A := isCompact_Icc.inter_right
      (isOpen_interior.isClosed_compl.preimage (hφc.comp (continuous_id.prodMk continuous_const)))
    obtain ⟨s, hsA, hmin⟩ := hA.exists_isLeast
      ⟨t, ⟨ht, le_rfl⟩, fun hi => hh.1 (interior_subset hi)⟩
    have hsT : S + T < s := not_le.1 fun hle => hsA.2 (hwin s ⟨hsA.1.1, hle⟩)
    have hin : ∀ u ∈ Ico S s, φ u z ∈ B := fun u hu => interior_subset <| by_contra fun hn =>
      not_lt.2 (hmin ⟨⟨hu.1, hu.2.le.trans hsA.1.2⟩, hn⟩) hu.2
    have hsB : φ s z ∈ B := by
      have hcl : closure (Ico S s) ⊆ {u | φ u z ∈ B} := closure_minimal hin
        (hB.isClosed.preimage (hφc.comp (continuous_id.prodMk continuous_const)))
      rw [closure_Ico (by linarith : S ≠ s)] at hcl
      exact hcl (right_mem_Icc.2 (by linarith))
    have hsb : g (φ s z) ≤ b := (hF.monotone_comp h z hsA.1.2).trans hh.2
    have hsO : φ s z ∈ O := by
      by_contra hn
      linarith [hle _ ⟨⟨hsB, hsA.2⟩, hn⟩]
    obtain ⟨r, hr, hrB⟩ := mem_iUnion₂.1 hsO
    have hrT : -T ≤ (r : ℝ) := neg_le.1 ((neg_le_abs _).trans
      (Finset.single_le_sum
        (f := fun s : {s : ℝ // s ≤ 0} => |(s : ℝ)|) (fun s _ => abs_nonneg _) hr))
    refine hrB (?_ : φ (r : ℝ) (φ s z) ∈ B)
    rw [← hF.isFlowOf.map_add]
    rcases r.2.eq_or_lt with h0 | h0
    · rw [h0, zero_add]; exact hsB
    · exact hin _ ⟨by linarith, by linarith⟩
  -- the feet of the branches
  set W := Γ ∩ ⋂ t ∈ Ici (0 : ℝ), φ t ⁻¹' B
  have hW : IsCompact W := hΓ.inter_right (isClosed_biInter fun t _ => hB.isClosed.preimage (hφt t))
  have hWlim : ∀ w ∈ W, Tendsto (fun t => φ t w) atTop (𝓝 p) := fun w hw => by
    obtain ⟨z, hzB, hz0, hlim⟩ := hF.exists_tendsto_atTop_of_mem h hB (y := w)
      fun t ht => mem_iInter₂.1 hw.2 t ht
    rwa [hBz z hzB hz0] at hlim
  have hWC : W ⊆ C := fun w hw => by
    rcases hlow Θ φ hF p w hp (fun e => hΓne w hw.1 (e ▸ hp0)) (hWlim w hw) with hbot | ⟨r, hr, -⟩
    · obtain ⟨t, ht⟩ := (hbot.eventually (eventually_lt_nhds ha)).exists
      exact hF.mem_crossed h (s := t) (t := 0) ht.le
        (by rw [hF.isFlowOf.map_zero]; exact (hBa w hw.1.1).le)
    · rcases hz r (pullField_eq_zero_of_isLinearZero hr) with h' | h' <;>
        exact absurd (IsLinearZero.unique hr h') (by omega)
  set F := levelHit φ g a '' W
  have hFc : IsCompact F := hW.image_of_continuousOn (hhit.mono hWC)
  have hFw : ∀ z ∈ F, (pullField ι v z ≠ 0 ∧ z ∉ G) ∧
      ∃ S, 0 ≤ S ∧ ∀ u, S ≤ u → φ u z ∈ interior B := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨⟨fun h0 => (haz _ h0).ne' (sub_eq_zero.1 (IsFlowCut.apply_crossTime (hWC hw))),
      fun hwG => (hBsub hw.1.1).2 ?_⟩, ?_⟩
    · simpa [levelHit, hF.isFlowOf.map_zero, ← hF.isFlowOf.map_add] using
        hinv (IsFlowCut.crossTime φ (fun z => g z - a) w) _ hwG
    set τ := IsFlowCut.crossTime φ (fun z => g z - a) w
    obtain ⟨S₀, hS₀⟩ := eventually_atTop.1
      ((hWlim w hw).eventually (isOpen_interior.mem_nhds hpB))
    refine ⟨max 0 (S₀ + τ), le_max_left _ _, fun u hu => ?_⟩
    rw [levelHit, ← hF.isFlowOf.map_add]
    exact hS₀ _ (by linarith [le_max_right 0 (S₀ + τ)])
  have hnb : ∀ z : F, ∃ (S : ℝ) (C' : Set P), 0 ≤ S ∧ IsCompact C' ∧ (z : P) ∈ interior C' ∧
      ∀ x ∈ C', (pullField ι v x ≠ 0 ∧ x ∉ G) ∧
        ∀ u ∈ Icc S (S + T), φ u x ∈ interior B := fun z => by
    obtain ⟨hz0, S, hS, hwin⟩ := hFw z z.2
    have hev : ∀ᶠ x in 𝓝 (z : P), ∀ u ∈ Icc S (S + T), φ u x ∈ interior B :=
      isCompact_Icc.eventually_forall_of_forall_eventually fun u hu =>
        (hφc.comp continuous_swap).continuousAt.eventually
          (isOpen_interior.mem_nhds (hwin u hu.1))
    obtain ⟨U, hU, hUo, hzU⟩ := eventually_nhds_iff.1
      (hev.and ((h.finite_zero.isClosed.isOpen_compl.inter hG.isOpen_compl).eventually_mem
        (show (z : P) ∈ Zᶜ ∩ Gᶜ from hz0)))
    obtain ⟨C', hC', hzC', hC'U⟩ := exists_compact_subset hUo hzU
    exact ⟨S, C', hS, hC', hzC', fun x hx => ⟨(hU x (hC'U hx)).2, (hU x (hC'U hx)).1⟩⟩
  choose S₂ C₂ hS₂ hC₂ hzC₂ hC₂w using hnb
  obtain ⟨J, hJ⟩ := hFc.elim_finite_subcover (fun z => interior (C₂ z))
    (fun z => isOpen_interior) fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, hzC₂ ⟨z, hz⟩⟩
  set Ω := ⋃ z ∈ J, interior (C₂ z)
  have hΩ : IsOpen Ω := isOpen_biUnion fun z _ => isOpen_interior
  obtain ⟨K₁, hK₁, hFK₁, hK₁Ω⟩ := exists_compact_between hFc hΩ hJ
  obtain ⟨θ, hθ0, hθ1, hθI⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := (⊤ : ℕ∞)) (𝓡 n)
    hΩ.isClosed_compl hK₁.isClosed (disjoint_compl_left_iff_subset.2 hK₁Ω)
  set Kt := B ∪ ⋃ z ∈ J, (fun q : ℝ × P => φ q.1 q.2) '' (Icc 0 (S₂ z + T) ×ˢ C₂ z)
  refine ⟨b, θ, Kt, hb, hb1, ?_, θ.contMDiff, hθI,
    hB.union (J.finite_toSet.isCompact_biUnion fun z _ =>
      (isCompact_Icc.prod (hC₂ z)).image hφc), ?_, ?_, ?_, ?_⟩
  · refine disjoint_left.2 ?_
    rintro x (hx | hx) hxG
    · exact (hBsub hx).2 hxG
    · obtain ⟨z, -, ⟨t, x'⟩, hq, rfl⟩ := mem_iUnion₂.1 hx
      exact (hC₂w z x' hq.2).1.2 (by simpa [hF.isFlowOf.neg_apply] using hinv (-t) _ hxG)
  · rintro x (hx | hx) hx0
    · exact hBz x hx hx0
    · obtain ⟨z, -, ⟨t, x'⟩, hq, rfl⟩ := mem_iUnion₂.1 hx
      refine absurd ?_ (hC₂w z x' hq.2).1.1
      have h1 : φ (-t) (φ t x') = φ t x' := hF.flow_eq_self h hx0 (-t)
      rw [hF.isFlowOf.neg_apply] at h1
      rwa [h1]
  · intro y hy hay hyb hθy
    obtain ⟨z, hzJ, hzΩ⟩ := mem_iUnion₂.1 (show levelHit φ g a y ∈ Ω from
      not_not.1 fun hn => hθy (hθ0 hn))
    set τ := IsFlowCut.crossTime φ (fun z => g z - a) y
    have hτa : g (φ (-τ) y) = a := sub_eq_zero.1 (IsFlowCut.apply_crossTime hy)
    have hτ : 0 ≤ τ := by
      by_contra hlt
      push Not at hlt
      have hm := hF.monotone_comp h y (show (0 : ℝ) ≤ -τ by linarith)
      simp only [hF.isFlowOf.map_zero] at hm
      have hga : g (φ (-(0 : ℝ)) y) - a = 0 := by
        rw [neg_zero, hF.isFlowOf.map_zero]
        exact sub_eq_zero.2 (le_antisymm (hτa ▸ hm) hay)
      exact hlt.ne (hcut.crossTime_eq hF.isFlowOf hga)
    have hy' : φ τ (levelHit φ g a y) = y := by
      rw [levelHit, ← hF.isFlowOf.map_add, add_neg_cancel, hF.isFlowOf.map_zero]
    rcases le_total τ (S₂ z + T) with hle' | hle'
    · exact Or.inr (mem_iUnion₂.2
        ⟨z, hzJ, (τ, levelHit φ g a y), ⟨⟨hτ, hle'⟩, interior_subset hzΩ⟩, hy'⟩)
    · rcases claimB _ (S₂ z) (hC₂w z _ (interior_subset hzΩ)).2 τ (by linarith [hS₂ z]) with
        h1 | h1 <;> rw [hy'] at h1
      · exact Or.inl h1
      · exact absurd hyb (not_le.2 h1)
  · intro y hlim hyb
    obtain ⟨S, hS⟩ := eventually_atBot.1 (hlim.eventually (isOpen_interior.mem_nhds hpB))
    rcases claimB y (min S 0 - T) (fun u hu => hS u (by linarith [hu.2, min_le_left S 0])) 0
      (by linarith [min_le_right S 0]) with h1 | h1 <;> rw [hF.isFlowOf.map_zero] at h1
    · exact Or.inl h1
    · exact absurd hyb (not_le.2 h1)
  · -- forwards the frontier leaves the neighbourhood or starts near the feet
    set D := C ∩ levelHit φ g a ⁻¹' interior K₁
    have hD : IsOpen D := hhit.isOpen_inter_preimage hCo isOpen_interior
    obtain ⟨S₃, hS₃⟩ := (hΓ.diff hD).elim_finite_subcover
      (fun s : {s : ℝ // 0 ≤ s} => φ s ⁻¹' Bᶜ)
      (fun s => hB.isClosed.isOpen_compl.preimage (hφt s))
      (fun w hw => mem_iUnion.2 <| by
        by_contra hh
        push Not at hh
        have hwW : w ∈ W := ⟨hw.1, mem_iInter₂.2 fun t ht => not_not.1 (hh ⟨t, ht⟩)⟩
        exact hw.2 ⟨hWC hwW, hFK₁ (mem_image_of_mem _ hwW)⟩)
    set T' := ∑ s ∈ S₃, |(s : ℝ)|
    filter_upwards [(isCompact_Icc (a := -T') (b := (0 : ℝ))).eventually_forall_of_forall_eventually
      (P := fun x u => φ u x ∈ interior B) fun u _ =>
        (hφc.comp continuous_swap).continuousAt.eventually (isOpen_interior.mem_nhds
          (show φ u p ∈ interior B by rwa [hF.flow_eq_self h hp0]))] with y hy
    have hy0 : y ∈ B := by
      have h0 : (0 : ℝ) ∈ Icc (-T') 0 :=
        ⟨neg_nonpos.2 (Finset.sum_nonneg fun s _ => abs_nonneg _), le_rfl⟩
      have := interior_subset (hy 0 h0)
      rwa [hF.isFlowOf.map_zero] at this
    by_cases hall : ∀ t ≤ 0, φ t y ∈ B
    · obtain ⟨z, hzB, hz0, hlim⟩ := hF.exists_tendsto_atBot_of_mem h hB hall
      rw [hBz z hzB hz0] at hlim
      refine Or.inr ⟨fun ⟨t, ht⟩ => ?_, hlim⟩
      have hta : g (φ t y) = a := sub_eq_zero.1 ht
      rcases le_total t 0 with ht' | ht'
      · exact (hBa _ (hall t ht')).ne' hta
      · have hm := hF.monotone_comp h y ht'
        simp only [hF.isFlowOf.map_zero] at hm
        linarith [hBa y hy0]
    push Not at hall
    obtain ⟨t₀, ht₀, ht₀B⟩ := hall
    set A := {u ∈ Icc t₀ 0 | φ u y ∉ interior B}
    have hA : IsCompact A := isCompact_Icc.inter_right
      (isOpen_interior.isClosed_compl.preimage (hφc.comp (continuous_id.prodMk continuous_const)))
    obtain ⟨s, hsA, hmax⟩ := hA.exists_isGreatest
      ⟨t₀, ⟨le_rfl, ht₀⟩, fun hi => ht₀B (interior_subset hi)⟩
    have hsT : s < -T' := not_le.1 fun hle => hsA.2 (hy s ⟨hle, hsA.1.2⟩)
    have hin : ∀ u ∈ Ioc s 0, φ u y ∈ B := fun u hu => interior_subset <| by_contra fun hn =>
      not_lt.2 (hmax ⟨⟨hsA.1.1.trans hu.1.le, hu.2⟩, hn⟩) hu.1
    have hs0 : s < 0 :=
      hsT.trans_le (neg_nonpos.2 (Finset.sum_nonneg fun s _ => abs_nonneg _))
    have hsB : φ s y ∈ B := by
      have hcl : closure (Ioc s 0) ⊆ {u | φ u y ∈ B} := closure_minimal hin
        (hB.isClosed.preimage (hφc.comp (continuous_id.prodMk continuous_const)))
      rw [closure_Ioc hs0.ne] at hcl
      exact hcl (left_mem_Icc.2 hs0.le)
    have hsD : φ s y ∈ D := by
      by_contra hn
      obtain ⟨r, hr, hrB⟩ := mem_iUnion₂.1 (hS₃ ⟨⟨hsB, hsA.2⟩, hn⟩)
      have hrT : (r : ℝ) ≤ T' := (le_abs_self _).trans
        (Finset.single_le_sum (f := fun s : {s : ℝ // 0 ≤ s} => |(s : ℝ)|)
          (fun s _ => abs_nonneg _) hr)
      refine hrB (?_ : φ (r : ℝ) (φ s y) ∈ B)
      rw [← hF.isFlowOf.map_add]
      rcases r.2.eq_or_lt with h0 | h0
      · rw [← h0, zero_add]; exact hsB
      · exact hin _ ⟨by linarith, by linarith⟩
    obtain ⟨hyC, hτ⟩ := hcut.crossTime_flow hF.isFlowOf hsD.1 (-s)
    rw [hF.isFlowOf.neg_apply] at hyC hτ
    refine Or.inl ⟨hyC, hθ1 (interior_subset ?_)⟩
    have := hsD.2
    rw [mem_preimage, levelHit] at this
    rw [levelHit, hτ]
    rwa [← hF.isFlowOf.map_add, show -IsFlowCut.crossTime φ (fun z => g z - a) (φ s y) + s =
      -(IsFlowCut.crossTime φ (fun z => g z - a) (φ s y) + -s) by ring] at this

end IsPairFlow

end Sutured.EndFlow
