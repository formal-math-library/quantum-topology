/-
Bicollars made to agree with given ones on a part of a surface.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.PushRegion
import Canon.Other.Proofs.Lemmas.Manifold.Surface.NullhomotopicCurve

/-!
# Blending bicollars

A surface `T` in a 3-manifold has a bicollar `c`, and a part of it a second bicollar `e`.  Then `T`
has a bicollar that is `e`, up to turning it over, at the heights below a given function `η` with
compact support on that part.

Route: the points near the part are pushed away from `T` along `e` by `η`, which opens a gap of
that height; the gap is filled by `e` and the rest by the pushed `c`, read from the height `η` on.

## Main results

* `SkeinStructure.Guts.exists_collar_blend`: the blended bicollar.
-/

open Set Filter Topology Function
open Canon (HasPlaneCharts HasSpaceChartsOn)

noncomputable section

namespace SkeinStructure.Guts

/-- The push of the nonzero heights away from zero by `η`, fading out at the height two. -/
private def gapShift (η b : ℝ) : ℝ :=
  (if 0 ≤ b then 1 else -1) * η * max 0 (1 - |b| / 2) + b

private theorem gapShift_of_pos {η b : ℝ} (hb : 0 < b) :
    gapShift η b = η * max 0 (1 - b / 2) + b := by
  rw [gapShift, if_pos hb.le, abs_of_pos hb, one_mul]

private theorem gapShift_of_neg {η b : ℝ} (hb : b < 0) :
    gapShift η b = -(η * max 0 (1 - -b / 2) + -b) := by
  rw [gapShift, if_neg hb.not_ge, abs_of_neg hb]
  ring

private theorem lt_push {η b : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (hb : 0 < b) :
    η < η * max 0 (1 - b / 2) + b := by
  nlinarith [mul_le_mul_of_nonneg_left (le_max_right 0 (1 - b / 2)) h0,
    mul_nonneg (sub_nonneg.2 h1) hb.le]

private theorem push_strictMono {η b b' : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (h : b < b') :
    η * max 0 (1 - b / 2) + b < η * max 0 (1 - b' / 2) + b' := by
  have hm : max 0 (1 - b / 2) ≤ max 0 (1 - b' / 2) + (b' - b) / 2 :=
    max_le (by linarith [le_max_left 0 (1 - b' / 2)]) (by linarith [le_max_right 0 (1 - b' / 2)])
  nlinarith [mul_le_mul_of_nonneg_left hm h0,
    mul_le_mul_of_nonneg_right h1 (show 0 ≤ b' - b by linarith)]

private theorem lt_abs_gapShift {η b : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (hb : b ≠ 0) :
    η < |gapShift η b| := by
  rcases lt_or_gt_of_ne hb with hb | hb
  · rw [gapShift_of_neg hb, abs_neg]
    exact (lt_push h0 h1 (neg_pos.2 hb)).trans_le (le_abs_self _)
  · rw [gapShift_of_pos hb]
    exact (lt_push h0 h1 hb).trans_le (le_abs_self _)

private theorem gapShift_inj {η b b' : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (hb : b ≠ 0) (hb' : b' ≠ 0)
    (h : gapShift η b = gapShift η b') : b = b' := by
  have hs : StrictMono fun x : ℝ => η * max 0 (1 - x / 2) + x := fun _ _ => push_strictMono h0 h1
  rcases lt_or_gt_of_ne hb with hb | hb <;> rcases lt_or_gt_of_ne hb' with hb' | hb'
  · rw [gapShift_of_neg hb, gapShift_of_neg hb'] at h
    linarith [hs.injective (neg_inj.1 h)]
  · rw [gapShift_of_neg hb, gapShift_of_pos hb'] at h
    linarith [lt_push h0 h1 (neg_pos.2 hb), lt_push h0 h1 hb']
  · rw [gapShift_of_pos hb, gapShift_of_neg hb'] at h
    linarith [lt_push h0 h1 hb, lt_push h0 h1 (neg_pos.2 hb')]
  · rw [gapShift_of_pos hb, gapShift_of_pos hb'] at h
    exact hs.injective h

private theorem gapShift_of_side {η b σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hb : 0 < σ * b) :
    gapShift η b = σ * η * max 0 (1 - |b| / 2) + b := by
  rcases hσ with rfl | rfl
  · rw [gapShift, if_pos (by linarith)]
  · rw [gapShift, if_neg (by linarith)]

variable {N W : Type*} [TopologicalSpace N] [TopologicalSpace W]

private theorem IsPreconnected.pos_or_neg {α : Type*} [TopologicalSpace α] {U : Set α}
    (hU : IsPreconnected U) {g : α → ℝ} (hg : ContinuousOn g U) (h0 : ∀ x ∈ U, g x ≠ 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ x ∈ U, 0 < σ * g x := by
  by_cases h : ∀ x ∈ U, 0 < g x
  · exact ⟨1, .inl rfl, fun x hx => by rw [one_mul]; exact h x hx⟩
  push Not at h
  obtain ⟨a, ha, ha'⟩ := h
  refine ⟨-1, .inr rfl, fun x hx => ?_⟩
  by_contra hx'
  obtain ⟨z, hz, hz'⟩ := hU.intermediate_value ha hx hg ⟨ha', by linarith⟩
  exact h0 z hz hz'

/-- **The side of a bicollar.** Near a point where a second bicollar starts, the first one runs
to one side of it above and to the other below. -/
private theorem exists_side {T : Set N} (hT : HasPlaneCharts T) {c : T × ℝ → N}
    (hc : IsOpenEmbedding c) (hc0 : ∀ y, c (y, 0) = y) (hcT : ∀ y s, c (y, s) ∈ T ↔ s = 0)
    {e : W × ℝ → N} (he : IsOpenEmbedding e) (heT : ∀ w b, e (w, b) ∈ T ↔ b = 0) (w₀ : W) :
    ∃ (V : Set T) (r σ : ℝ), IsOpen V ∧ (⟨e (w₀, 0), (heT _ _).2 rfl⟩ : T) ∈ V ∧ 0 < r ∧
      (σ = 1 ∨ σ = -1) ∧ ∀ y ∈ V, ∀ s : ℝ, |s| < r →
        ∃ w b, c (y, s) = e (w, b) ∧ (0 < s → 0 < σ * b) ∧ (s < 0 → σ * b < 0) := by
  classical
  have := hT.locallyPathConnectedSpace
  have : Nonempty (W × ℝ) := ⟨(w₀, 0)⟩
  set E := he.toOpenPartialHomeomorph e
  set y₀ : T := ⟨e (w₀, 0), (heT _ _).2 rfl⟩
  have h0 : (y₀, (0 : ℝ)) ∈ c ⁻¹' range e := by
    rw [mem_preimage, hc0]
    exact mem_range_self _
  obtain ⟨V₀, I₀, hV₀, hI₀, hy₀, h0I, hsub⟩ :=
    isOpen_prod_iff.1 (he.isOpen_range.preimage hc.continuous) _ _ h0
  obtain ⟨r, hr, hrI⟩ := Metric.isOpen_iff.1 hI₀ _ h0I
  set V := connectedComponentIn V₀ y₀
  have hVpc : IsPreconnected V := isPreconnected_connectedComponentIn
  have hdom : ∀ y ∈ V, ∀ s : ℝ, |s| < r → c (y, s) ∈ range e := fun y hy s hs =>
    hsub ⟨connectedComponentIn_subset _ _ hy, hrI (by simpa [Real.dist_eq] using hs)⟩
  have hEc : ∀ y ∈ V, ∀ s : ℝ, |s| < r → c (y, s) = e (E.symm (c (y, s))) := fun y hy s hs => by
    obtain ⟨q, hq⟩ := hdom y hy s hs
    rw [← hq, he.toOpenPartialHomeomorph_left_inv]
  have hne : ∀ y ∈ V, ∀ s : ℝ, |s| < r → s ≠ 0 → (E.symm (c (y, s))).2 ≠ 0 := fun y hy s hs hs0 hb =>
    hs0 ((hcT y s).1 (by
      rw [hEc y hy s hs, ← Prod.mk.eta (p := E.symm (c (y, s))), heT]
      exact hb))
  have hside : ∀ U : Set ℝ, IsPreconnected U → (∀ s ∈ U, |s| < r ∧ s ≠ 0) →
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ p ∈ V ×ˢ U, 0 < σ * (E.symm (c p)).2 := fun U hU hUr => by
    refine IsPreconnected.pos_or_neg (hVpc.prod hU) ?_ fun p hp =>
      hne p.1 hp.1 p.2 (hUr _ hp.2).1 (hUr _ hp.2).2
    refine continuous_snd.comp_continuousOn
      (E.continuousOn_symm.comp hc.continuous.continuousOn fun p hp => ?_)
    rw [he.toOpenPartialHomeomorph_target]
    exact hdom p.1 hp.1 p.2 (hUr _ hp.2).1
  obtain ⟨σ, hσ, hpos⟩ := hside (Ioo 0 r) isPreconnected_Ioo fun s hs =>
    ⟨by rw [abs_of_pos hs.1]; exact hs.2, hs.1.ne'⟩
  obtain ⟨τ, hτ, hneg⟩ := hside (Ioo (-r) 0) isPreconnected_Ioo fun s hs =>
    ⟨by rw [abs_of_neg hs.2]; linarith [hs.1], hs.2.ne⟩
  have hστ : τ = -σ := by
    by_contra hne'
    obtain rfl : σ = τ := by
      rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;>
        first | rfl | exact absurd (by norm_num) hne'
    -- both ends of the first bicollar would lie on one side
    have hV : IsOpen (c '' (V ×ˢ Ioo (-r) r)) :=
      hc.isOpenMap _ (hV₀.connectedComponentIn.prod isOpen_Ioo)
    have hmem : e (w₀, 0) ∈ c '' (V ×ˢ Ioo (-r) r) :=
      ⟨(y₀, 0), ⟨mem_connectedComponentIn hy₀, by simpa using hr⟩, hc0 y₀⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
      ((hV.preimage (he.continuous.comp (continuous_const.prodMk continuous_id))).mem_nhds
        (show (0 : ℝ) ∈ (fun b => e (w₀, b)) ⁻¹' _ from hmem))
    have hb : -(σ * (δ / 2)) ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_mul,
        show |σ| = 1 by rcases hσ with rfl | rfl <;> simp, one_mul, abs_of_pos (by linarith)]
      linarith
    obtain ⟨⟨y, s⟩, ⟨hy, hs⟩, heq⟩ := hball hb
    have hg : E.symm (c (y, s)) = (w₀, -(σ * (δ / 2))) := by
      rw [heq]
      exact he.toOpenPartialHomeomorph_left_inv e
    have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    rcases lt_trichotomy s 0 with h | rfl | h
    · have := hneg (y, s) ⟨hy, hs.1, h⟩
      rw [hg] at this
      nlinarith
    · have := (heT w₀ (-(σ * (δ / 2)))).1 (by
        rw [show e (w₀, -(σ * (δ / 2))) = c (y, 0) from heq.symm, hc0]
        exact y.2)
      rcases hσ with rfl | rfl <;> linarith
    · have := hpos (y, s) ⟨hy, h, hs.2⟩
      rw [hg] at this
      nlinarith
  refine ⟨V, r, σ, hV₀.connectedComponentIn, mem_connectedComponentIn hy₀, hr, hσ,
    fun y hy s hs => ⟨_, _, hEc y hy s hs, fun h => ?_, fun h => ?_⟩⟩
  · exact hpos (y, s) ⟨hy, h, (abs_lt.1 hs).2⟩
  · have := hneg (y, s) ⟨hy, (abs_lt.1 hs).1, h⟩
    rw [hστ, neg_mul] at this
    exact neg_pos.1 this

/-- **Blending.** A bicollar of a surface is changed to agree with a second bicollar of a part,
up to turning it over, at the heights below a function with compact support on that part. -/
theorem exists_collar_blend [T2Space N] [Nonempty W] {T : Set N} (hT : HasPlaneCharts T)
    (hN : HasSpaceChartsOn (univ : Set N)) {c : T × ℝ → N} (hc : IsOpenEmbedding c)
    (hc0 : ∀ y, c (y, 0) = y) (hcT : ∀ y s, c (y, s) ∈ T ↔ s = 0)
    {e : W × ℝ → N} (he : IsOpenEmbedding e) (heT : ∀ w b, e (w, b) ∈ T ↔ b = 0)
    {η : W → ℝ} (hη : Continuous η) (hη01 : ∀ w, η w ∈ Icc (0 : ℝ) 1) {K : Set W}
    (hK : IsCompact K) (hηK : ∀ w ∉ K, η w = 0) :
    ∃ (R : T × ℝ → N) (ς : W → ℝ), IsOpenEmbedding R ∧ (∀ y, R (y, 0) = y) ∧
      (∀ y s, R (y, s) ∈ T → s = 0) ∧ Continuous ς ∧ (∀ w, ς w = 1 ∨ ς w = -1) ∧
      ∀ w (h : e (w, 0) ∈ T) (s : ℝ), |s| ≤ η w → R (⟨_, h⟩, s) = e (w, ς w * s) := by
  classical
  set E := he.toOpenPartialHomeomorph e
  have hp : ∀ q, E.symm (e q) = q := fun q => he.toOpenPartialHomeomorph_left_inv e
  have hpc : ContinuousOn E.symm (range e) := by
    have h := E.continuousOn_symm
    rwa [he.toOpenPartialHomeomorph_target] at h
  have hpT : ∀ y : T, (y : N) ∈ range e → (y : N) = e ((E.symm y).1, 0) := fun y hy => by
    obtain ⟨⟨w, b⟩, hq⟩ := hy
    obtain rfl := (heT w b).1 (hq.symm ▸ y.2)
    rw [← hq, hp]
  -- the turn of the first bicollar
  let y_ : W → T := fun w => ⟨e (w, 0), (heT w 0).2 rfl⟩
  have hy_ : Continuous y_ :=
    (he.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _
  let ς : W → ℝ := fun w =>
    if ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ w' b, c (y_ w, s) = e (w', b) ∧ 0 < b then 1 else -1
  have hς1 : ∀ w, ς w = 1 ∨ ς w = -1 := fun w => by
    simp only [ς]; split_ifs <;> simp
  have hside : ∀ w₀, ∃ (V : Set T) (r : ℝ), IsOpen V ∧ y_ w₀ ∈ V ∧ 0 < r ∧
      (∀ w, y_ w ∈ V → ς w = ς w₀) ∧ ∀ y ∈ V, ∀ s : ℝ, |s| < r →
        ∃ w b, c (y, s) = e (w, b) ∧ (0 < s → 0 < ς w₀ * b) ∧ (s < 0 → ς w₀ * b < 0) := by
    intro w₀
    obtain ⟨V, r, σ, hV, hw₀, hr, hσ, hs⟩ := exists_side hT hc hc0 hcT he heT w₀
    have hval : ∀ w, y_ w ∈ V → ς w = σ := fun w hw => by
      have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 r := Ioo_mem_nhdsGT hr
      rcases hσ with rfl | rfl
      · refine if_pos (hev.mono fun s h => ?_)
        obtain ⟨w', b, hb, hpos, -⟩ := hs _ hw s (by rw [abs_of_pos h.1]; exact h.2)
        exact ⟨w', b, hb, by simpa using hpos h.1⟩
      · refine if_neg fun h => ?_
        obtain ⟨s, ⟨w', b, hb, hb0⟩, h1⟩ := (h.and hev).exists
        obtain ⟨w'', b', hb', hneg, -⟩ := hs _ hw s (by rw [abs_of_pos h1.1]; exact h1.2)
        rw [hb] at hb'
        obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ he.injective hb'
        linarith [hneg h1.1]
    exact ⟨V, r, hV, hw₀, hr, fun w hw => (hval w hw).trans (hval w₀ hw₀).symm,
      by rwa [hval w₀ hw₀]⟩
  have hςc : Continuous ς := continuous_iff_continuousAt.2 fun w₀ => by
    obtain ⟨V, r, hV, hw₀, -, hval, -⟩ := hside w₀
    exact continuousAt_const.congr
      (eventually_of_mem ((hV.preimage hy_).mem_nhds hw₀) fun w hw => (hval w hw).symm)
  -- the height of the gap, the filling and the push
  let ηT : T → ℝ := fun y => if (y : N) ∈ range e then η (E.symm y).1 else 0
  have hηT : ∀ w, ηT (y_ w) = η w := fun w => by simp [ηT, y_, hp]
  have hKc : IsClosed (e '' (K ×ˢ Icc (-2 : ℝ) 2)) :=
    ((hK.prod isCompact_Icc).image he.continuous).isClosed
  have hηT0 : ∀ y : T, (y : N) ∉ e '' (K ×ˢ Icc (-2 : ℝ) 2) → ηT y = 0 := fun y hy => by
    simp only [ηT]
    split_ifs with h
    · exact hηK _ fun hw => hy ⟨((E.symm (y : N)).1, 0), ⟨hw, by simp⟩, (hpT y h).symm⟩
    · rfl
  have hηTc : Continuous ηT := continuous_iff_continuousAt.2 fun y₀ => by
    by_cases h : (y₀ : N) ∈ range e
    · refine ((hη.comp continuous_fst).continuousAt.comp ((hpc.continuousAt
        (he.isOpen_range.mem_nhds h)).comp continuous_subtype_val.continuousAt)).congr ?_
      filter_upwards [(he.isOpen_range.preimage continuous_subtype_val).mem_nhds h] with y hy
      exact (if_pos hy).symm
    · exact continuousAt_const.congr (eventually_of_mem
        ((hKc.isOpen_compl.preimage continuous_subtype_val).mem_nhds
          fun h' => h (image_subset_range _ _ h')) fun y hy => (hηT0 y hy).symm)
  have hηT01 : ∀ y, ηT y ∈ Icc (0 : ℝ) 1 := fun y => by
    simp only [ηT]; split_ifs
    exacts [hη01 _, by simp]
  let P : T × ℝ → N := fun q =>
    if (q.1 : N) ∈ range e then e ((E.symm q.1).1, ς (E.symm q.1).1 * q.2) else q.1
  let Φ : N → N := fun x =>
    if x ∈ range e then e ((E.symm x).1, gapShift (η (E.symm x).1) (E.symm x).2) else x
  have hΦe : ∀ w b, Φ (e (w, b)) = e (w, gapShift (η w) b) := fun w b => by simp [Φ, hp]
  have hΦid : ∀ x ∉ e '' (K ×ˢ Icc (-2 : ℝ) 2), Φ x = x := fun x hx => by
    simp only [Φ]
    split_ifs with h
    · obtain ⟨⟨w, b⟩, rfl⟩ := h
      rw [hp]
      have h0 : η w * max 0 (1 - |b| / 2) = 0 := by
        by_cases hw : w ∈ K
        · have hb : 2 < |b| := lt_of_not_ge fun hb => hx ⟨_, ⟨hw, abs_le.1 hb⟩, rfl⟩
          rw [max_eq_left (by linarith), mul_zero]
        · rw [hηK w hw, zero_mul]
      simp only [gapShift, mul_assoc, h0, mul_zero, zero_add]
    · rfl
  have hΦc : ∀ x ∉ T, ContinuousAt Φ x := fun x hx => by
    by_cases h : x ∈ range e
    · obtain ⟨⟨w, b⟩, rfl⟩ := h
      have hb : b ≠ 0 := fun h => hx ((heT w b).2 h)
      have hev : ∀ᶠ q : W × ℝ in 𝓝 (w, b), 0 < b * q.2 :=
        (continuous_const.mul continuous_snd).continuousAt.eventually_const_lt
          (mul_self_pos.2 hb)
      have hcont : ContinuousAt (fun q : W × ℝ => e (q.1, gapShift (η q.1) q.2)) (w, b) := by
        refine (he.continuous.comp (continuous_fst.prodMk (((continuous_const.mul
          (hη.comp continuous_fst)).mul (continuous_const.max (continuous_const.sub
            ((continuous_abs.comp continuous_snd).div_const 2)))).add continuous_snd))
          ).continuousAt.congr (f := fun q : W × ℝ => e (q.1,
            (if 0 ≤ b then (1 : ℝ) else -1) * η q.1 * max 0 (1 - |q.2| / 2) + q.2)) ?_
        filter_upwards [hev] with q hq
        rcases lt_or_gt_of_ne hb with hb | hb
        · rw [gapShift, if_neg hb.not_ge, if_neg (show ¬ 0 ≤ q.2 by
            intro h; nlinarith)]
        · rw [gapShift, if_pos hb.le, if_pos (show 0 ≤ q.2 by nlinarith)]
      exact he.continuousAt_iff.1 (hcont.congr (.of_forall fun q => (hΦe q.1 q.2).symm))
    · exact continuousAt_id.congr (eventually_of_mem
        (hKc.isOpen_compl.mem_nhds fun h' => h (image_subset_range _ _ h'))
        fun z hz => (hΦid z hz).symm)
  let R : T × ℝ → N := fun q => if |q.2| ≤ ηT q.1 then P q else
    Φ (c (q.1, if 0 ≤ q.2 then q.2 - ηT q.1 else q.2 + ηT q.1))
  -- above and below the gap
  have hout : ∀ κ : ℝ, (κ = 1 ∨ κ = -1) →
      ContinuousOn R {q : T × ℝ | ηT q.1 ≤ κ * q.2} := by
    intro κ hκ
    have hκ2 : κ * κ = 1 := by rcases hκ with rfl | rfl <;> norm_num
    have habs : ∀ q : T × ℝ, ηT q.1 ≤ κ * q.2 → |q.2| = κ * q.2 := fun q hq => by
      have := (hηT01 q.1).1
      rcases hκ with rfl | rfl
      · rw [one_mul, abs_of_nonneg (by linarith)]
      · rw [neg_one_mul, abs_of_nonpos (by linarith)]
    have hRout : ∀ q : T × ℝ, ηT q.1 < κ * q.2 →
        R q = Φ (c (q.1, q.2 - κ * ηT q.1)) := fun q hq => by
      have := (hηT01 q.1).1
      simp only [R]
      rw [if_neg (by rw [habs q hq.le]; linarith)]
      rcases hκ with rfl | rfl
      · rw [if_pos (by linarith), one_mul]
      · rw [if_neg (show ¬ (0 : ℝ) ≤ q.2 by linarith), neg_one_mul, sub_neg_eq_add]
    have hσc : Continuous fun q : T × ℝ => c (q.1, q.2 - κ * ηT q.1) := hc.continuous.comp
      (continuous_fst.prodMk (continuous_snd.sub (continuous_const.mul (hηTc.comp continuous_fst))))
    rintro ⟨y₀, s₀⟩ hq₀
    rcases lt_or_eq_of_le (α := ℝ) hq₀ with hlt | heq
    · have hx : c (y₀, s₀ - κ * ηT y₀) ∉ T := fun h => by
        have := (hcT _ _).1 h
        rcases hκ with rfl | rfl <;> dsimp only at hlt <;> linarith
      refine (ContinuousAt.congr ((hΦc _ hx).comp (f := fun q : T × ℝ => c (q.1, q.2 - κ * ηT q.1))
        (x := (y₀, s₀)) hσc.continuousAt) ?_).continuousWithinAt
      filter_upwards [(isOpen_lt (hηTc.comp continuous_fst)
        (continuous_const.mul continuous_snd)).mem_nhds hlt] with q hq
      exact (hRout q hq).symm
    have hs₀ : s₀ - κ * ηT y₀ = 0 := by rw [heq, ← mul_assoc, hκ2, one_mul, sub_self]
    have hzero : ∀ q : T × ℝ, ηT q.1 = κ * q.2 →
        R q = P q ∧ q.2 - κ * ηT q.1 = 0 := fun q hq => by
      refine ⟨if_pos (by rw [habs q hq.le, hq]), ?_⟩
      rw [hq, ← mul_assoc, hκ2, one_mul, sub_self]
    by_cases hy₀ : (y₀ : N) ∈ range e
    · -- on the part the push continues the filling
      set w₀ := (E.symm y₀).1
      have hyw : y_ w₀ = y₀ := Subtype.ext (hpT y₀ hy₀).symm
      obtain ⟨V, r, hV, hw₀, hr, hval, hs⟩ := hside w₀
      set G : T × ℝ → W × ℝ := fun q => E.symm (c (q.1, q.2 - κ * ηT q.1))
      set O : Set (T × ℝ) := {q | q.1 ∈ V ∧ (q.1 : N) ∈ range e ∧ |q.2 - κ * ηT q.1| < r}
      have hO : O ∈ 𝓝 (y₀, s₀) := by
        have hop : IsOpen O := (hV.preimage continuous_fst).inter
          ((he.isOpen_range.preimage (continuous_subtype_val.comp continuous_fst)).inter
            (isOpen_lt (continuous_abs.comp (continuous_snd.sub (continuous_const.mul
              (hηTc.comp continuous_fst)))) continuous_const))
        exact hop.mem_nhds
          ⟨hyw ▸ hw₀, hy₀, show |s₀ - κ * ηT y₀| < r by rw [hs₀, abs_zero]; exact hr⟩
      have hGc : ContinuousAt G (y₀, s₀) := by
        refine (hpc.continuousAt (he.isOpen_range.mem_nhds ?_)).comp hσc.continuousAt
        show c (y₀, s₀ - κ * ηT y₀) ∈ range e
        rw [hs₀, hc0]
        exact hy₀
      have hF : ContinuousAt (fun q => e ((G q).1,
          ς w₀ * κ * η (G q).1 * max 0 (1 - |(G q).2| / 2) + (G q).2)) (y₀, s₀) := by
        refine he.continuous.continuousAt.comp ((hGc.fst).prodMk ?_)
        exact (((continuousAt_const.mul (hη.continuousAt.comp hGc.fst))).mul
          ((continuous_const.max (continuous_const.sub
            (continuous_abs.div_const 2))).continuousAt.comp hGc.snd)).add hGc.snd
      refine hF.continuousWithinAt.congr_of_eventuallyEq_of_mem ?_ hq₀
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hO] with q hq hqO
      obtain ⟨hqV, hqe, hqr⟩ := hqO
      rcases lt_or_eq_of_le (α := ℝ) hq with hlt | heq'
      · obtain ⟨w, b, hb, hpos, hneg⟩ := hs q.1 hqV _ hqr
        rw [hRout q hlt, hb, hΦe]
        simp only [G, hb, hp]
        rw [gapShift_of_side (σ := ς w₀ * κ)]
        · rcases hς1 w₀ with h | h <;> rcases hκ with rfl | rfl <;> rw [h] <;> simp
        · rcases hκ with rfl | rfl
          · rw [mul_one]; exact hpos (by linarith)
          · linarith [hneg (by linarith)]
      · obtain ⟨h1, h2⟩ := hzero q heq'
        simp only [G, h2, hc0]
        rw [h1]
        simp only [P, if_pos hqe]
        have hg : E.symm (q.1 : N) = ((E.symm (q.1 : N)).1, 0) := by
          conv_lhs => rw [hpT q.1 hqe, hp]
        have hςq : ς (E.symm (q.1 : N)).1 = ς w₀ := hval _ (by
          rwa [show y_ (E.symm (q.1 : N)).1 = q.1 from Subtype.ext (hpT q.1 hqe).symm])
        have hηq : η (E.symm (q.1 : N)).1 = ηT q.1 := (if_pos hqe).symm
        rw [hg]
        dsimp only
        rw [hςq, hηq, heq']
        congr 2
        rw [abs_zero]
        norm_num
        linear_combination (ς w₀ * q.2) * hκ2.symm
    · -- away from the part nothing is pushed
      have hev : ∀ᶠ q in 𝓝[{q : T × ℝ | ηT q.1 ≤ κ * q.2}] (y₀, s₀),
          c (q.1, q.2 - κ * ηT q.1) ∉ e '' (K ×ˢ Icc (-2 : ℝ) 2) ∧
          (q.1 : N) ∉ e '' (K ×ˢ Icc (-2 : ℝ) 2) := by
        refine mem_nhdsWithin_of_mem_nhds (((hKc.isOpen_compl.preimage hσc).inter
          (hKc.isOpen_compl.preimage (continuous_subtype_val.comp continuous_fst))).mem_nhds
          ⟨?_, fun h => hy₀ (image_subset_range _ _ h)⟩)
        show c (y₀, s₀ - κ * ηT y₀) ∉ _
        rw [hs₀, hc0]
        exact fun h => hy₀ (image_subset_range _ _ h)
      refine hσc.continuousWithinAt.congr_of_eventuallyEq_of_mem ?_ hq₀
      filter_upwards [self_mem_nhdsWithin, hev] with q hq ⟨hq1, hq2⟩
      rcases lt_or_eq_of_le (α := ℝ) hq with hlt | heq'
      · rw [hRout q hlt, hΦid _ hq1]
      · obtain ⟨h1, h2⟩ := hzero q heq'
        have h0 : q.2 = 0 := by
          rw [hηT0 _ hq2] at heq'
          rcases hκ with rfl | rfl <;> linarith
        rw [h1, h2, hc0]
        simp only [P, h0, mul_zero]
        split_ifs with h
        · exact (hpT q.1 h).symm
        · rfl
  -- in the gap
  have hmid : ContinuousOn R {q : T × ℝ | |q.2| ≤ ηT q.1} := by
    rintro ⟨y₀, s₀⟩ hq₀
    by_cases hy₀ : (y₀ : N) ∈ range e
    · have hw : ContinuousAt (fun q : T × ℝ => (E.symm (q.1 : N)).1) (y₀, s₀) :=
        ((hpc.continuousAt (he.isOpen_range.mem_nhds hy₀)).comp (f := fun q : T × ℝ => (q.1 : N))
          (x := (y₀, s₀)) (continuous_subtype_val.comp continuous_fst).continuousAt).fst
      have hF : ContinuousAt (fun q : T × ℝ =>
          e ((E.symm q.1).1, ς (E.symm q.1).1 * q.2)) (y₀, s₀) :=
        he.continuous.continuousAt.comp
          (hw.prodMk ((hςc.continuousAt.comp hw).mul continuous_snd.continuousAt))
      refine hF.continuousWithinAt.congr_of_eventuallyEq_of_mem ?_ hq₀
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((he.isOpen_range.preimage
        (continuous_subtype_val.comp continuous_fst)).mem_nhds hy₀)] with q hq hqe
      exact (if_pos hq).trans (if_pos hqe)
    · refine (continuous_subtype_val.comp continuous_fst).continuousWithinAt
        |>.congr_of_eventuallyEq_of_mem ?_ hq₀
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((hKc.isOpen_compl.preimage
        (continuous_subtype_val.comp continuous_fst)).mem_nhds
          fun h => hy₀ (image_subset_range _ _ h))] with q hq hqe
      have h0 : q.2 = 0 := abs_nonpos_iff.1 (hq.trans_eq (hηT0 _ hqe))
      simp only [R, P, if_pos (show |q.2| ≤ ηT q.1 from hq), h0, mul_zero, comp_apply]
      split_ifs with h
      · exact (hpT q.1 h).symm
      · rfl
  have hRc : Continuous R := by
    rw [← continuousOn_univ]
    refine ContinuousOn.mono (((hout 1 (.inl rfl)).union_of_isClosed hmid
      (isClosed_le (hηTc.comp continuous_fst) (continuous_const.mul continuous_snd))
      (isClosed_le (continuous_abs.comp continuous_snd) (hηTc.comp continuous_fst)))
      |>.union_of_isClosed (hout (-1) (.inr rfl))
        ((isClosed_le (hηTc.comp continuous_fst) (continuous_const.mul continuous_snd)).union
          (isClosed_le (continuous_abs.comp continuous_snd) (hηTc.comp continuous_fst)))
        (isClosed_le (hηTc.comp continuous_fst) (continuous_const.mul continuous_snd))) ?_
    rintro q -
    rcases le_or_gt |q.2| (ηT q.1) with h | h
    · exact .inl (.inr h)
    rcases le_total 0 q.2 with h0 | h0
    · exact .inl (.inl (by rw [abs_of_nonneg h0] at h; simpa using h.le))
    · exact .inr (by rw [abs_of_nonpos h0] at h; simpa using h.le)
  -- values in the gap and outside
  have hin : ∀ q : T × ℝ, |q.2| ≤ ηT q.1 →
      ((q.1 : N) ∈ range e → R q = e ((E.symm q.1).1, ς (E.symm q.1).1 * q.2)) ∧
      ((q.1 : N) ∉ range e → q.2 = 0 ∧ R q = q.1) := fun q hq => by
    refine ⟨fun h => (if_pos hq).trans (if_pos h), fun h => ⟨abs_nonpos_iff.1 (hq.trans_eq ?_),
      (if_pos hq).trans (if_neg h)⟩⟩
    exact if_neg h
  have hlev : ∀ q : T × ℝ, ¬ |q.2| ≤ ηT q.1 →
      (if 0 ≤ q.2 then q.2 - ηT q.1 else q.2 + ηT q.1) ≠ 0 := fun q hq => by
    have := (hηT01 q.1).1
    split_ifs with h
    · rw [abs_of_nonneg h] at hq; linarith
    · rw [abs_of_neg (not_le.1 h)] at hq; linarith
  have hΦT : ∀ x ∉ T, Φ x ∉ T ∧ ∀ w b, Φ x = e (w, b) → η w < |b| := fun x hx => by
    by_cases h : x ∈ range e
    · obtain ⟨⟨w, b⟩, rfl⟩ := h
      have hlt := lt_abs_gapShift (hη01 w).1 (hη01 w).2 fun h => hx ((heT w b).2 h)
      rw [hΦe]
      refine ⟨fun h => ?_, fun w' b' h => ?_⟩
      · rw [(heT _ _).1 h, abs_zero] at hlt
        linarith [(hη01 w).1]
      · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ he.injective h
        exact hlt
    · have : Φ x = x := if_neg h
      rw [this]
      exact ⟨hx, fun w b h' => absurd ⟨(w, b), h'.symm⟩ h⟩
  have hΦinj : ∀ x ∉ T, ∀ x' ∉ T, Φ x = Φ x' → x = x' := fun x hx x' hx' h => by
    by_cases h1 : x ∈ range e <;> by_cases h2 : x' ∈ range e
    · obtain ⟨⟨w, b⟩, rfl⟩ := h1
      obtain ⟨⟨w', b'⟩, rfl⟩ := h2
      rw [hΦe, hΦe] at h
      obtain ⟨rfl, hb⟩ := Prod.mk.injEq .. ▸ he.injective h
      rw [gapShift_inj (hη01 w).1 (hη01 w).2 (fun h => hx ((heT w b).2 h))
        (fun h => hx' ((heT w b').2 h)) hb]
    · simp only [Φ, if_pos h1, if_neg h2] at h
      exact absurd ⟨_, h⟩ h2
    · simp only [Φ, if_pos h2, if_neg h1] at h
      exact absurd ⟨_, h.symm⟩ h1
    · simpa only [Φ, if_neg h1, if_neg h2] using h
  have hςs : ∀ w (a b : ℝ), ς w * a = ς w * b → a = b := fun w a b h => by
    rcases hς1 w with h' | h' <;> rw [h'] at h <;> linarith
  have hmix : ∀ q q' : T × ℝ, |q.2| ≤ ηT q.1 → ¬ |q'.2| ≤ ηT q'.1 → R q ≠ R q' := by
    intro q q' hq hq' h
    obtain ⟨hT', hfar⟩ := hΦT (c (q'.1, if 0 ≤ q'.2 then q'.2 - ηT q'.1 else q'.2 + ηT q'.1))
      fun h' => hlev q' hq' ((hcT _ _).1 h')
    have hq'R : R q' = Φ _ := if_neg hq'
    rw [← hq'R, ← h] at hT' hfar
    clear hq'R
    by_cases he' : (q.1 : N) ∈ range e
    · have := hfar _ _ ((hin q hq).1 he')
      rw [abs_mul, show |ς (E.symm (q.1 : N)).1| = 1 by
        rcases hς1 (E.symm (q.1 : N)).1 with h1 | h1 <;> rw [h1] <;> norm_num,
        one_mul, ← show ηT q.1 = η (E.symm (q.1 : N)).1 from if_pos he'] at this
      linarith
    · exact hT' (((hin q hq).2 he').2 ▸ q.1.2)
  have hRi : Injective R := by
    intro q q' h
    by_cases hq : |q.2| ≤ ηT q.1 <;> by_cases hq' : |q'.2| ≤ ηT q'.1
    · by_cases h1 : (q.1 : N) ∈ range e <;> by_cases h2 : (q'.1 : N) ∈ range e
      · rw [(hin q hq).1 h1, (hin q' hq').1 h2] at h
        obtain ⟨hw, hb⟩ := Prod.mk.injEq .. ▸ he.injective h
        refine Prod.ext (Subtype.ext ?_) ?_
        · rw [hpT q.1 h1, hpT q'.1 h2, hw]
        · rw [hw] at hb
          exact hςs _ _ _ hb
      · rw [(hin q hq).1 h1, ((hin q' hq').2 h2).2] at h
        exact absurd ⟨_, h⟩ h2
      · rw [(hin q' hq').1 h2, ((hin q hq).2 h1).2] at h
        exact absurd ⟨_, h.symm⟩ h1
      · obtain ⟨hs, hR⟩ := (hin q hq).2 h1
        obtain ⟨hs', hR'⟩ := (hin q' hq').2 h2
        rw [hR, hR'] at h
        exact Prod.ext (Subtype.ext h) (hs.trans hs'.symm)
    · exact absurd h (hmix q q' hq hq')
    · exact absurd h.symm (hmix q' q hq' hq)
    · have hne := hlev q hq
      have hne' := hlev q' hq'
      simp only [R, if_neg hq, if_neg hq'] at h
      obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ hc.injective
        (hΦinj _ (fun h' => hne ((hcT _ _).1 h')) _ (fun h' => hne' ((hcT _ _).1 h')) h)
      refine Prod.ext h1 ?_
      rw [h1] at h2 hq
      have := (hηT01 q'.1).1
      rw [not_le, lt_abs] at hq hq'
      split_ifs at h2 <;> rcases hq with hq | hq <;> rcases hq' with hq' | hq' <;> linarith
  refine ⟨R, ς, .of_continuous_injective_isOpenMap hRc hRi fun U hU => ?_, fun y => ?_,
    fun y s h => by_contra fun hs => ?_, hςc, hς1, fun w h s hs => ?_⟩
  · exact Canon.isOpen_image_of_spaceCharts
      (fun q _ => Canon.hasSpaceChartsOn_prod_real hT q (mem_univ q)) hN hU hRc.continuousOn
      hRi.injOn (mapsTo_univ _ _)
  · have hq : |(y, (0 : ℝ)).2| ≤ ηT y := by simpa using (hηT01 y).1
    by_cases h : (y : N) ∈ range e
    · rw [(hin _ hq).1 h, mul_zero]
      exact (hpT y h).symm
    · exact ((hin _ hq).2 h).2
  · by_cases hq : |(y, s).2| ≤ ηT y
    · by_cases he' : (y : N) ∈ range e
      · rw [(hin _ hq).1 he', heT] at h
        rcases hς1 (E.symm (y : N)).1 with h' | h' <;> rw [h'] at h <;>
          exact hs (by simpa using h)
      · exact hs ((hin _ hq).2 he').1
    · simp only [R, if_neg hq] at h
      exact (hΦT _ fun h' => hlev (y, s) hq ((hcT _ _).1 h')).1 h
  · have hq : |(y_ w, s).2| ≤ ηT (y_ w) := by rw [hηT]; exact hs
    have := (hin _ hq).1 (mem_range_self _)
    simp only [y_, hp] at this
    exact this

end SkeinStructure.Guts

end
