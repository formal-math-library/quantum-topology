/-
A band sum is isotopic to the band sum by caps.
-/
import Canon.Bridge.Proofs.Kirby.SlideSides
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandSum.Curve

/-!
# A band sum in a thin chart is the sum by caps

A band sum whose arcs in the band are arbitrary is carried to the band sum by caps of the same
two loops by an ambient isotopy that fixes every closed set missing the box of the band.

## Main results

* `Kirby.BandSides.exists_ambientIsotopy_sumCurve`
-/

noncomputable section

open Set Filter Function Canon Canon.Skein.Slide
open scoped Topology ContDiff

namespace Kirby

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A curve read in the coordinates of a chart, cut off by a weight. -/
def coordinateCurve (χ : ℝ → ℝ) (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (f : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  χ t • Function.invFun ψ (f t)

/-- Where the weight is supported in the preimage of the chart the coordinates are smooth. -/
theorem contDiff_coordinateCurve {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {ψ : E3 → E3}
    (hψ : IsBandChart ψ) {f : ℝ → E3} (hf : ContDiff ℝ ∞ f)
    (hsupp : ∀ t ∈ tsupport χ, f t ∈ range ψ) : ContDiff ℝ ∞ (coordinateCurve χ ψ f) := by
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  by_cases ht : t ∈ tsupport χ
  · obtain ⟨q, hq⟩ := hsupp t ht
    exact hχ.contDiffAt.smul ((hq ▸ hψ.contDiffAt_invFun q).comp t hf.contDiffAt)
  · refine contDiffAt_const (c := (0 : E3)).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds ht] with s hs
    simp [coordinateCurve, image_eq_zero_of_notMem_tsupport hs]

/-- A window weight: one on `[a, b]`, supported in a given open set around it. -/
theorem exists_windowWeight {a b : ℝ} (hab : a < b) {U : Set ℝ} (hU : IsOpen U)
    (h : Icc a b ⊆ U) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ t ∈ Icc a b, χ t = 1) ∧ tsupport χ ⊆ U := by
  obtain ⟨e, he, hsub⟩ := (isCompact_Icc (a := a) (b := b)).exists_cthickening_subset_open hU h
  let χ : ContDiffBump ((a + b) / 2) := ⟨(b - a) / 2, (b - a) / 2 + e, by linarith, by linarith⟩
  refine ⟨χ, χ.contDiff, fun t ht => χ.one_of_mem_closedBall ?_, ?_⟩
  · rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    show -((b - a) / 2) ≤ _ ∧ _ ≤ (b - a) / 2
    constructor <;> linarith [ht.1, ht.2]
  · rw [χ.tsupport_eq]
    intro t ht
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at ht
    change -((b - a) / 2 + e) ≤ _ ∧ _ ≤ (b - a) / 2 + e at ht
    refine hsub (Metric.mem_cthickening_of_dist_le t (max a (min b t)) e _
      ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩ ?_)
    rw [Real.dist_eq, abs_le]
    rcases le_total b t with h1 | h1
    · simp [h1, max_eq_right hab.le]; constructor <;> linarith [ht.2]
    rcases le_total t a with h2 | h2
    · simp [h1, max_eq_left h2]; constructor <;> linarith [ht.1]
    · simp [h1, max_eq_right h2, he.le]

/-- A path with straight sides below the flat square is a bottom arc. -/
theorem isBottomArc_of_sides {η : ℝ} {α : ℝ → E3} {a t₁ t₂ b : ℝ} (hα : ContDiff ℝ ∞ α)
    (h₁ : a < t₁) (h₂ : t₁ < t₂) (h₃ : t₂ < b) (hp : b < a + 1) {m p r : ℝ} (hm : 0 < m)
    (hl : ∀ t ∈ Icc a t₁, α t = !₂[-1, m * t + p, 0])
    (hr : ∀ t ∈ Icc t₂ b, α t = !₂[1, r - m * t, 0])
    (e₁ : m * t₁ + p = -2) (e₂ : r - m * t₂ = -2) (e₀ : -(2 + η) ≤ m * a + p)
    (e₃ : -(2 + η) ≤ r - m * b)
    (hmid : ∀ t ∈ Icc t₁ t₂, ∃ x y : ℝ, α t = !₂[x, y, 0] ∧ |x| ≤ 2 ∧ |y| ≤ 2) :
    IsBottomArc η α a t₁ t₂ b := by
  have hd : ∀ {lo hi q k : ℝ} (c : ℝ), lo < hi → (∀ t ∈ Icc lo hi, α t = !₂[c, k * t + q, 0]) →
      ∀ t ∈ Icc lo hi, deriv α t 1 = k := fun {lo hi q k} c hlh h t ht => by
    have hu : UniqueDiffWithinAt ℝ (Icc lo hi) t := uniqueDiffOn_Icc hlh t ht
    rw [← (hasDerivAt_coordinate (hα.differentiable (by simp)) 1 t).hasDerivWithinAt.derivWithin hu]
    refine ((((hasDerivAt_id' t).const_mul k).add_const q).hasDerivWithinAt.congr
      (fun s hs => by simp [h s hs]) (by simp [h t ht])).derivWithin hu |>.trans ?_
    ring
  have hr' : ∀ t ∈ Icc t₂ b, α t = !₂[1, -m * t + r, 0] := fun t ht => by
    rw [hr t ht]; ring_nf
  exact
    { smooth := hα, lt_left := h₁, lt_mid := h₂, lt_right := h₃, lt_period := hp
      flat := fun t ht => by
        rcases le_total t t₁ with h | h
        · simp [hl t ⟨ht.1, h⟩]
        rcases le_total t t₂ with h' | h'
        · obtain ⟨x, y, e, -⟩ := hmid t ⟨h, h'⟩; simp [e]
        · simp [hr t ⟨h', ht.2⟩]
      left_x := fun t ht => by simp [hl t ht]
      left_deriv := fun t ht => by rw [hd (-1) h₁ hl t ht]; exact hm
      left_y := by simp [hl t₁ (right_mem_Icc.2 h₁.le), e₁]
      left_bound := by simpa [hl a (left_mem_Icc.2 h₁.le)] using e₀
      right_x := fun t ht => by simp [hr t ht]
      right_deriv := fun t ht => by rw [hd 1 h₃ hr' t ht]; linarith
      right_y := by simp [hr t₂ (left_mem_Icc.2 h₃.le), e₂]
      right_bound := by simpa [hr b (right_mem_Icc.2 h₃.le)] using e₃
      mid := fun t ht => by
        obtain ⟨x, y, e, hx, hy⟩ := hmid t ht
        simp [e, hx, hy] }

/-- The window of a band cap: flat, straight near the ends, and inside the square. -/
theorem bandCap_window {c : ℝ → E3} (hc : IsBandCap c) (u : ℝ) :
    c (3 * u / 16 - 1 / 16) =
        !₂[c (3 * u / 16 - 1 / 16) 0, c (3 * u / 16 - 1 / 16) 1, 0] ∧
      (u < 1 / 3 → c (3 * u / 16 - 1 / 16) = !₂[-1, 3 * u - 2, 0]) ∧
      (2 / 3 ≤ u → c (3 * u / 16 - 1 / 16) = !₂[1, 1 - 3 * u, 0]) ∧
      (u ∈ Icc (0 : ℝ) 1 → |c (3 * u / 16 - 1 / 16) 0| ≤ 2 ∧ |c (3 * u / 16 - 1 / 16) 1| ≤ 2) ∧
      (u ∈ Icc (1 / 6 : ℝ) (5 / 6) → |c (3 * u / 16 - 1 / 16) 1| ≤ 3 / 2) := by
  have hl : u < 1 / 3 → c (3 * u / 16 - 1 / 16) = !₂[-1, 3 * u - 2, 0] := fun h => by
    rw [hc.eq_of_le _ (by linarith)]
    ring_nf
  have hr : 2 / 3 ≤ u → c (3 * u / 16 - 1 / 16) = !₂[1, 1 - 3 * u, 0] := fun h => by
    rw [hc.eq_of_ge _ (by linarith)]
    ring_nf
  refine ⟨by ext i; fin_cases i <;> simp [hc.apply_two], hl, hr, fun hu => ?_, fun hu => ?_⟩
  all_goals
    rcases lt_or_ge u (1 / 3) with h | h
    · rw [hl h]
      simp [abs_le]
      and_intros <;> linarith [hu.1, hu.2]
    rcases lt_or_ge u (2 / 3) with h' | h'
    · obtain ⟨hx, hy, hy', -⟩ := hc.bounds (3 * u / 16 - 1 / 16) ⟨by linarith, by linarith⟩
      first
        | exact ⟨hx, abs_le.2 ⟨by linarith, by linarith⟩⟩
        | exact abs_le.2 ⟨by linarith, by linarith⟩
    · rw [hr h']
      simp [abs_le]
      and_intros <;> linarith [hu.1, hu.2]

variable {S : Set E3} (D : SlideData S)

/-- The first window of a band sum runs along the first cap. -/
theorem sumCurve_first {c : ℝ → E3} (hc : IsBandCap c) (d : ℝ → E3) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    D.sumCurve c d (13 / 30 + u / 10) = D.φ (c (3 * u / 16 - 1 / 16)) := by
  rw [SlideData.sumCurve, SlideData.sumBand, bandSplice,
    periodicContinuation_eq one_pos _ ⟨by linarith [hu.1], by linarith [hu.2]⟩]
  simp only [spliceRaw]
  split_ifs with h1 h2 h3
  · change D.a _ = _
    rw [hc.eq_of_le _ (by linarith), show 15 / 8 * (13 / 30 + u / 10) + 3 / 16 = 3 * u / 16 + 1 by
      ring, D.periodic_a, (D.side_a _ ⟨by linarith [hu.1], by linarith⟩).1]
    ring_nf
  · change D.φ _ = _
    ring_nf
  · change D.b _ = _
    rw [hc.eq_of_ge _ (by linarith), show 15 / 8 * (13 / 30 + u / 10) - 3 / 4 = 3 * u / 16 + 1 / 16
      by ring, (D.side_b _ ⟨by linarith, by linarith [hu.2]⟩).1]
    ring_nf
  · linarith [hu.2]

/-- The second window of a band sum runs along the opposite of the second cap. -/
theorem sumCurve_second (c : ℝ → E3) {d : ℝ → E3} (hd : IsBandCap d) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    D.sumCurve c d (14 / 15 + u / 10) = D.φ (-d (3 * u / 16 - 1 / 16)) := by
  rcases lt_or_ge u (2 / 3) with h | h
  · rw [SlideData.sumCurve, SlideData.sumBand, bandSplice,
      periodicContinuation_eq one_pos _ ⟨by linarith [hu.1], by linarith⟩]
    simp only [spliceRaw]
    split_ifs with h1 h2 h3
    · linarith [hu.1]
    · linarith [hu.1]
    · change D.b _ = _
      rw [hd.neg_of_le (show 3 * u / 16 - 1 / 16 ≤ 3 / 128 by linarith),
        show 15 / 8 * (14 / 15 + u / 10) - 3 / 4 = 3 * u / 16 + 1 by ring, D.periodic_b,
        (D.side_b _ ⟨by linarith [hu.1], by linarith⟩).1]
      ring_nf
    · change D.φ _ = _
      ring_nf
  · rw [show 14 / 15 + u / 10 = u / 10 - 1 / 15 + 1 by ring, D.periodic_sumCurve,
      SlideData.sumCurve, SlideData.sumBand, bandSplice,
      periodicContinuation_eq one_pos _ ⟨by linarith, by linarith [hu.2]⟩]
    simp only [spliceRaw]
    split_ifs with h1 h2 h3
    · change D.a _ = _
      rw [hd.neg_of_ge (show 5 / 128 ≤ 3 * u / 16 - 1 / 16 by linarith),
        (D.side_a _ ⟨by linarith, by linarith [hu.2]⟩).1]
      ring_nf
    all_goals linarith [hu.2]

/-- Between the windows a band sum runs along the first side. -/
theorem sumCurve_eq_side_a (c d : ℝ → E3) {t : ℝ} (ht : t ∈ Icc (1 / 30 : ℝ) (13 / 30)) :
    D.sumCurve c d t = D.a (15 / 8 * t + 3 / 16) := by
  rw [SlideData.sumCurve, SlideData.sumBand, bandSplice,
    periodicContinuation_eq one_pos _ ⟨by linarith [ht.1], by linarith [ht.2]⟩, spliceRaw,
    if_pos (by linarith [ht.2])]

/-- Between the windows a band sum runs along the second side. -/
theorem sumCurve_eq_side_b (c d : ℝ → E3) {t : ℝ} (ht : t ∈ Icc (16 / 30 : ℝ) (14 / 15)) :
    D.sumCurve c d t = D.b (15 / 8 * t - 3 / 4) := by
  rw [SlideData.sumCurve, SlideData.sumBand, bandSplice,
    periodicContinuation_eq one_pos _ ⟨by linarith [ht.1], by linarith [ht.2]⟩, spliceRaw,
    if_neg (by linarith [ht.1]), if_neg (by linarith [ht.1]), if_pos (by linarith [ht.2])]

/-- **Two loops in a window as bottom arcs.** Two loops that run up the side `x = -1`, through
the flat square and down the side `x = 1` are there bottom arcs with the same sides. -/
theorem exists_bottomArcs {ψ : E3 → E3} (hψ : IsBandChart ψ) {η a t₁ t₂ b lo hi : ℝ}
    (hlo : lo < a) (h₁ : a < t₁) (h₂ : t₁ < t₂) (h₃ : t₂ < b) (hhi : b < hi) (hp : b < a + 1)
    {m p r : ℝ} (hm : 0 < m) (e₁ : m * t₁ + p = -2) (e₂ : r - m * t₂ = -2)
    (e₀ : -(2 + η) ≤ m * a + p) (e₃ : -(2 + η) ≤ r - m * b) {f₀ f₁ : ℝ → E3}
    (s₀ : ContDiff ℝ ∞ f₀) (s₁ : ContDiff ℝ ∞ f₁)
    (heq : ∀ t ∈ Ioo lo hi, t ∉ Ioo t₁ t₂ → f₁ t = f₀ t)
    (hl : ∀ t ∈ Icc a t₁, f₀ t = ψ !₂[-1, m * t + p, 0])
    (hr : ∀ t ∈ Icc t₂ b, f₀ t = ψ !₂[1, r - m * t, 0])
    (hm₀ : ∀ t ∈ Icc t₁ t₂, ∃ x y : ℝ, |x| ≤ 2 ∧ |y| ≤ 2 ∧ f₀ t = ψ !₂[x, y, 0])
    (hm₁ : ∀ t ∈ Icc t₁ t₂, ∃ x y : ℝ, |x| ≤ 2 ∧ |y| ≤ 2 ∧ f₁ t = ψ !₂[x, y, 0]) :
    ∃ α β : ℝ → E3, IsBottomArc η α a t₁ t₂ b ∧ IsBottomArc η β a t₁ t₂ b ∧
      (∀ t, t ∉ Ioo t₁ t₂ → β t = α t) ∧
      (∀ t ∈ Icc a b, f₀ t = ψ (α t)) ∧ ∀ t ∈ Icc a b, f₁ t = ψ (β t) := by
  have hrange : ∀ t ∈ Icc a b, f₀ t ∈ range ψ ∧ f₁ t ∈ range ψ := fun t ht => by
    by_cases h : t ∈ Ioo t₁ t₂
    · obtain ⟨x, y, -, -, e⟩ := hm₀ t (Ioo_subset_Icc_self h)
      obtain ⟨x', y', -, -, e'⟩ := hm₁ t (Ioo_subset_Icc_self h)
      exact ⟨⟨_, e.symm⟩, ⟨_, e'.symm⟩⟩
    · rw [heq t ⟨hlo.trans_le ht.1, ht.2.trans_lt hhi⟩ h, and_self]
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at h
      rcases h with h | h
      exacts [⟨_, (hl t ⟨ht.1, h⟩).symm⟩, ⟨_, (hr t ⟨h, ht.2⟩).symm⟩]
  obtain ⟨χ, hχ, hχ1, hχU⟩ := exists_windowWeight (h₁.trans (h₂.trans h₃))
    ((isOpen_Ioo (a := lo) (b := hi)).inter ((hψ.isOpen_range.preimage s₀.continuous).inter
      (hψ.isOpen_range.preimage s₁.continuous)))
    fun t ht => ⟨⟨hlo.trans_le ht.1, ht.2.trans_lt hhi⟩, hrange t ht⟩
  have sα := contDiff_coordinateCurve hχ hψ s₀ fun t ht => (hχU ht).2.1
  have sβ := contDiff_coordinateCurve hχ hψ s₁ fun t ht => (hχU ht).2.2
  have hsame : ∀ t, t ∉ Ioo t₁ t₂ → coordinateCurve χ ψ f₁ t = coordinateCurve χ ψ f₀ t := by
    intro t ht
    by_cases h : t ∈ tsupport χ
    · simp [coordinateCurve, heq t (hχU h).1 ht]
    · simp [coordinateCurve, image_eq_zero_of_notMem_tsupport h]
  have hco : ∀ (f : ℝ → E3), ∀ t ∈ Icc a b, ∀ q, f t = ψ q → coordinateCurve χ ψ f t = q :=
    fun f t ht q e => by
      simp [coordinateCurve, hχ1 t ht, e, leftInverse_invFun hψ.injective q]
  have hsub₁ : Icc a t₁ ⊆ Icc a b := Icc_subset_Icc le_rfl (h₂.trans h₃).le
  have hsub₂ : Icc t₂ b ⊆ Icc a b := Icc_subset_Icc (h₁.trans h₂).le le_rfl
  have hsub : Icc t₁ t₂ ⊆ Icc a b := Icc_subset_Icc h₁.le h₃.le
  refine ⟨coordinateCurve χ ψ f₀, coordinateCurve χ ψ f₁,
    isBottomArc_of_sides sα h₁ h₂ h₃ hp hm (fun t ht => hco f₀ t (hsub₁ ht) _ (hl t ht))
      (fun t ht => hco f₀ t (hsub₂ ht) _ (hr t ht)) e₁ e₂ e₀ e₃ (fun t ht => ?_),
    isBottomArc_of_sides sβ h₁ h₂ h₃ hp hm (fun t ht => ?_) (fun t ht => ?_) e₁ e₂ e₀ e₃
      (fun t ht => ?_), hsame, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨x, y, hx, hy, e⟩ := hm₀ t ht
    exact ⟨x, y, hco f₀ t (hsub ht) _ e, hx, hy⟩
  · rw [hsame t fun h => h.1.not_ge ht.2]
    exact hco f₀ t (hsub₁ ht) _ (hl t ht)
  · rw [hsame t fun h => h.2.not_ge ht.1]
    exact hco f₀ t (hsub₂ ht) _ (hr t ht)
  · obtain ⟨x, y, hx, hy, e⟩ := hm₁ t ht
    exact ⟨x, y, hco f₁ t (hsub ht) _ e, hx, hy⟩
  · obtain ⟨q, hq⟩ := (hrange t ht).1
    rw [hco f₀ t ht q hq.symm, hq]
  · obtain ⟨q, hq⟩ := (hrange t ht).2
    rw [hco f₁ t ht q hq.symm, hq]

/-- **The sum by caps.** -/
theorem BandSides.exists_ambientIsotopy_sumCurve {γ β C : ℝ → E3} {b : ℝ × ℝ → E3}
    {S S' : Set E3} (B : BandSides γ β C b S) (hγ : Periodic γ 1) (hβ : Periodic β 1)
    (hC : IsEmbeddedLoop C) (D : SlideData S') (hφ : D.φ = B.ψ)
    (ha : D.a = fun t => γ (B.ga.toFun t)) (hb : D.b = fun t => β (B.gb.toFun t))
    {c d : ℝ → E3} (hc : IsBandCap c) (hd : IsBandCap d) (hS : IsClosed S) :
    ∃ Φ : AmbientIsotopy, (∀ t, Φ.toFun 1 (C (B.g.toFun t)) = D.sumCurve c d t) ∧
      ∀ x ∈ S, Φ.toFun 1 x = x := by
  set η := B.η
  have hη := B.η_pos
  have hηδ := B.η_le
  have hδ := B.δ_le
  have hδ0 := B.δ_pos
  set ν := η / 30
  have hν : 0 < ν := by positivity
  have hν' : ν ≤ 16 / 3000 := by simp only [ν]; linarith
  have hν30 : 30 * ν = η := by simp only [ν]; ring
  have hCg : IsEmbeddedLoop fun t => C (B.g.toFun t) :=
    { smooth := hC.smooth.comp B.g.smooth
      periodic := periodic_comp_circleReparam hC.periodic _
      deriv_ne_zero := fun t => by
        rw [show deriv (fun t => C (B.g.toFun t)) t =
          deriv B.g.toFun t • deriv C (B.g.toFun t) from
            ((hC.smooth.differentiable (by simp) _).hasDerivAt.scomp t
              (B.g.differentiable t).hasDerivAt).deriv]
        exact smul_ne_zero (B.g.deriv_pos t).ne' (hC.deriv_ne_zero _)
      eq_imp := fun s t e => by
        obtain ⟨k, hk⟩ := hC.eq_imp _ _ e
        exact ⟨k, B.g.strictMono.injective (by rw [B.g.map_add_int, hk])⟩ }
  have hσ : IsEmbeddedLoop (D.sumCurve c d) :=
    { smooth := D.contDiff_sumCurve hc hd
      periodic := D.periodic_sumCurve
      deriv_ne_zero := fun t => (D.linearIndependent_sum hc hd t).ne_zero 0
      eq_imp := D.sumCurve_eq_imp hc hd }
  -- both loops outside the windows
  have hleft : ∀ t ∈ Icc (1 / 30 : ℝ) (13 / 30), D.sumCurve c d t = C (B.g.toFun t) ∧
      C (B.g.toFun t) = γ (B.ga.toFun (15 / 8 * t + 3 / 16)) := fun t ht =>
    ⟨by rw [B.sum_left t ht, sumCurve_eq_side_a D c d ht, ha], B.sum_left t ht⟩
  have hright : ∀ t ∈ Icc (16 / 30 : ℝ) (14 / 15), D.sumCurve c d t = C (B.g.toFun t) ∧
      C (B.g.toFun t) = β (B.gb.toFun (15 / 8 * t - 3 / 4)) := fun t ht =>
    ⟨by rw [B.sum_right t ht, sumCurve_eq_side_b D c d ht, hb], B.sum_right t ht⟩
  have hper : ∀ t, C (B.g.toFun (t + 1)) = C (B.g.toFun t) := fun t => hCg.periodic t
  -- the lower window
  obtain ⟨αA, βA, hαA, hβA, hA, eA, fA⟩ := exists_bottomArcs B.chart (η := η)
    (a := 13 / 30 - ν) (t₁ := 13 / 30) (t₂ := 16 / 30) (b := 16 / 30 + ν) (lo := 1 / 30)
    (hi := 14 / 15) (by linarith) (by linarith) (by norm_num) (by linarith) (by linarith)
    (by linarith) (m := 30) (p := -15) (r := 14) (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by linarith) hCg.smooth hσ.smooth
    (fun t ht h => by
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at h
      rcases h with h | h
      exacts [(hleft t ⟨ht.1.le, h⟩).1, (hright t ⟨h, ht.2.le⟩).1])
    (fun t ht => by
      rw [(hleft t ⟨by linarith [ht.1], ht.2⟩).2,
        show 15 / 8 * t + 3 / 16 = 15 / 8 * t - 13 / 16 + 1 by ring, B.ga.map_add_one, hγ,
        B.side_a _ ⟨by linarith [ht.1], by linarith [ht.2]⟩]
      ring_nf)
    (fun t ht => by
      rw [(hright t ⟨ht.1, by linarith [ht.2]⟩).2,
        B.side_b _ ⟨by linarith [ht.1], by linarith [ht.2]⟩]
      ring_nf)
    (fun t ht => by
      obtain ⟨x, y, hx, hy, e⟩ := B.sum_middle t (.inl ht)
      exact ⟨x, y, hx.trans (by norm_num), hy, e⟩)
    (fun t ht => by
      have hu : 10 * t - 13 / 3 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      obtain ⟨hv, -, -, hb', -⟩ := bandCap_window hc (10 * t - 13 / 3)
      obtain ⟨hx, hy⟩ := hb' hu
      refine ⟨_, _, hx, hy, ?_⟩
      conv_lhs => rw [show t = 13 / 30 + (10 * t - 13 / 3) / 10 by ring]
      rw [sumCurve_first D hc d hu, hφ, ← hv])
  -- the upper window, seen from below
  set ψ' : E3 → E3 := fun q => B.ψ (-q)
  have hψ' : IsBandChart ψ' := by
    refine ⟨B.chart.smooth.comp contDiff_neg, fun p q e => neg_injective (B.chart.injective e),
      fun q => ?_⟩
    have hd : HasFDerivAt ψ' ((fderiv ℝ B.ψ (-q)).comp (-ContinuousLinearMap.id ℝ E3)) q :=
      (B.chart.smooth.differentiable (by simp) _).hasFDerivAt.comp q ((hasFDerivAt_id q).neg)
    rw [hd.fderiv]
    exact (B.chart.deriv_injective _).comp neg_injective
  have hneg : ∀ x y : ℝ, B.ψ !₂[x, y, 0] = ψ' !₂[-x, -y, 0] := fun x y => by
    show _ = B.ψ _
    congr 1
    ext k
    fin_cases k <;> simp
  have hupeq : ∀ t, 29 / 30 - 2 / 5 ≤ t → t ≤ 14 / 15 ∨ 31 / 30 ≤ t → t ≤ 43 / 30 →
      D.sumCurve c d t = C (B.g.toFun t) := fun t h0 h h1 => by
    rcases h with h | h
    · rcases le_or_gt (16 / 30) t with h' | h'
      · exact (hright t ⟨h', h⟩).1
      · linarith
    · rw [← sub_add_cancel t 1, D.periodic_sumCurve, hper]
      exact (hleft _ ⟨by linarith, by linarith⟩).1
  obtain ⟨αB, βB, hαB, hβB, hB, eB, fB⟩ := exists_bottomArcs hψ' (η := η)
    (a := 14 / 15 - ν) (t₁ := 14 / 15) (t₂ := 31 / 30) (b := 31 / 30 + ν) (lo := 17 / 30)
    (hi := 43 / 30) (by linarith) (by linarith) (by norm_num) (by linarith) (by linarith)
    (by linarith) (m := 30) (p := -30) (r := 29) (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by linarith) hCg.smooth hσ.smooth
    (fun t ht h => by
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at h
      exact hupeq t (by linarith [ht.1]) h ht.2.le)
    (fun t ht => by
      rw [(hright t ⟨by linarith [ht.1], ht.2⟩).2,
        show 15 / 8 * t - 3 / 4 = 15 / 8 * t - 7 / 4 + 1 by ring, B.gb.map_add_one, hβ,
        B.side_b _ ⟨by linarith [ht.1], by linarith [ht.2]⟩, hneg]
      ring_nf)
    (fun t ht => by
      rw [← sub_add_cancel t 1, hper, (hleft (t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩).2,
        B.side_a _ ⟨by linarith [ht.1], by linarith [ht.2]⟩, hneg]
      ring_nf)
    (fun t ht => by
      obtain ⟨x, y, hx, hy, e⟩ := B.sum_middle t (.inr ht)
      exact ⟨-x, -y, by rw [abs_neg]; exact hx.trans (by norm_num), by rwa [abs_neg],
        e.trans (hneg x y)⟩)
    (fun t ht => by
      have hu : 10 * t - 28 / 3 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      obtain ⟨hv, -, -, hb', -⟩ := bandCap_window hd (10 * t - 28 / 3)
      obtain ⟨hx, hy⟩ := hb' hu
      refine ⟨_, _, hx, hy, ?_⟩
      conv_lhs => rw [show t = 14 / 15 + (10 * t - 28 / 3) / 10 by ring]
      rw [sumCurve_second D c hd hu, hφ, ← hv])
  refine exists_ambientIsotopy_of_flat_arcs B.chart hη (show 16 / 30 + ν < 14 / 15 - ν by linarith)
    (show 31 / 30 + ν < 13 / 30 - ν + 1 by linarith) hαA hβA hA hαB hβB hB hCg hσ
    eA (fun t ht => eB t ht) fA (fun t ht => fB t ht) (fun t ht => ?_) hS B.box_spectators.symm
  rcases ht with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · obtain ⟨e, e'⟩ := hright t ⟨by linarith, by linarith⟩
    refine ⟨e, ?_⟩
    rintro ⟨q, hq, hq'⟩
    rw [e'] at hq'
    obtain ⟨-, -, n, -, hy⟩ := B.box_b _ q (.inr hq) hq'
    obtain ⟨y0, y1⟩ := abs_le.1 hq.2.1
    have k0 : (-1 : ℝ) < n := by linarith
    have k1 : (n : ℝ) < 0 := by linarith
    have k0' : (-1 : ℤ) < n := by exact_mod_cast k0
    have k1' : n < 0 := by exact_mod_cast k1
    omega
  · obtain ⟨e, e'⟩ := hleft (t - 1) ⟨by linarith, by linarith⟩
    rw [← sub_add_cancel t 1, D.periodic_sumCurve, hper]
    refine ⟨e, ?_⟩
    rintro ⟨q, hq, hq'⟩
    rw [e'] at hq'
    obtain ⟨-, -, n, -, hy⟩ := B.box_a _ q (.inr hq) hq'
    obtain ⟨y0, y1⟩ := abs_le.1 hq.2.1
    have k0 : (-1 : ℝ) < n := by linarith
    have k1 : (n : ℝ) < 0 := by linarith
    have k0' : (-1 : ℤ) < n := by exact_mod_cast k0
    have k1' : n < 0 := by exact_mod_cast k1
    omega

end Kirby
