/-
Green's functions where a surface is changed, but remains the same up to a homeomorphism.
-/
import Canon.Lemmas.BareCurves.Sheets.PoleStable

/-!
# Green's functions in small discs

Green's functions are stable if a surface is changed near finitely many points.  At these points
they are stable too, if the new surface is homeomorphic to the old one by a map that is close to the
identity.

## Main results

* `BareCurves.Sheets.abs_min_ratio_sub_le`: Green's functions are nearly constant on a set off the
  pole, if they are so on the frontier.
* `BareCurves.Sheets.IsWindow.exists_forall_homeomorph`: the function `closeness` is stable
  everywhere.
-/

open BorderedRiemannSurface EuclideanHalfSpace Filter Metric Set TopologicalSpace Topology
open scoped Manifold ContDiff

noncomputable section

namespace BareCurves.Sheets

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S] {A : S → ℝ}

/-- In an open set off the pole where Green's function is nearly constant on the frontier, it is so
everywhere. -/
theorem abs_min_ratio_sub_le {N : Set S} {q : S} {R e : ℝ} (hA : IsWindow A) (hq : A q < -1)
    (hN : IsOpen N) (hqN : q ∉ closure N) (hR : R < 1 → ∀ p ∈ N, A p < 0) (he : 0 ≤ e)
    (h : ∀ p ∈ frontier N, |ratio A q p - R| ≤ e) {p : S} (hp : p ∈ N) :
    |min 1 (ratio A q p) - min 1 R| ≤ e := by
  have hV := isGreen_green hA hq
  have ht := hV.one_le_threshold hA hq
  have hne {p : S} (hp : p ∈ closure N) := hV.off p fun h => hqN (h ▸ hp)
  set t := threshold A (green A q)
  have hr {p : S} : ratio A q p = (t + 1) / green A q p := rfl
  have h0 {p : S} (hp : p ∈ closure N) : 0 < green A q p := by linarith [(hne hp).one_le]
  have h0' {p : S} (hp : p ∈ closure N) : 0 < ratio A q p := div_pos (by linarith) (h0 hp)
  have hpN := subset_closure hp
  -- from below
  have h1 : min 1 R - e ≤ min 1 (ratio A q p) := by
    refine le_min (by linarith [min_le_left 1 R]) ?_
    rcases le_or_gt (min 1 R - e) 0 with hm | hm
    · exact hm.trans (h0' hpN).le
    · have h2 : min 1 R - e ≤ 1 := by linarith [min_le_left 1 R]
      rw [hr, le_div_comm₀ hm (h0 hpN)]
      refine hV.le_of_frontier hA hN hqN ((one_le_div hm).2 (by linarith)) (fun y hy => ?_) hpN
      rw [← le_div_comm₀ hm (h0 hy.1), ← hr]
      linarith [(abs_le.1 (h y hy)).1, min_le_right 1 R]
  -- from above
  have h2 : min 1 (ratio A q p) ≤ min 1 R + e := by
    rcases le_or_gt 1 (min 1 R + e) with hm | hm
    · exact (min_le_left _ _).trans hm
    have hR1 : R < 1 := not_le.1 fun h => by
      rw [min_eq_left h] at hm
      linarith
    rw [min_eq_right hR1.le] at hm ⊢
    refine (min_le_right _ _).trans ?_
    have h3 {s : ℝ} (hs : 0 < s) (hs' : R + e ≤ s) : ratio A q p ≤ s := by
      have h4 := le_zero_of_frontier (D := fun y => (t + 1) / s + -green A q y) hN
        (fun y hy => (continuousAt_const.add (hne hy).continuousAt.neg).continuousWithinAt)
        (fun y hy => ?_) (fun y hy _ => ?_) (fun y _ => ?_) hpN
      · rw [hr, div_le_comm₀ (h0 hpN) hs]
        linarith
      · have h5 : ratio A q y ≤ s := by linarith [(abs_le.1 (h y hy)).2]
        rw [hr, div_le_comm₀ (h0 hy.1) hs] at h5
        linarith
      · have h5 := hR hR1 y hy
        exact ⟨hA.mem_interior (by linarith), (isSubAt_const _).add
          ((hne (subset_closure hy)).isSubAt_neg (by nlinarith [h0 (subset_closure hy)]))⟩
      · obtain ⟨x, hx, hx'⟩ := hA.component y
        exact ⟨x, hx, fun hxN => by linarith [hR hR1 x hxN]⟩
    by_contra! h4
    have h5 := h3 (s := max (R + e) (ratio A q p / 2)) (lt_max_of_lt_right (half_pos (h0' hpN)))
      (le_max_left _ _)
    exact h5.not_gt (max_lt h4 (half_lt_self (h0' hpN)))
  exact abs_le.2 ⟨by linarith, by linarith⟩

omit [BorderedRiemannSurface S] [CompactSpace S] in
theorem closeness_eq_cutoff_min {q p : S} : closeness A q p = cutoff (min 1 (ratio A q p)) := by
  rw [closeness]
  rcases le_total 1 (ratio A q p) with h | h
  · rw [min_eq_left h, cutoff_eq_zero (by linarith), cutoff_eq_zero (by norm_num)]
  · rw [min_eq_right h]

/-- **The function `closeness` is stable** also near the points where the surface is changed, if the
surface remains the same up to a homeomorphism `θ`. -/
theorem IsWindow.exists_forall_homeomorph (hA : IsWindow A) {P : Finset S} {O₁ : Set S}
    (hO₁ : IsOpen O₁) (hPO : ↑P ⊆ O₁) {ε : ℝ} (hε : 0 < ε) :
    ∃ O, IsOpen O ∧ ↑P ⊆ O ∧ ∃ W, IsOpen W ∧ ↑P ⊆ W ∧ ∃ δ > 0, ∀ {T : Type} [TopologicalSpace T]
      [ChartedSpace (EuclideanHalfSpace 2) T] [BorderedRiemannSurface T] [CompactSpace T]
      {ψ : S → T} {A' : T → ℝ}, IsNear W δ ψ A A' → IsWindow A' → ∀ θ : S ≃ₜ T,
        (∀ p ∉ O, θ p = ψ p) → (∀ p, |A' (θ p) - A p| ≤ δ) → ∀ q ∉ O₁, A q ≤ -2 → ∀ p,
          |closeness A' (ψ q) (θ p) - closeness A q p| ≤ ε := by
  classical
  obtain ⟨η, hη, hηε⟩ := Metric.uniformContinuous_iff.1 uniformContinuous_cutoff ε hε
  set e := η / 4 with he
  have he0 : 0 < e := by positivity
  have hZ : IsCompact (O₁ᶜ ∩ {q | A q ≤ -2}) :=
    (hO₁.isClosed_compl.inter (isClosed_le hA.continuous continuous_const)).isCompact
  -- small neighbourhoods of the points
  have h1 (x : S) : ∀ᶠ p in 𝓝 x, ∀ q ∈ O₁ᶜ ∩ {q | A q ≤ -2}, |ratio A q p - ratio A q x| < e := by
    refine hZ.eventually_forall_of_forall_eventually fun q hq => ?_
    have hq' : A q < -1 := lt_of_le_of_lt hq.2 (by norm_num)
    have hU : univ ×ˢ {q | A q < -1} ∈ 𝓝 (x, q) :=
      (isOpen_univ.prod (isOpen_lt hA.continuous continuous_const)).mem_nhds ⟨mem_univ _, hq'⟩
    have h2 := (continuousOn_ratio hA).continuousAt hU
    have h3 : Tendsto (fun z : S × S => |ratio A z.2 z.1 - ratio A z.2 x|) (𝓝 (x, q)) (𝓝 0) := by
      have h4 := h2.tendsto.sub (h2.tendsto.comp
        ((continuous_const.prodMk continuous_snd : Continuous fun z : S × S => (x, z.2)).tendsto
          (x, q)))
      rw [sub_self] at h4
      simpa using h4.abs
    exact h3.eventually (gt_mem_nhds he0)
  have h2 (x : S) : ∀ᶠ p in 𝓝 x, A x < 0 → A p < A x / 2 := by
    by_cases hx : A x < 0
    · filter_upwards [hA.continuous.continuousAt.eventually (gt_mem_nhds
        (show A x < A x / 2 by linarith))] with p hp _ using hp
    · exact Eventually.of_forall fun p h => (hx h).elim
  obtain ⟨U, hU, hUP⟩ := P.finite_toSet.t2_separation
  have h3 (x : S) (hx : x ∈ P) : ∃ N, IsOpen N ∧ x ∈ N ∧ closure N ⊆ U x ∩ O₁ ∧ ∀ p ∈ closure N,
      (∀ q ∈ O₁ᶜ ∩ {q | A q ≤ -2}, |ratio A q p - ratio A q x| < e) ∧
        (A x < 0 → A p < A x / 2) := by
    have h4 := inter_mem (inter_mem ((hU x).2.mem_nhds (hU x).1) (hO₁.mem_nhds (hPO hx)))
      ((h1 x).and (h2 x))
    obtain ⟨C, ⟨hC, hC'⟩, hCs⟩ := (closed_nhds_basis x).mem_iff.1 h4
    have h5 : closure (interior C) ⊆ C := closure_minimal interior_subset hC'
    exact ⟨interior C, _root_.isOpen_interior, mem_interior_iff_mem_nhds.2 hC,
      fun p hp => (hCs (h5 hp)).1, fun p hp => (hCs (h5 hp)).2⟩
  choose! N hN hxN hNU hNe using h3
  set O := ⋃ x ∈ P, N x
  have hO : IsOpen O := isOpen_biUnion hN
  have hPO' : ↑P ⊆ O := fun x hx => mem_biUnion hx (hxN x hx)
  have hOO₁ : O ⊆ O₁ := iUnion₂_subset fun x hx p hp => (hNU x hx (subset_closure hp)).2
  have hfr {x : S} (hx : x ∈ P) {p : S} (hp : p ∈ frontier (N x)) : p ∉ O := by
    intro h
    obtain ⟨y, hy, hpy⟩ := mem_iUnion₂.1 h
    rcases eq_or_ne x y with rfl | hxy
    · exact hp.2 ((hN x hx).interior_eq.symm ▸ hpy)
    · exact disjoint_left.1 (hUP hx hy hxy) (hNU x hx hp.1).1 (hNU y hy (subset_closure hpy)).1
  obtain ⟨δ₁, hδ₁, hδ₁P⟩ : ∃ δ₁ > 0, ∀ x ∈ P, A x < 0 → δ₁ < -A x / 2 := by
    have h4 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ P, A x < 0 → δ < -A x / 2 := by
      refine (eventually_all_finset P).2 fun x _ => ?_
      by_cases hx : A x < 0
      · filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (show 0 < -A x / 2 by linarith))]
          with δ hδ _ using hδ
      · exact Eventually.of_forall fun p h => (hx h).elim
    obtain ⟨δ, h5, h6⟩ := (h4.and self_mem_nhdsWithin).exists
    exact ⟨δ, h6, h5⟩
  obtain ⟨W, hW, hPW, δ, hδ, hS⟩ := hA.exists_forall_forall_abs_sub_le hO hPO' he0
  refine ⟨O, hO, hPO', W, hW, hPW, min δ (min δ₁ (1 / 2)), by positivity, ?_⟩
  intro T _ _ _ _ ψ A' hψ hA' θ hθ hθA q hq hqA p
  have hqO : q ∉ O := fun h => hq (hOO₁ h)
  have h5 := fun p hp => (hS (hψ.mono subset_rfl (min_le_left _ _)) hA' q hqO hqA p hp).2
  have hqA' : A q < -1 := hqA.trans_lt (by norm_num)
  have hd1 : min δ (min δ₁ (1 / 2)) ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hd2 : min δ (min δ₁ (1 / 2)) ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hq' : A' (ψ q) < -1 := by
    have h6 := hθA q
    rw [hθ q hqO] at h6
    linarith [(abs_le.1 h6).2]
  rw [closeness_eq_cutoff_min, closeness_eq_cutoff_min, ← Real.dist_eq]
  refine (hηε ?_).le
  rw [Real.dist_eq]
  by_cases hp : p ∈ O
  · obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.1 hp
    have hqN : q ∉ closure (N x) := fun h => hq (hNU x hx h).2
    have h6 : |min 1 (ratio A' (ψ q) (θ p)) - min 1 (ratio A q x)| ≤ 2 * e := by
      refine abs_min_ratio_sub_le (N := θ '' N x) hA' hq' (θ.isOpen_image.2 (hN x hx)) ?_ ?_
        (by linarith) ?_ ⟨p, hpx, rfl⟩
      · rw [← θ.image_closure, ← hθ q hqO]
        rintro ⟨y, hy, hyq⟩
        exact hqN (θ.injective hyq ▸ hy)
      · rintro hR _ ⟨y, hy, rfl⟩
        have hAx : A x < 0 := by
          by_contra! hAx
          have hxq : x ≠ q := fun h => hqN (h ▸ subset_closure (hxN x hx))
          have hV := isGreen_green hA hqA'
          have h7 := hV.le_threshold hA hqA' hAx
          have h8 := (hV.off x hxq).one_le
          rw [ratio, ← div_eq_mul_inv, div_lt_one (by linarith)] at hR
          linarith
        have h7 := (hNe x hx y (subset_closure hy)).2 hAx
        linarith [(abs_le.1 (hθA y)).2, hδ₁P x hx hAx]
      · rw [← θ.image_frontier]
        rintro _ ⟨y, hy, rfl⟩
        have h7 := hfr hx hy
        have h8 := h5 y h7
        have h9 := (hNe x hx y hy.1).1 q ⟨hq, hqA⟩
        rw [hθ y h7]
        linarith [abs_sub_le (ratio A' (ψ q) (ψ y)) (ratio A q y) (ratio A q x)]
    have h7 : |min 1 (ratio A q x) - min 1 (ratio A q p)| ≤ e := by
      refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simpa using he0.le) ?_)
      rw [abs_sub_comm]
      exact ((hNe x hx p (subset_closure hpx)).1 q ⟨hq, hqA⟩).le
    linarith [abs_sub_le (min 1 (ratio A' (ψ q) (θ p))) (min 1 (ratio A q x))
      (min 1 (ratio A q p))]
  · refine (abs_min_sub_min_le_max _ _ _ _).trans_lt (max_lt (by simpa) ?_)
    rw [hθ p hp]
    linarith [h5 p hp]

end BareCurves.Sheets
