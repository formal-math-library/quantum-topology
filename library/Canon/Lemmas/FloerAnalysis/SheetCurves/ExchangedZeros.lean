/-
The points of a holomorphic curve over the surface.
-/
import Canon.Lemmas.FloerAnalysis.SheetCurves.LocalTuples

/-!
# Curves over the surface

A holomorphic curve in the product of the plane with a surface has points near `(ζ₀, p₀)` over all
nearby points `p` of the surface, or over none of them. So a function of `p` like the distance from
a point has no minimum on the curve, unless the curve contains a line `p = p₀`.

## Main results

* `FloerAnalysis.eventually_exists_eq_zero_or`: the zeros of a function of two variables.
* `FloerAnalysis.IsSheetCurveAt.eventually_exists_ne_zero_or`: the points of a curve.
* `FloerAnalysis.IsSheetCurveAt.eventually_eq`: the order of an isolated line is constant.
-/

open Filter Metric Set Topology

namespace FloerAnalysis

/-- **Zeros along the first variable**: a holomorphic function of two variables has zeros near a
point for all nearby values of the second variable, or it has none but perhaps a line. -/
theorem eventually_exists_eq_zero_or {f : ℂ × ℂ → ℂ} {ζ₀ w₀ : ℂ} (hf : AnalyticAt ℂ f (ζ₀, w₀))
    (h0 : ∃ᶠ x in 𝓝 (ζ₀, w₀), f x ≠ 0) {O : Set ℂ} (hO : O ∈ 𝓝 ζ₀) :
    (∀ᶠ w in 𝓝[≠] w₀, ∃ ζ ∈ O, f (ζ, w) = 0) ∨
      (∀ᶠ x in 𝓝 (ζ₀, w₀), x.2 ≠ w₀ → f x ≠ 0) ∧
        ((∀ᶠ ζ in 𝓝 ζ₀, f (ζ, w₀) = 0) ∨ f (ζ₀, w₀) ≠ 0) := by
  obtain ⟨r, hr, hrO, d, b, -, hb, -, h1, h2⟩ := exists_zeros_of_analyticAt
    (f := fun x => f (x.2, x.1)) (σ₀ := w₀) (w₀ := ζ₀)
    (hf.comp₂ (f := Prod.snd) (g := Prod.fst) (x := (w₀, ζ₀)) analyticAt_snd analyticAt_fst)
    ((continuous_swap.tendsto (ζ₀, w₀)).frequently h0) hO
  obtain rfl | hd := Nat.eq_zero_or_pos d
  · simp only [Nat.card_of_isEmpty, Nat.cast_zero] at h1 h2
    have h3 {x : ℂ × ℂ} (hx : AnalyticAt ℂ f x)
        (h : 0 = analyticOrderAt (fun ζ => f (ζ, x.2)) x.1) : f x ≠ 0 :=
      hx.along_fst.analyticOrderAt_eq_zero.1 h.symm
    refine .inr ⟨?_, h2.imp (fun h => analyticOrderAt_eq_top.1 (h ζ₀ (mem_ball_self hr)))
      fun h => h3 hf (h ζ₀ (mem_ball_self hr))⟩
    filter_upwards [hf.eventually_analyticAt, continuousAt_snd.eventually
      (eventually_nhdsWithin_iff.1 h1), continuousAt_fst.eventually (ball_mem_nhds ζ₀ hr)]
      with x hx h4 h5 h6 using h3 hx (h4 h6 _ h5)
  · refine .inl ?_
    filter_upwards [h1, hb.filter_mono nhdsWithin_le_nhds] with w h3 h4
    refine ⟨b w ⟨0, hd⟩, hrO (h4 _), (analyticOrderAt_ne_zero (f := fun ζ => f (ζ, w)).1 ?_).2⟩
    rw [← h3 _ (h4 _), Nat.cast_ne_zero]
    have : Nonempty {i // b w i = b w ⟨0, hd⟩} := ⟨⟨0, hd⟩, rfl⟩
    exact Nat.card_pos.ne'

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {N : ℂ → S → ℕ∞} {ζ₀ : ℂ} {p₀ : S}

namespace IsSheetCurveAt

/-- The points of the curve are the zeros of a holomorphic function. -/
theorem exists_eq_zero_iff (h : IsSheetCurveAt N (ζ₀, p₀)) :
    ∃ κ : OpenPartialHomeomorph S ℂ, p₀ ∈ κ.source ∧ ∃ f : ℂ × ℂ → ℂ, AnalyticAt ℂ f (ζ₀, κ p₀) ∧
      (∃ᶠ x in 𝓝 (ζ₀, κ p₀), f x ≠ 0) ∧
        ∀ᶠ x in 𝓝 (ζ₀, p₀), N x.1 x.2 = 0 ↔ f (x.1, κ x.2) ≠ 0 := by
  obtain ⟨κ, -, hκ, f, hf, h0, hN⟩ := h
  have h1 : Tendsto (fun x : ℂ × S => (x.1, κ x.2)) (𝓝 (ζ₀, p₀)) (𝓝 (ζ₀, κ p₀)) :=
    continuousAt_fst.prodMk ((κ.continuousAt hκ).comp continuousAt_snd)
  refine ⟨κ, hκ, f, hf, h0, ?_⟩
  filter_upwards [h1.eventually (hf.eventually_analyticAt.and hN),
    continuousAt_snd.eventually_mem (κ.open_source.mem_nhds hκ)] with x ⟨h2, h3⟩ h4
  rw [κ.left_inv h4] at h3
  rw [h3]
  exact h2.along_snd.analyticOrderAt_eq_zero

/-- Near a point off the curve there are no points of it. -/
theorem eventually_eq_zero (h : IsSheetCurveAt N (ζ₀, p₀)) (h0 : N ζ₀ p₀ = 0) :
    ∀ᶠ x in 𝓝 (ζ₀, p₀), N x.1 x.2 = 0 := by
  obtain ⟨κ, hκ, f, hf, -, hN⟩ := h.exists_eq_zero_iff
  have h1 : Tendsto (fun x : ℂ × S => f (x.1, κ x.2)) (𝓝 (ζ₀, p₀)) (𝓝 (f (ζ₀, κ p₀))) :=
    hf.continuousAt.tendsto.comp
      (continuousAt_fst.prodMk ((κ.continuousAt hκ).comp continuousAt_snd))
  filter_upwards [hN, h1.eventually_ne (hN.self_of_nhds.1 h0)] with x hx hx' using hx.2 hx'

/-- **The points of a curve over the surface**: the curve has points near `(ζ₀, p₀)` over all nearby
points of the surface, or it has none but perhaps a line. -/
theorem eventually_exists_ne_zero_or (h : IsSheetCurveAt N (ζ₀, p₀)) {O : Set ℂ}
    (hO : O ∈ 𝓝 ζ₀) : (∀ᶠ p in 𝓝[≠] p₀, ∃ ζ ∈ O, N ζ p ≠ 0) ∨
      (∀ᶠ x in 𝓝 (ζ₀, p₀), x.2 ≠ p₀ → N x.1 x.2 = 0) ∧
        ((∀ᶠ ζ in 𝓝 ζ₀, N ζ p₀ ≠ 0) ∨ N ζ₀ p₀ = 0) := by
  obtain ⟨κ, hκ, f, hf, h0, hN⟩ := h.exists_eq_zero_iff
  obtain ⟨O₁, hO₁, O₂, hO₂, hV⟩ := mem_nhds_prod_iff.1 hN
  have hκ' : ∀ᶠ p in 𝓝 p₀, p ∈ κ.source := κ.open_source.mem_nhds hκ
  refine (eventually_exists_eq_zero_or hf h0 (inter_mem hO hO₁)).imp (fun h1 => ?_)
    fun ⟨h1, h2⟩ => ⟨?_, h2.imp (fun h2 => ?_) hN.self_of_nhds.2⟩
  · have h2 : Tendsto κ (𝓝[≠] p₀) (𝓝[≠] (κ p₀)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(κ.continuousAt hκ).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [hκ'.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with p hp hp'
        using κ.injOn.ne hp hκ hp'
    filter_upwards [h2.eventually h1, mem_nhdsWithin_of_mem_nhds hO₂] with p ⟨ζ, hζ, h0⟩ hp
    exact ⟨ζ, hζ.1, fun h => (hV (mk_mem_prod hζ.2 hp)).1 h h0⟩
  · have h3 : Tendsto (fun x : ℂ × S => (x.1, κ x.2)) (𝓝 (ζ₀, p₀)) (𝓝 (ζ₀, κ p₀)) :=
      continuousAt_fst.prodMk ((κ.continuousAt hκ).comp continuousAt_snd)
    filter_upwards [h3.eventually h1, continuousAt_snd.eventually hκ', hN] with x hx h4 h5 hx'
    exact h5.2 (hx (κ.injOn.ne h4 hκ hx'))
  · filter_upwards [h2, hO₁] with ζ hζ hζ' h4
    exact (hV (mk_mem_prod hζ' (mem_of_mem_nhds hO₂))).1 h4 hζ

/-- **The order of an isolated line** `p = p₀` of the curve does not depend on the parameter. -/
theorem eventually_eq [RiemannSurface S] (h : IsSheetCurveAt N (ζ₀, p₀))
    (h0 : ∀ᶠ x in 𝓝 (ζ₀, p₀), x.2 ≠ p₀ → N x.1 x.2 = 0) : ∀ᶠ ζ in 𝓝 ζ₀, N ζ p₀ = N ζ₀ p₀ := by
  classical
  have : Nonempty S := ⟨p₀⟩
  have hc := mem_chart_source ℂ p₀
  have : (𝓝[≠] p₀).NeBot := by
    refine Tendsto.neBot (f := (chartAt ℂ p₀).symm) (x := 𝓝[≠] (chartAt ℂ p₀ p₀))
      (tendsto_nhdsWithin_iff.2 ⟨((chartAt ℂ p₀).tendsto_symm hc).mono_left nhdsWithin_le_nhds, ?_⟩)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((chartAt ℂ p₀).open_target.mem_nhds ((chartAt ℂ p₀).map_source hc))] with w hw hw' h1
    exact hw (((chartAt ℂ p₀).right_inv hw').symm.trans (congrArg (chartAt ℂ p₀) h1))
  obtain ⟨O₁, hO₁, O₂, hO₂, hV⟩ := mem_nhds_prod_iff.1 h0
  obtain ⟨V, hVO, hV', hp, d, u, -, hu, hu', h1, h2⟩ := h.exists_tuple hO₂
  have h3 {ζ : ℂ} (h : ∀ p ∈ SymmetricProductSpace.points (u ζ), p = p₀) :
      (SymmetricProductSpace.points (u ζ)).count p₀ = d := by
    rw [Multiset.count_eq_card.2 fun p hp => (h p hp).symm, SymmetricProductSpace.card_points]
  have h4 : ((Multiset.count p₀ (SymmetricProductSpace.points (u ζ₀)) : ℕ) : ℕ∞) = N ζ₀ p₀ := by
    refine h2.resolve_left (fun h2 => ?_) p₀ hp
    obtain ⟨p, hpV, hp0⟩ := (𝓝[≠] p₀).nonempty_of_mem (inter_mem
      (mem_nhdsWithin_of_mem_nhds (hV'.mem_nhds hp)) self_mem_nhdsWithin)
    exact ENat.zero_ne_top ((hV (mk_mem_prod (mem_of_mem_nhds hO₁) (hVO hpV)) hp0).symm.trans
      (h2 p hpV))
  filter_upwards [hO₁, hu', eventually_nhdsWithin_iff.1 h1] with ζ h5 h6 h7
  obtain rfl | hne := eq_or_ne ζ ζ₀
  · rfl
  rw [← h7 hne p₀ hp, ← h4, h3 hu, h3 fun p hp' => ?_]
  by_contra hp0
  have h8 := h7 hne p (h6 p hp')
  rw [hV (mk_mem_prod h5 (hVO (h6 p hp'))) hp0, Nat.cast_eq_zero, Multiset.count_eq_zero] at h8
  exact h8 hp'

end IsSheetCurveAt

end FloerAnalysis
