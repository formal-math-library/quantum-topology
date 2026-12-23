/-
Normal heights of layouts with held arcs.
-/
import Canon.Lemmas.Diagram.Layout.Heights
import Canon.Lemmas.Diagram.Layout.Held.TreeMatch

/-!
# Normal heights of layouts with held arcs

The normal height of a layout with held arcs vanishes near them, as its height does, and makes
another such layout, to which the first is joined.

## Main results

* `Diagram.Layout.IsLayoutOff.exists_normalHeight`: the normal heights of two layouts.
-/

open scoped ContDiff Topology
open Set

noncomputable section

namespace Diagram.Layout

variable {k : ℕ} {F : Frame k} {H : Finset F.Arc} {O : Set (EuclideanSpace ℝ (Fin 2))} {η : ℝ}
  {rank rank' : F.Arc → ℕ} {p q : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)} {z w : Fin k → ℝ → ℝ}

/-- The middle height vanishes where the height does. -/
theorem middleHeight_eq_zero_of_eq_zero (hm : F.IsMargin η)
    (hz : ∀ i, Function.Periodic (z i) (2 * Real.pi)) {x : CirclePoint k} (h : z x.1 x.2 = 0) :
    middleHeight F η z x.1 x.2 = 0 := by
  rcases F.core_or_inArc x with hc | ⟨g, hg, hxg⟩
  · exact middleHeight_of_core hm hc
  · obtain ⟨τ, hτ, hs⟩ := hxg.exists_lift
    rw [hs.apply_eq (periodic_middleHeight z), middleHeight_of_mem hm hg hτ,
      ← hs.apply_eq hz, h, mul_zero]

namespace IsLayoutOff

/-- Near the held arcs the height of the upper branches vanishes. -/
theorem eventually_overHeight_eq_zero (h : IsLayoutOff F H O η rank p z) {x : CirclePoint k}
    (hx : x ∈ F.held H) : ∀ᶠ t in 𝓝 x.2, overHeight F η x.1 t = 0 := by
  have hm := h.margin
  have hη := hm.1
  obtain ⟨e, he, hc, n, hn⟩ := hx
  filter_upwards [Metric.ball_mem_nhds x.2 (half_pos hη)] with t ht
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
  refine overHeight_eq_zero hm (x := (x.1, t)) fun c hxc m => not_lt.1 fun hlt => ?_
  rw [abs_lt] at hlt
  have hend : ∀ v, ¬ SamePoint (F.endPoint e v) (F.over c) := fun v hs =>
    h.not_isPair (Frame.endPoint_mem_held he v) ⟨c, Or.inl ⟨hs, SamePoint.refl _⟩⟩
  have hnear : ∀ v, ∀ r : ℤ, η ≤ |(F.endPoint e v).2 + r * (2 * Real.pi) - (F.over c).2| :=
    fun v r => not_lt.1 fun hlt' => hend v
      (samePoint_over_of_near hm (Frame.isNode_endPoint e v) (hc.symm.trans hxc) hlt')
  have h0 := hnear false (m - n)
  have h1 := hnear true (m - n)
  simp only [Frame.endPoint, Bool.false_eq_true, if_false, if_true] at h0 h1
  push_cast at h0 h1
  -- the upper branch would be inside the arc
  rcases le_abs.1 h0 with h0 | h0
  · linarith [hn.1]
  rcases le_abs.1 h1 with h1 | h1
  swap
  · linarith [hn.2]
  obtain ⟨a, ha⟩ := F.over_eq_start c
  exact (show F.InArc e (F.over c) from ⟨hxc.symm.trans hc, n - m, by push_cast; linarith,
    by push_cast; linarith⟩).not_samePoint_start ha

/-- The normal height of a layout with held arcs makes another one, to which the first is joined. -/
theorem normal (h : IsLayoutOff F H O η rank p z) :
    IsLayoutOff F H O (η / 2) rank p (normalHeight F η z) ∧
      JoinedOff (F.held H) O p z p (normalHeight F η z) := by
  have hm := h.margin
  have hη := hm.1
  have hs : ∀ i, ContDiff ℝ ∞ (normalHeight F η z i) := fun i =>
    (contDiff_middleHeight hm h.contDiff_height i).add (contDiff_overHeight hm i)
  have hper : ∀ i, Function.Periodic (normalHeight F η z i) (2 * Real.pi) := fun i t => by
    simp only [normalHeight, periodic_middleHeight z i t, periodic_overHeight i t]
  have hover : ∀ c, normalHeight F η z (F.over c).1 (F.over c).2 = 1 := fun c => by
    rw [normalHeight, middleHeight_of_core hm (Or.inl ((F.over_eq_start c).imp fun e he => he)),
      overHeight_over hm, zero_add]
  have hunder : ∀ c, normalHeight F η z (F.under c).1 (F.under c).2 = 0 := fun c => by
    rw [normalHeight, middleHeight_of_core hm (Or.inl ((F.under_eq_start c).imp fun e he => he)),
      overHeight_under hm, zero_add]
  have hkeep : ∀ x, ¬ F.Prohibited η x → normalHeight F η z x.1 x.2 = z x.1 x.2 := fun x hx =>
    normalHeight_of_not_prohibited hm hx h.periodic_height
  have hflat : ∀ x ∈ F.held H, ∀ᶠ t in 𝓝 x.2, normalHeight F η z x.1 t = 0 := fun x hx => by
    filter_upwards [h.flat x hx, h.eventually_overHeight_eq_zero hx] with t h1 h2
    rw [normalHeight, h2, add_zero]
    exact middleHeight_eq_zero_of_eq_zero hm h.periodic_height (x := (x.1, t)) h1
  refine ⟨{ (h.toIsProjection.mono (half_pos hη) (by linarith)) with
      contDiff_height := hs
      periodic_height := hper
      over_higher := fun c => by rw [hover, hunder]; exact one_pos
      immersed_off := h.immersed_off
      embedded := h.embedded
      stacked := fun g hgH e heH x y hg he hx hy hxy hne => by
        rw [hkeep x (h.toIsProjection.not_prohibited_of_inArc hx hy hne hxy),
          hkeep y (h.toIsProjection.not_prohibited_of_inArc hy hx (Ne.symm hne) hxy.symm)]
        exact h.stacked g hgH e heH x y hg he hx hy hxy hne
      mem_iff := h.mem_iff
      flat := hflat },
    h.isSpatialOff.joinedOff_of_order hs hper (fun x _ y _ hxy hlt => ?_)
      (fun x hx ht => absurd ht (h.immersed_off x hx))
      (fun x hx hO => absurd ((h.mem_iff x).1 hO) hx)
      fun x hx => ((hflat x hx).and (h.flat x hx)).mono fun t ht => ht.1.trans ht.2.symm⟩
  have hns : ¬ SamePoint x y := fun e => hlt.ne (e.apply_eq h.periodic_height)
  by_cases hxy' : F.IsPair x y
  · obtain ⟨c, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩ := hxy'
    · rw [hx.apply_eq h.periodic_height, hy.apply_eq h.periodic_height] at hlt
      exact absurd hlt (h.over_higher c).not_gt
    · rw [hx.apply_eq hper, hy.apply_eq hper, hover, hunder]
      exact one_pos
  · rw [hkeep x fun hP => hxy' (h.toIsProjection.isPair hP hxy hns),
      hkeep y fun hP => hxy' (h.toIsProjection.isPair hP hxy.symm fun e => hns e.symm).symm]
    exact hlt

/-- **Normal heights.** -/
theorem exists_normalHeight (hp : IsLayoutOff F H O η rank p z)
    (hq : IsLayoutOff F H O η rank' q w) :
    ∃ z₀ w₀, IsLayoutOff F H O (η / 2) rank p z₀ ∧ IsLayoutOff F H O (η / 2) rank' q w₀ ∧
      JoinedOff (F.held H) O p z p z₀ ∧ JoinedOff (F.held H) O q w q w₀ ∧
      (∀ x, F.Prohibited (η / 2) x → z₀ x.1 x.2 = w₀ x.1 x.2) ∧
      ∀ g, g ∉ F.tree → ∀ τ ∈ Icc (F.start g + η / 32) (F.start g + η / 2) ∪
        Icc (F.stop g - η / 2) (F.stop g - η / 32),
          z₀ (F.comp g) τ = 0 ∧ w₀ (F.comp g) τ = 0 := by
  have hm := hp.margin
  have hη := hm.1
  have hzero : ∀ (u : Fin k → ℝ → ℝ) g, g ∉ F.tree → ∀ τ ∈ Ioo (F.start g) (F.stop g),
      τ ≤ F.start g + η / 2 ∨ F.stop g - η / 2 ≤ τ → middleHeight F η u (F.comp g) τ = 0 := by
    intro u g hg τ hτ h
    rw [middleHeight_of_mem hm hg hτ]
    rcases h with h | h
    · rw [Real.smoothTransition.zero_of_nonpos (x := (τ - (F.start g + η / 2)) / (η / 2))
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))]
      simp
    · rw [Real.smoothTransition.zero_of_nonpos (x := (F.stop g - η / 2 - τ) / (η / 2))
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))]
      simp
  refine ⟨_, _, hp.normal.1, hq.normal.1, hp.normal.2, hq.normal.2, fun x hx => ?_,
    fun g hg τ hτ => ?_⟩
  · rcases F.core_or_inArc x with hc | ⟨g, hg, hxg⟩
    · simp only [normalHeight, middleHeight_of_core hm hc]
    · obtain ⟨τ, hτ, hs⟩ := hxg.exists_lift
      have hm2 : F.IsMargin (η / 2) := ⟨half_pos hη, fun e => by linarith [hm.2 e]⟩
      rw [hs.apply_eq hp.normal.1.periodic_height, hs.apply_eq hq.normal.1.periodic_height,
        normalHeight, normalHeight]
      have := (Frame.prohibited_iff_of_mem hm2 hg hτ).1 (hx.congr hs.symm)
      rw [hzero z g hg τ hτ this, hzero w g hg τ hτ this]
  · have hτ' : τ ∈ Icc (F.start g + η / 32) (F.stop g - η / 32) := by
      have := hm.2 g
      rcases hτ with h | h <;> constructor <;> linarith [h.1, h.2]
    have hτ'' : τ ∈ Ioo (F.start g) (F.stop g) := ⟨by linarith [hτ'.1], by linarith [hτ'.2]⟩
    have hd := hτ.imp (fun h : τ ∈ Icc _ _ => h.2) fun h : τ ∈ Icc _ _ => h.1
    simp only [normalHeight, overHeight_eq_zero_of_mem hm hτ', hzero z g hg τ hτ'' hd,
      hzero w g hg τ hτ'' hd, add_zero, and_self]

end IsLayoutOff

end Diagram.Layout
