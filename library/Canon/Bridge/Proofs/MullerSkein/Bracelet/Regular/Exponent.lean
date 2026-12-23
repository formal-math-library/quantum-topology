/-
Shears keep the exponents of Muller.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.MullerSkein.Bracelet.Regular.Step

/-!
# Exponents after a shear

The order of two ends at a marked point is read on small circles around the point, and a shear
keeps the circles and the order of the angles on them.

## Main results

* `Canon.MarkedSurface.IsShearAt.endPairExponent_eq`,
  `Canon.MarkedSurface.IsShearAt.selfExponent_eq`,
  `Canon.MarkedSurface.IsShearAt.crossExponent_eq`.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

open _root_.Skein.MullerSkein.IsQuantumBracelet (IsClockwiseAt IsPositivePair endGerm
  endPairExponent selfExponent crossExponent)

variable {S : MarkedSurface} {k : ℕ}

/-- The germ of an end is the curve along the parameters of that end. -/
lemma endGerm_eq_endInto (γ : ℝ → S.carrier) (b : Bool) : endGerm γ b = fun s =>
    γ (endInto b s) := by
  cases b <;> rfl

/-- A clockwise pair of germs stays one under a change which keeps, for small parameters, the
equal distances to the point and the positive pairs. -/
lemma isClockwiseAt_iff {o : Manifold.Orientation (𝓡∂ 2) S.carrier} {p : S.carrier}
    {c c' d d' : ℝ → S.carrier} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ s ∈ Ioo 0 ε, ∀ s' ∈ Ioo 0 ε,
      (‖extChartAt (𝓡∂ 2) p (c s) - extChartAt (𝓡∂ 2) p p‖ =
          ‖extChartAt (𝓡∂ 2) p (c' s') - extChartAt (𝓡∂ 2) p p‖ ↔
        ‖extChartAt (𝓡∂ 2) p (d s) - extChartAt (𝓡∂ 2) p p‖ =
          ‖extChartAt (𝓡∂ 2) p (d' s') - extChartAt (𝓡∂ 2) p p‖) ∧
      (‖extChartAt (𝓡∂ 2) p (c s) - extChartAt (𝓡∂ 2) p p‖ =
          ‖extChartAt (𝓡∂ 2) p (c' s') - extChartAt (𝓡∂ 2) p p‖ →
        (IsPositivePair (o.toFun p) (extChartAt (𝓡∂ 2) p (c s) - extChartAt (𝓡∂ 2) p p)
            (extChartAt (𝓡∂ 2) p (c' s') - extChartAt (𝓡∂ 2) p p) ↔
          IsPositivePair (o.toFun p) (extChartAt (𝓡∂ 2) p (d s) - extChartAt (𝓡∂ 2) p p)
            (extChartAt (𝓡∂ 2) p (d' s') - extChartAt (𝓡∂ 2) p p)))) :
    IsClockwiseAt o p c c' ↔ IsClockwiseAt o p d d' := by
  constructor
  all_goals
    rintro ⟨ε', hε', hp⟩
    refine ⟨min ε ε', lt_min hε hε', fun s hs s' hs' he => ?_⟩
    obtain ⟨hn, hpp⟩ := h s ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩ s'
      ⟨hs'.1, hs'.2.trans_le (min_le_left _ _)⟩
    have hs1 : s ∈ Ioo 0 ε' := ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩
    have hs1' : s' ∈ Ioo 0 ε' := ⟨hs'.1, hs'.2.trans_le (min_le_right _ _)⟩
    first
    | exact (hpp (hn.2 he)).1 (hp s hs1 s' hs1' (hn.2 he))
    | exact (hpp he).2 (hp s hs1 s' hs1' (hn.1 he))

namespace IsShearAt

variable {a : Fin k → Bool} {γ : Fin k → ℝ → S.carrier} {p : S.carrier}
  {H : unitInterval → S.carrier ≃ₜ S.carrier} {d : EndData k}

/-- The first point of a germ of a moved curve. -/
theorem shearCurve_endInto_zero (hd : IsShearAt S a γ p H d) (h : IsSimpleFamily S a γ) (i : Fin k)
    (b : Bool) (u : ℝ) : shearCurve H (γ i) u (endInto b 0) = γ i (endInto b 0) := by
  cases hi : a i
  · exact hd.apply_loop hi _ _
  · rw [endInto_zero]
    exact hd.fixed _ _ ((h.curve i).end_mem hi b)

/-- **A shear keeps the exponent of two ends at one marked point.** -/
theorem endPairExponent_eq (hd : IsShearAt S a γ p H d) (h : IsSimpleFamily S a γ)
    (o : Manifold.Orientation (𝓡∂ 2) S.carrier) {q : S.carrier} {i j : Fin k} {b b' : Bool}
    (hi : a i = true) (hj : a j = true) (hqi : γ i (endParam b) = q) (hqj : γ j (endParam b') = q)
    (u : ℝ) :
    endPairExponent o q (endGerm (shearCurve H (γ i) u) b) (endGerm (shearCurve H (γ j) u) b') =
      endPairExponent o q (endGerm (γ i) b) (endGerm (γ j) b') := by
  have key : ∀ (i j : Fin k) (b b' : Bool), a i = true → a j = true →
      γ i (endParam b) = q → γ j (endParam b') = q →
      (IsClockwiseAt o q (endGerm (γ i) b) (endGerm (γ j) b') ↔
        IsClockwiseAt o q (endGerm (shearCurve H (γ i) u) b)
          (endGerm (shearCurve H (γ j) u) b')) := by
    intro i j b b' hi hj hqi hqj
    simp only [endGerm_eq_endInto]
    have hnear : ∀ (l : Fin k) (c : Bool), a l = true → γ l (endParam c) = q → ∀ U ∈ 𝓝 q,
        ∀ᶠ s in 𝓝[>] (0 : ℝ), γ l (endInto c s) ∈ U ∧
          (𝓡∂ 2).IsInteriorPoint (γ l (endInto c s)) := fun l c hl hlq U hU => by
      have hc : ContinuousOn (fun s => γ l (endInto c s)) (Icc 0 1) := by
        have := (h.curve l).contMDiffOn.continuousOn
        rw [hl] at this
        exact this.comp (contDiff_endInto c).continuous.continuousOn
          fun s hs => endInto_mem_Icc c hs
      have h0 : γ l (endInto c 0) = q := by rw [endInto_zero]; exact hlq
      have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 1] 0 := by
        rw [← nhdsWithin_Ioc_eq_nhdsGT zero_lt_one]
        exact nhdsWithin_mono _ Ioc_subset_Icc_self
      filter_upwards [hle ((hc 0 (left_mem_Icc.2 zero_le_one)).preimage_mem_nhdsWithin
        (h0.symm ▸ hU)), Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with s hs hs'
      refine ⟨hs, (h.curve l).interior _ ?_⟩
      rw [hl]
      exact endInto_mem_Ioo ⟨hs'.1, hs'.2.le⟩
    obtain ⟨ε, hε, hall⟩ : ∃ ε > (0 : ℝ), ∀ s ∈ Ioo 0 ε, ∀ s' ∈ Ioo 0 ε,
        (‖extChartAt (𝓡∂ 2) q (H (unitTime u) (γ i (endInto b s))) - extChartAt (𝓡∂ 2) q q‖ =
            ‖extChartAt (𝓡∂ 2) q (γ i (endInto b s)) - extChartAt (𝓡∂ 2) q q‖ ∧
          ‖extChartAt (𝓡∂ 2) q (H (unitTime u) (γ j (endInto b' s'))) - extChartAt (𝓡∂ 2) q q‖ =
            ‖extChartAt (𝓡∂ 2) q (γ j (endInto b' s')) - extChartAt (𝓡∂ 2) q q‖) ∧
        (‖extChartAt (𝓡∂ 2) q (γ i (endInto b s)) - extChartAt (𝓡∂ 2) q q‖ =
            ‖extChartAt (𝓡∂ 2) q (γ j (endInto b' s')) - extChartAt (𝓡∂ 2) q q‖ →
          (IsPositivePair (o.toFun q)
              (extChartAt (𝓡∂ 2) q (γ i (endInto b s)) - extChartAt (𝓡∂ 2) q q)
              (extChartAt (𝓡∂ 2) q (γ j (endInto b' s')) - extChartAt (𝓡∂ 2) q q) ↔
            IsPositivePair (o.toFun q)
              (extChartAt (𝓡∂ 2) q (H (unitTime u) (γ i (endInto b s))) - extChartAt (𝓡∂ 2) q q)
              (extChartAt (𝓡∂ 2) q (H (unitTime u) (γ j (endInto b' s'))) -
                extChartAt (𝓡∂ 2) q q))) := by
      by_cases hqp : q = p
      · subst hqp
        obtain ⟨N, hN, hpos⟩ := hd.positive (o.toFun q)
        obtain ⟨ε, hε, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
          ((hnear i b hi hqi N hN).and (hnear j b' hj hqj N hN))
        refine ⟨ε, hε, fun s hs s' hs' => ?_⟩
        obtain ⟨hy, hyi⟩ := (hsub hs).1
        obtain ⟨hy', hyi'⟩ := (hsub hs').2
        exact ⟨⟨(hpos _ _ hy _ hy').1, (hpos _ _ hy' _ hy).1⟩, (hpos _ _ hy _ hy').2 hyi hyi'⟩
      · have hfix : ∀ (l : Fin k) (c : Bool), a l = true → γ l (endParam c) = q →
            ∀ᶠ s in 𝓝[>] (0 : ℝ), H (unitTime u) (γ l (endInto c s)) = γ l (endInto c s) :=
          fun l c hl hlq => by
            have hev := hd.eventually_eq_of_ne (x := (l, c)) hl (hlq.symm ▸ hqp)
            have ht : Tendsto (endInto c) (𝓝[>] (0 : ℝ)) (𝓝[Icc 0 1] endParam c) := by
              refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
              · rw [← endInto_zero c]
                exact (contDiff_endInto c).continuous.continuousAt.tendsto.mono_left
                  nhdsWithin_le_nhds
              · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
                exact endInto_mem_Icc c (Ioo_subset_Icc_self hs)
            exact (ht.eventually hev).mono fun s hs => hs _
        obtain ⟨ε, hε, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
          ((hfix i b hi hqi).and (hfix j b' hj hqj))
        refine ⟨ε, hε, fun s hs s' hs' => ?_⟩
        rw [(hsub hs).1, (hsub hs').2]
        exact ⟨⟨rfl, rfl⟩, fun _ => Iff.rfl⟩
    refine isClockwiseAt_iff hε fun s hs s' hs' => ?_
    obtain ⟨⟨h1, h2⟩, h3⟩ := hall s hs s' hs'
    simp only [shearCurve]
    exact ⟨by rw [h1, h2], h3⟩
  rw [endPairExponent, endPairExponent]
  rw [key i j b b' hi hj hqi hqj, key j i b' b hj hi hqj hqi]

/-- **A shear keeps the exponent of the two ends of a curve.** -/
theorem selfExponent_eq (hd : IsShearAt S a γ p H d) (h : IsSimpleFamily S a γ)
    (o : Manifold.Orientation (𝓡∂ 2) S.carrier) (i : Fin k) (η : ℝ → ℝ) (u : ℝ) :
    selfExponent o (S.marked : Set S.carrier) (shearCurve H (γ i) u) η =
      selfExponent o (S.marked : Set S.carrier) (γ i) η := by
  cases hi : a i
  · have : shearCurve H (γ i) u = γ i := funext fun t => hd.apply_loop hi _ t
    rw [this]
  · have h0 : shearCurve H (γ i) u 0 = γ i 0 := hd.fixed _ _ ((h.curve i).end_mem hi false)
    have h1 : shearCurve H (γ i) u 1 = γ i 1 := hd.fixed _ _ ((h.curve i).end_mem hi true)
    rw [selfExponent, selfExponent, h0, h1]
    by_cases hc : γ i 0 ∈ (S.marked : Set S.carrier) ∧ γ i 1 = γ i 0
    · have e0 : γ i (endParam false) = γ i 0 := rfl
      have e1 : γ i (endParam true) = γ i 0 := hc.2
      rw [if_pos hc, if_pos hc,
        hd.endPairExponent_eq h o (q := γ i 0) (b := false) (b' := true) hi hi e0 e1,
        hd.endPairExponent_eq h o (q := γ i 0) (b := true) (b' := false) hi hi e1 e0]
    · rw [if_neg hc, if_neg hc]

/-- **A shear keeps the exponent of the ends of two curves.** -/
theorem crossExponent_eq (hd : IsShearAt S a γ p H d) (hS : S.BoundaryMarked)
    (h : IsSimpleFamily S a γ) (o : Manifold.Orientation (𝓡∂ 2) S.carrier) (i j : Fin k) (u : ℝ) :
    crossExponent o (S.marked : Set S.carrier) (shearCurve H (γ i) u) (shearCurve H (γ j) u) =
      crossExponent o (S.marked : Set S.carrier) (γ i) (γ j) := by
  have hval : ∀ l c, endGerm (shearCurve H (γ l) u) c 0 = endGerm (γ l) c 0 := fun l c => by
    simp only [endGerm_eq_endInto]
    exact hd.shearCurve_endInto_zero h l c u
  have harc : ∀ l c, endGerm (γ l) c 0 ∈ (S.marked : Set S.carrier) →
      a l = true ∧ γ l (endParam c) = endGerm (γ l) c 0 := fun l c hm => by
    simp only [endGerm_eq_endInto, endInto_zero] at hm ⊢
    simp only [and_true]
    cases hl : a l
    · refine absurd hm ((h.curve l).notMem_marked hS ?_)
      rw [hl]
      trivial
    · rfl
  rw [crossExponent, crossExponent]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
  rw [hval i b, hval j b']
  by_cases hc : endGerm (γ i) b 0 ∈ (S.marked : Set S.carrier) ∧
      endGerm (γ i) b 0 = endGerm (γ j) b' 0
  · rw [if_pos hc, if_pos hc]
    obtain ⟨hi, hqi⟩ := harc i b hc.1
    obtain ⟨hj, hqj⟩ := harc j b' (hc.2 ▸ hc.1)
    exact hd.endPairExponent_eq h o hi hj hqi (hqj.trans hc.2.symm) u
  · rw [if_neg hc, if_neg hc]

end IsShearAt

end Canon.MarkedSurface

end
