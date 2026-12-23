/-
Moving slices in general position inside a column that avoid a kind of triple points.
-/
import Canon.FoamCategories.Ball.Proofs.InsideChanges
import Canon.FoamCategories.Ball.Proofs.InsideShift
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.SlabAgreement
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.FineOfMorse

/-!
# Shifts inside a column that keep the avoided triple points away

A moving link that avoids a closed kind of triple points still does after a small shift.  So if a
fine surface is changed inside a column to one whose slices avoid such triple points, it can be
changed there to a fine one whose slices have in the column one event at a time and avoid them.

## Main results

* `FloerLinks.InsideShift.exists_pos_familyAvoids_image`: avoiding is stable.
* `FloerLinks.InsideShift.exists_isFine_avoiding`: **fine changes that avoid triple points.**
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace FloerLinks.InsideShift

open Canon Canon.LinkCobordism
open CyclicThird (FamilyAvoids)

variable {F : CurveFamily} {Bad : ℝ → ℝ → ℝ → Prop}

/-- Projections and heights that are with their velocities closer than `ε` to those of the moving
link. -/
private def IsClose (F : CurveFamily) (ε : ℝ) (g g' : Fin F.numComponents → ℝ × ℝ → ℝ × ℝ)
    (k : Fin F.numComponents → ℝ × ℝ → ℝ) : Prop :=
  (∀ i τ t, HasDerivAt (fun u => g i (τ, u)) (g' i (τ, t)) t) ∧
    (∀ i τ t (m : ℤ), g i (τ, t + m) = g i (τ, t)) ∧
    ∀ i, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t, ‖g i (τ, t) - F.plane i (τ, t)‖ ≤ ε ∧
      ‖g' i (τ, t) - partialParam (F.plane i) (τ, t)‖ ≤ ε ∧ |k i (τ, t) - F.height i (τ, t)| ≤ ε

/-- Near a pair at one parameter close projections are injective. -/
private theorem eventually_not_meet (hav : FamilyAvoids Bad F) {i j : Fin F.numComponents}
    {τ₀ t₀ u₀ : ℝ} (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1) (hsame : SameParam (i, t₀) (j, u₀)) :
    ∀ᶠ z : ℝ × ℝ × ℝ × ℝ in 𝓝 (0, τ₀, t₀, u₀), z.2.1 ∈ Icc (0 : ℝ) 1 → ∀ g g' k,
      IsClose F z.1 g g' k → ¬ SameParam (i, z.2.2.1) (j, z.2.2.2) →
        g i (z.2.1, z.2.2.1) ≠ g j (z.2.1, z.2.2.2) := by
  obtain ⟨rfl, m, hm⟩ := hsame
  set v := partialParam (F.plane i) (τ₀, t₀) with hv
  set φ : ℝ × ℝ × ℝ → ℝ := fun w => v.1 * (partialParam (F.plane i) (w.2.1, w.2.2)).1 +
    v.2 * (partialParam (F.plane i) (w.2.1, w.2.2)).2 - (|v.1| + |v.2|) * w.1 with hφ
  have hc : Continuous φ := by
    have := (contDiff_partialParam (F.contDiff_plane i)).continuous
    fun_prop
  have h0 : 0 < φ (0, τ₀, t₀) := by
    have hne : v ≠ 0 := (hav τ₀ hτ₀).1 i t₀
    simp only [hφ, ← hv, mul_zero, sub_zero]
    exact (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)).lt_of_ne fun e => hne <| by
      obtain ⟨e₁, e₂⟩ :=
        (add_eq_zero_iff_of_nonneg (mul_self_nonneg _) (mul_self_nonneg _)).1 e.symm
      exact Prod.ext (mul_self_eq_zero.1 e₁) (mul_self_eq_zero.1 e₂)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (hc.continuousAt.eventually (lt_mem_nhds h0))
  filter_upwards [prod_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ)
    (prod_mem_nhds (Metric.ball_mem_nhds τ₀ hδ) (prod_mem_nhds
      (Metric.ball_mem_nhds t₀ hδ) (Metric.ball_mem_nhds u₀ hδ)))] with
    ⟨η, τ, t, u⟩ ⟨hη, hτ, ht, hu⟩ hτI g g' k hclose hne he
  obtain ⟨hder, hper, hbd⟩ := hclose
  dsimp only at hη hτ ht hu hτI hne he hbd ⊢
  have hu' : u - m ∈ Metric.ball t₀ δ := by
    simp only at hm
    rw [Metric.mem_ball, Real.dist_eq] at hu ⊢
    rwa [show u - m - t₀ = u - u₀ by rw [hm]; ring]
  have hmono : StrictMonoOn (fun w => v.1 * (g i (τ, w)).1 + v.2 * (g i (τ, w)).2)
      (Metric.ball t₀ δ) := by
    have hd : ∀ w, HasDerivAt (fun w => v.1 * (g i (τ, w)).1 + v.2 * (g i (τ, w)).2)
        (v.1 * (g' i (τ, w)).1 + v.2 * (g' i (τ, w)).2) w := fun w =>
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt w
        (hder i τ w)).const_mul v.1).add
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt w
        (hder i τ w)).const_mul v.2)
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_ball t₀ δ)
      (fun w _ => (hd w).continuousAt.continuousWithinAt) (fun w _ => (hd w).hasDerivWithinAt)
      fun w hw => ?_
    have hpos := hball (y := (η, τ, w)) (by
      simp only [Prod.dist_eq]
      exact max_lt hη (max_lt hτ ((interior_subset hw : w ∈ Metric.ball t₀ δ))))
    have hb := (hbd i τ hτI w).2.1
    rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs, Prod.fst_sub,
      Prod.snd_sub] at hb
    simp only [hφ] at hpos
    have h₁ := neg_abs_le (v.1 * ((g' i (τ, w)).1 - (partialParam (F.plane i) (τ, w)).1))
    have h₂ := neg_abs_le (v.2 * ((g' i (τ, w)).2 - (partialParam (F.plane i) (τ, w)).2))
    rw [abs_mul] at h₁ h₂
    have h₃ := mul_le_mul_of_nonneg_left hb.1 (abs_nonneg v.1)
    have h₄ := mul_le_mul_of_nonneg_left hb.2 (abs_nonneg v.2)
    nlinarith
  refine hne ⟨rfl, m, ?_⟩
  have := hmono.injOn ht hu' (by
    rw [he, show g i (τ, u) = g i (τ, u - m) by rw [← hper i τ (u - m) m, sub_add_cancel]])
  dsimp only
  linarith

/-- **Avoiding a closed kind of triple points is stable.** -/
private theorem exists_pos_avoids (hBad : IsClosed {x : ℝ × ℝ × ℝ | Bad x.1 x.2.1 x.2.2})
    (hav : FamilyAvoids Bad F) :
    ∃ ε > 0, ∀ g g' k, IsClose F ε g g' k → ∀ s ∈ Icc (0 : ℝ) 1,
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, g' i (s, t) ≠ 0) ∧
      ∀ i j l, ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1,
        ¬ SameParam (i, t) (j, u) → ¬ SameParam (j, u) (l, w) →
        g i (s, t) = g j (s, u) → g j (s, u) = g l (s, w) →
        k j (s, u) < k i (s, t) → k l (s, w) < k j (s, u) →
        ¬ Bad (Link.planeCross (g' i (s, t)) (g' j (s, u)))
          (Link.planeCross (g' i (s, t)) (g' l (s, w)))
          (Link.planeCross (g' j (s, u)) (g' l (s, w))) := by
  have hpl : ∀ i, Continuous (F.plane i) := fun i => (F.contDiff_plane i).continuous
  have hvel : ∀ i, Continuous (partialParam (F.plane i)) := fun i =>
    (contDiff_partialParam (F.contDiff_plane i)).continuous
  have hht : ∀ i, Continuous (F.height i) := fun i => (F.contDiff_height i).continuous
  have himm : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      z.1 ∈ Icc (0 : ℝ) 1 → ∀ g g' k, IsClose F η g g' k → g' i z ≠ 0 := by
    refine eventually_all.2 fun i =>
      (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun z hz => ?_
    have hc : Continuous fun w : ℝ × ℝ × ℝ => ‖partialParam (F.plane i) w.2‖ - w.1 := by
      have := hvel i
      fun_prop
    have h0 : (0 : ℝ) < ‖partialParam (F.plane i) z‖ - 0 := by
      simpa using (hav z.1 hz.1).1 i z.2
    filter_upwards [(hc.continuousAt (x := ((0 : ℝ), z))).eventually (lt_mem_nhds h0)]
      with w hw hwI g g' k hclose h
    have := (hclose.2.2 i w.2.1 hwI w.2.2).2.1
    rw [h, zero_sub, norm_neg] at this
    linarith
  have htriple : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ i j l,
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        z.1 ∈ Icc (0 : ℝ) 1 → ∀ g g' k, IsClose F η g g' k →
        ¬ SameParam (i, z.2.1) (j, z.2.2.1) → ¬ SameParam (j, z.2.2.1) (l, z.2.2.2) →
        g i (z.1, z.2.1) = g j (z.1, z.2.2.1) → g j (z.1, z.2.2.1) = g l (z.1, z.2.2.2) →
        k j (z.1, z.2.2.1) < k i (z.1, z.2.1) → k l (z.1, z.2.2.2) < k j (z.1, z.2.2.1) →
        ¬ Bad (Link.planeCross (g' i (z.1, z.2.1)) (g' j (z.1, z.2.2.1)))
          (Link.planeCross (g' i (z.1, z.2.1)) (g' l (z.1, z.2.2.2)))
          (Link.planeCross (g' j (z.1, z.2.2.1)) (g' l (z.1, z.2.2.2))) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun l =>
      (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod
        isCompact_Icc))).eventually_forall_of_forall_eventually fun z hz => ?_
    obtain ⟨τ, t, u, w⟩ := z
    have hτ : τ ∈ Icc (0 : ℝ) 1 := hz.1
    -- pairs at one parameter
    by_cases hij : SameParam (i, t) (j, u)
    · have hcont : Tendsto (fun q : ℝ × ℝ × ℝ × ℝ × ℝ => (q.1, q.2.1, q.2.2.1, q.2.2.2.1))
          (𝓝 (0, τ, t, u, w)) (𝓝 (0, τ, t, u)) :=
        (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ × ℝ × ℝ =>
          (q.1, q.2.1, q.2.2.1, q.2.2.2.1)).tendsto _
      exact (hcont.eventually (eventually_not_meet hav hτ hij)).mono
        fun q hq hI g g' k hc hne _ he => absurd he (hq hI g g' k hc hne)
    by_cases hjl : SameParam (j, u) (l, w)
    · have hcont : Tendsto (fun q : ℝ × ℝ × ℝ × ℝ × ℝ => (q.1, q.2.1, q.2.2.2.1, q.2.2.2.2))
          (𝓝 (0, τ, t, u, w)) (𝓝 (0, τ, u, w)) :=
        (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ × ℝ × ℝ =>
          (q.1, q.2.1, q.2.2.2.1, q.2.2.2.2)).tendsto _
      exact (hcont.eventually (eventually_not_meet hav hτ hjl)).mono
        fun q hq hI g g' k hc _ hne _ he => absurd he (hq hI g g' k hc hne)
    -- otherwise the limit is no such triple
    set Φ : ℝ × ℝ × ℝ × ℝ → ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ × ℝ) ×
        ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) := fun q =>
      ((F.plane i (q.1, q.2.1), F.plane j (q.1, q.2.2.1), F.plane l (q.1, q.2.2.2)),
        (F.height i (q.1, q.2.1), F.height j (q.1, q.2.2.1), F.height l (q.1, q.2.2.2)),
        (partialParam (F.plane i) (q.1, q.2.1), partialParam (F.plane j) (q.1, q.2.2.1),
          partialParam (F.plane l) (q.1, q.2.2.2))) with hΦ
    have hΦc : Continuous Φ := by
      have := hpl i; have := hpl j; have := hpl l
      have := hvel i; have := hvel j; have := hvel l
      have := hht i; have := hht j; have := hht l
      fun_prop
    set O : Set (((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ × ℝ) ×
        ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) :=
      {y | ¬ (y.1.1 = y.1.2.1 ∧ y.1.2.1 = y.1.2.2 ∧ y.2.1.2.1 ≤ y.2.1.1 ∧ y.2.1.2.2 ≤ y.2.1.2.1 ∧
        (Link.planeCross y.2.2.1 y.2.2.2.1, Link.planeCross y.2.2.1 y.2.2.2.2,
          Link.planeCross y.2.2.2.1 y.2.2.2.2) ∈ {x : ℝ × ℝ × ℝ | Bad x.1 x.2.1 x.2.2})} with hO
    have hOo : IsOpen O := by
      have hcl : IsClosed {y : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ × ℝ) ×
          ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) | y.1.1 = y.1.2.1 ∧ y.1.2.1 = y.1.2.2 ∧
            y.2.1.2.1 ≤ y.2.1.1 ∧ y.2.1.2.2 ≤ y.2.1.2.1 ∧
            (Link.planeCross y.2.2.1 y.2.2.2.1, Link.planeCross y.2.2.1 y.2.2.2.2,
              Link.planeCross y.2.2.2.1 y.2.2.2.2) ∈ {x : ℝ × ℝ × ℝ | Bad x.1 x.2.1 x.2.2}} :=
        IsClosed.inter (isClosed_eq (by fun_prop) (by fun_prop))
          (IsClosed.inter (isClosed_eq (by fun_prop) (by fun_prop))
            (IsClosed.inter (isClosed_le (α := ℝ) (by fun_prop) (by fun_prop))
              (IsClosed.inter (isClosed_le (α := ℝ) (by fun_prop) (by fun_prop))
                (hBad.preimage (by unfold Link.planeCross; fun_prop)))))
      exact hcl.isOpen_compl
    have hmem : Φ (τ, t, u, w) ∈ O := fun ⟨h₁, h₂, h₃, h₄, h₅⟩ => by
      have hm₁ : F.IsMeeting τ (i, t) (j, u) := ⟨h₁, hij⟩
      have hm₂ : F.IsMeeting τ (j, u) (l, w) := ⟨h₂, hjl⟩
      exact (hav τ hτ).2 (i, t) (j, u) (l, w) hm₁ hm₂
        (h₃.lt_of_ne (CurveFamily.height_ne_of_isMeeting hτ hm₁).symm)
        (h₄.lt_of_ne (CurveFamily.height_ne_of_isMeeting hτ hm₂).symm) h₅
    obtain ⟨ρ, hρ, hρO⟩ := Metric.isOpen_iff.1 hOo _ hmem
    filter_upwards [prod_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) (half_pos hρ))
      (hΦc.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ (half_pos hρ)))] with
      ⟨η, τ', t', u', w'⟩ ⟨hη, hnear⟩ hI g g' k hclose _ _ e₁ e₂ z₁ z₂ hbad
    dsimp only at hI e₁ e₂ z₁ z₂ hbad
    obtain ⟨hi, hi', hi''⟩ := hclose.2.2 i τ' hI t'
    obtain ⟨hj, hj', hj''⟩ := hclose.2.2 j τ' hI u'
    obtain ⟨hl, hl', hl''⟩ := hclose.2.2 l τ' hI w'
    have hηρ : η < ρ / 2 := (le_abs_self η).trans_lt (by
      simpa [Metric.mem_ball, Real.dist_eq] using hη)
    have hin : ((g i (τ', t'), g j (τ', u'), g l (τ', w')),
        (k i (τ', t'), k j (τ', u'), k l (τ', w')),
        (g' i (τ', t'), g' j (τ', u'), g' l (τ', w'))) ∈ O := by
      refine hρO (Metric.mem_ball.2 ((dist_triangle _ (Φ (τ', t', u', w')) _).trans_lt ?_))
      have hd : dist ((g i (τ', t'), g j (τ', u'), g l (τ', w')),
          (k i (τ', t'), k j (τ', u'), k l (τ', w')),
          (g' i (τ', t'), g' j (τ', u'), g' l (τ', w'))) (Φ (τ', t', u', w')) ≤ η := by
        simp only [hΦ, max_le_iff, dist_eq_norm, Prod.fst_sub, Prod.snd_sub,
          Real.norm_eq_abs, Prod.norm_def] at *
        refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> assumption
      have hn : dist (Φ (τ', t', u', w')) (Φ (τ, t, u, w)) < ρ / 2 := hnear
      linarith
    exact hin ⟨e₁, e₂, z₁.le, z₂.le, hbad⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (himm.and htriple)
  refine ⟨ε / 2, half_pos hε, fun g g' k hclose s hs => ?_⟩
  obtain ⟨h₁, h₂⟩ := hball (y := ε / 2) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith)
  exact ⟨fun i t ht => h₁ i (s, t) ⟨hs, ht⟩ hs g g' k hclose,
    fun i j l t ht u hu w hw => h₂ i j l (s, t, u, w) ⟨hs, ht, hu, hw⟩ hs g g' k hclose⟩

/-- **Avoiding is kept by small shifts of space-time that keep the times.** -/
theorem exists_pos_familyAvoids_image (a b : ℝ)
    (hBad : IsClosed {x : ℝ × ℝ × ℝ | Bad x.1 x.2.1 x.2.2}) (hav : FamilyAvoids Bad F) :
    ∃ ε > 0, ∀ v, IsSmallShift ε v → ∀ (e : SpaceTime ≃ SpaceTime) (he : ContDiff ℝ ∞ e)
      (he' : Differentiable ℝ e.symm) (hsnd : ∀ p, (e p).2 = p.2), (∀ p, e p = p + v p) →
      FamilyAvoids Bad (F.image a b he he' hsnd) := by
  obtain ⟨ε, hε, hgood⟩ := exists_pos_avoids hBad hav
  obtain ⟨M, hM⟩ : ∃ M, ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ‖partialParam (F.spaceTimePoint a b i) z‖ ≤ M := by
    choose M hM using fun i => (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (contDiff_partialParam (F.contDiff_spaceTimePoint a b i)).continuous.continuousOn
      (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    obtain ⟨N, hN⟩ := (Set.finite_range M).bddAbove
    exact ⟨N, fun i z hz => (hM i z hz).trans (hN ⟨i, rfl⟩)⟩
  refine ⟨ε / max M 1, by positivity, fun v hv e he he' hsnd hev => ?_⟩
  set G := F.image a b he he' hsnd
  have hηε : ε / max M 1 ≤ ε := div_le_self hε.le (le_max_right _ _)
  have hcoord : ∀ (p : SpaceTime) k, |p.1 k| ≤ ‖p‖ := fun p k =>
    ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le p.1 k)).trans (norm_fst_le p)
  have hsh : ∀ p : SpaceTime, ‖shadowPoint p‖ ≤ ‖p‖ := fun p => by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (hcoord p 0) (hcoord p 1)
  have hlin : ∀ p q : SpaceTime, shadowPoint (p + q) = shadowPoint p + shadowPoint q :=
    fun p q => by
    simp [shadowPoint]
  have hclose : IsClose F ε G.plane (fun i => partialParam (G.plane i)) G.height := by
    refine ⟨fun i τ t => G.hasDerivAt_plane i τ t, fun i τ t m => G.plane_add_int i τ t m,
      fun (i : Fin F.numComponents) τ hτ t => ⟨?_, ?_, ?_⟩⟩
    · show ‖shadowPoint (e (F.spaceTimePoint a b i (τ, t))) - _‖ ≤ ε
      rw [hev, hlin, F.shadowPoint_spaceTimePoint, add_sub_cancel_left]
      exact ((hsh _).trans (hv.norm_le _)).trans hηε
    · obtain ⟨t₀, k, ht₀, rfl⟩ : ∃ (t₀ : ℝ) (k : ℤ), t₀ ∈ Icc (0 : ℝ) 1 ∧ t = t₀ + k :=
        ⟨Int.fract t, ⌊t⌋, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
          (Int.fract_add_floor t).symm⟩
      beta_reduce
      rw [show partialParam (G.plane i) (τ, t₀ + k) = partialParam (G.plane i) (τ, t₀) from
        G.partialParam_add_int i τ t₀ k, F.partialParam_add_int]
      have hC := F.contDiff_spaceTimePoint a b i
      have hd := hasDerivAt_param (hC.differentiable (by simp) (τ, t₀))
      have hπ : HasDerivAt (fun u => G.plane i (τ, u))
          (partialParam (F.plane i) (τ, t₀) + shadowPoint (fderiv ℝ v
            (F.spaceTimePoint a b i (τ, t₀)) (partialParam (F.spaceTimePoint a b i) (τ, t₀))))
          t₀ := by
        have h₁ := (hv.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t₀ hd
        have h₂ := (shadowCLM.hasFDerivAt.comp_hasDerivAt t₀ h₁)
        refine ((F.hasDerivAt_plane i τ t₀).add h₂).congr_of_eventuallyEq
          (Eventually.of_forall fun u => ?_)
        show shadowPoint (e _) = _
        rw [hev, hlin, F.shadowPoint_spaceTimePoint]
        rfl
      rw [(G.hasDerivAt_plane i τ t₀).unique hπ, add_sub_cancel_left]
      refine (hsh _).trans (((fderiv ℝ v _).le_opNorm _).trans ?_)
      calc _ ≤ ε / max M 1 * max M 1 := mul_le_mul (hv.norm_fderiv_le _)
            ((hM i _ ⟨hτ, ht₀⟩).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
        _ = ε := div_mul_cancel₀ _ (by positivity)
    · show |(e (F.spaceTimePoint a b i (τ, t))).1 2 - _| ≤ ε
      rw [hev]
      have : (F.spaceTimePoint a b i (τ, t) + v (F.spaceTimePoint a b i (τ, t))).1 2 -
          F.height i (τ, t) = (v (F.spaceTimePoint a b i (τ, t))).1 2 := by
        simp [CurveFamily.spaceTimePoint]
      rw [this]
      exact ((hcoord _ 2).trans (hv.norm_le _)).trans hηε
  intro s hs
  obtain ⟨hi, htri⟩ := hgood _ _ _ hclose s hs
  have hred : ∀ x : Fin F.numComponents × ℝ, ∃ x' : Fin F.numComponents × ℝ,
      SameParam x' x ∧ x'.2 ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨(x.1, Int.fract x.2), ⟨rfl, ⌊x.2⌋, (Int.fract_add_floor x.2).symm⟩,
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩
  refine ⟨fun (i : Fin F.numComponents) u => ?_,
    fun (x y z : Fin F.numComponents × ℝ) hxy hyz h₁ h₂ => ?_⟩
  · obtain ⟨x', hx', hmem⟩ := hred (i, u)
    rw [CurveFamily.partialParam_eq_of_sameParam (F := G) hx' s]
    exact hi x'.1 x'.2 hmem
  · obtain ⟨⟨i, t⟩, hx, ht⟩ := hred x
    obtain ⟨⟨j, u⟩, hy, hu⟩ := hred y
    obtain ⟨⟨l, w⟩, hz, hw⟩ := hred z
    have m₁ := hxy.congr hx.symm hy.symm
    have m₂ := hyz.congr hy.symm hz.symm
    rw [CurveFamily.height_eq_of_sameParam (F := G) hx s,
      CurveFamily.height_eq_of_sameParam (F := G) hy s] at h₁
    rw [CurveFamily.height_eq_of_sameParam (F := G) hy s,
      CurveFamily.height_eq_of_sameParam (F := G) hz s] at h₂
    rw [CurveFamily.cross_eq_of_sameParam (F := G) hx hy s,
      CurveFamily.cross_eq_of_sameParam (F := G) hx hz s,
      CurveFamily.cross_eq_of_sameParam (F := G) hy hz s]
    exact htri i j l t ht u hu w hw m₁.2 m₂.2 m₁.1 m₂.1 h₁ h₂

/-- **Fine changes that avoid triple points.**  A change of a fine surface inside a column, whose
slices avoid a closed kind of triple points, can be replaced by a fine one whose slices have one
event at a time there and avoid them. -/
theorem exists_isFine_avoiding {L₀ L₁ : Link} {T S : LinkCobordism L₀ L₁} {c : ℝ × ℝ}
    {r r' a a' b b' : ℝ} (hBad : IsClosed {x : ℝ × ℝ × ℝ | Bad x.1 x.2.1 x.2.2})
    (hfine : T.IsFine) (hcol : T.IsColumn c r a b) (hr₀ : 0 ≤ r') (hr : r' < r) (ha : a ≤ a')
    (hb : b' ≤ b) (hout : ∀ τ ∈ Icc a b, T.IsGenericOver τ (openRoundDisc c r')ᶜ)
    (hag : AgreeOutsideColumn T S c r' a' b') (hF : S.IsSliceFamily a b F)
    (hav : FamilyAvoids Bad F) :
    ∃ (T' : LinkCobordism L₀ L₁) (G : CurveFamily), T'.IsFine ∧
      AgreeOutsideColumn T T' c r a b ∧ T'.IsSliceFamily a b G ∧ FamilyAvoids Bad G ∧
      ∀ s, ∀ hs : s ∈ Ioo (0 : ℝ) 1, (G.link (Ioo_subset_Icc_self hs)).IsGeneric ∨
        (∃ x, G.IsCuspAt s x) ∨ (∃ x y, G.IsTangencyAt s x y) ∨
          ∃ x y z, G.IsTripleAt s x y z := by
  have hagS := hag.mono hr₀ hr.le ha hb
  have hoff : AgreeOn T S (openRoundDisc c r')ᶜ univ := fun p u v _ hs => hag p u v (.inr hs)
  obtain ⟨ε, hε, hstable⟩ := exists_pos_familyAvoids_image a b hBad hav
  obtain ⟨v, T', e, he, he', hsnd, hv, hev, -, -, hcol', hframes, hG, hevent⟩ :=
    exists_insideShift (hagS.isColumn hcol) hr₀ hr
      (fun τ hτ => hoff.isGenericOver (hout τ hτ) (mem_univ τ) fun x hx => hx) hF hε
  have hagT : AgreeOutsideColumn T T' c r a b := hagS.trans fun p u w hp => hframes p u w hp
  refine ⟨T', F.image a b he he' hsnd, ?_, hagT, hG, hstable v hv e he he' hsnd hev, hevent⟩
  have hlen : 0 < b - a := sub_pos.2 hcol.lt
  -- outside the column nothing changes
  have hslab : ∀ {t}, t ∉ Icc a b → ∃ l l', t ∈ Ioo l l' ∧
      ∀ p u w, p.2 ∈ Ioo l l' → (T.IsPositiveFrame p u w ↔ T'.IsPositiveFrame p u w) :=
    fun {t} ht => by
    rcases not_and_or.1 ht with h | h <;> rw [not_le] at h
    · exact ⟨t - 1, a, ⟨by linarith, h⟩,
        fun p u w hp => hagT p u w (.inl fun hq => lt_asymm hp.2 hq.1)⟩
    · exact ⟨b, t + 1, ⟨h, by linarith⟩,
        fun p u w hp => hagT p u w (.inl fun hq => lt_asymm hp.1 hq.2)⟩
  -- inside it the singular times are isolated events
  have hinside : ∀ t ∈ Icc a b, (T'.IsGenericOver t univ ∨ T'.IsEventTime t) ∧
      ∀ᶠ σ in 𝓝[≠] t, T'.IsGenericOver σ univ := by
    intro t ht
    by_cases hg : T'.IsGenericOver t univ
    · exact ⟨.inl hg, eventually_nhdsWithin_of_eventually_nhds (hg.eventually isClosed_univ)⟩
    set s := (t - a) / (b - a) with hsdef
    have hts : a + s * (b - a) = t := by rw [hsdef, div_mul_cancel₀ _ hlen.ne']; ring
    have hs : s ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨div_pos (sub_pos.2 (ht.1.lt_of_ne fun e => hg (e ▸ hcol'.generic_start))) hlen, ?_⟩
      rw [div_lt_one hlen]
      linarith [ht.2.lt_of_ne fun e => hg (e ▸ hcol'.generic_end)]
    rcases hevent s hs with hgen | hev'
    · exact absurd (hts ▸ hG.isGenericOver_of_isGeneric _ hgen) hg
    refine ⟨.inr (.inr ⟨a, b, _, s, hG, hs, hts, hev'⟩), ?_⟩
    have hmap : Tendsto (fun σ => (σ - a) / (b - a)) (𝓝[≠] t) (𝓝[≠] s) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((by fun_prop : Continuous fun σ : ℝ => (σ - a) / (b - a)).tendsto' t s rfl).mono_left
          nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun σ hσ e => hσ (by
          simp only [mem_singleton_iff, hsdef] at e ⊢
          have := congrArg (· * (b - a)) e
          simp only [div_mul_cancel₀ _ hlen.ne'] at this
          linarith))
    filter_upwards [hmap.eventually (CurveFamily.eventually_isGeneric_of_event hs hev'),
      hmap.eventually (eventually_nhdsWithin_of_eventually_nhds
        (eventually_mem_set.2 (Icc_mem_nhds hs.1 hs.2)))] with σ hσ hσI
    have := hG.isGenericOver_of_isGeneric hσI (hσ hσI)
    rwa [div_mul_cancel₀ _ hlen.ne', add_sub_cancel] at this
  obtain ⟨J, -, hJ⟩ := (isCompact_Icc (a := a) (b := b)).elim_nhds_subcover
    (fun τ : ℝ => {σ | σ = τ ∨ T'.IsGenericOver σ univ}) fun τ hτ =>
      (eventually_nhdsWithin_iff.1 (hinside τ hτ).2).mono fun σ hσ => or_iff_not_imp_left.2 hσ
  refine ⟨?_, ?_, (J.finite_toSet.union hfine.finite).subset fun t ht => ?_, fun t ht hng => ?_⟩
  · exact (hagT.agreeOn_univ fun h => (hcol.subset ⟨le_rfl, hcol.lt.le⟩).1.not_gt h.1).isGenericOver
      hfine.generic_zero ⟨le_rfl, le_rfl⟩ fun x _ => mem_univ x
  · exact (hagT.agreeOn_univ fun h => (hcol.subset ⟨hcol.lt.le, le_rfl⟩).2.not_gt h.2).isGenericOver
      hfine.generic_one ⟨le_rfl, le_rfl⟩ fun x _ => mem_univ x
  · by_cases htab : t ∈ Icc a b
    · obtain ⟨τ, hτJ, hτt⟩ := mem_iUnion₂.1 (hJ htab)
      rcases hτt with rfl | hg
      exacts [.inl hτJ, absurd hg ht.2]
    · obtain ⟨l, l', htl, hfr⟩ := hslab htab
      exact .inr ⟨ht.1, fun hg => ht.2 (isGenericOver_of_slab hfr htl hg)⟩
  · by_cases htab : t ∈ Icc a b
    · exact (hinside t htab).1.resolve_left hng
    · obtain ⟨l, l', htl, hfr⟩ := hslab htab
      exact IsEventTime.congr hfr htl
        (hfine.event t ht fun hg => hng (isGenericOver_of_slab hfr htl hg))

end FloerLinks.InsideShift

end
