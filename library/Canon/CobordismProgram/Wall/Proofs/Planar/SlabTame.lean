import Canon.CobordismProgram.Wall.Proofs.Planar.SlabReading
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.NhdsWithin

/-!
# Slabs along a line that depend on a parameter

Values at finitely many levels that depend on a time and a parameter, pass zero only with a
derivative, in one direction at each time, and are positive at a lower set of levels, are read
along each interval, and between continuously moving ends off the zeros the walk read is locally
constant in the parameter.

## Main definitions

* `CobordismProgram.Walls.Planar.IsSlabCurve Ω w w'`: such values on a set of times and parameters.

## Main results

* `CobordismProgram.Walls.Planar.IsSlabCurve.isReadable`: the slabs are read along each interval.
* `CobordismProgram.Walls.Planar.IsSlabCurve.eventually_readBetween_eq`: the walk is locally
  constant.
-/

open Set Filter Topology CobordismLow.DimensionOne.Lists

noncomputable section

namespace CobordismProgram.Walls.Planar

/-- A function which passes zero only upwards stays positive. -/
theorem pos_of_forall_zero_deriv_pos {f f' : ℝ → ℝ} {y z : ℝ} (hyz : y ≤ z)
    (hd : ∀ x ∈ Icc y z, HasDerivAt f (f' x) x) (h : ∀ x ∈ Icc y z, f x = 0 → 0 < f' x)
    (hy : 0 < f y) : 0 < f z := by
  have hle : ∀ ⦃x⦄, x ∈ Icc y z → -f x ≤ (fun _ ↦ (0 : ℝ)) x :=
    image_le_of_deriv_right_lt_deriv_boundary' (f' := fun x ↦ -f' x) (B' := fun _ ↦ (0 : ℝ))
      (fun x hx ↦ (hd x hx).neg.continuousAt.continuousWithinAt)
      (fun x hx ↦ (hd x (Ico_subset_Icc_self hx)).neg.hasDerivWithinAt)
      (neg_nonpos.2 hy.le) continuousOn_const (fun x _ ↦ hasDerivWithinAt_const _ _ _)
      (fun x hx e ↦ neg_neg_of_pos (h x (Ico_subset_Icc_self hx) (neg_eq_zero.1 e)))
  refine (neg_nonpos.1 (hle (right_mem_Icc.2 hyz))).lt_of_ne fun e ↦ ?_
  have hlt : y < z := hyz.lt_of_ne fun e' ↦ hy.ne' ((congrArg f e').trans e.symm)
  have hs : ∀ᶠ x in 𝓝[<] z, 0 < slope f z x :=
    ((hd z (right_mem_Icc.2 hyz)).tendsto_slope.mono_left
      (nhdsWithin_mono _ fun x hx ↦ hx.ne)).eventually
      (eventually_gt_nhds (h z (right_mem_Icc.2 hyz) e.symm))
  obtain ⟨x, hsx, hxy, hxz⟩ := (hs.and (Ioo_mem_nhdsLT hlt)).exists
  rw [slope_def_field, ← e, sub_zero] at hsx
  have := mul_neg_of_pos_of_neg hsx (sub_neg.2 hxz)
  rw [div_mul_cancel₀ _ (sub_ne_zero.2 hxz.ne)] at this
  linarith [hle ⟨hxy.le, hxz.le⟩]

variable {P : Type*} [TopologicalSpace P] {k : ℕ} {Ω : Set (ℝ × P)}
  {w w' : ℝ × P → Fin (k + 1) → ℝ}

/-- Values at levels which pass zero with a derivative of one sign at each time and are positive
at a lower set of levels. -/
structure IsSlabCurve (Ω : Set (ℝ × P)) (w w' : ℝ × P → Fin (k + 1) → ℝ) : Prop where
  /-- The times and parameters considered form an open set. -/
  isOpen : IsOpen Ω
  /-- The values are continuous. -/
  continuousOn : ContinuousOn w Ω
  /-- The derivatives are continuous. -/
  continuousOn_deriv : ContinuousOn w' Ω
  /-- The derivatives along the times. -/
  hasDerivAt : ∀ q ∈ Ω, ∀ j, HasDerivAt (fun t ↦ w (t, q.2) j) (w' q j) q.1
  /-- The positive values form a lower set of levels. -/
  lower : ∀ q ∈ Ω, ∀ i j, i ≤ j → 0 < w q j → 0 < w q i
  /-- At each time the levels are passed in one direction, with a derivative. -/
  transverse : ∀ q ∈ Ω, ∃ ε : ℝ, ∀ j, w q j = 0 → 0 < ε * w' q j

/-- The slab at a parameter along the times. -/
def slabAt (w : ℝ × P → Fin (k + 1) → ℝ) (s : P) (t : ℝ) : ℕ := positiveCount (w (t, s))

omit [TopologicalSpace P] in
/-- The slab is a slab. -/
theorem slabAt_le (w : ℝ × P → Fin (k + 1) → ℝ) (s : P) (t : ℝ) : slabAt w s t ≤ k + 1 :=
  positiveCount_le _

/-- No level has the value zero. -/
def IsOffLevels (w : ℝ × P → Fin (k + 1) → ℝ) (q : ℝ × P) : Prop := ∀ j, w q j ≠ 0

/-- A time up to which the walk from a given one is read locally constantly. -/
def IsStableRead (w : ℝ × P → Fin (k + 1) → ℝ) (s₀ : P) (a b : ℝ) : Prop :=
  IsReadable (slabAt w s₀) a b ∧ ∀ᶠ s in 𝓝 s₀, IsReadable (slabAt w s) a b ∧
    readBetween k (slabAt w s) a b = readBetween k (slabAt w s₀) a b

namespace IsSlabCurve

variable (h : IsSlabCurve Ω w w')

include h in
/-- Near a time the slab moves in one direction, at all parameters nearby. -/
theorem exists_interval {q : ℝ × P} (hq : q ∈ Ω) :
    ∃ δ > 0, ∃ V ∈ 𝓝 q.2, Ioo (q.1 - δ) (q.1 + δ) ×ˢ V ⊆ Ω ∧
      ∀ s ∈ V, ∀ y z, y ≤ z → Icc y z ⊆ Ioo (q.1 - δ) (q.1 + δ) →
        MonotoneOn (slabAt w s) (Icc y z) ∨ AntitoneOn (slabAt w s) (Icc y z) := by
  obtain ⟨ε, hε⟩ := h.transverse q hq
  have hG : ∀ᶠ x in 𝓝 q, x ∈ Ω ∧ ∀ j, w x j = 0 → 0 < ε * w' x j := by
    refine (h.isOpen.eventually_mem hq).and (eventually_all.2 fun j ↦ ?_)
    have hw := (continuous_apply j).continuousAt.comp (h.continuousOn.continuousAt
        (h.isOpen.mem_nhds hq))
    by_cases hj : w q j = 0
    · have hw' := ((continuous_apply j).continuousAt.comp
        (h.continuousOn_deriv.continuousAt (h.isOpen.mem_nhds hq))).const_mul ε
      filter_upwards [hw'.eventually (eventually_gt_nhds (hε j hj))] with x hx _ using hx
    · filter_upwards [hw.eventually_ne hj] with x hx hx0 using absurd hx0 hx
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hG
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hU
  rw [Real.ball_eq_Ioo] at hball
  refine ⟨δ, hδ, V, hV, fun x hx ↦ (hUV ⟨hball hx.1, hx.2⟩).1, fun s hs y z hyz hsub ↦ ?_⟩
  have hd : ∀ x ∈ Icc y z, ∀ j, HasDerivAt (fun t ↦ w (t, s) j) (w' (x, s) j) x := fun x hx ↦
    h.hasDerivAt (x, s) (hUV ⟨hball (hsub hx), hs⟩).1
  have hz : ∀ x ∈ Icc y z, ∀ j, w (x, s) j = 0 → 0 < ε * w' (x, s) j := fun x hx ↦
    (hUV ⟨hball (hsub hx), hs⟩).2
  rcases le_total ε 0 with hε₀ | hε₀
  · refine Or.inr fun u hu v hv huv ↦ ?_
    unfold slabAt positiveCount
    refine Finset.card_le_card fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    have hmem : ∀ x ∈ Icc (-v) (-u), -x ∈ Icc y z := fun x hx ↦
      ⟨by linarith [hu.1, hx.2], by linarith [hv.2, hx.1]⟩
    have := pos_of_forall_zero_deriv_pos (f := fun t ↦ w (-t, s) j)
      (f' := fun t ↦ -w' (-t, s) j) (neg_le_neg huv)
      (fun x hx ↦ by
        simpa [Function.comp_def] using (hd _ (hmem x hx) j).comp x (hasDerivAt_neg x))
      (fun x hx e ↦ by
        have := hz _ (hmem x hx) j e
        exact neg_pos.2 (neg_of_mul_pos_right this hε₀)) (by simpa using hj)
    simpa using this
  · refine Or.inl fun u hu v hv huv ↦ ?_
    unfold slabAt positiveCount
    refine Finset.card_le_card fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact pos_of_forall_zero_deriv_pos huv (fun x hx ↦ hd x ⟨hu.1.trans hx.1, hx.2.trans hv.2⟩ j)
      (fun x hx e ↦ pos_of_mul_pos_right (hz x ⟨hu.1.trans hx.1, hx.2.trans hv.2⟩ j e) hε₀) hj

include h in
/-- Near every time there are times off the levels. -/
theorem eventually_isOffLevels {q : ℝ × P} (hq : q ∈ Ω) :
    ∀ᶠ t in 𝓝[≠] q.1, IsOffLevels w (t, q.2) :=
  eventually_all.2 fun j ↦ by
    by_cases hj : w q j = 0
    · obtain ⟨ε, hε⟩ := h.transverse q hq
      exact (h.hasDerivAt q hq j).eventually_ne (right_ne_zero_of_mul (hε j hj).ne')
    · exact (h.hasDerivAt q hq j).continuousAt.continuousWithinAt.eventually_ne hj

include h in
/-- Off the levels the slab is locally constant. -/
theorem eventually_slabAt_eq {q : ℝ × P} (hq : q ∈ Ω) (hoff : IsOffLevels w q) :
    ∀ᶠ x in 𝓝 q, slabAt w x.2 x.1 = slabAt w q.2 q.1 ∧ IsOffLevels w x := by
  have : ∀ᶠ x in 𝓝 q, ∀ j, (0 < w x j ↔ 0 < w q j) ∧ w x j ≠ 0 := eventually_all.2 fun j ↦ by
    have hw := (continuous_apply j).continuousAt.comp
      (h.continuousOn.continuousAt (h.isOpen.mem_nhds hq))
    rcases (hoff j).lt_or_gt with hj | hj
    · filter_upwards [hw.eventually (eventually_lt_nhds hj)] with x hx
      exact ⟨iff_of_false hx.not_gt hj.not_gt, hx.ne⟩
    · filter_upwards [hw.eventually (eventually_gt_nhds hj)] with x hx
      exact ⟨iff_of_true hx hj, hx.ne'⟩
  filter_upwards [this] with x hx
  refine ⟨?_, fun j ↦ (hx j).2⟩
  unfold slabAt positiveCount
  exact congrArg Finset.card (Finset.filter_congr fun j _ ↦ (hx j).1)

include h in
/-- Between two times off the levels the walk is read, locally constantly in the parameter. -/
theorem isStableRead {s₀ : P} {a b : ℝ} (hab : a ≤ b)
    (hΩ : ∀ t ∈ Icc a b, (t, s₀) ∈ Ω) (ha : IsOffLevels w (a, s₀)) (hb : IsOffLevels w (b, s₀)) :
    IsStableRead w s₀ a b := by
  -- between two times off the levels in a short interval
  have hstep : ∀ t ∈ Icc a b, ∃ δ > 0, ∀ y z, y ≤ z → Icc y z ⊆ Ioo (t - δ) (t + δ) →
      IsOffLevels w (y, s₀) → IsOffLevels w (z, s₀) → IsStableRead w s₀ y z := by
    intro t ht
    obtain ⟨δ, hδ, V, hV, hVΩ, hmono⟩ := h.exists_interval (hΩ t ht)
    refine ⟨δ, hδ, fun y z hyz hsub hy hz ↦ ?_⟩
    have hfine : ∀ s ∈ V, IsFineList (slabAt w s) [z, y] := fun s hs ↦
      ⟨hyz, hmono s hs y z hyz hsub, trivial⟩
    have hs₀ : s₀ ∈ V := mem_of_mem_nhds hV
    have hev : ∀ x, x ∈ Icc y z → IsOffLevels w (x, s₀) →
        ∀ᶠ s in 𝓝 s₀, slabAt w s x = slabAt w s₀ x := fun x hx hoff ↦
      ((Continuous.prodMk_right x).tendsto s₀).eventually
        ((h.eventually_slabAt_eq (hVΩ ⟨hsub hx, hs₀⟩) hoff).mono fun _ h ↦ h.1)
    refine ⟨⟨_, hfine s₀ hs₀, rfl, rfl⟩, ?_⟩
    filter_upwards [hV, hev y (left_mem_Icc.2 hyz) hy, hev z (right_mem_Icc.2 hyz) hz]
      with s hs ey ez
    refine ⟨⟨_, hfine s hs, rfl, rfl⟩, ?_⟩
    rw [readBetween_eq (slabAt_le w s) (hfine s hs) (b := z) (a := y) rfl rfl,
      readBetween_eq (slabAt_le w s₀) (hfine s₀ hs₀) (b := z) (a := y) rfl rfl]
    simp [ey, ez]
  set A := {x ∈ Icc a b | IsOffLevels w (x, s₀) ∧ IsStableRead w s₀ a x}
  have haA : a ∈ A := by
    refine ⟨left_mem_Icc.2 hab, ha, ?_⟩
    obtain ⟨δ, hδ, hst⟩ := hstep a (left_mem_Icc.2 hab)
    exact hst a a le_rfl (by simp [hδ]) ha ha
  have hAb : BddAbove A := ⟨b, fun x hx ↦ hx.1.2⟩
  set c := sSup A
  have hc : c ∈ Icc a b := ⟨le_csSup hAb haA, csSup_le ⟨a, haA⟩ fun x hx ↦ hx.1.2⟩
  obtain ⟨δ, hδ, hst⟩ := hstep c hc
  obtain ⟨y, hy, hcy⟩ := exists_lt_of_lt_csSup ⟨a, haA⟩ (show c - δ < c by linarith)
  have hyc : y ≤ c := le_csSup hAb hy
  have hext : ∀ z, y ≤ z → z < c + δ → z ≤ b → IsOffLevels w (z, s₀) → z ∈ A := by
    intro z hyz hzδ hzb hz
    have h₁ := hst y z hyz (fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩) hy.2.1 hz
    refine ⟨⟨hy.1.1.trans hyz, hzb⟩, hz, hy.2.2.1.trans h₁.1, ?_⟩
    filter_upwards [hy.2.2.2, h₁.2] with s hs hs₁
    refine ⟨hs.1.trans hs₁.1, ?_⟩
    rw [readBetween_append (slabAt_le w s) hs.1 hs₁.1,
      readBetween_append (slabAt_le w s₀) hy.2.2.1 h₁.1, hs.2, hs₁.2]
  rcases hc.2.eq_or_lt with hcb | hcb
  · exact (hext b (hyc.trans hcb.le) (by linarith) le_rfl hb).2.2
  · exfalso
    obtain ⟨z, hz, hz₁, hz₂⟩ :=
      (((h.eventually_isOffLevels (hΩ c hc)).filter_mono (nhdsWithin_mono (s := Ioi c) _
        fun x hx ↦ ne_of_gt hx)).and (Ioo_mem_nhdsGT (lt_min (show c < c + δ by
          linarith) hcb))).exists
    have := le_csSup hAb (hext z (by linarith) (hz₂.trans_le (min_le_left _ _))
      (hz₂.le.trans (min_le_right _ _)) hz)
    linarith

include h in
/-- Between times off the levels the slabs are read. -/
theorem isReadable {s : P} {a b : ℝ} (hab : a ≤ b) (hΩ : ∀ t ∈ Icc a b, (t, s) ∈ Ω)
    (ha : IsOffLevels w (a, s)) (hb : IsOffLevels w (b, s)) : IsReadable (slabAt w s) a b :=
  (h.isStableRead hab hΩ ha hb).1

include h in
/-- **Between moving ends off the levels the walk is locally constant.** -/
theorem eventually_readBetween_eq {s₀ : P} {a b : P → ℝ} (ha : ContinuousAt a s₀)
    (hb : ContinuousAt b s₀) (hab : ∀ s, a s ≤ b s) (hΩ : ∀ t ∈ Icc (a s₀) (b s₀), (t, s₀) ∈ Ω)
    (haoff : IsOffLevels w (a s₀, s₀)) (hboff : IsOffLevels w (b s₀, s₀)) :
    ∀ᶠ s in 𝓝 s₀, readBetween k (slabAt w s) (a s) (b s) =
      readBetween k (slabAt w s₀) (a s₀) (b s₀) := by
  -- near an end the slab is constant
  have hend : ∀ t, (t, s₀) ∈ Ω → IsOffLevels w (t, s₀) → ∃ δ > 0, ∃ V ∈ 𝓝 s₀, ∀ s ∈ V,
      ∀ y ∈ Ioo (t - δ) (t + δ), slabAt w s y = slabAt w s₀ t ∧ IsOffLevels w (y, s) := by
    intro t ht hoff
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 (h.eventually_slabAt_eq ht hoff)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hU
    rw [Real.ball_eq_Ioo] at hball
    exact ⟨δ, hδ, V, hV, fun s hs y hy ↦ hUV (mk_mem_prod (hball hy) hs)⟩
  have hshort : ∀ {s : P} {t δ y z : ℝ}, (∀ x ∈ Ioo (t - δ) (t + δ),
      slabAt w s x = slabAt w s₀ t ∧ IsOffLevels w (x, s)) → y ≤ z → y ∈ Ioo (t - δ) (t + δ) →
        z ∈ Ioo (t - δ) (t + δ) →
        IsReadable (slabAt w s) y z ∧ readBetween k (slabAt w s) y z = [] := by
    intro s t δ y z hs hyz hy hz
    have hc : ∀ x ∈ Icc y z, slabAt w s x = slabAt w s₀ t := fun x hx ↦
      (hs x ⟨hy.1.trans_le hx.1, hx.2.trans_lt hz.2⟩).1
    have hfine : IsFineList (slabAt w s) [z, y] := ⟨hyz,
      Or.inl fun u hu v hv _ ↦ ((hc u hu).trans (hc v hv).symm).le, trivial⟩
    refine ⟨⟨_, hfine, rfl, rfl⟩, ?_⟩
    rw [readBetween_eq (slabAt_le w s) hfine (b := z) (a := y) rfl rfl]
    simp [expand, straight_self, hc y (left_mem_Icc.2 hyz), hc z (right_mem_Icc.2 hyz)]
  obtain ⟨δ, hδ, V, hV, hVa⟩ := hend (a s₀) (hΩ _ (left_mem_Icc.2 (hab s₀))) haoff
  obtain ⟨δ', hδ', V', hV', hVb⟩ := hend (b s₀) (hΩ _ (right_mem_Icc.2 (hab s₀))) hboff
  rcases (hab s₀).eq_or_lt with heq | hlt
  · filter_upwards [hV, ha.eventually (Ioo_mem_nhds (show a s₀ - δ < a s₀ by linarith)
      (show a s₀ < a s₀ + δ by linarith)), hb.eventually (Ioo_mem_nhds
      (show a s₀ - δ < b s₀ by linarith) (show b s₀ < a s₀ + δ by linarith))] with s hs hsa hsb
    rw [(hshort (hVa s hs) (hab s) hsa hsb).2,
      (hshort (hVa s₀ (mem_of_mem_nhds hV)) (hab s₀) (by simp [hδ]) (by simp [← heq, hδ])).2]
  · set η := min (min δ δ') (b s₀ - a s₀) / 2
    have hη : 0 < η := half_pos (lt_min (lt_min hδ hδ') (sub_pos.2 hlt))
    have hη₁ : 2 * η ≤ δ ∧ 2 * η ≤ δ' ∧ 2 * η ≤ b s₀ - a s₀ := by
      simp [η, mul_div_cancel₀]
    set a' := a s₀ + η
    set b' := b s₀ - η
    have hst : IsStableRead w s₀ a' b' := h.isStableRead (by simp [a', b']; linarith)
      (fun t ht ↦ hΩ t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (hVa s₀ (mem_of_mem_nhds hV) a' ⟨by linarith, by linarith⟩).2
      (hVb s₀ (mem_of_mem_nhds hV') b' ⟨by linarith, by linarith⟩).2
    have key : ∀ s, s ∈ V → s ∈ V' → a s ∈ Ioo (a s₀ - η) (a s₀ + η) →
        b s ∈ Ioo (b s₀ - η) (b s₀ + η) → IsReadable (slabAt w s) a' b' →
        readBetween k (slabAt w s) (a s) (b s) = readBetween k (slabAt w s) a' b' := by
      intro s hs hs' hsa hsb hrd
      obtain ⟨r₁, e₁⟩ := hshort (hVa s hs) (y := a s) (z := a') hsa.2.le
        ⟨by linarith [hsa.1], by linarith [hsa.2]⟩ ⟨by linarith, by linarith⟩
      obtain ⟨r₂, e₂⟩ := hshort (hVb s hs') (y := b') (z := b s) hsb.1.le
        ⟨by linarith, by linarith⟩ ⟨by linarith [hsb.1], by linarith [hsb.2]⟩
      rw [readBetween_append (slabAt_le w s) (r₁.trans hrd) r₂,
        readBetween_append (slabAt_le w s) r₁ hrd, e₁, e₂, List.nil_append, List.append_nil]
    filter_upwards [hV, hV', hst.2, ha.eventually (Ioo_mem_nhds
      (show a s₀ - η < a s₀ by linarith) (show a s₀ < a s₀ + η by linarith)),
      hb.eventually (Ioo_mem_nhds (show b s₀ - η < b s₀ by linarith)
        (show b s₀ < b s₀ + η by linarith))] with s hs hs' hsr hsa hsb
    rw [key s hs hs' hsa hsb hsr.1, key s₀ (mem_of_mem_nhds hV) (mem_of_mem_nhds hV')
      (by simp [hη]) (by simp [hη]) hst.1, hsr.2]

end IsSlabCurve

end CobordismProgram.Walls.Planar
