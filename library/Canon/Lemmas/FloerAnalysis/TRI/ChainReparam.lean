/-
Chains of slices in a coordinate that differs from a given one by an asymptotic translation.
-/
import Canon.Lemmas.FloerAnalysis.TRI.CornerModel
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Chains in an asymptotically translated coordinate

Two strip coordinates at one vertex differ, deep in the end, by a translation and possibly a
reflection of the arcs, up to an error that tends to zero uniformly.  So slices that break in one
of them break likewise in the other, with centres moved by the translation and the strips
reflected.

## Main results

* `FloerAnalysis.CornerBreaking.TranslatesTo.reparam_seq`: the limits of translates.
* `FloerAnalysis.CornerBreaking.IsSingleBreak.reparam_seq`: a single strip in the other coordinate.
* `FloerAnalysis.CornerBreaking.Chain.reparam_seq`, `…reparam`: the chain in a translated
  coordinate, which may depend on the index or not.
-/

open Filter Set
open scoped Topology

noncomputable section

namespace FloerAnalysis

namespace CornerBreaking

variable {X : Type*} [MetricSpace X] {Line : (ℝ → C(Icc (0 : ℝ) 1, X)) → Prop}
  {γ γ' : ℕ → ℝ → C(Icc (0 : ℝ) 1, X)}
  {η : ℕ → Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × ℝ} {φ : C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 1)}
  {c T₀ A : ℝ}

/-- At times near whose translates the given slices stay near one arc, the new ones stay near this
arc, reflected by `φ`. -/
theorem exists_dist_le_of_reparam
    (hη : ∀ ε > 0, ∃ T, ∀ᶠ n in atTop, ∀ s t, T ≤ t →
      dist (η n (s, t)).1 (φ s) ≤ ε ∧ |(η n (s, t)).2 - (t + c)| ≤ ε)
    (hγ : ∀ᶠ n in atTop, ∀ s t, T₀ ≤ t → γ' n t s = γ n (η n (s, t)).2 (η n (s, t)).1)
    (g : C(Icc (0 : ℝ) 1, X)) {δ : ℝ} (hδ : 0 < δ) : ∃ T, ∀ᶠ n in atTop,
      ∀ t, T ≤ t → (∀ u, |u - (t + c)| ≤ 1 → dist (γ n u) g ≤ δ / 2) →
        dist (γ' n t) (g.comp φ) ≤ δ := by
  obtain ⟨ε, hε, hg⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous g.continuous) (δ / 2) (half_pos hδ)
  obtain ⟨T, hT⟩ := hη (min (ε / 2) 1) (lt_min (half_pos hε) one_pos)
  refine ⟨max T T₀, (hT.and hγ).mono fun n ⟨hTn, hn⟩ t ht hnear => ?_⟩
  refine (ContinuousMap.dist_le hδ.le).2 fun s => ?_
  obtain ⟨h1, h2⟩ := hTn s t ((le_max_left _ _).trans ht)
  rw [hn s t ((le_max_right _ _).trans ht)]
  refine (dist_triangle _ (g (η n (s, t)).1) _).trans ?_
  refine (add_le_add ((ContinuousMap.dist_apply_le_dist _).trans
    (hnear _ (h2.trans (min_le_right _ _))))
    (hg (lt_of_le_of_lt (h1.trans (min_le_left _ _)) (half_lt_self hε))).le).trans ?_
  linarith

/-- Limits of translates by times that go to infinity, in the other coordinate. -/
theorem TranslatesTo.reparam_seq
    (hη : ∀ ε > 0, ∃ T, ∀ᶠ n in atTop, ∀ s t, T ≤ t →
      dist (η n (s, t)).1 (φ s) ≤ ε ∧ |(η n (s, t)).2 - (t + c)| ≤ ε)
    (hγ : ∀ᶠ n in atTop, ∀ s t, T₀ ≤ t → γ' n t s = γ n (η n (s, t)).2 (η n (s, t)).1)
    {τ : ℕ → ℝ} {w : ℝ → C(Icc (0 : ℝ) 1, X)} (h : TranslatesTo γ τ w) (hw : Continuous w)
    (hτ : Tendsto τ atTop atTop) :
    TranslatesTo γ' (fun n => τ n - c) fun t => (w t).comp φ := by
  intro L δ hδ
  have hwc : Continuous fun p : ℝ × Icc (0 : ℝ) 1 => w p.1 p.2 :=
    continuous_eval.comp ((hw.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨ε, hε, hwu⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := -(|L| + 1)) (b := |L| + 1)).prod
      (isCompact_univ (X := Icc (0 : ℝ) 1))
      |>.uniformContinuousOn_of_continuous hwc.continuousOn) (δ / 2) (half_pos hδ)
  obtain ⟨T, hT⟩ := hη (min (ε / 2) 1) (lt_min (half_pos hε) one_pos)
  filter_upwards [h (|L| + 1) (δ / 2) (half_pos hδ), hγ, hT,
    hτ.eventually_ge_atTop (c + |L| + max T T₀)] with n hl hn hTn hbig t ht
  refine (ContinuousMap.dist_le hδ.le).2 fun s => ?_
  have htT : max T T₀ ≤ τ n - c + t := by linarith [ht.1, le_abs_self L]
  obtain ⟨h1, h2⟩ := hTn s (τ n - c + t) ((le_max_left _ _).trans htT)
  rw [hn s _ ((le_max_right _ _).trans htT)]
  set e := (η n (s, τ n - c + t)).2 - τ n with he
  have h2' : |e - t| ≤ min (ε / 2) 1 := by
    rw [he]
    convert h2 using 2
    ring
  have hel : e ∈ Icc (-(|L| + 1)) (|L| + 1) := by
    have := abs_le.1 (h2'.trans (min_le_right _ _))
    exact ⟨by linarith [ht.1, le_abs_self L], by linarith [ht.2, le_abs_self L]⟩
  have htl : t ∈ Icc (-(|L| + 1)) (|L| + 1) :=
    ⟨by linarith [ht.1, le_abs_self L], by linarith [ht.2, le_abs_self L]⟩
  have h3 := hl e hel
  rw [show τ n + e = (η n (s, τ n - c + t)).2 by rw [he]; ring] at h3
  refine (dist_triangle _ (w e (η n (s, τ n - c + t)).1) _).trans
    ((add_le_add ((ContinuousMap.dist_apply_le_dist _).trans h3) ?_).trans (add_halves δ).le)
  refine (hwu (e, (η n (s, τ n - c + t)).1) ⟨hel, mem_univ _⟩ (t, φ s) ⟨htl, mem_univ _⟩ ?_).le
  rw [Prod.dist_eq]
  exact max_lt (lt_of_le_of_lt (h2'.trans (min_le_left _ _)) (half_lt_self hε))
    (lt_of_le_of_lt (h1.trans (min_le_left _ _)) (half_lt_self hε))

/-- Times whose distance to times above `A` tends to infinity do so themselves. -/
theorem tendsto_atTop_of_sub {τ a : ℕ → ℝ} (h : Tendsto (fun n => τ n - a n) atTop atTop)
    (ha : ∀ᶠ n in atTop, A ≤ a n) : Tendsto τ atTop atTop :=
  tendsto_atTop_mono' _ (ha.mono fun n hn => show A + (τ n - a n) ≤ τ n by linarith)
    (tendsto_atTop_add_const_left _ A h)

/-- **A single strip in the other coordinate**: the centres are moved and the strip reflected. -/
theorem IsSingleBreak.reparam_seq
    (hη : ∀ ε > 0, ∃ T, ∀ᶠ n in Filter.atTop, ∀ s t, T ≤ t →
      dist (η n (s, t)).1 (φ s) ≤ ε ∧ |(η n (s, t)).2 - (t + c)| ≤ ε)
    (hγ : ∀ᶠ n in Filter.atTop, ∀ s t, T₀ ≤ t → γ' n t s = γ n (η n (s, t)).2 (η n (s, t)).1)
    {a τ : ℕ → ℝ} {w : ℝ → C(Icc (0 : ℝ) 1, X)} {g g' : C(Icc (0 : ℝ) 1, X)}
    (hw : Continuous w) (ha : ∀ᶠ n in Filter.atTop, A ≤ a n) (h : IsSingleBreak γ a τ w g g') :
    IsSingleBreak γ' a (fun n => τ n - c) (fun t => (w t).comp φ) (g.comp φ) (g'.comp φ) := by
  have hτa := h.times
  have hτ' : Tendsto (fun n => τ n - c - a n) Filter.atTop Filter.atTop :=
    (tendsto_atTop_add_const_right _ (-c) hτa).congr fun n => by ring
  refine ⟨hτ', ((ContinuousMap.continuous_precomp φ).tendsto g).comp h.atBot,
    ((ContinuousMap.continuous_precomp φ).tendsto g').comp h.atTop,
    h.translates.reparam_seq hη hγ hw (tendsto_atTop_of_sub hτa ha), fun δ hδ => ?_,
    fun δ hδ => ?_⟩
  · obtain ⟨T, hT⟩ := exists_dist_le_of_reparam hη hγ g hδ
    obtain ⟨L, hL⟩ := h.gap (δ / 2) (half_pos hδ)
    refine ⟨|L| + |c| + 1 + |T - A|, ?_⟩
    filter_upwards [hT, hL, ha] with n hn hLn han t h1 h2
    refine hn t ?_ fun u hu => hLn u ?_ ?_
    · linarith [abs_nonneg L, abs_nonneg c, le_abs_self (T - A)]
    · linarith [(abs_le.1 hu).1, le_abs_self L, neg_abs_le c, abs_nonneg (T - A)]
    · linarith [(abs_le.1 hu).2, le_abs_self L, abs_nonneg c, abs_nonneg (T - A)]
  · obtain ⟨T, hT⟩ := exists_dist_le_of_reparam hη hγ g' hδ
    obtain ⟨L, hL⟩ := h.tail (δ / 2) (half_pos hδ)
    refine ⟨|L| + |c| + 1 + |T - A|, ?_⟩
    filter_upwards [hT, hL, ha, hτa.eventually_ge_atTop |c|] with n hn hLn han hb t ht
    refine hn t ?_ fun u hu => hLn u ?_
    · linarith [abs_nonneg L, abs_nonneg c, le_abs_self c, le_abs_self (T - A)]
    · linarith [(abs_le.1 hu).1, le_abs_self L, abs_nonneg c, abs_nonneg (T - A)]

/-- A chain passes to slices that are the given ones in coordinates that are, deep in the end, a
translation by `c` up to an error tending to zero uniformly from some index on. -/
theorem Chain.reparam_seq
    (hη : ∀ ε > 0, ∃ T, ∀ᶠ n in atTop, ∀ s t, T ≤ t →
      dist (η n (s, t)).1 s ≤ ε ∧ |(η n (s, t)).2 - (t + c)| ≤ ε)
    (hγ : ∀ᶠ n in atTop, ∀ s t, T₀ ≤ t → γ' n t s = γ n (η n (s, t)).2 (η n (s, t)).1)
    (hLine : ∀ w, Line w → Continuous w) {a : ℕ → ℝ} {g g' : C(Icc (0 : ℝ) 1, X)}
    (h : Chain Line γ a g g') : (∀ᶠ n in atTop, A ≤ a n) → Chain Line γ' a g g' := by
  induction h with
  | @nil a g h =>
    intro ha
    refine .nil fun δ hδ => ?_
    obtain ⟨T, hT⟩ := exists_dist_le_of_reparam (φ := ContinuousMap.id _) hη hγ g hδ
    obtain ⟨L, hL⟩ := h (δ / 2) (half_pos hδ)
    refine ⟨|L| + |c| + 1 + |T - A|, ?_⟩
    filter_upwards [hT, hL, ha] with n hn hLn han t ht
    refine hn t ?_ fun u hu => hLn u ?_
    · linarith [abs_nonneg L, abs_nonneg c, le_abs_self (T - A)]
    · linarith [(abs_le.1 hu).1, le_abs_self L, neg_abs_le c, abs_nonneg (T - A)]
  | @cons a τ g g₁ g' w hτ hw hne hbot htop hlim hgap _ ih =>
    intro ha
    have hτ' : Tendsto (fun n => τ n - c - a n) atTop atTop :=
      (tendsto_atTop_add_const_right _ (-c) hτ).congr fun n => by ring
    have haτ : ∀ᶠ n in atTop, A ≤ τ n := by
      filter_upwards [ha, hτ.eventually_ge_atTop 0] with n h1 h2
      linarith
    refine .cons (τ := fun n => τ n - c) hτ' hw hne hbot htop
      (hlim.reparam_seq (φ := ContinuousMap.id _) hη hγ (hLine w hw) (tendsto_atTop_of_sub hτ ha))
      (fun δ hδ => ?_) ((ih haτ).of_add fun n => (sub_add_cancel _ _).symm)
    obtain ⟨T, hT⟩ := exists_dist_le_of_reparam (φ := ContinuousMap.id _) hη hγ g hδ
    obtain ⟨L, hL⟩ := hgap (δ / 2) (half_pos hδ)
    refine ⟨|L| + |c| + 1 + |T - A|, ?_⟩
    filter_upwards [hT, hL, ha] with n hn hLn han t h1 h2
    refine hn t ?_ fun u hu => hLn u ?_ ?_
    · linarith [abs_nonneg L, abs_nonneg c, le_abs_self (T - A)]
    · linarith [(abs_le.1 hu).1, le_abs_self L, neg_abs_le c, abs_nonneg (T - A)]
    · linarith [(abs_le.1 hu).2, le_abs_self L, abs_nonneg c, abs_nonneg (T - A)]

/-- A chain passes to slices that are the given ones in a coordinate that is, deep in the end, a
translation by `c` up to an error tending to zero. -/
theorem Chain.reparam {η : Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × ℝ} {c T₀ A : ℝ}
    (hη : ∀ ε > 0, ∃ T, ∀ s t, T ≤ t → dist (η (s, t)).1 s ≤ ε ∧ |(η (s, t)).2 - (t + c)| ≤ ε)
    (hγ : ∀ᶠ n in atTop, ∀ s t, T₀ ≤ t → γ' n t s = γ n (η (s, t)).2 (η (s, t)).1)
    (hLine : ∀ w, Line w → Continuous w) {a : ℕ → ℝ} {g g' : C(Icc (0 : ℝ) 1, X)}
    (h : Chain Line γ a g g') : (∀ᶠ n in atTop, A ≤ a n) → Chain Line γ' a g g' :=
  h.reparam_seq (η := fun _ => η)
    (fun ε hε => (hη ε hε).imp fun _ hT => Eventually.of_forall fun _ => hT) hγ hLine

end CornerBreaking

end FloerAnalysis
