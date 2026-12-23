/-
The chart along an edge of a graph, for the smooth models of marked surfaces.
-/
import Canon.Bridge.Proofs.MarkedSkein.SmoothModel.EdgeEnd
import Canon.Lemmas.Jordan.Arc
import Canon.Lemmas.MarkedSurface.Parallel.StripChain
import Canon.Lemmas.MarkedSurface.SphereCharts

/-!
# The chart along an edge

An edge of a graph between the centres of two star charts, which lies in the domain of one line
chart apart from its ends, has a chart along all but the ends in which the graph is the real axis
and which agrees affinely with the two star charts at the points where it takes over.  The
coordinate along the edge in this chart is near each end the distance from that end.

## Main definitions

* `Canon.IsEdgeChart`: such a chart.

## Main results

* `Canon.exists_edgeChart`: it exists.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon

variable {X : Type*} [TopologicalSpace X]

/-- A chart `E` along an edge between two charts: up to the time `α` the edge lies in the first
chart, from the time `β` on in the second, between them on the real axis in `E`, whose domain has
convex image and contains no other point of the graph, and `E` agrees affinely with each of the
two charts where it takes over. -/
structure IsEdgeChart (L : Set X) (χ₀ χ₁ : OpenPartialHomeomorph X ℂ) (h : ℝ → X) (α β : ℝ)
    (E : OpenPartialHomeomorph X ℂ) : Prop where
  pos : 0 < α
  lt : α < β
  lt_one : β < 1
  left : ∀ t ∈ Icc 0 α, h t ∈ χ₀.source
  right : ∀ t ∈ Icc β 1, h t ∈ χ₁.source
  mem_source : ∀ t ∈ Icc α β, h t ∈ E.source
  source_inter : E.source ∩ L ⊆ h '' Ioo 0 1
  graph_iff : ∀ q ∈ E.source, q ∈ L ↔ (E q).im = 0
  convex_target : Convex ℝ E.target
  agrees_left : AgreesAffinely χ₀ E (h α)
  agrees_right : AgreesAffinely χ₁ E (h β)

/-- The clamping of the line to an interval, as a monotone continuous function. -/
theorem clamp_props {p q : ℝ} (hpq : p ≤ q) :
    Monotone (fun t : ℝ => max p (min q t)) ∧ Continuous (fun t : ℝ => max p (min q t)) ∧
      ∀ t, max p (min q t) ∈ Icc p q :=
  ⟨fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h), by fun_prop,
    fun t => ⟨le_max_left _ _, max_le hpq (min_le_left _ _)⟩⟩

/-- **A coordinate with given values near the ends.**  An increasing coordinate on `[0, a]` and a
decreasing one on `[b, 1]`, both measured from the ends, extend to a coordinate of the line. -/
theorem exists_coordinate {r r' : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hr : ContinuousOn r (Icc 0 a)) (hrm : StrictMonoOn r (Icc 0 a)) (hr0 : r 0 = 0)
    (hr' : ContinuousOn r' (Icc 0 (1 - b))) (hrm' : StrictMonoOn r' (Icc 0 (1 - b)))
    (hr0' : r' 0 = 0) :
    ∃ lam : ℝ ≃ₜ ℝ, StrictMono lam ∧ (∀ t ∈ Icc 0 a, lam t = r t) ∧
      ∀ t ∈ Icc b 1, lam 1 - lam t = r' (1 - t) := by
  set c₁ : ℝ → ℝ := fun t => max 0 (min a t)
  set c₂ : ℝ → ℝ := fun t => max a (min b t)
  set c₃ : ℝ → ℝ := fun t => max b (min 1 t)
  obtain ⟨hm₁, hc₁, hI₁⟩ := clamp_props ha.le
  obtain ⟨hm₂, hc₂, hI₂⟩ := clamp_props hab.le
  obtain ⟨hm₃, hc₃, hI₃⟩ := clamp_props hb.le
  have hI₃' : ∀ t, 1 - c₃ t ∈ Icc 0 (1 - b) := fun t => by
    constructor <;> linarith [(hI₃ t).1, (hI₃ t).2]
  set f : ℝ → ℝ := fun t =>
    min t 0 + r (c₁ t) + (c₂ t - a) + (r' (1 - b) - r' (1 - c₃ t)) + max (t - 1) 0 with hf
  have hfc : Continuous f := by
    have h₁ : Continuous fun t => r (c₁ t) := hr.comp_continuous hc₁ hI₁
    have h₃ : Continuous fun t => r' (1 - c₃ t) :=
      hr'.comp_continuous (continuous_const.sub hc₃) hI₃'
    exact ((((continuous_id.min continuous_const).add h₁).add (hc₂.sub continuous_const)).add
      (continuous_const.sub h₃)).add ((continuous_id.sub continuous_const).max continuous_const)
  have hfm : StrictMono f := by
    intro s t hst
    have e₁ : r (c₁ s) ≤ r (c₁ t) := hrm.monotoneOn (hI₁ s) (hI₁ t) (hm₁ hst.le)
    have e₂ : c₂ s ≤ c₂ t := hm₂ hst.le
    have e₃ : r' (1 - c₃ t) ≤ r' (1 - c₃ s) :=
      hrm'.monotoneOn (hI₃' t) (hI₃' s) (sub_le_sub_left (hm₃ hst.le) _)
    have e₀ : min s 0 ≤ min t 0 := min_le_min hst.le le_rfl
    have e₄ : max (s - 1) 0 ≤ max (t - 1) 0 := max_le_max (by linarith) le_rfl
    have key : min s 0 < min t 0 ∨ r (c₁ s) < r (c₁ t) ∨ c₂ s < c₂ t ∨
        r' (1 - c₃ t) < r' (1 - c₃ s) ∨ max (s - 1) 0 < max (t - 1) 0 := by
      rcases lt_or_ge s 0 with h0 | h0
      · exact Or.inl (by rw [min_eq_left h0.le]; exact lt_min hst h0)
      rcases lt_or_ge s a with h1 | h1
      · refine Or.inr (Or.inl (hrm (hI₁ s) (hI₁ t) ?_))
        simp only [c₁, min_eq_right h1.le, max_eq_right h0]
        exact lt_max_of_lt_right (lt_min h1 hst)
      rcases lt_or_ge s b with h2 | h2
      · refine Or.inr (Or.inr (Or.inl ?_))
        simp only [c₂, min_eq_right h2.le, max_eq_right h1]
        exact lt_max_of_lt_right (lt_min h2 hst)
      rcases lt_or_ge s 1 with h3 | h3
      · refine Or.inr (Or.inr (Or.inr (Or.inl (hrm' (hI₃' t) (hI₃' s) (sub_lt_sub_left ?_ _)))))
        simp only [c₃, min_eq_right h3.le, max_eq_right h2]
        exact lt_max_of_lt_right (lt_min h3 hst)
      · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
        rw [max_eq_left (by linarith : 0 ≤ s - 1), max_eq_left (by linarith : 0 ≤ t - 1)]
        linarith
    simp only [hf]
    rcases key with h | h | h | h | h <;> linarith
  have hlow : ∀ t ≤ 0, f t = t := fun t ht => by
    simp [hf, c₁, c₂, c₃, min_eq_left ht, min_eq_right (ht.trans ha.le), max_eq_left ht,
      min_eq_right (ht.trans (ha.le.trans hab.le)), max_eq_left (ht.trans ha.le),
      min_eq_right (ht.trans zero_le_one), max_eq_left (ht.trans (ha.trans hab).le), hr0,
      max_eq_right (by linarith : t - 1 ≤ 0)]
  have hhigh : ∀ t ≥ 1, f t = f 1 + (t - 1) := fun t ht => by
    simp [hf, c₁, c₂, c₃, min_eq_right (zero_le_one.trans ht),
      min_eq_left (hab.le.trans (hb.le.trans ht)), min_eq_left ht,
      min_eq_left (hb.le.trans ht), min_eq_left hb.le, min_eq_left (hab.trans hb).le,
      max_eq_left (by linarith : 0 ≤ t - 1)]
  have hsurj : Function.Surjective f := by
    refine hfc.surjective ?_ ?_
    · refine (tendsto_atTop_add_const_left _ (f 1)
        (tendsto_atTop_add_const_right _ (-1 : ℝ) tendsto_id)).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with t ht
      rw [hhigh t ht, sub_eq_add_neg]
      rfl
    · refine tendsto_id.congr' ?_
      filter_upwards [eventually_le_atBot 0] with t ht
      exact (hlow t ht).symm
  refine ⟨(hfm.orderIsoOfSurjective f hsurj).toHomeomorph, hfm, fun t ht => ?_, fun t ht => ?_⟩
  · show f t = r t
    simp [hf, c₁, c₂, c₃, min_eq_right ht.1, min_eq_right ht.2, max_eq_right ht.1,
      min_eq_right (ht.2.trans hab.le), max_eq_left ht.2,
      min_eq_right (ht.2.trans (hab.trans hb).le), max_eq_left (ht.2.trans hab.le),
      max_eq_right (by linarith [ht.2] : t - 1 ≤ 0)]
  · show f 1 - f t = r' (1 - t)
    simp [hf, c₁, c₂, c₃, min_eq_right (ha.le.trans (hab.le.trans ht.1)),
      min_eq_left (hab.le.trans ht.1), min_eq_left (hab.trans hb).le, min_eq_left hb.le,
      min_eq_left ht.1, min_eq_right ht.2, max_eq_right ht.1, max_eq_right hb.le, hr0',
      max_eq_right (by linarith [ht.2] : t - 1 ≤ 0)]

/-- **The chart along an edge.** -/
theorem exists_edgeChart [T2Space X] {L : Set X} {χ₀ χ₁ : OpenPartialHomeomorph X ℂ}
    {d₀ d₁ : Finset ℂ} (hd₀ : ∀ u ∈ d₀, ‖u‖ = 1) (hd₁ : ∀ u ∈ d₁, ‖u‖ = 1)
    (hL₀ : ∀ y ∈ χ₀.source, y ∈ L ↔ χ₀ y ∈ _root_.MarkedSurface.star d₀)
    (hL₁ : ∀ y ∈ χ₁.source, y ∈ L ↔ χ₁ y ∈ _root_.MarkedSurface.star d₁)
    {h : ℝ → X} (hc : ContinuousOn h (Icc 0 1)) (hi : InjOn h (Icc 0 1))
    (hhL : h '' Icc 0 1 ⊆ L) (h0 : h 0 ∈ χ₀.source) (hχ0 : χ₀ (h 0) = 0)
    (h1 : h 1 ∈ χ₁.source) (hχ1 : χ₁ (h 1) = 0) {ψ : OpenPartialHomeomorph X ℂ}
    (hψ : ∀ q ∈ ψ.source, q ∈ L ↔ (ψ q).im = 0) (hhψ : h '' Ioo 0 1 ⊆ ψ.source) :
    ∃ (α β : ℝ) (E : OpenPartialHomeomorph X ℂ), IsEdgeChart L χ₀ χ₁ h α β E := by
  -- the edge runs to the right in the line chart, after a reflection if necessary
  obtain ⟨ψ', hψ', hhψ', hmono⟩ : ∃ ψ' : OpenPartialHomeomorph X ℂ,
      (∀ q ∈ ψ'.source, q ∈ L ↔ (ψ' q).im = 0) ∧ h '' Ioo 0 1 ⊆ ψ'.source ∧
        StrictMonoOn (fun t => (ψ' (h t)).re) (Ioo 0 1) := by
    have hmem : ∀ t ∈ Ioo (0 : ℝ) 1, h t ∈ ψ.source := fun t ht => hhψ (mem_image_of_mem h ht)
    have hfc : ContinuousOn (fun t => (ψ (h t)).re) (Ioo 0 1) :=
      Complex.continuous_re.comp_continuousOn
        (ψ.continuousOn.comp (hc.mono Ioo_subset_Icc_self) hmem)
    have hfi : InjOn (fun t => (ψ (h t)).re) (Ioo 0 1) := fun s hs t ht hst =>
      hi (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht) (ψ.injOn (hmem s hs) (hmem t ht)
        (Complex.ext hst (by
          rw [(hψ _ (hmem s hs)).1 (hhL (mem_image_of_mem h (Ioo_subset_Icc_self hs))),
            (hψ _ (hmem t ht)).1 (hhL (mem_image_of_mem h (Ioo_subset_Icc_self ht)))])))
    rcases hfc.strictMonoOn_of_injOn_Ioo zero_lt_one hfi with hm | hm
    · exact ⟨ψ, hψ, hhψ, hm⟩
    · set R := rayChart (one_ne_zero : (1 : ℂ) ≠ 0) (by norm_num : (-1 : ℝ) ≠ 0)
        (one_ne_zero : (1 : ℝ) ≠ 0)
      refine ⟨ψ.transHomeomorph R.toHomeomorph, fun q hq => ?_, hhψ, fun s hs t ht hst => ?_⟩
      · refine (hψ q hq).trans ?_
        show _ ↔ (R (ψ q)).im = 0
        simp [R, rayChart_apply]
      · show (R (ψ (h s))).re < (R (ψ (h t))).re
        simpa [R, rayChart_apply] using hm hs ht hst
  -- the two first rays
  obtain ⟨u₀, hu₀, δ₀, hg₀⟩ := exists_edgeGerm hd₀ hL₀ hc hi hhL h0 hχ0
  set g : ℝ → X := fun s => h (1 - s) with hgdef
  have hflip : MapsTo (fun s : ℝ => 1 - s) (Icc 0 1) (Icc 0 1) := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hgc : ContinuousOn g (Icc 0 1) := hc.comp (by fun_prop) hflip
  have hgi : InjOn g (Icc 0 1) := fun s hs t ht hst => by
    have := hi (hflip hs) (hflip ht) hst
    linarith
  have hgL : g '' Icc 0 1 ⊆ L := by
    rintro _ ⟨s, hs, rfl⟩
    exact hhL (mem_image_of_mem h (hflip hs))
  obtain ⟨u₁, hu₁, δ₁, hg₁⟩ := exists_edgeGerm hd₁ hL₁ hgc hgi hgL
    (by simpa [hgdef] using h1) (by simpa [hgdef] using hχ1)
  have hgψ : g '' Ioo 0 1 ⊆ ψ'.source := by
    rintro _ ⟨s, hs, rfl⟩
    exact hhψ' (mem_image_of_mem h ⟨by linarith [hs.2], by linarith [hs.1]⟩)
  obtain ⟨δ, hδ, hδ₀, hδ₁, hδ3⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ δ ≤ δ₁ ∧ δ ≤ 1 / 3 :=
    ⟨min δ₀ δ₁, lt_min hg₀.pos hg₁.pos, min_le_left _ _, min_le_right _ _,
      (min_le_left _ _).trans hg₀.le_third⟩
  -- the end charts
  obtain ⟨ea, hea⟩ := exists_endChart hd₀ hL₀ hc hi hu₀ hg₀ hhL hψ' hhψ'
    (show 0 < δ / 8 by linarith) (show δ / 8 < 3 * δ / 4 by linarith)
    (show 3 * δ / 4 < δ₀ by linarith) (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1)
  obtain ⟨eb, heb⟩ := exists_endChart hd₁ hL₁ hgc hgi hu₁ hg₁ hgL hψ' hgψ
    (show 0 < δ / 8 by linarith) (show δ / 8 < 3 * δ / 4 by linarith)
    (show 3 * δ / 4 < δ₁ by linarith) (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1)
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = δ / 4 := ⟨_, rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a' : ℝ, a' = δ / 2 := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b' : ℝ, b' = 1 - δ / 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 1 - δ / 4 := ⟨_, rfl⟩
  have haI : Icc a b ⊆ Ioo 0 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hleft : ∀ t ∈ Icc a a', h t ∈ ea.source ∧ ea (h t) = ((‖χ₀ (h t)‖ : ℝ) : ℂ) := by
    intro t ht
    have htI : t ∈ Ioo (δ / 8) (3 * δ / 4) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨(hea.mem_source_iff t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2 htI, ?_⟩
    rw [hea.apply_eq t htI, one_mul]
  have hright : ∀ t ∈ Icc b' b, h t ∈ eb.source ∧ eb (h t) = ((-‖χ₁ (h t)‖ : ℝ) : ℂ) := by
    intro t ht
    have htI : 1 - t ∈ Ioo (δ / 8) (3 * δ / 4) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hmem := (heb.mem_source_iff (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).2 htI
    have happ := heb.apply_eq (1 - t) htI
    simp only [hgdef, sub_sub_cancel, neg_one_mul] at hmem happ
    exact ⟨hmem, happ⟩
  -- the family of the three charts
  set 𝒜 : Set (OpenPartialHomeomorph X ℂ) := {ψ', ea, eb}
  have hdir : ∀ (e : OpenPartialHomeomorph X ℂ) (f : ℝ → ℝ) (T : Set ℝ),
      (∀ t ∈ Icc a b, h t ∈ e.source → t ∈ T ∧ (e (h t)).re = f t) → StrictMonoOn f T →
      ∀ s t : ℝ, a ≤ s → s < t → t ≤ b → h '' Icc s t ⊆ e.source →
        (e (h s)).re < (e (h t)).re := by
    intro e f T he hf s t hs hst ht hsub
    obtain ⟨hsT, hsv⟩ := he s ⟨hs, hst.le.trans ht⟩ (hsub (mem_image_of_mem h ⟨le_rfl, hst.le⟩))
    obtain ⟨htT, htv⟩ := he t ⟨hs.trans hst.le, ht⟩ (hsub (mem_image_of_mem h ⟨hst.le, le_rfl⟩))
    rw [hsv, htv]
    exact hf hsT htT hst
  have hpos : ∀ e ∈ 𝒜, ∀ q ∈ e.source, q ∈ ψ'.source ∧ (0 < (e q).im ↔ 0 < (ψ' q).im) := by
    simp only [𝒜, forall_mem_insert, mem_singleton_iff, forall_eq]
    exact ⟨fun q hq => ⟨hq, trivial⟩, fun q hq => ⟨(hea.source_subset hq).2, hea.pos_iff q hq⟩,
      fun q hq => ⟨(heb.source_subset hq).2, heb.pos_iff q hq⟩⟩
  have h𝒜 : _root_.MarkedSurface.IsAdmissible L h a b 𝒜 := by
    refine ⟨?_, ?_, fun e he e' he' t _ _ _ => ⟨univ, univ_mem, fun q _ hq hq' hpq =>
      (hpos e' he' q hq').2.2 ((hpos e he q hq).2.1 hpq)⟩⟩
    · simp only [𝒜, forall_mem_insert, mem_singleton_iff, forall_eq,
        _root_.MarkedSurface.image_inter_source_eq_iff]
      exact ⟨hψ', hea.graph_iff, heb.graph_iff⟩
    · simp only [𝒜, forall_mem_insert, mem_singleton_iff, forall_eq]
      refine ⟨?_, ?_, ?_⟩
      · exact hdir _ (fun t => (ψ' (h t)).re) (Ioo 0 1) (fun t ht _ => ⟨haI ht, rfl⟩) hmono
      · refine hdir _ (fun t => ‖χ₀ (h t)‖) (Icc 0 δ₀) (fun t ht hts => ?_) hg₀.strictMonoOn
        have htI := (hea.mem_source_iff t (Ioo_subset_Icc_self (haI ht))).1 hts
        exact ⟨⟨by linarith [htI.1], by linarith [htI.2]⟩, by
          rw [hea.apply_eq t htI, Complex.ofReal_re, one_mul]⟩
      · refine hdir _ (fun t => -‖χ₁ (h t)‖) (Icc (1 - δ₁) 1) (fun t ht hts => ?_) ?_
        · have hg1 : g (1 - t) = h t := by simp [hgdef]
          have htI := (heb.mem_source_iff (1 - t) (hflip (Ioo_subset_Icc_self (haI ht)))).1
            (hg1.symm ▸ hts)
          refine ⟨⟨by linarith [htI.2], by linarith [htI.1]⟩, ?_⟩
          rw [← hg1, heb.apply_eq _ htI, Complex.ofReal_re, neg_one_mul]
        · intro s hs t ht hst
          have := hg₁.strictMonoOn (a := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
            (b := 1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ (by linarith)
          simp only [hgdef, sub_sub_cancel] at this
          linarith
  -- the neighbourhood of the middle
  set f : ℝ → ℝ := fun t => (ψ' (h t)).re
  set W : Set X := ψ'.source ∩ ψ' ⁻¹' {z | z.re ∈ Ioo (f a) (f b)}
  have hW : IsOpen W :=
    ψ'.isOpen_inter_preimage (isOpen_Ioo.preimage Complex.continuous_re)
  have hfa : ContinuousOn f (Icc a b) :=
    Complex.continuous_re.comp_continuousOn (ψ'.continuousOn.comp
      (hc.mono (haI.trans Ioo_subset_Icc_self)) fun t ht => hhψ' (mem_image_of_mem h (haI ht)))
  have hWL : ∀ q ∈ W, q ∈ L → ∃ c ∈ Icc a b, h c = q := by
    intro q hq hqL
    obtain ⟨c, hc', hfc'⟩ := intermediate_value_Icc (by linarith) hfa (Ioo_subset_Icc_self hq.2)
    have hcs := hhψ' (mem_image_of_mem h (haI hc'))
    refine ⟨c, hc', ψ'.injOn hcs hq.1 (Complex.ext hfc' ?_)⟩
    rw [(hψ' q hq.1).1 hqL,
      (hψ' _ hcs).1 (hhL (mem_image_of_mem h (Ioo_subset_Icc_self (haI hc'))))]
  have hhW : h '' Icc a' b' ⊆ W := by
    rintro _ ⟨t, ht, rfl⟩
    have htI : t ∈ Icc a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ⟨hhψ' (mem_image_of_mem h (haI htI)),
      hmono (haI ⟨le_rfl, by linarith⟩) (haI htI) (by linarith [ht.1]),
      hmono (haI htI) (haI ⟨by linarith, le_rfl⟩) (by linarith [ht.2])⟩
  -- the strip
  obtain ⟨κa, κb, hκa, -, hκb, -, σ, hσc, hσi, hσ0, hσa, hσb, hσW, hσo⟩ :=
    _root_.MarkedSurface.exists_strip_of_isAdmissible (by linarith : a < a')
      (by linarith : a' < b') (by linarith : b' < b)
      (hc.mono (haI.trans Ioo_subset_Icc_self)) (hi.mono (haI.trans Ioo_subset_Icc_self))
      ((image_mono (haI.trans Ioo_subset_Icc_self)).trans hhL) h𝒜
      (fun t ht => ⟨ψ', Or.inl rfl, hhψ' (mem_image_of_mem h (haI ht))⟩)
      (Or.inr (Or.inl rfl) : ea ∈ 𝒜) (Or.inr (Or.inr rfl) : eb ∈ 𝒜)
      (by rintro _ ⟨t, ht, rfl⟩; exact (hleft t ht).1)
      (by rintro _ ⟨t, ht, rfl⟩; exact (hright t ht).1) hW hhW one_pos
  -- only the axis of the strip lies on the graph
  have hσL : ∀ t ∈ Icc a b, ∀ y ∈ Icc (-1 : ℝ) 1, σ (t, y) ∈ L ↔ y = 0 := by
    intro t ht y hy
    refine ⟨fun hL => ?_, fun hy0 => ?_⟩
    swap
    · rw [hy0, hσ0 t ht]
      exact hhL (mem_image_of_mem h (Ioo_subset_Icc_self (haI ht)))
    rcases le_or_gt t a' with hta | hta
    · obtain ⟨htgt, hσe⟩ := hσa t ⟨ht.1, hta⟩ y hy
      rw [hσe, hea.graph_iff _ (ea.map_target htgt), ea.right_inv htgt,
        (hleft t ⟨ht.1, hta⟩).2] at hL
      simpa [hκa.ne'] using hL
    rcases le_or_gt b' t with htb | htb
    · obtain ⟨htgt, hσe⟩ := hσb t ⟨htb, ht.2⟩ y hy
      rw [hσe, heb.graph_iff _ (eb.map_target htgt), eb.right_inv htgt,
        (hright t ⟨htb, ht.2⟩).2] at hL
      simpa [hκb.ne'] using hL
    obtain ⟨c, hc', hcq⟩ := hWL _ (hσW (mem_image_of_mem σ
      (show (t, y) ∈ Icc a' b' ×ˢ Icc (-1 : ℝ) 1 from ⟨⟨hta.le, htb.le⟩, hy⟩))) hL
    rw [← hσ0 c hc'] at hcq
    have := hσi (show (c, (0 : ℝ)) ∈ Icc a b ×ˢ Icc (-1 : ℝ) 1 from
      ⟨hc', by norm_num, by norm_num⟩) (show (t, y) ∈ Icc a b ×ˢ Icc (-1 : ℝ) 1 from ⟨ht, hy⟩) hcq
    simp only [Prod.mk.injEq] at this
    exact this.2.symm
  -- the coordinate
  have hrc : ∀ (χ : OpenPartialHomeomorph X ℂ) (k : ℝ → X) (u : ℂ) (d : ℝ),
      ContinuousOn k (Icc 0 1) → IsEdgeGerm χ k u d → δ / 2 ≤ d →
      ContinuousOn (fun t => ‖χ (k t)‖) (Icc 0 (δ / 2)) := fun χ k u d hk hg hd =>
    (χ.continuousOn.comp (hk.mono (Icc_subset_Icc le_rfl (by linarith)))
      fun t ht => hg.mem_source t ⟨ht.1, ht.2.trans hd⟩).norm
  obtain ⟨lam, hlm, hl₀, hl₁⟩ := exists_coordinate (r := fun t => ‖χ₀ (h t)‖)
    (r' := fun t => ‖χ₁ (g t)‖) (by linarith : 0 < a') (by linarith : a' < b')
    (by linarith : b' < 1)
    ((hrc χ₀ h u₀ δ₀ hc hg₀ (by linarith)).mono (Icc_subset_Icc le_rfl ha'.le))
    (hg₀.strictMonoOn.mono (Icc_subset_Icc le_rfl (by linarith))) hg₀.norm_zero
    ((hrc χ₁ g u₁ δ₁ hgc hg₁ (by linarith)).mono (Icc_subset_Icc le_rfl (by linarith)))
    (hg₁.strictMonoOn.mono (Icc_subset_Icc le_rfl (by linarith))) hg₁.norm_zero
  -- the chart
  have hσg : ContinuousOn (Function.invFunOn σ (Icc a b ×ˢ Icc (-1 : ℝ) 1))
      (σ '' (Icc a b ×ˢ Icc (-1) 1)) :=
    Jordan.continuousOn_invFunOn (isCompact_Icc.prod isCompact_Icc) hσc hσi
  set G : X → ℝ × ℝ := Function.invFunOn σ (Icc a b ×ˢ Icc (-1 : ℝ) 1)
  have hsub : Ioo a b ×ˢ Ioo (-1 : ℝ) 1 ⊆ Icc a b ×ˢ Icc (-1 : ℝ) 1 :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hG : ∀ p ∈ Ioo a b ×ˢ Ioo (-1 : ℝ) 1, G (σ p) = p := fun p hp =>
    hσi.leftInvOn_invFunOn (hsub hp)
  have hmemT : ∀ z ∈ Ioo (lam a) (lam b) ×ℂ Ioo (-1 : ℝ) 1,
      (lam.symm z.re, z.im) ∈ Ioo a b ×ˢ Ioo (-1 : ℝ) 1 := fun z hz =>
    ⟨⟨hlm.lt_iff_lt.1 (by rw [lam.apply_symm_apply]; exact hz.1.1),
      hlm.lt_iff_lt.1 (by rw [lam.apply_symm_apply]; exact hz.1.2)⟩, hz.2⟩
  let E : OpenPartialHomeomorph X ℂ :=
    { toFun := fun q => ⟨lam (G q).1, (G q).2⟩
      invFun := fun z => σ (lam.symm z.re, z.im)
      source := σ '' (Ioo a b ×ˢ Ioo (-1) 1)
      target := Ioo (lam a) (lam b) ×ℂ Ioo (-1 : ℝ) 1
      map_source' := by
        rintro _ ⟨p, hp, rfl⟩
        rw [Complex.mem_reProdIm, hG p hp]
        exact ⟨⟨hlm hp.1.1, hlm hp.1.2⟩, hp.2⟩
      map_target' := fun z hz => mem_image_of_mem σ (hmemT z hz)
      left_inv' := by
        rintro _ ⟨p, hp, rfl⟩
        simp [hG p hp]
      right_inv' := fun z hz => by simp [hG _ (hmemT z hz)]
      open_source := hσo
      open_target := isOpen_Ioo.reProdIm isOpen_Ioo
      continuousOn_toFun := by
        have hGc := hσg.mono (image_mono hsub)
        exact Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
          ((lam.continuous.comp_continuousOn hGc.fst).prodMk hGc.snd)
      continuousOn_invFun := hσc.comp
        ((lam.symm.continuous.comp Complex.continuous_re).prodMk
          Complex.continuous_im).continuousOn fun z hz => hsub (hmemT z hz) }
  have hEσ : ∀ p ∈ Ioo a b ×ˢ Ioo (-1 : ℝ) 1, σ p ∈ E.source ∧ E (σ p) = ⟨lam p.1, p.2⟩ :=
    fun p hp => ⟨mem_image_of_mem σ hp, by
      show (⟨lam (G (σ p)).1, (G (σ p)).2⟩ : ℂ) = _
      rw [hG p hp]⟩
  have hEh : ∀ t ∈ Ioo a b, h t ∈ E.source ∧ E (h t) = (lam t : ℂ) := fun t ht => by
    have := hEσ (t, 0) ⟨ht, by norm_num⟩
    rwa [hσ0 t (Ioo_subset_Icc_self ht)] at this
  -- near each end the chart is affine in the end chart
  have hagree : ∀ (e : OpenPartialHomeomorph X ℂ) (κ c p q : ℝ), κ ≠ 0 →
      (∀ t ∈ Ioo p q, ∀ y ∈ Ioo (-1 : ℝ) 1, e (σ (t, y)) = ⟨lam t + c, κ * y⟩) →
      ∀ t ∈ Ioo p q, t ∈ Ioo a b → AgreesAffinely E e (h t) := by
    intro e κ c p q hκ hv t ht htab
    obtain ⟨htE, htv⟩ := hEh t htab
    refine ⟨rayChart (one_ne_zero : (1 : ℂ) ≠ 0) (one_ne_zero : (1 : ℝ) ≠ 0) hκ, (c : ℂ), ?_⟩
    have hnhds : E.source ∩ E ⁻¹' {z | z.re ∈ Ioo (lam p) (lam q)} ∈ 𝓝 (h t) :=
      (E.isOpen_inter_preimage (isOpen_Ioo.preimage Complex.continuous_re)).mem_nhds
        ⟨htE, by rw [mem_preimage, htv]; exact ⟨hlm ht.1, hlm ht.2⟩⟩
    filter_upwards [hnhds] with x hx
    obtain ⟨⟨s, y⟩, hsy, rfl⟩ := hx.1
    have hx2 := hx.2
    rw [mem_preimage, (hEσ _ hsy).2] at hx2
    rw [(hEσ _ hsy).2, hv s ⟨hlm.lt_iff_lt.1 hx2.1, hlm.lt_iff_lt.1 hx2.2⟩ y hsy.2, rayChart_apply]
    apply Complex.ext <;> simp
  have hea' : AgreesAffinely E ea (h (3 * δ / 8)) := by
    refine hagree ea κa 0 a a' hκa.ne' (fun t ht y hy => ?_) _ ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩
    obtain ⟨htgt, hσe⟩ := hσa t (Ioo_subset_Icc_self ht) y (Ioo_subset_Icc_self hy)
    rw [hσe, ea.right_inv htgt, (hleft t (Ioo_subset_Icc_self ht)).2,
      hl₀ t ⟨by linarith [ht.1], ht.2.le⟩]
    apply Complex.ext <;> simp
  have heb' : AgreesAffinely E eb (h (1 - 3 * δ / 8)) := by
    refine hagree eb κb (-lam 1) b' b hκb.ne' (fun t ht y hy => ?_) _
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    obtain ⟨htgt, hσe⟩ := hσb t (Ioo_subset_Icc_self ht) y (Ioo_subset_Icc_self hy)
    have hlt := hl₁ t ⟨ht.1.le, by linarith [ht.2]⟩
    simp only [hgdef, sub_sub_cancel] at hlt
    rw [hσe, eb.right_inv htgt, (hright t (Ioo_subset_Icc_self ht)).2, ← hlt]
    apply Complex.ext <;> simp
    ring
  refine ⟨3 * δ / 8, 1 - 3 * δ / 8, E,
    { pos := by linarith
      lt := by linarith
      lt_one := by linarith
      left := fun t ht => hg₀.mem_source t ⟨ht.1, by linarith [ht.2]⟩
      right := fun t ht => ?_
      mem_source := fun t ht => (hEh t ⟨by linarith [ht.1], by linarith [ht.2]⟩).1
      source_inter := ?_
      graph_iff := ?_
      convex_target := ?_
      agrees_left := ?_
      agrees_right := ?_ }⟩
  · have hmem := hg₁.mem_source (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa only [hgdef, sub_sub_cancel] using hmem
  · rintro _ ⟨⟨⟨t, y⟩, hty, rfl⟩, hqL⟩
    have hy0 : y = 0 :=
      (hσL t (Ioo_subset_Icc_self hty.1) y (Ioo_subset_Icc_self hty.2)).1 hqL
    subst hy0
    rw [hσ0 t (Ioo_subset_Icc_self hty.1)]
    exact mem_image_of_mem h (haI (Ioo_subset_Icc_self hty.1))
  · rintro _ ⟨⟨t, y⟩, hty, rfl⟩
    rw [(hEσ _ hty).2]
    exact hσL t (Ioo_subset_Icc_self hty.1) y (Ioo_subset_Icc_self hty.2)
  · exact ((convex_Ioo _ _).linear_preimage Complex.reLm).inter
      ((convex_Ioo _ _).linear_preimage Complex.imLm)
  · exact (hea.agrees _ ((hleft _ ⟨by linarith, by linarith⟩).1)).trans hea'.symm
  · exact (heb.agrees _ ((hright _ ⟨by linarith, by linarith⟩).1)).trans heb'.symm

end Canon

end
