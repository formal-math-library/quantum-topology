/-
Two paths along one edge of a PLCW decomposition.
-/
import Canon.Lemmas.BordismPresentation.StringNet.PLCW.Orient

/-!
# Two paths along one edge

Two piecewise-linear paths that run once along the same open edge differ in a piecewise-linear
change of the time, up to the direction.

## Main definitions

* `BordismPresentation.StringNets.IsPLTimeChange`: a piecewise-linear change of the time.

## Main results

* `BordismPresentation.StringNets.IsEdgePath.exists_isPLTimeChange`: the change between two paths.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology BordismPresentation.StringNet
open scoped Manifold

universe s

/-- A piecewise-linear change of the time on `[0, 1]`. -/
structure IsPLTimeChange (θ : ℝ → ℝ) : Prop where
  strictMonoOn : StrictMonoOn θ (Icc 0 1)
  zero : θ 0 = 0
  one : θ 1 = 1
  continuousOn : ContinuousOn θ (Icc 0 1)
  exists_breaks : ∃ B : Set ℝ, B.Finite ∧ ∀ x y, 0 ≤ x → x < y → y ≤ 1 → (∀ b ∈ B, b ∉ Ioo x y) →
    ∃ c m : ℝ, ∀ t ∈ Icc x y, θ t = c + t * m

theorem IsPLTimeChange.mapsTo {θ : ℝ → ℝ} (hθ : IsPLTimeChange θ) : MapsTo θ (Icc 0 1) (Icc 0 1) :=
  fun t ht => by
    rw [← hθ.zero, ← hθ.one]
    exact ⟨hθ.strictMonoOn.monotoneOn ⟨le_rfl, zero_le_one⟩ ht ht.1,
      hθ.strictMonoOn.monotoneOn ht ⟨zero_le_one, le_rfl⟩ ht.2⟩

theorem IsPLTimeChange.mapsTo_Ioo {θ : ℝ → ℝ} (hθ : IsPLTimeChange θ) :
    MapsTo θ (Ioo 0 1) (Ioo 0 1) := fun t ht => by
  rw [← hθ.zero, ← hθ.one]
  exact ⟨hθ.strictMonoOn ⟨le_rfl, zero_le_one⟩ (Ioo_subset_Icc_self ht) ht.1,
    hθ.strictMonoOn (Ioo_subset_Icc_self ht) ⟨zero_le_one, le_rfl⟩ ht.2⟩

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] [T2Space S] {P a : Set S} {γ δ : ℝ → S}

omit [T2Space S] in
/-- A path along an edge is continuous. -/
theorem IsEdgePath.continuousOn (hγ : IsEdgePath P a γ) : ContinuousOn γ (Icc 0 1) :=
  continuousOn_iff_continuous_domRestrict.2 hγ.isPLPath.1

/-- Points close to an inner point of an edge have close times. -/
theorem IsEdgePath.exists_nhds (hPa : Disjoint P a) (hγ : IsEdgePath P a γ) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ N ∈ 𝓝 (γ t), ∀ u ∈ Icc (0 : ℝ) 1, γ u ∈ N → |u - t| < ε := by
  have hK : IsCompact (γ '' (Icc 0 1 \ Ioo (t - ε) (t + ε))) :=
    (isCompact_Icc.diff isOpen_Ioo).image_of_continuousOn (hγ.continuousOn.mono sdiff_subset)
  refine ⟨_, hK.isClosed.isOpen_compl.mem_nhds fun ⟨u, hu, e⟩ => ?_, fun u hu h => ?_⟩
  · have hta : γ t ∈ a := hγ.image_eq ▸ mem_image_of_mem γ ht
    rcases hu.1.1.eq_or_lt with rfl | h0
    · exact disjoint_left.1 hPa hγ.zero_mem (e ▸ hta)
    rcases hu.1.2.eq_or_lt with rfl | h1
    · exact disjoint_left.1 hPa hγ.one_mem (e ▸ hta)
    · obtain rfl := hγ.injOn ⟨h0, h1⟩ ht e
      exact hu.2 ⟨by linarith, by linarith⟩
  · by_contra hc
    refine h ⟨u, ⟨hu, fun hu' => hc ?_⟩, rfl⟩
    rw [abs_lt]
    constructor <;> linarith [hu'.1, hu'.2]

omit [T2Space S] in
/-- The change of the time is straight for a short time after each time. -/
theorem exists_straight_right (hγ : IsEdgePath P a γ) (hδ : IsEdgePath P a δ) {θ : ℝ → ℝ}
    (hmono : StrictMono θ) (hc : Continuous θ) (h1 : θ 1 = 1)
    (hθ : ∀ t ∈ Icc (0 : ℝ) 1, δ t = γ (θ t)) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (h0 : 0 ≤ θ t) :
    ∃ η > 0, ∃ m : ℝ, ∀ s ∈ Icc (0 : ℝ) η, θ (t + s) = θ t + s * m := by
  have hθt : θ t ∈ Ico (0 : ℝ) 1 := ⟨h0, h1 ▸ hmono ht.2⟩
  have he := (PL.plGroupoid 𝓘(ℝ, ℂ)).chart_mem_maximalAtlas (δ t)
  have hte := mem_chart_source ℂ (δ t)
  have hte' : γ (θ t) ∈ (chartAt ℂ (δ t)).source := hθ t (Ico_subset_Icc_self ht) ▸ hte
  obtain ⟨η₁, hη₁, hη₁', w, hw⟩ := exists_segment_germ hδ.isPLPath he ht hte
  obtain ⟨η₂, hη₂, hη₂', u, hu⟩ := exists_segment_germ hγ.isPLPath he hθt hte'
  have hu0 : u ≠ 0 := by
    rintro rfl
    have h2 := hu (η₂ / 2) ⟨by linarith, by linarith⟩
    have h3 := hu (η₂ / 3) ⟨by linarith, by linarith⟩
    have := hγ.injOn (x₁ := θ t + η₂ / 2) ⟨by linarith, by linarith⟩
      (x₂ := θ t + η₂ / 3) ⟨by linarith, by linarith⟩
      ((chartAt ℂ (δ t)).injOn h2.1 h3.1 (by rw [h2.2, h3.2, smul_zero, smul_zero]))
    linarith
  obtain ⟨η, hη, hηball⟩ := Metric.eventually_nhds_iff.1
    (hc.continuousAt.eventually (Iio_mem_nhds (lt_add_of_pos_right (θ t) hη₂)))
  refine ⟨min η₁ (η / 2), lt_min hη₁ (half_pos hη), (w * (starRingEnd ℂ) u).re / ‖u‖ ^ 2,
    fun s hs => ?_⟩
  have hs1 : s ≤ η₁ := hs.2.trans (min_le_left _ _)
  have hx0 : θ t ≤ θ (t + s) := hmono.monotone (by linarith [hs.1])
  have hx1 : θ (t + s) < θ t + η₂ := hηball (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hs.1]
    linarith [hs.2.trans (min_le_right η₁ (η / 2))])
  have e1 := (hw s ⟨hs.1, hs1⟩).2
  have e2 := (hu (θ (t + s) - θ t) ⟨by linarith, by linarith⟩).2
  rw [add_sub_cancel, ← hθ _ ⟨by linarith [ht.1, hs.1], by linarith⟩, e1,
    ← hθ t (Ico_subset_Icc_self ht), add_right_inj] at e2
  have e3 := congrArg (fun z => (z * (starRingEnd ℂ) u).re) e2
  have e4 : (u * (starRingEnd ℂ) u).re = ‖u‖ ^ 2 := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp only [smul_mul_assoc, Complex.smul_re, smul_eq_mul, e4] at e3
  have : ‖u‖ ^ 2 ≠ 0 := by positivity
  field_simp
  linarith

/-- A strictly increasing change of the time inside extends to the ends. -/
theorem IsEdgePath.exists_isPLTimeChange_of_strictMonoOn (hγ : IsEdgePath P a γ)
    (hδ : IsEdgePath P a δ) {τ : ℝ → ℝ}
    (hτ : ∀ t ∈ Ioo (0 : ℝ) 1, τ t ∈ Ioo (0 : ℝ) 1 ∧ γ (τ t) = δ t)
    (hmono : StrictMonoOn τ (Ioo 0 1)) :
    ∃ θ, IsPLTimeChange θ ∧ ∀ t ∈ Icc (0 : ℝ) 1, δ t = γ (θ t) := by
  classical
  let θ : ℝ → ℝ := fun t => if t ∈ Ioo (0 : ℝ) 1 then τ t else t
  have hin : ∀ t ∈ Ioo (0 : ℝ) 1, θ t = τ t := fun t ht => if_pos ht
  have hout : ∀ t ∉ Ioo (0 : ℝ) 1, θ t = t := fun t ht => if_neg ht
  have hθmono : StrictMono θ := fun t u htu => by
    by_cases ht : t ∈ Ioo (0 : ℝ) 1 <;> by_cases hu : u ∈ Ioo (0 : ℝ) 1
    · rw [hin t ht, hin u hu]
      exact hmono ht hu htu
    · rw [hin t ht, hout u hu]
      have : 1 ≤ u := by
        by_contra hc
        exact hu ⟨ht.1.trans htu, not_le.1 hc⟩
      linarith [(hτ t ht).1.2]
    · rw [hout t ht, hin u hu]
      have : t ≤ 0 := by
        by_contra hc
        exact ht ⟨not_le.1 hc, htu.trans hu.2⟩
      linarith [(hτ u hu).1.1]
    · rw [hout t ht, hout u hu]
      exact htu
  have hsurj : Function.Surjective θ := fun y => by
    by_cases hy : y ∈ Ioo (0 : ℝ) 1
    · obtain ⟨t, ht, e⟩ : γ y ∈ δ '' Ioo 0 1 := by
        rw [hδ.image_eq, ← hγ.image_eq]
        exact mem_image_of_mem γ hy
      refine ⟨t, (hin t ht).trans (hγ.injOn (hτ t ht).1 hy ((hτ t ht).2.trans e))⟩
    · exact ⟨y, hout y hy⟩
  have hθc : Continuous θ := hθmono.monotone.continuous_of_surjective hsurj
  have h0 : θ 0 = 0 := hout 0 (by simp)
  have h1 : θ 1 = 1 := hout 1 (by simp)
  have hmaps : MapsTo θ (Icc 0 1) (Icc 0 1) := fun t ht =>
    ⟨h0 ▸ hθmono.monotone ht.1, h1 ▸ hθmono.monotone ht.2⟩
  have heq : EqOn δ (γ ∘ θ) (Icc 0 1) := EqOn.of_subset_closure (s := Ioo 0 1)
    (fun t ht => by rw [Function.comp_apply, hin t ht, (hτ t ht).2]) hδ.continuousOn
    (hγ.continuousOn.comp hθc.continuousOn hmaps) Ioo_subset_Icc_self
    (by rw [closure_Ioo zero_ne_one])
  refine ⟨θ, ⟨hθmono.strictMonoOn _, h0, h1, hθc.continuousOn, ?_⟩, heq⟩
  have hright : ∀ x ∈ Icc (0 : ℝ) 1, ∃ η > 0, ∃ m : ℝ, ∀ s ∈ Icc (0 : ℝ) η, x + s ≤ 1 →
      θ (x + s) = θ x + s * m := fun x hx => by
    rcases hx.2.lt_or_eq with h | rfl
    · obtain ⟨η, hη, m, h⟩ := exists_straight_right hγ hδ hθmono hθc h1 heq ⟨hx.1, h⟩ (hmaps hx).1
      exact ⟨η, hη, m, fun s hs _ => h s hs⟩
    · refine ⟨1, one_pos, 0, fun s hs hs' => ?_⟩
      rw [show s = 0 by linarith [hs.1]]
      simp
  have hleft : ∀ x ∈ Icc (0 : ℝ) 1, ∃ η > 0, ∃ m : ℝ, ∀ s ∈ Icc (0 : ℝ) η, 0 ≤ x - s →
      θ (x - s) = θ x - s * m := fun x hx => by
    rcases hx.1.lt_or_eq with h | rfl
    · obtain ⟨η, hη, m, h⟩ := exists_straight_right hγ.reverse hδ.reverse
        (θ := fun t => 1 - θ (1 - t))
        (fun t u htu => by linarith [hθmono (show 1 - u < 1 - t by linarith)])
        (by fun_prop) (by simp [h0])
        (fun t ht => by
          rw [sub_sub_cancel]
          exact heq ⟨by linarith [ht.2], by linarith [ht.1]⟩) (t := 1 - x)
        ⟨by linarith [hx.2], by linarith⟩
        (by rw [sub_sub_cancel]; linarith [(hmaps hx).2])
      refine ⟨η, hη, m, fun s hs _ => ?_⟩
      have := h s hs
      rw [sub_sub_cancel, show 1 - (1 - x + s) = x - s by ring] at this
      linarith
    · refine ⟨1, one_pos, 0, fun s hs hs' => ?_⟩
      rw [show s = 0 by linarith [hs.1]]
      simp
  obtain ⟨B, hB, h⟩ := isCompact_Icc.induction_on (s := Icc (0 : ℝ) 1)
    (p := fun K => ∃ B : Set ℝ, B.Finite ∧ ∀ t ∈ K, t ∉ B → ∃ a ∈ B, ∃ b ∈ B, t ∈ Ioo a b ∧
      ∃ c m : ℝ, ∀ u ∈ Icc a b, u ∈ Icc (0 : ℝ) 1 → θ u = c + u * m)
    ⟨∅, finite_empty, fun t ht => ht.elim⟩
    (fun K K' h ⟨B, hB, h'⟩ => ⟨B, hB, fun t ht => h' t (h ht)⟩)
    (fun K K' ⟨B, hB, h⟩ ⟨B', hB', h'⟩ => ⟨B ∪ B', hB.union hB', fun t ht htB => by
      rw [mem_union, not_or] at htB
      rcases ht with ht | ht
      · obtain ⟨a, ha, b, hb, h⟩ := h t ht htB.1
        exact ⟨a, .inl ha, b, .inl hb, h⟩
      · obtain ⟨a, ha, b, hb, h⟩ := h' t ht htB.2
        exact ⟨a, .inr ha, b, .inr hb, h⟩⟩) fun x hx => by
      obtain ⟨η, hη, m, h⟩ := hright x hx
      obtain ⟨η', hη', m', h'⟩ := hleft x hx
      refine ⟨Ioo (x - η') (x + η), mem_nhdsWithin_of_mem_nhds
        (Ioo_mem_nhds (by linarith) (by linarith)), {x - η', x, x + η}, by simp, fun t ht htx => ?_⟩
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at htx
      rcases lt_or_gt_of_ne htx.2.1 with hxt | hxt
      · refine ⟨x - η', by simp, x, by simp, ⟨ht.1, hxt⟩, θ x - x * m', m', fun u hu hu' => ?_⟩
        have := h' (x - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩ (by linarith [hu'.1])
        rw [sub_sub_cancel] at this
        rw [this]
        ring
      · refine ⟨x, by simp, x + η, by simp, ⟨hxt, ht.2⟩, θ x - x * m, m, fun u hu hu' => ?_⟩
        have := h (u - x) ⟨by linarith [hu.1], by linarith [hu.2]⟩ (by linarith [hu'.2])
        rw [add_sub_cancel] at this
        rw [this]
        ring
  refine ⟨B, hB, fun x y hx hxy hy hBxy => ?_⟩
  have hm : (x + y) / 2 ∈ Ioo x y := ⟨by linarith, by linarith⟩
  obtain ⟨a, ha, b, hb, hab, c, m, h⟩ := h ((x + y) / 2) ⟨by linarith, by linarith⟩
    fun hc => hBxy _ hc hm
  have hax : a ≤ x := not_lt.1 fun hc => hBxy a ha ⟨hc, hab.1.trans hm.2⟩
  have hyb : y ≤ b := not_lt.1 fun hc => hBxy b hb ⟨hm.1.trans hab.2, hc⟩
  exact ⟨c, m, fun t ht => h t ⟨hax.trans ht.1, ht.2.trans hyb⟩ ⟨hx.trans ht.1, ht.2.trans hy⟩⟩

/-- **Two paths along one edge** differ in a change of the time, up to the direction. -/
theorem IsEdgePath.exists_isPLTimeChange (hPa : Disjoint P a) (hγ : IsEdgePath P a γ)
    (hδ : IsEdgePath P a δ) : ∃ θ, IsPLTimeChange θ ∧
      ((∀ t ∈ Icc (0 : ℝ) 1, δ t = γ (θ t)) ∨ ∀ t ∈ Icc (0 : ℝ) 1, δ t = γ (1 - θ t)) := by
  let τ : ℝ → ℝ := fun t => Function.invFunOn γ (Ioo 0 1) (δ t)
  have hτ : ∀ t ∈ Ioo (0 : ℝ) 1, τ t ∈ Ioo (0 : ℝ) 1 ∧ γ (τ t) = δ t := fun t ht =>
    Function.invFunOn_pos (by
      have : δ t ∈ γ '' Ioo 0 1 := by
        rw [hγ.image_eq, ← hδ.image_eq]
        exact mem_image_of_mem δ ht
      exact this)
  have hτi : InjOn τ (Ioo 0 1) := fun t ht u hu e => hδ.injOn ht hu (by
    rw [← (hτ t ht).2, ← (hτ u hu).2, e])
  have hτc : ContinuousOn τ (Ioo 0 1) := fun t ht => Metric.tendsto_nhds.2 fun ε hε => by
    obtain ⟨N, hN, h⟩ := hγ.exists_nhds hPa (hτ t ht).1 hε
    rw [(hτ t ht).2] at hN
    filter_upwards [(hδ.continuousOn.mono Ioo_subset_Icc_self) t ht hN, self_mem_nhdsWithin]
      with u hu hu'
    exact h _ (Ioo_subset_Icc_self (hτ u hu').1) ((hτ u hu').2.symm ▸ hu)
  rcases hτc.strictMonoOn_of_injOn_Ioo one_pos hτi with h | h
  · obtain ⟨θ, hθ, e⟩ := hγ.exists_isPLTimeChange_of_strictMonoOn hδ hτ h
    exact ⟨θ, hθ, .inl e⟩
  · obtain ⟨θ, hθ, e⟩ := hγ.reverse.exists_isPLTimeChange_of_strictMonoOn hδ
      (τ := fun t => 1 - τ t) (fun t ht => ⟨⟨by linarith [(hτ t ht).1.2],
        by linarith [(hτ t ht).1.1]⟩, by rw [sub_sub_cancel, (hτ t ht).2]⟩)
      fun t ht u hu htu => by linarith [h ht hu htu]
    exact ⟨θ, hθ, .inr e⟩

end BordismPresentation.StringNets
