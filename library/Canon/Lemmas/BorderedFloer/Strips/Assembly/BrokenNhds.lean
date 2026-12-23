/-
Neighbourhoods of broken pairs in the orbit space.
-/
import Canon.Lemmas.BorderedFloer.Strips.Assembly.Orbits
import Canon.Lemmas.FloerAnalysis.CPT.StripPath
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Neighbourhoods of broken pairs

An orbit is near a pair of maps of the disc when, along the strip, it is uniformly near the first
moved below and the second moved above, the two moves being far apart.  These neighbourhoods are
open.  If the maps of the pair are not constant they shrink away from every map, so no orbit is
the pair and no single map is near it, and two pairs that are no translates of each other are
apart.

## Main definitions

* `FloerAnalysis.Orbits.brokenNhd`: the neighbourhoods.

## Main results

* `FloerAnalysis.Orbits.isOpen_brokenNhd`, `FloerAnalysis.Orbits.brokenNhd_mono`.
* `FloerAnalysis.Orbits.exists_disjoint_brokenNhd_nhds`: apart from single maps.
* `FloerAnalysis.Orbits.exists_disjoint_brokenNhd`: different pairs are apart.
* `FloerAnalysis.Orbits.exists_eventually_notMem_brokenNhd`: no orbit is the pair.
-/

open Metric Set Filter
open scoped Topology unitInterval

noncomputable section

namespace FloerAnalysis.Orbits

open StripPath (stripPoint topPoint bottomPoint)

variable {X : Type*} [MetricSpace X] (M : Set C(closedBall (0 : ℂ) 1, X))

/-- The orbits within `ε` of the pair `v₁`, `v₂`, moved more than `ε⁻¹` apart. -/
def brokenNhd (v₁ v₂ : C(closedBall (0 : ℂ) 1, X)) (ε : ℝ) : Set (Space M) :=
  mk M '' {w | ∃ c₁ c₂ ε', ε' < ε ∧ ε⁻¹ < c₂ - c₁ ∧ ∀ (s : I) (t : ℝ),
    (t ≤ (c₁ + c₂) / 2 → dist (w.1 (stripPoint (t, s))) (v₁ (stripPoint (t - c₁, s))) ≤ ε') ∧
    ((c₁ + c₂) / 2 ≤ t → dist (w.1 (stripPoint (t, s))) (v₂ (stripPoint (t - c₂, s))) ≤ ε')}

variable {M}

/-- The neighbourhoods of a pair are open. -/
theorem isOpen_brokenNhd (hinv : ∀ τ, ∀ u ∈ M, translate τ u ∈ M)
    (v₁ v₂ : C(closedBall (0 : ℂ) 1, X)) (ε : ℝ) : IsOpen (brokenNhd M v₁ v₂ ε) := by
  refine (isOpenQuotientMap_mk hinv).isOpenMap _ (isOpen_iff_mem_nhds.2 ?_)
  rintro w ⟨c₁, c₂, ε', hε', hc, h⟩
  have hnhd : {w' : M | dist w'.1 w.1 < (ε - ε') / 2} ∈ 𝓝 w :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds
      (ball_mem_nhds _ (by linarith : (0 : ℝ) < (ε - ε') / 2))
  filter_upwards [hnhd] with w' hw'
  refine ⟨c₁, c₂, ε' + (ε - ε') / 2, by linarith, hc, fun s t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
  · linarith [dist_triangle (w'.1 (stripPoint (t, s))) (w.1 (stripPoint (t, s)))
      (v₁ (stripPoint (t - c₁, s))), (h s t).1 ht,
      (ContinuousMap.dist_apply_le_dist (f := w'.1) (g := w.1) (stripPoint (t, s))).trans hw'.le]
  · linarith [dist_triangle (w'.1 (stripPoint (t, s))) (w.1 (stripPoint (t, s)))
      (v₂ (stripPoint (t - c₂, s))), (h s t).2 ht,
      (ContinuousMap.dist_apply_le_dist (f := w'.1) (g := w.1) (stripPoint (t, s))).trans hw'.le]

/-- They shrink. -/
theorem brokenNhd_mono (v₁ v₂ : C(closedBall (0 : ℂ) 1, X)) {ε ε' : ℝ} (hε : 0 < ε)
    (hle : ε ≤ ε') : brokenNhd M v₁ v₂ ε ⊆ brokenNhd M v₁ v₂ ε' := by
  refine image_mono ?_
  rintro w ⟨c₁, c₂, e, he, hc, h⟩
  exact ⟨c₁, c₂, e, he.trans_le hle, (inv_anti₀ hε hle).trans_lt hc, h⟩

/-- A map with one value on the strip is constant. -/
theorem eq_of_forall_stripPoint {v : C(closedBall (0 : ℂ) 1, X)} {a : X}
    (h : ∀ (s : I) (t : ℝ), v (stripPoint (t, s)) = a) (z z' : closedBall (0 : ℂ) 1) :
    v z = v z' := by
  have hv : ⇑v = fun _ => a := StripPath.denseRange_stripPoint.equalizer v.continuous
    continuous_const (funext fun q => h q.2 q.1)
  rw [hv]

/-- Far up a map has its value at the upper end, far down that at the lower. -/
theorem tendsto_apply_stripPoint (v : C(closedBall (0 : ℂ) 1, X)) {ι : Type*} {l : Filter ι}
    {x : ι → ℝ} (t : ℝ) (s : I) :
    (Tendsto x l atTop → Tendsto (fun j => v (stripPoint (t + x j, s))) l (𝓝 (v topPoint))) ∧
      (Tendsto x l atBot → Tendsto (fun j => v (stripPoint (t + x j, s))) l
        (𝓝 (v bottomPoint))) := by
  refine ⟨fun hx => fun W hW => ?_, fun hx => fun W hW => ?_⟩
  · obtain ⟨R, hR⟩ := StripPath.exists_forall_mem_top (v.continuous.continuousAt hW)
    exact (hx.eventually_ge_atTop (R - t)).mono fun j hj => hR (_, s) (by linarith)
  · obtain ⟨R, hR⟩ := StripPath.exists_forall_mem_bottom (v.continuous.continuousAt hW)
    exact (hx.eventually_le_atBot (R - t)).mono fun j hj => hR (_, s) (by linarith)

/-- Along an ultrafilter a real sequence tends to `±∞` or to a number. -/
theorem tendsto_cases {ι : Type*} (l : Ultrafilter ι) (x : ι → ℝ) :
    Tendsto x l atTop ∨ Tendsto x l atBot ∨ ∃ a, Tendsto x l (𝓝 a) := by
  by_cases h₁ : ∃ a, ∀ᶠ j in (l : Filter ι), x j ≤ a
  · by_cases h₂ : ∃ b, ∀ᶠ j in (l : Filter ι), b ≤ x j
    · obtain ⟨a, ha⟩ := h₁
      obtain ⟨b, hb⟩ := h₂
      obtain ⟨c, -, hc⟩ := isCompact_Icc.ultrafilter_le_nhds (l.map x)
        (le_principal_iff.2 ((hb.and ha).mono fun j hj => hj) : (l.map x : Filter ℝ) ≤ 𝓟 (Icc b a))
      exact .inr (.inr ⟨c, hc⟩)
    · push Not at h₂
      exact .inr (.inl (tendsto_atBot.2 fun b => (h₂ b).mono fun j hj => hj.le))
  · push Not at h₁
    exact .inl (tendsto_atTop.2 fun a => (h₁ a).mono fun j hj => hj.le)

/-- **A map near a pair is a translate of one of the two.**  If moved maps tend at each point to
`f`, which is not constant, and are uniformly near the pair moved far apart, the moves differ from
one of the two by a number, by which that map of the pair is moved to `f`. -/
theorem eq_translate_or {ι : Type*} (l : Ultrafilter ι)
    {u : ι → C(closedBall (0 : ℂ) 1, X)} {c c₁ c₂ ε : ι → ℝ}
    {f v₁ v₂ : C(closedBall (0 : ℂ) 1, X)}
    (hu : ∀ (s : I) (t : ℝ), Tendsto (fun j => u j (stripPoint (t + c j, s))) l
      (𝓝 (f (stripPoint (t, s)))))
    (hε : Tendsto ε l (𝓝 0)) (hgap : Tendsto (fun j => c₂ j - c₁ j) l atTop)
    (hnear : ∀ᶠ j in (l : Filter ι), ∀ (s : I) (t : ℝ),
      (t ≤ (c₁ j + c₂ j) / 2 →
        dist (u j (stripPoint (t, s))) (v₁ (stripPoint (t - c₁ j, s))) ≤ ε j) ∧
      ((c₁ j + c₂ j) / 2 ≤ t →
        dist (u j (stripPoint (t, s))) (v₂ (stripPoint (t - c₂ j, s))) ≤ ε j))
    (hf : ∃ z z', f z ≠ f z') :
    (∃ a, Tendsto (fun j => c j - c₁ j) l (𝓝 a) ∧ translate a v₁ = f) ∨
      ∃ a, Tendsto (fun j => c j - c₂ j) l (𝓝 a) ∧ translate a v₂ = f := by
  have hone : ∀ (s : I) (t : ℝ), (∀ᶠ j in (l : Filter ι), t + c j ≤ (c₁ j + c₂ j) / 2) →
      Tendsto (fun j => v₁ (stripPoint (t + (c j - c₁ j), s))) l
        (𝓝 (f (stripPoint (t, s)))) := fun s t hside => by
    refine (hu s t).congr_dist (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hε)
    filter_upwards [hnear, hside] with j hj ht
    simpa [add_sub_assoc] using (hj s _).1 ht
  have htwo : ∀ (s : I) (t : ℝ), (∀ᶠ j in (l : Filter ι), (c₁ j + c₂ j) / 2 ≤ t + c j) →
      Tendsto (fun j => v₂ (stripPoint (t + (c j - c₂ j), s))) l
        (𝓝 (f (stripPoint (t, s)))) := fun s t hside => by
    refine (hu s t).congr_dist (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hε)
    filter_upwards [hnear, hside] with j hj ht
    simpa [add_sub_assoc] using (hj s _).2 ht
  have hmove : ∀ {v : C(closedBall (0 : ℂ) 1, X)} {x : ι → ℝ} {a : ℝ}, Tendsto x l (𝓝 a) →
      (∀ s t, Tendsto (fun j => v (stripPoint (t + x j, s))) l (𝓝 (f (stripPoint (t, s))))) →
      translate a v = f := fun {v x a} hx h => by
    refine ContinuousMap.ext (congrFun (StripPath.denseRange_stripPoint.equalizer
      (translate a v).continuous f.continuous (funext fun q => ?_)))
    show translate a v (GLUB.stripPointIn q.2 q.1) = f (stripPoint q)
    rw [GLUB.translate_stripPointIn]
    exact tendsto_nhds_unique (((v.continuous.comp stripPoint.continuous).tendsto
      (q.1 + a, q.2)).comp ((hx.const_add q.1).prodMk_nhds tendsto_const_nhds)) (h q.2 q.1)
  rcases tendsto_cases l fun j => c j - c₁ j with h₁ | h₁ | ⟨a, ha⟩
  rotate_left
  · -- below both
    refine absurd hf fun ⟨z, z', hz⟩ => hz (eq_of_forall_stripPoint (a := v₁ bottomPoint)
      (fun s t => tendsto_nhds_unique (hone s t ?_) ((tendsto_apply_stripPoint v₁ t s).2 h₁)) z z')
    filter_upwards [h₁.eventually_le_atBot (-t), hgap.eventually_ge_atTop 0] with j hj hg
    linarith
  · refine .inl ⟨a, ha, hmove ha fun s t => hone s t ?_⟩
    filter_upwards [ha.eventually (Iio_mem_nhds (lt_add_one a)),
      hgap.eventually_ge_atTop (2 * (t + (a + 1)))] with j hj hg
    linarith
  rcases tendsto_cases l fun j => c j - c₂ j with h₂ | h₂ | ⟨a, ha⟩
  · -- above both
    refine absurd hf fun ⟨z, z', hz⟩ => hz (eq_of_forall_stripPoint (a := v₂ topPoint)
      (fun s t => tendsto_nhds_unique (htwo s t ?_) ((tendsto_apply_stripPoint v₂ t s).1 h₂)) z z')
    filter_upwards [h₂.eventually_ge_atTop (-t), hgap.eventually_ge_atTop 0] with j hj hg
    linarith
  · -- between the two: the values at the inner ends
    exfalso
    have hval : range (fun q : ℝ × I => f (stripPoint q)) ⊆ {v₁ topPoint, v₂ bottomPoint} := by
      rintro _ ⟨⟨t, s⟩, rfl⟩
      rcases Ultrafilter.eventually_or.1 (Eventually.of_forall (f := (l : Filter ι)) fun j =>
        le_total (t + c j) ((c₁ j + c₂ j) / 2)) with h | h
      · exact .inl (tendsto_nhds_unique (hone s t h) ((tendsto_apply_stripPoint v₁ t s).1 h₁))
      · exact .inr (tendsto_nhds_unique (htwo s t h) ((tendsto_apply_stripPoint v₂ t s).2 h₂))
    have hsub : (range fun q : ℝ × I => f (stripPoint q)).Subsingleton := by
      refine not_nontrivial_iff.1 fun hnt => ?_
      exact (isPreconnected_range (f.continuous.comp stripPoint.continuous)).infinite_of_nontrivial
        hnt ((toFinite _).subset hval)
    obtain ⟨z, z', hz⟩ := hf
    exact hz (eq_of_forall_stripPoint (a := f (stripPoint (0, 0)))
      (fun s t => hsub ⟨(t, s), rfl⟩ ⟨(0, 0), rfl⟩) z z')
  · refine .inr ⟨a, ha, hmove ha fun s t => htwo s t ?_⟩
    filter_upwards [ha.eventually (Ioi_mem_nhds (sub_one_lt a)),
      hgap.eventually_ge_atTop (2 * (-t - (a - 1)))] with j hj hg
    linarith

/-- A sequence of orbits in neighbourhoods shrinking to a pair gives moved maps. -/
theorem exists_maps_of_mem_brokenNhd {v₁ v₂ : C(closedBall (0 : ℂ) 1, X)} {p : Space M} {ε : ℝ}
    (hp : p ∈ brokenNhd M v₁ v₂ ε) (w : M) (hw : mk M w = p) :
    ∃ c₁ c₂, ε⁻¹ < c₂ - c₁ ∧ ∀ (s : I) (t : ℝ),
      (t ≤ (c₁ + c₂) / 2 → dist (w.1 (stripPoint (t, s))) (v₁ (stripPoint (t - c₁, s))) ≤ ε) ∧
      ((c₁ + c₂) / 2 ≤ t →
        dist (w.1 (stripPoint (t, s))) (v₂ (stripPoint (t - c₂, s))) ≤ ε) := by
  obtain ⟨w', ⟨c₁, c₂, e, he, hc, h⟩, hw'⟩ := hp
  obtain ⟨τ, hτ⟩ := mk_eq_mk_iff.1 (hw'.trans hw.symm)
  have key : ∀ (s : I) (t : ℝ), w.1 (stripPoint (t, s)) = w'.1 (stripPoint (t + τ, s)) :=
    fun s t => by
      rw [← hτ]
      exact GLUB.translate_stripPointIn τ w'.1 s t
  refine ⟨c₁ - τ, c₂ - τ, by linarith, fun s t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
  · rw [key, show t - (c₁ - τ) = t + τ - c₁ by ring]
    exact ((h s _).1 (by linarith)).trans he.le
  · rw [key, show t - (c₂ - τ) = t + τ - c₂ by ring]
    exact ((h s _).2 (by linarith)).trans he.le

/-- **A pair is apart from single maps.** -/
theorem exists_disjoint_brokenNhd_nhds {v₁ v₂ : C(closedBall (0 : ℂ) 1, X)}
    (h₁ : ∃ z z', v₁ z ≠ v₁ z') (h₂ : ∃ z z', v₂ z ≠ v₂ z') (v : C(closedBall (0 : ℂ) 1, X)) :
    ∃ ε > 0, ∃ U ∈ 𝓝 v, Disjoint (brokenNhd M v₁ v₂ ε) (mk M '' (Subtype.val ⁻¹' U)) := by
  by_contra! hcon
  have hstep : ∀ j : ℕ, ∃ (u : M) (c₁ c₂ : ℝ), dist u.1 v < ((j : ℝ) + 1)⁻¹ ∧
      (j : ℝ) + 1 < c₂ - c₁ ∧ ∀ (s : I) (t : ℝ),
        (t ≤ (c₁ + c₂) / 2 →
          dist (u.1 (stripPoint (t, s))) (v₁ (stripPoint (t - c₁, s))) ≤ ((j : ℝ) + 1)⁻¹) ∧
        ((c₁ + c₂) / 2 ≤ t →
          dist (u.1 (stripPoint (t, s))) (v₂ (stripPoint (t - c₂, s))) ≤ ((j : ℝ) + 1)⁻¹) := by
    intro j
    have hj : (0 : ℝ) < ((j : ℝ) + 1)⁻¹ := by positivity
    obtain ⟨p, hp, u, hu, hup⟩ := not_disjoint_iff.1 (hcon _ hj _ (ball_mem_nhds v hj))
    obtain ⟨c₁, c₂, hc, h⟩ := exists_maps_of_mem_brokenNhd hp u hup
    exact ⟨u, c₁, c₂, hu, by rwa [inv_inv] at hc, h⟩
  choose u c₁ c₂ hu hc h using hstep
  obtain ⟨z, z', hz⟩ := h₁
  let l : Ultrafilter ℕ := Ultrafilter.of atTop
  have hl : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hε : Tendsto (fun j : ℕ => ((j : ℝ) + 1)⁻¹) l (𝓝 0) :=
    ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).inv_tendsto_atTop).mono_left hl
  have hlim : ∀ (s : I) (x : ℕ → ℝ) (a : X),
      Tendsto (fun j => v (stripPoint (x j, s))) l (𝓝 a) →
      Tendsto (fun j => (u j).1 (stripPoint (x j, s))) l (𝓝 a) := fun s x a hx =>
    hx.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun j => by
      rw [dist_comm]
      exact (ContinuousMap.dist_apply_le_dist _).trans (hu j).le) hε)
  have hgap : Tendsto (fun j => c₂ j - c₁ j) l atTop :=
    (tendsto_atTop_mono (fun j => (hc j).le)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mono_left hl
  -- one of the two moves escapes
  rcases tendsto_cases l c₂ with h' | h'
  · obtain ⟨z, z', hz'⟩ := h₂
    refine hz' (eq_of_forall_stripPoint (a := v topPoint) (fun s t => ?_) z z')
    refine (tendsto_nhds_unique ((hlim s (fun j => t + c₂ j) _
      ((tendsto_apply_stripPoint v t s).1 h')).congr_dist (squeeze_zero'
        (Eventually.of_forall fun _ => dist_nonneg) ?_ hε)) tendsto_const_nhds).symm
    filter_upwards [hgap.eventually_ge_atTop (-2 * t)] with j hj
    simpa using (h j s _).2 (show (c₁ j + c₂ j) / 2 ≤ t + c₂ j by linarith)
  · have h₁' : Tendsto c₁ l atBot := by
      rw [show c₁ = fun j => c₂ j + -(c₂ j - c₁ j) from funext fun j => by ring]
      rcases h' with h' | ⟨a, ha⟩
      · exact h'.atBot_add_atBot (tendsto_neg_atTop_atBot.comp hgap)
      · exact ha.add_atBot (tendsto_neg_atTop_atBot.comp hgap)
    refine hz (eq_of_forall_stripPoint (a := v bottomPoint) (fun s t => ?_) z z')
    refine (tendsto_nhds_unique ((hlim s (fun j => t + c₁ j) _
      ((tendsto_apply_stripPoint v t s).2 h₁')).congr_dist (squeeze_zero'
        (Eventually.of_forall fun _ => dist_nonneg) ?_ hε)) tendsto_const_nhds).symm
    filter_upwards [hgap.eventually_ge_atTop (2 * t)] with j hj
    simpa using (h j s _).1 (show t + c₁ j ≤ (c₁ j + c₂ j) / 2 by linarith)

/-- **No orbit is the pair.** -/
theorem exists_eventually_notMem_brokenNhd (hinv : ∀ τ, ∀ u ∈ M, translate τ u ∈ M)
    {v₁ v₂ : C(closedBall (0 : ℂ) 1, X)} (h₁ : ∃ z z', v₁ z ≠ v₁ z')
    (h₂ : ∃ z z', v₂ z ≠ v₂ z') (p : Space M) :
    ∃ ε > 0, ∀ᶠ q in 𝓝 p, q ∉ brokenNhd M v₁ v₂ ε := by
  obtain ⟨w, rfl⟩ := Quotient.mk_surjective p
  obtain ⟨ε, hε, U, hU, hd⟩ := exists_disjoint_brokenNhd_nhds (M := M) h₁ h₂ w.1
  exact ⟨ε, hε, mem_of_superset ((isOpenQuotientMap_mk hinv).isOpenMap.image_mem_nhds
    (continuous_subtype_val.continuousAt.preimage_mem_nhds hU)) fun q hq h =>
      disjoint_left.1 hd h hq⟩

/-- **Different pairs are apart.** -/
theorem exists_disjoint_brokenNhd {v₁ v₂ v₁' v₂' : C(closedBall (0 : ℂ) 1, X)}
    (h₁ : ∃ z z', v₁ z ≠ v₁ z') (h₂ : ∃ z z', v₂ z ≠ v₂ z')
    (hne : ¬ ((∃ a, translate a v₁' = v₁) ∧ ∃ a, translate a v₂' = v₂)) :
    ∃ ε > 0, Disjoint (brokenNhd M v₁ v₂ ε) (brokenNhd M v₁' v₂' ε) := by
  by_contra! hcon
  have hstep : ∀ j : ℕ, ∃ (w : M) (c₁ c₂ d₁ d₂ : ℝ),
      (j : ℝ) + 1 < c₂ - c₁ ∧ (j : ℝ) + 1 < d₂ - d₁ ∧ (∀ (s : I) (t : ℝ),
        (t ≤ (c₁ + c₂) / 2 →
          dist (w.1 (stripPoint (t, s))) (v₁ (stripPoint (t - c₁, s))) ≤ ((j : ℝ) + 1)⁻¹) ∧
        ((c₁ + c₂) / 2 ≤ t →
          dist (w.1 (stripPoint (t, s))) (v₂ (stripPoint (t - c₂, s))) ≤ ((j : ℝ) + 1)⁻¹)) ∧
      ∀ (s : I) (t : ℝ),
        (t ≤ (d₁ + d₂) / 2 →
          dist (w.1 (stripPoint (t, s))) (v₁' (stripPoint (t - d₁, s))) ≤ ((j : ℝ) + 1)⁻¹) ∧
        ((d₁ + d₂) / 2 ≤ t →
          dist (w.1 (stripPoint (t, s))) (v₂' (stripPoint (t - d₂, s))) ≤ ((j : ℝ) + 1)⁻¹) := by
    intro j
    obtain ⟨p, hp, hp'⟩ := not_disjoint_iff.1 (hcon ((j : ℝ) + 1)⁻¹ (by positivity))
    obtain ⟨w, rfl⟩ := Quotient.mk_surjective p
    obtain ⟨c₁, c₂, hc, h⟩ := exists_maps_of_mem_brokenNhd hp w rfl
    obtain ⟨d₁, d₂, hd, h'⟩ := exists_maps_of_mem_brokenNhd hp' w rfl
    rw [inv_inv] at hc hd
    exact ⟨w, c₁, c₂, d₁, d₂, hc, hd, h, h'⟩
  choose w c₁ c₂ d₁ d₂ hc hd h h' using hstep
  let l : Ultrafilter ℕ := Ultrafilter.of atTop
  have hl : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hj : Tendsto (fun j : ℕ => (j : ℝ) + 1) l atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).mono_left hl
  have hε : Tendsto (fun j : ℕ => ((j : ℝ) + 1)⁻¹) l (𝓝 0) := hj.inv_tendsto_atTop
  have hc' := tendsto_atTop_mono (fun j => (hc j).le) hj
  have hd' := tendsto_atTop_mono (fun j => (hd j).le) hj
  have hu₁ : ∀ (s : I) (t : ℝ), Tendsto (fun j => (w j).1 (stripPoint (t + c₁ j, s))) l
      (𝓝 (v₁ (stripPoint (t, s)))) := fun s t => by
    refine (tendsto_const_nhds (x := v₁ (stripPoint (t, s)))).congr_dist
      (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hε)
    filter_upwards [hc'.eventually_ge_atTop (2 * t)] with j hj'
    simpa [dist_comm] using (h j s _).1 (show t + c₁ j ≤ (c₁ j + c₂ j) / 2 by linarith)
  have hu₂ : ∀ (s : I) (t : ℝ), Tendsto (fun j => (w j).1 (stripPoint (t + c₂ j, s))) l
      (𝓝 (v₂ (stripPoint (t, s)))) := fun s t => by
    refine (tendsto_const_nhds (x := v₂ (stripPoint (t, s)))).congr_dist
      (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hε)
    filter_upwards [hc'.eventually_ge_atTop (-2 * t)] with j hj'
    simpa [dist_comm] using (h j s _).2 (show (c₁ j + c₂ j) / 2 ≤ t + c₂ j by linarith)
  have hnear : ∀ᶠ j in (l : Filter ℕ), _ := Eventually.of_forall h'
  rcases eq_translate_or l hu₁ hε hd' hnear h₁ with ⟨a, ha, ha'⟩ | ⟨a, ha, ha'⟩ <;>
    rcases eq_translate_or l hu₂ hε hd' hnear h₂ with ⟨b, hb, hb'⟩ | ⟨b, hb, hb'⟩
  · exact not_tendsto_nhds_of_tendsto_atTop hc' (b - a) ((hb.sub ha).congr fun j => by ring)
  · exact hne ⟨⟨a, ha'⟩, b, hb'⟩
  · exact not_tendsto_nhds_of_tendsto_atTop (hc'.atTop_add_atTop hd') (b - a)
      ((hb.sub ha).congr fun j => by ring)
  · exact not_tendsto_nhds_of_tendsto_atTop hc' (b - a) ((hb.sub ha).congr fun j => by ring)

end FloerAnalysis.Orbits
