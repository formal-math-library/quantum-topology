/-
The gap on a space of orbits near a broken pair, and levels of functions along a half line.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.Gap
import Canon.Lemmas.FloerAnalysis.GLUB.Reduction

/-!
# The gap along an end

A gluable pair gives a continuous function of the orbits near it which differs as little as one
likes from the distance of the times of any nearby splice.  Along a half line on which it grows
without bound it runs, between some two times, exactly through a given interval.

## Main results

* `FarFloer.Signs.exists_Icc_between`: two levels along a half line.
* `FarFloer.Signs.eventually_straddle`: values on both sides where the derivative is positive.
* `FarFloer.Signs.exists_orbit_gap`: the gap.
-/

open Metric Set Filter Topology
open scoped Manifold ContDiff
open FloerAnalysis FloerAnalysis.GLUB
open HeegaardFloer (IsWhitneyDisk WhitneyClass moduliSpace)

noncomputable section

namespace FarFloer.Signs

/-- A continuous function on a half line tending to infinity runs, between some two times,
exactly through any interval above its first value. -/
theorem exists_Icc_between {G : ℝ → ℝ} {L : ℝ} (hG : ContinuousOn G (Ici L))
    (hlim : Tendsto G atTop atTop) {g s : ℝ} (hg : G L ≤ g) (hs : 0 < s) :
    ∃ l₁ l₂, L ≤ l₁ ∧ l₁ < l₂ ∧ G l₁ = g ∧ G l₂ = g + s ∧
      ∀ l ∈ Icc l₁ l₂, G l ∈ Icc g (g + s) := by
  obtain ⟨M, hM, hLM⟩ := ((hlim.eventually_ge_atTop (g + s)).and (eventually_ge_atTop L)).exists
  have hc : ContinuousOn G (Icc L M) := hG.mono Icc_subset_Ici_self
  obtain ⟨l₂, ⟨hl₂, hl₂g⟩, hmin⟩ := (isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
      ).exists_isLeast (s := Icc L M ∩ G ⁻¹' Ici (g + s)) ⟨M, ⟨hLM, le_rfl⟩, hM⟩
  have hbelow : ∀ l ∈ Icc L M, l < l₂ → G l < g + s := fun l hl hlt =>
    not_le.1 fun h => hlt.not_ge (hmin ⟨hl, h⟩)
  have hc₂ : ContinuousOn G (Icc L l₂) := hc.mono (Icc_subset_Icc le_rfl hl₂.2)
  have h₂ : G l₂ = g + s := by
    obtain ⟨l, hl, hlg⟩ := intermediate_value_Icc hl₂.1 hc₂
      (show g + s ∈ Icc (G L) (G l₂) from ⟨by linarith, hl₂g⟩)
    rcases hl.2.lt_or_eq with h | rfl
    · exact absurd hlg (hbelow l ⟨hl.1, hl.2.trans hl₂.2⟩ h).ne
    · exact hlg
  obtain ⟨l₁, ⟨hl₁, hl₁g⟩, hmax⟩ := (isCompact_Icc.of_isClosed_subset
    (hc₂.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
      ).exists_isGreatest (s := Icc L l₂ ∩ G ⁻¹' Iic g) ⟨L, ⟨le_rfl, hl₂.1⟩, hg⟩
  have habove : ∀ l ∈ Icc L l₂, l₁ < l → g < G l := fun l hl hlt =>
    not_le.1 fun h => hlt.not_ge (hmax ⟨hl, h⟩)
  have h₁ : G l₁ = g := by
    obtain ⟨l, hl, hlg⟩ := intermediate_value_Icc hl₁.2 (hc₂.mono (Icc_subset_Icc hl₁.1 le_rfl))
      (show g ∈ Icc (G l₁) (G l₂) from ⟨hl₁g, by linarith⟩)
    rcases hl.1.lt_or_eq with h | rfl
    · exact absurd hlg (habove l ⟨hl₁.1.trans hl.1, hl.2⟩ h).ne'
    · exact hlg
  have hlt : l₁ < l₂ := lt_of_le_of_ne hl₁.2 fun h => by rw [h] at h₁; linarith
  refine ⟨l₁, l₂, hl₁.1, hlt, h₁, h₂, fun l hl => ⟨?_, ?_⟩⟩
  · rcases hl.1.lt_or_eq with h | rfl
    exacts [(habove l ⟨hl₁.1.trans hl.1, hl.2⟩ h).le, h₁.ge]
  · rcases hl.2.lt_or_eq with h | rfl
    exacts [(hbelow l ⟨hl₁.1.trans hl.1, hl.2.trans hl₂.2⟩ h).le, h₂.le]

/-- Where the derivative is positive the values at nearby times on the two sides straddle. -/
theorem eventually_straddle {f : ℝ → ℝ} {D : ℝ} (hf : HasDerivAt f D 0) (hD : 0 < D) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), f (-t) < f 0 ∧ f 0 < f t := by
  have h := (hasDerivAt_iff_tendsto_slope.1 hf).eventually (eventually_gt_nhds hD)
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2
      ⟨by simpa using tendsto_nhdsWithin_of_tendsto_nhds (continuous_neg.tendsto (0 : ℝ)),
        eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => by simp [ht.ne']⟩
  filter_upwards [h.filter_mono (nhdsWithin_mono _ fun t (ht : 0 < t) => ht.ne'), hneg.eventually h,
    self_mem_nhdsWithin] with t hp hn (ht : 0 < t)
  rw [slope_def_field, sub_zero] at hp hn
  rw [div_pos_iff_of_pos_right ht] at hp
  rcases div_pos_iff.1 hn with ⟨-, h'⟩ | ⟨h', -⟩
  · linarith
  · exact ⟨by linarith, by linarith⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {J : ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p} {Tα Tβ : Set X} {x y z : X}
  {φ : WhitneyClass Tα Tβ x z} {u₁ u₂ : C(closedBall (0 : ℂ) 1, X)}

/-- **The gap of an orbit** near a gluable pair. -/
theorem exists_orbit_gap (hglue : IsGluable I J φ id u₁ u₂) (h₁ : IsWhitneyDisk Tα Tβ x y u₁)
    (h₂ : IsWhitneyDisk Tα Tβ y z u₂) (hne₁ : ∃ s t, stripCurve id u₁ s t ≠ x)
    (hne₂ : ∃ s t, stripCurve id u₂ s t ≠ z) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∃ G : UnparametrizedModuliSpace I J Tα Tβ x z φ → ℝ,
      ContinuousOn G {m | ∃ v, UnparametrizedModuliSpace.mk I J Tα Tβ x z φ v = m ∧
        IsNearBroken (stripCurve id u₁) (stripCurve id u₂) ε (stripCurve id v.1)} ∧
      ∀ v a b, IsSplicedAt (stripCurve id u₁) (stripCurve id u₂) ε a b (stripCurve id v.1) →
        IsNearBroken (stripCurve id u₁) (stripCurve id u₂) ε (stripCurve id v.1) →
        |G (UnparametrizedModuliSpace.mk I J Tα Tβ x z φ v) - (b - a)| ≤ η := by
  classical
  obtain ⟨Ξ₁, Ξ₂, hΞ₁, hΞ₂, -, -⟩ := hglue
  have hl₁ := hasLimits_stripCurve continuous_id h₁
  have hl₂ := hasLimits_stripCurve continuous_id h₂
  have hc₁ := continuous_stripCurve_apply (W := X) continuous_id u₁
  have hc₂ := continuous_stripCurve_apply (W := X) continuous_id u₂
  obtain ⟨e₁, he₁, c₁, hcont₁, hshift₁, r₁, -, hc₁'⟩ := exists_centre
    (ev := fun v : moduliSpace I J Tα Tβ x z φ => v.1) (π := stripPointIn)
    continuous_subtype_val hl₁ hl₂ hne₁ hne₂ hc₁ hc₂ (pick := fun a _ => a)
    (fun _ _ _ _ _ h _ => h) (fun _ _ _ => rfl) hΞ₁ (half_pos hη)
  obtain ⟨e₂, he₂, c₂, hcont₂, hshift₂, r₂, -, hc₂'⟩ := exists_centre
    (ev := fun v : moduliSpace I J Tα Tβ x z φ => v.1) (π := stripPointIn)
    continuous_subtype_val hl₁ hl₂ hne₁ hne₂ hc₁ hc₂ (pick := fun _ b => b)
    (fun _ _ _ _ _ _ h => h) (fun _ _ _ => rfl) hΞ₂ (half_pos hη)
  set ε := min e₁ e₂
  have hε : 0 < ε := lt_min he₁ he₂
  let q := UnparametrizedModuliSpace.mk I J Tα Tβ x z φ
  let near := fun v : moduliSpace I J Tα Tβ x z φ =>
    IsNearBroken (stripCurve id u₁) (stripCurve id u₂) ε (stripCurve id v.1)
  let G := fun m => if h : ∃ v, q v = m ∧ near v then c₂ h.choose - c₁ h.choose else 0
  have hG : ∀ v, near v → G (q v) = c₂ v - c₁ v := fun v hv => by
    have h : ∃ w, q w = q v ∧ near w := ⟨v, rfl, hv⟩
    obtain ⟨he, hw⟩ := h.choose_spec
    simp only [G]
    rw [dif_pos h]
    obtain ⟨τ, hτ⟩ := exists_eq_shift_of_mk_eq he.symm
    rw [hshift₁ h.choose v τ (hw.mono hε (min_le_left _ _)) hτ,
      hshift₂ h.choose v τ (hw.mono hε (min_le_right _ _)) hτ]
    ring
  refine ⟨ε, hε, G, ?_, fun v a b hab hv => ?_⟩
  · have ho : IsOpen {v | near v} := isOpen_iff_mem_nhds.2 fun v ⟨a, b, δ, hδ, hab, hd⟩ => by
      filter_upwards [(continuous_subtype_val.tendsto v).eventually
        (ball_mem_nhds v.1 (sub_pos.2 hδ))] with w hw
      refine ⟨a, b, δ + dist w.1 v.1, by linarith, hab, fun s t => ?_⟩
      refine (dist_triangle _ (stripCurve id v.1 s t) _).trans ?_
      linarith [hd s t, ContinuousMap.dist_apply_le_dist (f := w.1) (g := v.1) (stripPointIn s t),
        show dist (stripCurve id w.1 s t) (stripCurve id v.1 s t) =
          dist (w.1 (stripPointIn s t)) (v.1 (stripPointIn s t)) from rfl]
    rintro _ ⟨v, rfl, hv⟩
    refine ContinuousAt.continuousWithinAt ?_
    have hc : ContinuousAt (fun w => c₂ w - c₁ w) v :=
      ((hcont₂.mono fun w (hw : near w) => hw.mono hε (min_le_right _ _)).sub
        (hcont₁.mono fun w (hw : near w) => hw.mono hε (min_le_left _ _))).continuousAt
          (ho.mem_nhds hv)
    have hG' : ContinuousAt (G ∘ q) v :=
      hc.congr (mem_of_superset (ho.mem_nhds hv) fun w hw => (hG w hw).symm)
    exact (tendsto_map'_iff.2 hG'.tendsto).mono_left (isOpenQuotientMap_mk.isOpenMap.nhds_le v)
  · rw [hG v hv]
    obtain ⟨h1, -⟩ := hc₁' v a b (hab.mono hε (min_le_left _ _)) (hv.mono hε (min_le_left _ _))
    obtain ⟨h2, -⟩ := hc₂' v a b (hab.mono hε (min_le_right _ _)) (hv.mono hε (min_le_right _ _))
    obtain ⟨a1, a2⟩ := abs_le.1 h1
    obtain ⟨b1, b2⟩ := abs_le.1 h2
    exact abs_le.2 ⟨by linarith, by linarith⟩

end FarFloer.Signs

end
