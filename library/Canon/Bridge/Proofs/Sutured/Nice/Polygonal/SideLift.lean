/-
How the map dual to a band winds along a path across the core in a chart.
-/
import Canon.Bridge.Proofs.Sutured.Nice.Polygonal.Unwound
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveDual
import Mathlib.Analysis.Convex.Contractible

/-!
# The winding across the core of a band

Off the core the map dual to a band has a lift that vanishes away from the band and jumps by a
turn at the core.  In a chart in which the core is the line `y = 1` a path from below to above
therefore lifts with the change of that lift less one turn.

## Main results

* `Sutured.Nice.exists_sideLift`, `Sutured.Nice.lift_sub_of_crossing`.
-/

noncomputable section

open Set Filter Topology Function Metric Real
open scoped Manifold ContDiff unitInterval

namespace Sutured.Nice

variable {S : Type*} [TopologicalSpace S] [T2Space S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {e : ℝ × ℝ → S}
  (he : Canon.IsAnnularBand (𝓡 2) e)

include he

omit [IsManifold (𝓡 2) ∞ S] in
/-- Off the core the dual map has a lift that vanishes away from the band and tends to `-π` on
the upper side and to `π` on the lower one. -/
theorem exists_sideLift :
    ∃ Λ : S → ℝ, (∀ x, Circle.exp (Λ x) = Canon.IsAnnularBand.dualMap e x) ∧
      (∀ x ∉ range e, Λ x = 0) ∧ ContinuousOn Λ (range fun t => e (t, (0 : ℝ)))ᶜ ∧
      (∀ t, Tendsto (fun w => Λ (e (t, w))) (𝓝[>] 0) (𝓝 (-π))) ∧
      ∀ t, Tendsto (fun w => Λ (e (t, w))) (𝓝[<] 0) (𝓝 π) := by
  set g : ℝ × ℝ → ℝ := fun q => 2 * π * Canon.Band.step q.2 - if 0 < q.2 then 2 * π else 0
  set Λ : S → ℝ := Function.extend e g fun _ => 0
  have hfac : FactorsThrough g e := he.factorsThrough fun _ _ _ => rfl
  have happ : ∀ q, Λ (e q) = g q := fun q => hfac.extend_apply _ q
  have hout : ∀ x ∉ range e, Λ x = 0 := fun x hx => Function.extend_apply' _ _ x hx
  have hexp : ∀ x, Circle.exp (Λ x) = Canon.IsAnnularBand.dualMap e x := by
    intro x
    by_cases hx : x ∈ range e
    · obtain ⟨q, rfl⟩ := hx
      rw [happ, he.dualMap_apply, Canon.Band.phase]
      simp only [g]
      split_ifs
      · rw [Circle.exp_sub, Circle.exp_two_pi, div_one]
      · rw [sub_zero]
    · rw [hout x hx, Circle.exp_zero, he.dualMap_eq_one]
      exact fun h => hx (image_subset_range _ _ h)
  set K := e '' (Icc (0 : ℝ) 1 ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))
  have hK : IsClosed K := ((isCompact_Icc.prod isCompact_Icc).image he.contMDiff.continuous).isClosed
  have hzero : ∀ x ∉ K, Λ x = 0 := by
    intro x hx
    by_cases hr : x ∈ range e
    · obtain ⟨⟨u, w⟩, rfl⟩ := hr
      have hw : w ∉ Icc (-(1 / 2) : ℝ) (1 / 2) := fun hw => hx ⟨(Int.fract u, w),
        ⟨⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩, hw⟩,
        by rw [← he.apply_add_int (Int.fract u) w ⌊u⌋, Int.fract_add_floor]⟩
      simp only [mem_Icc, not_and_or, not_le] at hw
      rw [happ]
      simp only [g, Canon.Band.step]
      rcases hw with h | h
      · rw [smoothTransition.zero_of_nonpos (by linarith), if_neg (by linarith)]
        ring
      · rw [smoothTransition.one_of_one_le (by linarith), if_pos (by linarith)]
        ring
    · exact hout x hr
  have hstep : Continuous Canon.Band.step := by
    exact smoothTransition.continuous.comp (continuous_id.add continuous_const)
  refine ⟨Λ, hexp, hout, fun x hx => ContinuousAt.continuousWithinAt ?_, fun t => ?_, fun t => ?_⟩
  · by_cases hr : x ∈ range e
    · obtain ⟨q, rfl⟩ := hr
      have hq : q.2 ≠ 0 := fun h => hx ⟨q.1, congrArg e (Prod.ext rfl h.symm)⟩
      rw [ContinuousAt, ← he.isLocalDiffeomorph.isLocalHomeomorph.map_nhds_eq q, tendsto_map'_iff,
        show Λ ∘ e = g from funext happ, happ]
      refine ContinuousAt.sub ((hstep.comp continuous_snd).const_mul _).continuousAt ?_
      rcases hq.lt_or_gt with h | h
      · exact continuousAt_const.congr (((isOpen_Iio.preimage continuous_snd).mem_nhds
          (x := q) h : _ ∈ 𝓝 q) |> fun hn => Filter.eventuallyEq_of_mem hn
            fun p hp => (if_neg (not_lt.2 (le_of_lt hp))).symm)
      · exact continuousAt_const.congr (Filter.eventuallyEq_of_mem
          ((isOpen_Ioi.preimage continuous_snd).mem_nhds (x := q) h)
          fun p hp => (if_pos hp).symm)
    · refine continuousAt_const.congr (Filter.eventuallyEq_of_mem
        (hK.isOpen_compl.mem_nhds fun h => hr (image_subset_range _ _ h))
        fun y hy => (hzero y hy).symm)
  · simp only [happ, g]
    refine ((tendsto_nhdsWithin_of_tendsto_nhds ((hstep.const_mul (2 * π)).tendsto 0)).sub
      (tendsto_const_nhds (x := 2 * π))).congr' ?_ |>.trans (le_of_eq ?_)
    · filter_upwards [self_mem_nhdsWithin] with w (hw : (0 : ℝ) < w) using by rw [if_pos hw]
    · rw [Canon.Band.step_eq_half_iff.2 rfl]; ring_nf
  · simp only [happ, g]
    refine ((tendsto_nhdsWithin_of_tendsto_nhds ((hstep.const_mul (2 * π)).tendsto 0)).sub
      (tendsto_const_nhds (x := (0 : ℝ)))).congr' ?_ |>.trans (le_of_eq ?_)
    · filter_upwards [self_mem_nhdsWithin] with w (hw : w < (0 : ℝ)) using by
        rw [if_neg hw.not_gt]
    · rw [Canon.Band.step_eq_half_iff.2 rfl]; ring_nf

omit [IsManifold (𝓡 2) ∞ S] in
/-- **Crossing the core.**  In a chart in which the core is the line `y = 1`, approached from
below by the upper side, a lift along a path from below to above changes by the change of the lift
off the core less one turn. -/
theorem lift_sub_of_crossing {c : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    (htgt : c.target = univ)
    (hcore : ∀ z ∈ c.source, z ∈ (range fun t => e (t, (0 : ℝ))) ↔ c z 1 = 1)
    {t : ℝ} (ht : e (t, 0) ∈ c.source) (hside : ∀ᶠ w in 𝓝[>] 0, c (e (t, w)) 1 < 1)
    {Λ : S → ℝ} (hΛ : ∀ x, Circle.exp (Λ x) = Canon.IsAnnularBand.dualMap e x)
    (hΛc : ContinuousOn Λ (range fun t => e (t, (0 : ℝ)))ᶜ)
    (hup : Tendsto (fun w => Λ (e (t, w))) (𝓝[>] 0) (𝓝 (-π)))
    (hdown : Tendsto (fun w => Λ (e (t, w))) (𝓝[<] 0) (𝓝 π))
    {τ : C(I, S)} (hτ : range τ ⊆ c.source) (h0 : c (τ 0) 1 < 1) (h1 : 1 < c (τ 1) 1)
    {L : C(I, ℝ)} (hL : ∀ s, Circle.exp (L s) = Canon.IsAnnularBand.dualMap e (τ s)) :
    L 1 - L 0 = Λ (τ 1) - Λ (τ 0) - 2 * π := by
  set E := EuclideanSpace ℝ (Fin 2)
  have hmem : ∀ v : E, c.symm v ∈ c.source := fun v => c.map_target (htgt ▸ mem_univ v)
  have hcv : ∀ v : E, c (c.symm v) = v := fun v => c.right_inv (htgt ▸ mem_univ v)
  have hsc : Continuous c.symm := by
    rw [← continuousOn_univ, ← htgt]; exact c.continuousOn_symm
  let f : C(E, Circle) := ⟨fun v => Canon.IsAnnularBand.dualMap e (c.symm v), by
    have h : Continuous fun x => (Canon.IsAnnularBand.dualMap e x : ℂ) :=
      he.contMDiff_dualMap.continuous
    exact (h.subtype_mk fun x => (Canon.IsAnnularBand.dualMap e x).2).comp hsc⟩
  obtain ⟨b, hb⟩ := Circle.exp_surjective (f 0)
  obtain ⟨Ψ, ⟨-, hΨ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f 0 b hb
  have hΨ' : ∀ v, Circle.exp (Ψ v) = Canon.IsAnnularBand.dualMap e (c.symm v) :=
    fun v => congrFun hΨ v
  -- on each side of the line the two lifts differ by a constant
  have hhalf : ∀ U : Set E, Convex ℝ U → (∀ v ∈ U, v 1 ≠ 1) → ∀ v ∈ U, ∀ w ∈ U,
      Ψ w - Ψ v = Λ (c.symm w) - Λ (c.symm v) := by
    intro U hU hne v hv w hw
    have : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.1 hU.isPreconnected
    have hoff : ∀ u ∈ U, c.symm u ∈ (range fun t => e (t, (0 : ℝ)))ᶜ := fun u hu h =>
      hne u hu (by simpa [hcv] using (hcore _ (hmem u)).1 h)
    exact lift_sub_eq (L := fun u : U => Ψ u) (L' := fun u : U => Λ (c.symm u))
      (Ψ.continuous.comp continuous_subtype_val)
      (hΛc.comp_continuous (hsc.comp continuous_subtype_val) fun u => hoff _ u.2)
      (fun u => by rw [hΨ', hΛ]) ⟨v, hv⟩ ⟨w, hw⟩
  have hlo : Convex ℝ {v : E | v 1 < 1} :=
    (convex_Iio (1 : ℝ)).linear_preimage (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1).toLinearMap
  have hhi : Convex ℝ {v : E | 1 < v 1} :=
    (convex_Ioi (1 : ℝ)).linear_preimage (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1).toLinearMap
  have hec := he.contMDiff.continuous
  -- a box about the point whose two halves go to the two sides
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (c.open_source.preimage hec) (t, 0) ht
  have hhalves : ∀ P : Set (ℝ × ℝ), Convex ℝ P → P ⊆ ball (t, 0) r → (∀ q ∈ P, q.2 ≠ 0) →
      (∀ q ∈ P, c (e q) 1 < 1) ∨ ∀ q ∈ P, 1 < c (e q) 1 := by
    intro P hP hPs hne
    have hne' : ∀ q ∈ P, c (e q) 1 ≠ 1 := fun q hq h => by
      obtain ⟨u, hu⟩ := (hcore _ (hball (hPs hq))).2 h
      exact hne q hq ((he.injective_mod (u, 0) q hu).1).symm
    have himg : IsPreconnected ((fun q => c (e q) 1) '' P) :=
      hP.isPreconnected.image _ ((PiLp.continuous_apply 2 _ 1).comp_continuousOn
        (c.continuousOn.comp hec.continuousOn fun q hq => hball (hPs hq)))
    have hsub : (fun q => c (e q) 1) '' P ⊆ Iio 1 ∪ Ioi 1 := by
      rintro _ ⟨q, hq, rfl⟩; exact (hne' q hq).lt_or_gt
    rcases himg.subset_or_subset isOpen_Iio isOpen_Ioi (Set.disjoint_left.2 fun x hx hx' =>
      lt_asymm (mem_Iio.1 hx) (mem_Ioi.1 hx')) hsub with h | h
    exacts [Or.inl fun q hq => h ⟨q, hq, rfl⟩, Or.inr fun q hq => h ⟨q, hq, rfl⟩]
  have hconv : ∀ T : Set ℝ, Convex ℝ T → Convex ℝ (ball (t, (0 : ℝ)) r ∩ Prod.snd ⁻¹' T) :=
    fun T hT => (convex_ball _ r).inter (hT.linear_preimage (LinearMap.snd ℝ ℝ ℝ))
  have hnear : ∀ᶠ w in 𝓝 (0 : ℝ), (t, w) ∈ ball (t, (0 : ℝ)) r :=
    (Continuous.prodMk_right t).continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr)
  have hup' : ∀ q ∈ ball (t, (0 : ℝ)) r ∩ Prod.snd ⁻¹' Ioi 0, c (e q) 1 < 1 := by
    refine (hhalves _ (hconv _ (convex_Ioi 0)) inter_subset_left fun q hq => ne_of_gt hq.2
      ).resolve_right fun h => ?_
    obtain ⟨w, hw, hwn, hw0⟩ :=
      (hside.and ((hnear.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
    exact absurd (h (t, w) ⟨hwn, hw0⟩) (not_lt.2 hw.le)
  have hdown' : ∀ q ∈ ball (t, (0 : ℝ)) r ∩ Prod.snd ⁻¹' Iio 0, 1 < c (e q) 1 := by
    refine (hhalves _ (hconv _ (convex_Iio 0)) inter_subset_left fun q hq => ne_of_lt hq.2
      ).resolve_left fun h => ?_
    -- the image of the box is open, so it has points above the line
    have hopen : IsOpen (c '' (e '' ball (t, 0) r)) :=
      c.isOpen_image_of_subset_source (he.isLocalDiffeomorph.isOpenMap _ isOpen_ball)
        (image_subset_iff.2 hball)
    have hp : c (e (t, 0)) ∈ c '' (e '' ball (t, 0) r) :=
      mem_image_of_mem c (mem_image_of_mem e (mem_ball_self hr))
    have hp1 : c (e (t, 0)) 1 = 1 := (hcore _ ht).1 ⟨t, rfl⟩
    obtain ⟨δ, hδ, hδs⟩ := Metric.isOpen_iff.1 hopen _ hp
    obtain ⟨_, ⟨⟨u, w⟩, hq, rfl⟩, hqv⟩ := hδs (show c (e (t, 0)) +
      (δ / 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ ball _ δ by
        rw [mem_ball, dist_self_add_left, norm_smul, PiLp.norm_single, norm_one, mul_one,
          Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
        exact half_lt_self hδ)
    have hgt : 1 < c (e (u, w)) 1 := by
      rw [hqv]; simp [hp1, hδ]
    rcases lt_trichotomy w 0 with hw | rfl | hw
    · exact absurd (h (u, w) ⟨hq, hw⟩) hgt.le.not_gt
    · exact absurd ((hcore _ (hball hq)).1 ⟨u, rfl⟩) hgt.ne'
    · exact absurd (hup' (u, w) ⟨hq, hw⟩) hgt.le.not_gt
  -- the two constants differ by a turn
  have hlift : L 1 - L 0 = Ψ (c (τ 1)) - Ψ (c (τ 0)) := lift_sub_eq L.continuous
    (Ψ.continuous.comp (c.continuousOn.comp_continuous τ.continuous fun s => hτ ⟨s, rfl⟩))
    (fun s => by rw [hL, comp_apply, comp_apply, hΨ', c.left_inv (hτ ⟨s, rfl⟩)]) 0 1
  set v₀ := c (e (t, 0))
  have hside' : ∀ {l : Filter ℝ}, l ≤ 𝓝 0 →
      Tendsto (fun w => Ψ (c (e (t, w)))) l (𝓝 (Ψ v₀)) := fun {l} hl =>
    (((Ψ.continuous.continuousAt.comp (c.continuousAt ht)).comp_of_eq
      (hec.comp (Continuous.prodMk_right t)).continuousAt rfl).tendsto).mono_left hl
  have hA : Ψ v₀ + π = Ψ (c (τ 0)) - Λ (τ 0) := by
    have hlim := (hside' (nhdsWithin_le_nhds (s := Ioi 0))).sub hup
    rw [sub_neg_eq_add] at hlim
    refine tendsto_nhds_unique (hlim.congr' ?_) tendsto_const_nhds
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw hw0
    have h := hhalf _ hlo (fun v hv => ne_of_lt hv) (c (τ 0)) h0 (c (e (t, w))) (hup' _ ⟨hw, hw0⟩)
    rw [c.left_inv (hτ ⟨0, rfl⟩), c.left_inv (hball hw)] at h
    linarith
  have hB : Ψ v₀ - π = Ψ (c (τ 1)) - Λ (τ 1) := by
    have hlim := (hside' (nhdsWithin_le_nhds (s := Iio 0))).sub hdown
    refine tendsto_nhds_unique (hlim.congr' ?_) tendsto_const_nhds
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw hw0
    have h := hhalf _ hhi (fun v hv => ne_of_gt hv) (c (τ 1)) h1 (c (e (t, w)))
      (hdown' _ ⟨hw, hw0⟩)
    rw [c.left_inv (hτ ⟨1, rfl⟩), c.left_inv (hball hw)] at h
    linarith
  linarith

end Sutured.Nice
