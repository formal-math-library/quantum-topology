/-
An orbit does not stay long in a thin film at the edge of a side.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.Increase
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Orbits
import Canon.Lemmas.Bordism.FlowLine
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Existence

/-!
# No turn between the edges

An orbit in the edge of a side would keep the sign at zero, where it increases, so no orbit stays
for a given time in a film thin enough.  Away from the sheet the region between the edges of a thin
cut is such a film.  So a curve between the edges that follows the field, except on an interval
on which the real part of `φ` moves little, has positive real part throughout once it is next to
the sheet somewhere: it does not turn round to the other side of the sheet.

## Main results

* `Canon.Sutured.exists_film_time`
* `Canon.Sutured.BetweenData.exists_noTurn`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff
open Sutured

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {h s : N → ℝ}

/-- **No long orbit in a thin film.**  If a field crosses the edge of a compact side by a sign
that increases along it at its zeros there, then for every time no orbit stays that long in a
film at the edge that is thin enough. -/
theorem exists_film_time {X : N → EuclideanSpace ℝ (Fin 3)} {ψ : ℝ → N → N}
    (hψ : IsFlowOf ψ X) [T2Space N] (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) (hK : IsCompact {x | 0 ≤ h x})
    (hedge : ∀ x, h x = 0 → rateAlong X h x = -s x)
    (hsign : ∀ x, h x = 0 → s x = 0 → 0 < rateAlong X s x) {τ : ℝ} (hτ : 0 < τ) :
    ∃ η > 0, ∀ x, ∃ t ∈ Icc 0 τ, h (ψ t x) ∉ Icc 0 η := by
  by_contra! hcon
  let A : ℕ → Set N := fun n => {x | ∀ t ∈ Icc (0 : ℝ) τ, h (ψ t x) ∈ Icc 0 (1 / (n + 1 : ℝ))}
  have hc : ∀ t, Continuous fun x => h (ψ t x) := fun t =>
    hh.continuous.comp (hψ.continuous.comp (continuous_const.prodMk continuous_id))
  have hclosed : ∀ n, IsClosed (A n) := fun n => by
    simp only [A, ofPred_forall]
    exact isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_Icc.preimage (hc t)
  have hsub : ∀ n, A n ⊆ {x | 0 ≤ h x} := fun n x hx => by
    simpa [hψ.map_zero] using (hx 0 ⟨le_rfl, hτ.le⟩).1
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed A
    (fun n x hx t ht => ⟨(hx t ht).1, (hx t ht).2.trans (by gcongr; linarith)⟩)
    (fun n => (hcon (1 / (n + 1 : ℝ)) (by positivity)).imp fun x hx => hx)
    (hK.of_isClosed_subset (hclosed 0) (hsub 0)) hclosed
  -- the limit orbit lies in the edge
  have h0 : ∀ t ∈ Icc 0 τ, h (ψ t x) = 0 := fun t ht => by
    refine le_antisymm ?_ (mem_iInter.1 hx 0 t ht).1
    exact ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat
      fun n => (mem_iInter.1 hx n t ht).2
  have hs0 : ∀ t ∈ Ioo 0 τ, s (ψ t x) = 0 := fun t ht => by
    have hd : HasDerivAt (fun u => h (ψ u x)) 0 t :=
      (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        (eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun u hu => h0 u (Ioo_subset_Icc_self hu))
    have h1 := hd.unique (hψ.hasDerivAt_comp (hh.mdifferentiable (by simp)) x t)
    have h2 := h1.trans (hedge _ (h0 t (Ioo_subset_Icc_self ht)))
    linarith
  have ht : τ / 2 ∈ Ioo 0 τ := ⟨by linarith, by linarith⟩
  have hd : HasDerivAt (fun u => s (ψ u x)) 0 (τ / 2) :=
    (hasDerivAt_const (τ / 2) (0 : ℝ)).congr_of_eventuallyEq
      (eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) hs0)
  exact (hsign _ (h0 _ (Ioo_subset_Icc_self ht)) (hs0 _ ht)).ne
    (hd.unique (hψ.hasDerivAt_comp (hs.mdifferentiable (by simp)) x (τ / 2)))

namespace BetweenData

variable {φ : N → ℂ} (B : BetweenData h s φ)

include B in
/-- The base field crosses the edge by the sign. -/
theorem rate_base_edge {x : N} (hx : h x = 0) : rateAlong B.base h x = -s x := by
  rcases le_or_gt B.zone (φ x).re with hz | hz
  · exact B.edge_base x hx.ge (hx ▸ B.depth_pos) hz
  · have h1 := B.edge_base_mul x hx.ge (hx ▸ B.depth_pos)
    simp only [hx, zero_mul, add_zero] at h1
    have hne : (2 - 2 * (φ x).re) ≠ 0 := by linarith [B.zone_mem.2]
    exact mul_left_cancel₀ hne (h1.trans (mul_neg _ _).symm)

/-- **No turn.**  For thin cuts, a curve between the edges that follows the field except on an
interval on which the real part of `φ` moves little has positive real part throughout, if it is
next to the sheet somewhere. -/
theorem exists_noTurn [T2Space N] [CompactSpace N] (hK : IsCompact {x | 0 ≤ h x}) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀, ∀ r : ℝ, ∀ (c : ℝ → N) (a b p q : ℝ), ContinuousOn c (Icc a b) →
      (∀ t ∈ Icc a b, c t ∈ B.between ε) →
      IsMIntegralCurveOn (I := 𝓡 3) c (fun y => B.field r y) (Icc a p) →
      IsMIntegralCurveOn (I := 𝓡 3) c (fun y => B.field r y) (Icc q b) →
      (∀ t ∈ Icc a b ∩ Icc p q, ∀ t' ∈ Icc a b ∩ Icc p q,
        |(φ (c t')).re - (φ (c t)).re| ≤ 1 / 8) →
      ∀ u ∈ Icc a b, B.zone ≤ (φ (c u)).re → ∀ t ∈ Icc a b, 0 < (φ (c t)).re := by
  obtain ⟨ψ, hψ⟩ := exists_isFlowOf B.contMDiff_base
  have hre : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).re :=
    Complex.reCLM.contDiff.contMDiff.comp B.contMDiff_map
  obtain ⟨C₀, hC₀⟩ := hK.bddAbove_image
    (contMDiff_rateAlong hre B.contMDiff_base).continuous.abs.continuousOn
  set C := max C₀ 1
  have hC1 : 1 ≤ C := le_max_right _ _
  have hC : ∀ x, 0 ≤ h x → |rateAlong B.base (fun y => (φ y).re) x| ≤ C := fun x hx =>
    (hC₀ ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  obtain ⟨η, hη, hfilm⟩ := exists_film_time hψ B.contMDiff_height B.contMDiff_sign hK
    (fun x hx => B.rate_base_edge hx) B.sign_base
    (show (0 : ℝ) < 1 / (32 * C) by positivity)
  refine ⟨η, hη, fun ε hε r c a b p q hc hin hp hq hmid u hu hzu t ht => ?_⟩
  set f : ℝ → ℝ := fun w => (φ (c w)).re
  have hfc : ContinuousOn f (Icc a b) := hre.continuous.comp_continuousOn hc
  -- on a piece that follows the field away from the sheet the real part moves little
  have piece : ∀ i j, i ≤ j → Icc i j ⊆ Icc a b →
      (i = j ∨ IsMIntegralCurveOn (I := 𝓡 3) c (fun y => B.field r y) (Icc i j)) →
      (∀ w ∈ Icc i j, f w ≤ 1 / 4) → |f j - f i| ≤ 1 / 32 := by
    intro i j hij hsub hcur hle
    rcases hcur with rfl | hcur
    · simp
    have hbase : IsMIntegralCurveOn (I := 𝓡 3) c (fun y => B.base y) (Icc i j) := fun w hw => by
      have h1 := hcur w hw
      have hfield : B.field r (c w) = B.base (c w) := by
        rw [BetweenData.field, SlabAngle.speedShift_outer (.inl (hle w hw)), zero_smul, add_zero]
      simpa only [hfield] using h1
    have horb : ∀ w ∈ Icc i j, c w = ψ (w - i) (c i) := by
      have hcur' : IsMIntegralCurveOn (I := 𝓡 3) (fun w => ψ (w + -i) (c i)) (fun y => B.base y)
          (Icc i j) := ((hψ.isIntegralCurve (c i)).comp_add (-i)).isMIntegralCurveOn _
      exact fun w hw => Manifold.eqOn_Icc_of_isMIntegralCurveOn hbase hcur'
        (fun v _ => (B.contMDiff_base.of_le (by simp)).contMDiffAt) (by simp [hψ.map_zero]) hw
    have hd : ∀ w ∈ Icc i j, HasDerivAt (fun v => (φ (ψ (v - i) (c i))).re)
        (rateAlong B.base (fun y => (φ y).re) (ψ (w - i) (c i))) w := fun w _ => by
      exact (hψ.hasDerivAt_comp (hre.mdifferentiable (by simp)) (c i) (w - i)).comp_sub_const w i
    have hlen : j - i < 1 / (32 * C) := by
      by_contra! hlong
      obtain ⟨v, hv, hout⟩ := hfilm (c i)
      have hv' : i + v ∈ Icc i j := ⟨by linarith [hv.1], by linarith [hv.2]⟩
      refine hout ?_
      rw [show ψ v (c i) = c (i + v) by rw [horb _ hv', add_sub_cancel_left]]
      obtain ⟨h1, h2⟩ := hin _ (hsub hv')
      refine ⟨h1, ?_⟩
      rw [B.gauge_eq h1] at h2
      have h3 : f (i + v) ≤ 1 / 4 := hle _ hv'
      nlinarith [hε.2]
    have hbound := (convex_Icc i j).norm_image_sub_le_of_norm_hasDerivWithin_le (C := C)
      (fun w hw => (hd w hw).hasDerivWithinAt)
      (fun w hw => by rw [Real.norm_eq_abs, ← horb w hw]; exact hC _ (hin _ (hsub hw)).1)
      (left_mem_Icc.2 hij) (right_mem_Icc.2 hij)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hij),
      ← horb i (left_mem_Icc.2 hij), ← horb j (right_mem_Icc.2 hij)] at hbound
    refine hbound.trans ((mul_le_mul_of_nonneg_left hlen.le (by linarith)).trans_eq ?_)
    field_simp
  -- three pieces
  have drop : ∀ i j, i ≤ j → Icc i j ⊆ Icc a b → (∀ w ∈ Icc i j, f w ≤ 1 / 4) →
      |f j - f i| < 1 / 4 := by
    intro i j hij hsub hle
    set m₁ := max i (min j p)
    set m₂ := max m₁ (min j q)
    have hi₁ : i ≤ m₁ := le_max_left _ _
    have h₁₂ : m₁ ≤ m₂ := le_max_left _ _
    have h₁j : m₁ ≤ j := max_le hij (min_le_left _ _)
    have h₂j : m₂ ≤ j := max_le h₁j (min_le_left _ _)
    have ha := hsub (left_mem_Icc.2 hij)
    have hb := hsub (right_mem_Icc.2 hij)
    have e1 : |f m₁ - f i| ≤ 1 / 32 := by
      refine piece i m₁ hi₁ ((Icc_subset_Icc le_rfl h₁j).trans hsub) ?_
        fun w hw => hle w ⟨hw.1, hw.2.trans h₁j⟩
      by_cases hip : i ≤ min j p
      · exact .inr (hp.mono (Icc_subset_Icc ha.1
          ((max_eq_right hip).trans_le (min_le_right _ _))))
      · exact .inl (max_eq_left (le_of_not_ge hip)).symm
    have e3 : |f j - f m₂| ≤ 1 / 32 := by
      refine piece m₂ j h₂j ((Icc_subset_Icc (hi₁.trans h₁₂) le_rfl).trans hsub) ?_
        fun w hw => hle w ⟨(hi₁.trans h₁₂).trans hw.1, hw.2⟩
      by_cases hjq : j ≤ q
      · exact .inl (le_antisymm h₂j ((le_min le_rfl hjq).trans (le_max_right _ _)))
      · refine .inr (hq.mono (Icc_subset_Icc ?_ hb.2))
        exact (le_min (le_of_not_ge hjq) le_rfl).trans (le_max_right _ _)
    have e2 : |f m₂ - f m₁| ≤ 1 / 8 := by
      rcases h₁₂.eq_or_lt with he | hlt
      · rw [← he]; simp
      -- then both are in the middle interval
      have hm₂ : m₂ = min j q := max_eq_right (le_of_lt (by
        by_contra hle'
        exact hlt.ne' (max_eq_left (not_lt.1 hle'))))
      have hm₁ : p ≤ m₁ := by
        by_cases hjp : j ≤ p
        · have : j ≤ m₁ := (le_min le_rfl hjp).trans (le_max_right _ _)
          linarith
        · exact (min_eq_right (le_of_not_ge hjp)).ge.trans (le_max_right _ _)
      exact hmid m₁ ⟨⟨ha.1.trans hi₁, h₁j.trans hb.2⟩, hm₁,
          (hlt.le.trans hm₂.le).trans (min_le_right _ _)⟩ m₂
        ⟨⟨(ha.1.trans hi₁).trans h₁₂, h₂j.trans hb.2⟩, hm₁.trans h₁₂,
          hm₂.le.trans (min_le_right _ _)⟩
    obtain ⟨a1, a2⟩ := abs_le.1 e1
    obtain ⟨b1, b2⟩ := abs_le.1 e2
    obtain ⟨c1, c2⟩ := abs_le.1 e3
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  by_contra! hneg
  have hzone : 1 / 4 ≤ f u := le_trans (by linarith [B.zone_mem.1]) hzu
  set S := {w ∈ uIcc u t | 1 / 4 ≤ f w}
  have hsub : uIcc u t ⊆ Icc a b := uIcc_subset_Icc hu ht
  have hS : IsCompact S := isCompact_uIcc.of_isClosed_subset
    ((hfc.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) fun w hw => hw.1
  have hne : S.Nonempty := ⟨u, left_mem_uIcc, hzone⟩
  have hlow : ∀ i j, i < j → Icc i j ⊆ uIcc u t → (∀ w ∈ Ioo i j, f w < 1 / 4) →
      ∀ w ∈ Icc i j, f w ≤ 1 / 4 := fun i j hij hI hlt w hw => by
    rw [← closure_Ioo hij.ne] at hw
    refine le_on_closure (fun v hv => (hlt v hv).le) ?_ continuousOn_const hw
    rw [closure_Ioo hij.ne]
    exact (hfc.mono hsub).mono hI
  rcases le_total u t with hut | htu
  · obtain ⟨i, ⟨hi, hfi⟩, himax⟩ := hS.exists_isGreatest hne
    rw [uIcc_of_le hut] at hi
    have hit : i < t := hi.2.lt_of_ne (by rintro rfl; linarith)
    have hI : Icc i t ⊆ uIcc u t := (Icc_subset_Icc hi.1 le_rfl).trans Icc_subset_uIcc
    have hd := drop i t hi.2 (hI.trans hsub) (hlow i t hit hI fun w hw => by
      by_contra! hge
      exact hw.1.not_ge (himax ⟨hI (Ioo_subset_Icc_self hw), hge⟩))
    linarith [(abs_lt.1 hd).1]
  · obtain ⟨j, ⟨hj, hfj⟩, hjmin⟩ := hS.exists_isLeast hne
    rw [uIcc_of_ge htu] at hj
    have htj : t < j := hj.1.lt_of_ne (by rintro rfl; linarith)
    have hI : Icc t j ⊆ uIcc u t := (Icc_subset_Icc le_rfl hj.2).trans Icc_subset_uIcc'
    have hd := drop t j hj.1 (hI.trans hsub) (hlow t j htj hI fun w hw => by
      by_contra! hge
      exact hw.2.not_ge (hjmin ⟨hI (Ioo_subset_Icc_self hw), hge⟩))
    linarith [(abs_lt.1 hd).2]

end BetweenData

end Canon.Sutured

end
