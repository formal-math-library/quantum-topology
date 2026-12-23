/-
The conformal triangles of the two triangular regions over a band.
-/
import Canon.Lemmas.FloerAnalysis.SURG.BandTriangle
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.LiftedTriangle

/-!
# Conformal cut and graph triangles

Both regions are images of the standard triangle under maps of positive determinant that move
along the fibres over the side on the curve, with the difference quotient of the curve as factor.

## Main results

* `FloerAnalysis.Isotopy.IsBand.exists_cutTriangle`: the triangle cut by `s = C t`.
* `FloerAnalysis.Isotopy.IsBand.exists_graphTriangle`: the triangle under `t = h s`.
-/

noncomputable section

open Set Filter Topology Metric Function HeegaardFloer
open scoped Manifold ContDiff Real

namespace FloerAnalysis.Isotopy

/-- Inner points of the standard triangle have both coordinates below one. -/
theorem lt_one_of_mem_interior_standardTriangle {p : ℝ × ℝ}
    (hp : p ∈ interior standardTriangle) : p.1 < 1 ∧ p.2 < 1 := by
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 isOpen_interior p hp
  have h := interior_subset (hsub (show (p.1 + ε / 2, p.2 + ε / 2) ∈ ball p ε by
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩))
  have h' := interior_subset (s := standardTriangle) hp
  constructor <;> linarith [h.2.2, h'.1, h'.2.1]

/-- The standard triangle in the first coordinate and a fraction of the rest. -/
theorem exists_fraction_iff {σ τ : ℝ} (hτ : 0 ≤ τ ∧ τ ≤ 1) :
    (∃ r ∈ Icc (0 : ℝ) 1, σ = r * (1 - τ)) ↔ 0 ≤ σ ∧ σ + τ ≤ 1 := by
  constructor
  · rintro ⟨r, hr, rfl⟩
    constructor <;> nlinarith [hr.1, hr.2, hτ.1, hτ.2]
  · rintro ⟨h0, h1⟩
    rcases eq_or_lt_of_le hτ.2 with rfl | hlt
    · exact ⟨0, by simp, by linarith⟩
    · exact ⟨σ / (1 - τ), ⟨div_nonneg h0 (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩,
        (div_mul_cancel₀ _ (by linarith)).symm⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {G : ℝ × ℝ → S}

/-- **The triangle cut by an antitone curve.** -/
theorem IsBand.exists_cutTriangle (hG : IsBand G) (hpos : IsPositiveAt G 0) {C : ℝ → ℝ} {L θ : ℝ}
    (hC : Differentiable ℝ C) (hanti : Antitone C) (hθ : ∀ t, C t = L ↔ t = θ)
    (hd : deriv C θ < 0) (hθ0 : θ ≠ 0) (hθ1 : |θ| < 1) :
    ∃ Ψ : ℂ → ℝ × ℝ, IsLiftedTriangle G (cutTriangle C L θ) {p | p.1 = L} {p | p.1 = C p.2}
      {p | p.2 = 0} Ψ (L, θ) (C 0, 0) (L, 0) := by
  set r : ℝ → ℝ := dslope C θ
  have hsl : ∀ t, C t - L = (t - θ) * r t := fun t => by
    rw [← (hθ θ).2 rfl]
    exact (sub_smul_dslope C θ t).symm
  have hr : ∀ t, r t < 0 := fun t => by
    rcases eq_or_ne t θ with rfl | hne
    · rwa [show r t = deriv C t from dslope_same C t]
    · have hle : C t ≠ L := fun h => hne ((hθ t).1 h)
      rcases lt_or_gt_of_ne hne with h | h
      · have : L < C t := lt_of_le_of_ne ((hθ θ).2 rfl ▸ hanti h.le) hle.symm
        nlinarith [hsl t]
      · have : C t < L := lt_of_le_of_ne ((hθ θ).2 rfl ▸ hanti h.le) hle
        nlinarith [hsl t]
  have hrc : Continuous r := continuous_iff_continuousAt.2 fun t => by
    rcases eq_or_ne t θ with rfl | hne
    · exact continuousAt_dslope_same.2 (hC t)
    · exact (continuousAt_dslope_of_ne hne).2 (hC t).continuousAt
  set η : ℝ × ℝ → ℝ × ℝ := fun p => (L - p.1 * θ * r (p.2 * θ), p.2 * θ)
  have hcurve : ∀ p : ℝ × ℝ, C (p.2 * θ) = L - (1 - p.2) * θ * r (p.2 * θ) := fun p => by
    linarith [hsl (p.2 * θ)]
  have himg : η '' standardTriangle = cutTriangle C L θ := by
    ext q
    simp only [cutTriangle, mem_ofPred_eq, ← segment_eq_uIcc, segment_eq_image', mem_image,
      smul_eq_mul, zero_add, sub_zero]
    constructor
    · rintro ⟨p, ⟨h1, h2, h3⟩, rfl⟩
      obtain ⟨l, hl, hσ⟩ := (exists_fraction_iff ⟨h2, by linarith⟩).2 ⟨h1, h3⟩
      refine ⟨⟨p.2, ⟨h2, by linarith⟩, rfl⟩, l, hl, ?_⟩
      simp only [η]
      rw [hcurve, hσ]
      ring
    · rintro ⟨⟨τ, hτ, hq2⟩, l, hl, hq1⟩
      obtain ⟨h1, h3⟩ := (exists_fraction_iff hτ).1 ⟨l, hl, rfl⟩
      refine ⟨(l * (1 - τ), τ), ⟨h1, hτ.1, h3⟩, Prod.ext ?_ hq2⟩
      simp only [η]
      rw [← hq1, ← hq2, hcurve (0, τ)]
      ring
  have hinj : InjOn η standardTriangle := fun p _ p' _ h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have e2 := mul_right_cancel₀ hθ0 h2
    rw [e2] at h1
    have e1 : p.1 * (θ * r (p'.2 * θ)) = p'.1 * (θ * r (p'.2 * θ)) := by linarith
    exact Prod.ext (mul_right_cancel₀ (mul_ne_zero hθ0 (hr _).ne) e1) e2
  have hside : ∀ p ∈ standardTriangle, ((η p).1 = L ↔ p.1 = 0) ∧
      ((η p).1 = C (η p).2 ↔ p.1 + p.2 = 1) ∧ ((η p).2 = 0 ↔ p.2 = 0) := fun p _ => by
    simp only [η, hcurve p, sub_eq_self, mul_eq_zero, hθ0, (hr _).ne, or_false, sub_right_inj,
      mul_eq_mul_right_iff, true_and]
    exact ⟨eq_sub_iff_add_eq, trivial⟩
  have hder : ∀ p ∈ interior standardTriangle, ∃ D : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt η D p ∧
      0 < (D (1, 0)).1 * (D (0, 1)).2 - (D (1, 0)).2 * (D (0, 1)).1 := fun p hp => by
    have hne : p.2 * θ ≠ θ := fun h =>
      (lt_one_of_mem_interior_standardTriangle hp).2.ne
        (mul_right_cancel₀ hθ0 (h.trans (one_mul θ).symm))
    have h2 : HasFDerivAt (fun p : ℝ × ℝ => p.2 * θ) (θ • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      hasFDerivAt_snd.mul_const θ
    have hrd := ((differentiableAt_dslope_of_ne hne).2 (hC _)).hasDerivAt
    have h1 := ((hasFDerivAt_fst (p := p)).mul_const θ).mul
      (hrd.comp_hasFDerivAt p h2)
    refine ⟨_, (h1.const_sub L).prodMk h2, ?_⟩
    simp only [ContinuousLinearMap.prod_apply, neg_apply,
      add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', comp_apply,
      smul_eq_mul]
    nlinarith [hr (p.2 * θ), mul_self_pos.2 hθ0]
  obtain ⟨Ψ, hΨ⟩ := hG.exists_isLiftedTriangle hpos (η := η)
    (Continuous.continuousOn (by fun_prop : Continuous η)) hinj
    (fun p hp => mem_bandStrip.2 ((show |p.2 * θ| ≤ |θ| by
      rw [abs_mul, abs_of_nonneg hp.2.1]
      exact mul_le_of_le_one_left (abs_nonneg θ) (by linarith [hp.1, hp.2.2])).trans_lt hθ1))
    hder (a := {p | p.1 = L}) (b := {p | p.1 = C p.2}) (c := {p | p.2 = 0})
    (fun p hp h => (hside p hp).1.2 h) (fun p hp h => (hside p hp).2.1.2 h)
    (fun p hp h => (hside p hp).2.2.2 h) (fun p hp h => (hside p hp).1.1 h)
    (fun p hp h => h.elim (fun h => Or.inr ((hside p hp).2.1.1 h))
      fun h => Or.inl ((hside p hp).2.2.1 h))
  refine ⟨Ψ, ?_⟩
  rw [himg] at hΨ
  convert hΨ using 1 <;> simp [η]
  linarith [hsl 0]

/-- **The triangle under a graph that vanishes at `π`.** -/
theorem IsBand.exists_graphTriangle (hG : IsBand G) (hpos : IsPositiveAt G 0) {h : ℝ → ℝ} {L : ℝ}
    (hh : Differentiable ℝ h) (hπ : h π = 0) (hL : L ≠ π)
    (hq : ∀ s ∈ uIcc L π, dslope h π s < 0) (hb : ∀ s ∈ uIcc L π, |h s| < 1) :
    ∃ Ψ : ℂ → ℝ × ℝ, IsLiftedTriangle G (graphTriangle h L) {p | p.1 = L} {p | p.2 = h p.1}
      {p | p.2 = 0} Ψ (L, h L) (π, 0) (L, 0) := by
  set q : ℝ → ℝ := dslope h π
  set c : ℝ := π - L
  have hc : c ≠ 0 := sub_ne_zero.2 hL.symm
  have hsl : ∀ s, h s = (s - π) * q s := fun s => by
    have := sub_smul_dslope h π s
    rwa [hπ, sub_zero, eq_comm] at this
  set η : ℝ × ℝ → ℝ × ℝ := fun p => (L + p.1 * c, -(p.2 * c * q (L + p.1 * c)))
  have hu : ∀ p ∈ standardTriangle, L + p.1 * c ∈ uIcc L π := fun p hp => by
    rw [← segment_eq_uIcc, segment_eq_image']
    exact ⟨p.1, ⟨hp.1, by linarith [hp.2.1, hp.2.2]⟩, rfl⟩
  have hcurve : ∀ σ, h (L + σ * c) = -((1 - σ) * c * q (L + σ * c)) := fun σ => by
    rw [hsl]
    simp only [c]
    ring
  have himg : η '' standardTriangle = graphTriangle h L := by
    ext r
    simp only [graphTriangle, mem_ofPred_eq, ← segment_eq_uIcc, segment_eq_image', mem_image,
      smul_eq_mul, zero_add, sub_zero]
    constructor
    · rintro ⟨p, ⟨h1, h2, h3⟩, rfl⟩
      obtain ⟨l, hl, hτ⟩ := (exists_fraction_iff ⟨h1, by linarith⟩).2 ⟨h2, by linarith⟩
      refine ⟨⟨p.1, ⟨h1, by linarith⟩, rfl⟩, l, hl, ?_⟩
      simp only [η]
      rw [hcurve, hτ]
      ring
    · rintro ⟨⟨σ, hσ, hr1⟩, l, hl, hr2⟩
      obtain ⟨h2, h3⟩ := (exists_fraction_iff hσ).1 ⟨l, hl, rfl⟩
      refine ⟨(σ, l * (1 - σ)), ⟨hσ.1, h2, by linarith⟩, Prod.ext hr1 ?_⟩
      simp only [η]
      rw [← hr2, ← hr1, hcurve σ]
      ring
  have hne : ∀ p ∈ standardTriangle, c * q (L + p.1 * c) ≠ 0 := fun p hp =>
    mul_ne_zero hc (hq _ (hu p hp)).ne
  have hinj : InjOn η standardTriangle := fun p hp p' _ hpp => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj hpp
    have e1 := mul_right_cancel₀ hc (add_left_cancel h1)
    rw [← e1] at h2
    have e2 : p.2 * (c * q (L + p.1 * c)) = p'.2 * (c * q (L + p.1 * c)) := by linarith
    exact Prod.ext e1 (mul_right_cancel₀ (hne p hp) e2)
  have hside : ∀ p ∈ standardTriangle, ((η p).1 = L ↔ p.1 = 0) ∧
      ((η p).2 = h (η p).1 ↔ p.1 + p.2 = 1) ∧ ((η p).2 = 0 ↔ p.2 = 0) := fun p hp => by
    simp only [η, hcurve, add_eq_left, mul_eq_zero, hc, or_false, neg_inj, neg_eq_zero,
      mul_assoc, mul_eq_mul_right_iff, hne p hp, true_and]
    exact ⟨eq_sub_iff_add_eq', trivial⟩
  have hqc : ContinuousOn q univ := fun s _ => by
    rcases eq_or_ne s π with rfl | hs
    · exact (continuousAt_dslope_same.2 (hh _)).continuousWithinAt
    · exact ((continuousAt_dslope_of_ne hs).2 (hh s).continuousAt).continuousWithinAt
  have hder : ∀ p ∈ interior standardTriangle, ∃ D : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt η D p ∧
      0 < (D (1, 0)).1 * (D (0, 1)).2 - (D (1, 0)).2 * (D (0, 1)).1 := fun p hp => by
    have hs : L + p.1 * c ≠ π := fun h => (lt_one_of_mem_interior_standardTriangle hp).1.ne
      (mul_right_cancel₀ hc (by simp only [c] at h ⊢; linarith))
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => L + p.1 * c) (c • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      (hasFDerivAt_fst.mul_const c).const_add L
    have hqd := ((differentiableAt_dslope_of_ne hs).2 (hh _)).hasDerivAt
    have h2 := ((hasFDerivAt_snd (p := p)).mul_const c).mul
      (hqd.comp_hasFDerivAt p h1)
    refine ⟨_, h1.prodMk h2.neg, ?_⟩
    simp only [ContinuousLinearMap.prod_apply, neg_apply,
      add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', comp_apply,
      smul_eq_mul]
    nlinarith [hq _ (hu p (interior_subset hp)), mul_self_pos.2 hc]
  have hstrip : MapsTo η standardTriangle bandStrip := fun p hp => mem_bandStrip.2 (by
    obtain ⟨hu', hv⟩ := (himg ▸ mem_image_of_mem η hp : η p ∈ graphTriangle h L)
    have := hb _ hu'
    rw [abs_lt] at this ⊢
    rcases mem_uIcc.1 hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith)
  obtain ⟨Ψ, hΨ⟩ := hG.exists_isLiftedTriangle hpos (η := η)
    (Continuous.continuousOn (by
      have hqc' : Continuous q := continuousOn_univ.1 hqc
      fun_prop : Continuous η)) hinj
    hstrip hder
    (a := {p | p.1 = L}) (b := {p | p.2 = h p.1}) (c := {p | p.2 = 0})
    (fun p hp h => (hside p hp).1.2 h) (fun p hp h => (hside p hp).2.1.2 h)
    (fun p hp h => (hside p hp).2.2.2 h) (fun p hp h => (hside p hp).1.1 h)
    (fun p hp h => h.elim (fun h => Or.inr ((hside p hp).2.1.1 h))
      fun h => Or.inl ((hside p hp).2.2.1 h))
  refine ⟨Ψ, ?_⟩
  rw [himg] at hΨ
  convert hΨ using 1 <;> simp [η, c, hsl L]
  ring

end FloerAnalysis.Isotopy

end
