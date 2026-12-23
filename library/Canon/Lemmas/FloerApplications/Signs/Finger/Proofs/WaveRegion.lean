/-
Lemmas only: the triangular region between two opposite low waves at one crossing of a core.
-/
import Canon.Lemmas.FloerApplications.Signs.Finger.Proofs.PushedRegion
import Canon.Lemmas.FloerAnalysis.HS.Proofs.BandTranslateRegions
import Canon.Lemmas.FloerAnalysis.ISO.BandTops

/-!
# The small triangle between two opposite waves

A strand crosses the core of a band away from the zeros of the sine.  Two low waves of opposite
signs meet over these zeros alone, and with the strand they bound a triangular region at their top,
in angles of the band that stay away from those opposite to the top.

## Main results

* `FarFloer.Signs.waveArg_opposite`, `FarFloer.Signs.sin_waveArg_opposite`: the phase of two
  opposite waves.
* `FarFloer.Signs.exists_waveRegion`: the region.
-/

open Set Metric Filter Topology Function Complex HeegaardFloer HeegaardFloer.ClassMaslov
open HeegaardFloer.CurveFamily Manifold3 FloerAnalysis FloerAnalysis.Isotopy FloerAnalysis.HS
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FarFloer.Signs

/-- The phase from a wave to its negative is zero or `π`, by the sign. -/
theorem waveArg_opposite {b : ℝ} (hb : b ≠ 0) :
    waveArg (-b, 0) (b, 0) = if 0 < b then 0 else π := by
  have e : (⟨((b, (0 : ℝ)) - (-b, 0)).1, -((b, (0 : ℝ)) - (-b, 0)).2⟩ : ℂ) = ((2 * b : ℝ) : ℂ) :=
    Complex.ext (by simp; ring) (by simp)
  rw [waveArg, e]
  split_ifs with h
  · exact Complex.arg_ofReal_of_nonneg (by linarith)
  · exact Complex.arg_ofReal_of_neg (by linarith [lt_of_le_of_ne (not_lt.1 h) hb])

/-- The sine vanishes at the phase from a wave to its negative. -/
theorem sin_waveArg_opposite {b : ℝ} (hb : b ≠ 0) :
    Real.sin (waveArg (-b, 0) (b, 0)) = 0 := by
  rw [waveArg_opposite hb]
  split_ifs <;> simp

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [PreconnectedSpace S] {d : ℕ} {n : Type*}

/-- **The triangle between two opposite waves.**  At a transverse crossing of the strand `a k` and
the core of the band `G i` away from the zeros of the sine there are a neighbourhood and a margin
such that for all low waves of opposite signs their common points with the strand there are the
first two vertices of a region at the top, that keeps the margin from the opposite angle. -/
theorem exists_waveRegion {G : n → ℝ × ℝ → S} (i : n) (hG : IsBand (G i))
    {a : Fin d → Circle → S} (ha : IsCurveFamily a) (k : Fin d) {σ s : ℝ}
    (h₀ : a k (Circle.exp σ) = G i (s, 0))
    (htr : signedArea (curveVelocity (fun x => a k (Circle.exp x)) σ)
      (curveVelocity (fun u => G i (u, 0)) s) ≠ 0)
    (hs : Real.sin s ≠ 0) :
    ∃ N ∈ 𝓝 (G i (s, 0)), ∃ ε > 0, ∀ᶠ b in 𝓝[≠] (0 : ℝ), ∀ β γ : Circle → S,
      (∀ t : ℝ, β (Circle.exp t) = G i (t, -b * Real.sin t)) →
      (∀ t : ℝ, γ (Circle.exp t) = G i (t, b * Real.sin t)) →
      ∀ x ∈ range (a k) ∩ range β, x ∈ N → ∀ v ∈ range (a k) ∩ range γ, v ∈ N →
      ∃ (K E : Set S) (Φ : S → ℂ) (Ψ : ℂ → S) (φ : OpenPartialHomeomorph S ℂ),
        IsTranslateRegion (circleSet a) (a k) β γ K E Φ Ψ φ ∧
        K ⊆ G i '' {q | |q.2| < 1 ∧ ε - 1 < Real.cos (q.1 - topAngle G (-b, 0) (b, 0) i)} ∧
        Ψ (-I) = x ∧ Ψ I = v ∧ Ψ (-1) = topPoint G (-b, 0) (b, 0) i := by
  classical
  obtain ⟨α, e, hcase, hval⟩ := exists_orientedBand_eq (G i)
  have hα : α = if IsPositiveAt (G i) 0 then 0 else π := by
    rcases hcase with ⟨hp, rfl, -⟩ | ⟨hp, rfl, -⟩ <;> simp [hp]
  have hsin : ∀ t, Real.sin (t + α) = e * Real.sin t := fun t => by
    rcases hcase with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> simp [Real.sin_add_pi]
  set core₀ : Circle → S := Manifold.circleDescent fun u => G i (u, 0) with hcore₀
  have hc₀ : ∀ u, core₀ (Circle.exp u) = G i (u, 0) :=
    Manifold.circleDescent_exp fun u => hG.periodic u 0
  have hc₀1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun u : ℝ => core₀ (Circle.exp u) := by
    simp only [hc₀]
    exact (hG.contMDiff.comp (contMDiff_id.prodMk_space contMDiff_const)).of_le
      (WithTop.coe_le_coe.2 le_top)
  have key : ∀ ψ : ℝ, Real.sin ψ = 0 → ∃ N ∈ 𝓝 (G i (s, 0)), ∃ ε > 0, ∀ᶠ b in 𝓝 (0 : ℝ),
      0 < b * Real.cos ψ → ∀ β γ : Circle → S,
        (∀ t : ℝ, β (Circle.exp t) = G i (t, -b * Real.sin t)) →
        (∀ t : ℝ, γ (Circle.exp t) = G i (t, b * Real.sin t)) →
        ∀ x ∈ range (a k) ∩ range β, x ∈ N → ∀ v ∈ range (a k) ∩ range γ, v ∈ N →
        ∃ (K E : Set S) (Φ : S → ℂ) (Ψ : ℂ → S) (φ : OpenPartialHomeomorph S ℂ),
          IsTranslateRegion (circleSet a) (a k) β γ K E Φ Ψ φ ∧
          K ⊆ G i '' {q | |q.2| < 1 ∧ ε - 1 < Real.cos (q.1 - (ψ + α))} ∧
          Ψ (-I) = x ∧ Ψ I = v ∧ Ψ (-1) = G i (ψ + α, 0) := by
    intro ψ hψ
    have hcψ : Real.cos ψ ≠ 0 := fun h0 => by
      have := Real.sin_sq_add_cos_sq ψ
      simp [hψ, h0] at this
    have hsinψ : ∀ t, Real.sin t = Real.sin (t - ψ) * Real.cos ψ := fun t => by
      have h := Real.sin_add (t - ψ) ψ
      rwa [sub_add_cancel, hψ, mul_zero, add_zero] at h
    set s₀ := toIocMod Real.two_pi_pos (ψ - π) (s - α) with hs₀
    obtain ⟨hlo, hhi⟩ := toIocMod_mem_Ioc Real.two_pi_pos (ψ - π) (s - α)
    obtain ⟨m, hm⟩ : ∃ m : ℤ, s₀ + α = s + (m : ℝ) * (2 * π) := by
      refine ⟨-toIocDiv Real.two_pi_pos (ψ - π) (s - α), ?_⟩
      rw [hs₀, toIocMod, zsmul_eq_mul]
      push_cast
      ring
    have hsin₀ : Real.sin (s₀ - ψ) ≠ 0 := fun h => hs (by
      rw [← Real.sin_add_int_mul_two_pi s m, ← hm, hsin, hsinψ, h, zero_mul, mul_zero])
    have hne : s₀ ≠ ψ := fun h => hsin₀ (by rw [h, sub_self, Real.sin_zero])
    have hlt : |s₀ - ψ| < π := abs_lt.2 ⟨by linarith, lt_of_le_of_ne (by linarith) fun h =>
      hsin₀ (by rw [h, Real.sin_pi])⟩
    set η := (π - |s₀ - ψ|) / 2 with hη
    have hη0 : 0 < η := by simp only [η]; linarith
    have hη1 : η ≤ π / 2 := by simp only [η]; linarith [abs_nonneg (s₀ - ψ)]
    set core : Circle → S := fun u => core₀ (u * Circle.exp α) with hcoredef
    have hcore : ∀ t, core (Circle.exp t) = orientedBand (G i) (t, 0) := fun t => by
      simp only [hcoredef]
      rw [← Circle.exp_add, hc₀, hval, mul_zero]
    have hcore1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun t : ℝ => core (Circle.exp t) := by
      simp only [hcoredef, ← Circle.exp_add]
      exact hc₀1.comp (contDiff_id.add contDiff_const).contMDiff
    have hG₀ : orientedBand (G i) (s₀, 0) = a k (Circle.exp σ) := by
      rw [hval, mul_zero, hm, hG.periodic_int, h₀]
    have htr' : (conj (velocity (a k) (Circle.exp σ)) * velocity core (Circle.exp s₀)).im ≠ 0 := by
      have e1 : velocity core (Circle.exp s₀) = bandDeriv (G i) (s₀ + α, 0) (1, 0) :=
        hG.velocity_eq hcore1 (q := fun t => (t + α, 0))
          (((hasDerivAt_id s₀).add_const α).prodMk (hasDerivAt_const s₀ (0 : ℝ)))
          (Eventually.of_forall fun t => by rw [hcore, hval, mul_zero])
      have e2 : velocity core₀ (Circle.exp (s₀ + α)) = bandDeriv (G i) (s₀ + α, 0) (1, 0) :=
        hG.velocity_eq hc₀1 (q := fun t => (t, 0))
          ((hasDerivAt_id (s₀ + α)).prodMk (hasDerivAt_const (s₀ + α) (0 : ℝ)))
          (Eventually.of_forall hc₀)
      have e3 : Circle.exp (s₀ + α) = Circle.exp s := Circle.exp_eq_exp.2 ⟨m, hm⟩
      have hk0 : (fun u : ℝ => core₀ (Circle.exp u)) = fun u => G i (u, 0) := funext hc₀
      rw [e1, ← e2, e3, ← RegionIndex.curveVelocity_comp_exp hc₀1,
        ← RegionIndex.curveVelocity_comp_exp (ha.contMDiff k), hk0]
      intro h0
      refine htr ?_
      simp [signedArea] at h0 ⊢
      linarith
    obtain ⟨N, hN, τ, hτ, hreg⟩ := exists_translateRegion_pushed (isBand_orientedBand hG)
      (isPositive_orientedBand hG) ha k hcore1 hcore hG₀.symm htr'
      (lo := ψ - π + η) (hi := ψ + π - η) (by linarith) (θ := ψ)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [neg_abs_le (s₀ - ψ)], by linarith [le_abs_self (s₀ - ψ)]⟩ hne
    rw [hval, mul_zero, hm, hG.periodic_int] at hN
    refine ⟨N, hN, 1 - Real.cos η, ?_, ?_⟩
    · have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) hη0
      rw [Real.cos_zero] at this
      linarith
    filter_upwards [(continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually_lt_const hτ]
      with b hb hbψ β γ hβ hγ x hx hxN v hv hvN
    have hb0 : b ≠ 0 := fun h => by rw [h, zero_mul] at hbψ; exact lt_irrefl _ hbψ
    set f : ℝ → ℝ := fun t => -b * Real.sin t
    set g : ℝ → ℝ := fun t => b * Real.sin t
    have hfd : ∀ t, deriv f t = -b * Real.cos t := fun t =>
      ((Real.hasDerivAt_sin t).const_mul (-b)).deriv
    have hgd : ∀ t, deriv g t = b * Real.cos t := fun t =>
      ((Real.hasDerivAt_sin t).const_mul b).deriv
    have hle : ∀ {c r : ℝ}, |r| ≤ 1 → |c * r| ≤ |c| := fun hr => by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hr
    have hshift : ∀ (c : Circle → S) (u : ℝ → ℝ), (∀ t, c (Circle.exp t) = G i (t, u t)) →
        (∀ t, u (t + α) = e * u t) →
        ∀ t, (fun w => c (w * Circle.exp α)) (Circle.exp t) = orientedBand (G i) (t, u t) :=
      fun c u hc hu t => by
        simp only
        rw [← Circle.exp_add, hc, hval, hu]
    have hβ' := hshift β f hβ fun t => by simp only [f, hsin]; ring
    have hγ' := hshift γ g hγ fun t => by simp only [g, hsin]; ring
    have hrot : ∀ (c : Circle → S) {y : S}, y ∈ range c →
        y ∈ range fun w => c (w * Circle.exp α) := fun c y ⟨w, hw⟩ =>
      ⟨w * (Circle.exp α)⁻¹, by simpa using hw⟩
    obtain ⟨K, E, Φ, Ψ, φ, hR, hK, hΨx, hΨv, hΨy⟩ := hreg f g
      (contDiff_const.mul Real.contDiff_sin) (contDiff_const.mul Real.contDiff_sin)
      (fun t => by simp only [f, Real.sin_add_two_pi])
      (fun t => by simp only [g, Real.sin_add_two_pi])
      (fun t => ⟨(hle (Real.abs_sin_le_one t)).trans_lt (by rwa [abs_neg]), by
        rw [hfd]; exact (hle (Real.abs_cos_le_one t)).trans_lt (by rwa [abs_neg])⟩)
      (fun t => ⟨(hle (Real.abs_sin_le_one t)).trans_lt hb, by
        rw [hgd]; exact (hle (Real.abs_cos_le_one t)).trans_lt hb⟩)
      (by simp [f, g, hψ]) (by rw [hfd, hgd]; linarith)
      (fun t ht htψ h => by
        have h0 : Real.sin t = 0 :=
          (mul_eq_zero.1 (show b * Real.sin t = 0 by simp only [f, g] at h; linarith)).resolve_left
            hb0
        rw [hsinψ, mul_eq_zero, or_iff_left hcψ] at h0
        rcases lt_or_gt_of_ne htψ with h1 | h1
        · exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [ht.1])).ne h0
        · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ht.2])).ne' h0)
      _ _ hβ' hγ' x ⟨hx.1, hrot β hx.2⟩ hxN v ⟨hv.1, hrot γ hv.2⟩ hvN
    refine ⟨K, E, Φ, Ψ, φ, hR.of_rotate, hK.trans ?_, hΨx, hΨv, ?_⟩
    · rintro _ ⟨q, ⟨hq, -, hq1⟩, rfl⟩
      have he : |e * q.2| = |q.2| := by
        rcases hcase with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> simp
      refine ⟨(q.1 + α, e * q.2), ⟨he.trans_lt hq1, ?_⟩, (hval q).symm⟩
      show 1 - Real.cos η - 1 < Real.cos (q.1 + α - (ψ + α))
      have hq' : |q.1 - ψ| < π - η := abs_lt.2 ⟨by linarith [hq.1], by linarith [hq.2]⟩
      have := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hq'
      rw [Real.cos_abs, Real.cos_pi_sub] at this
      rw [add_sub_add_right_eq_sub]
      linarith
    · rw [hΨy, hval]
      simp [f, hψ]
  obtain ⟨N₀, hN₀, ε₀, hε₀, h0⟩ := key 0 Real.sin_zero
  obtain ⟨N₁, hN₁, ε₁, hε₁, h1⟩ := key π Real.sin_pi
  refine ⟨N₀ ∩ N₁, inter_mem hN₀ hN₁, min ε₀ ε₁, lt_min hε₀ hε₁, ?_⟩
  filter_upwards [nhdsWithin_le_nhds h0, nhdsWithin_le_nhds h1, self_mem_nhdsWithin]
    with b hb0 hb1 (hb : b ≠ 0) β γ hβ hγ x hx hxN v hv hvN
  have htop : topPoint G (-b, 0) (b, 0) i = G i (waveArg (-b, 0) (b, 0) + α, 0) := by
    have hθ : topAngle G (-b, 0) (b, 0) i = waveArg (-b, 0) (b, 0) + α := by
      rw [topAngle, hα]
    simp [topPoint, hθ, wave, hsin, sin_waveArg_opposite hb]
  have hfin : ∀ {ψ ε : ℝ}, waveArg (-b, 0) (b, 0) = ψ → min ε₀ ε₁ ≤ ε →
      {q : ℝ × ℝ | |q.2| < 1 ∧ ε - 1 < Real.cos (q.1 - (ψ + α))} ⊆
      {q | |q.2| < 1 ∧ min ε₀ ε₁ - 1 < Real.cos (q.1 - topAngle G (-b, 0) (b, 0) i)} :=
    fun {ψ ε} hψ hε q hq => ⟨hq.1, by rw [topAngle, ← hα, hψ]; linarith [hq.2]⟩
  have e := waveArg_opposite hb
  rw [htop]
  by_cases h : 0 < b
  · rw [if_pos h] at e
    rw [e]
    have hpos : 0 < b * Real.cos 0 := by simpa using h
    obtain ⟨K, E, Φ, Ψ, φ, hR, hK, hx', hv', hy⟩ := hb0 hpos β γ hβ hγ x hx hxN.1 v hv hvN.1
    exact ⟨K, E, Φ, Ψ, φ, hR, hK.trans (image_mono (hfin e (min_le_left _ _))), hx', hv', hy⟩
  · rw [if_neg h] at e
    rw [e]
    have hpos : 0 < b * Real.cos π := by simpa using lt_of_le_of_ne (not_lt.1 h) hb
    obtain ⟨K, E, Φ, Ψ, φ, hR, hK, hx', hv', hy⟩ := hb1 hpos β γ hβ hγ x hx hxN.2 v hv hvN.2
    exact ⟨K, E, Φ, Ψ, φ, hR, hK.trans (image_mono (hfin e (min_le_right _ _))), hx', hv', hy⟩

end FarFloer.Signs

end
