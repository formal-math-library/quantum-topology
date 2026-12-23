/-
Lemmas only: the small triangles of a thin slide at the crossings with the circles before it.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.Proofs.PhaseRegion
import Canon.Lemmas.FloerApplications.Signs.Slide.Proofs.ThinGraphs
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinTests
import Canon.Lemmas.FloerAnalysis.HS.SlideCrossings

/-!
# The small triangles of a thin slide

Circles `a` cross the circles before a slide away from the arc and from the corners.  Every
crossing has a neighbourhood such that, for small parameters, a point there of the same circle of
`a` and of the thin circle, left of the band on the slid one, spans with the crossing and the
rising zero a region of a small translate.  It lies in the band of the circle, meets no other
circle of either family and keeps clear of the falling zero.

## Main results

* `FarFloer.Signs.exists_thinRegions`: the regions.
-/

noncomputable section

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open FloerAnalysis FloerAnalysis.HS FloerAnalysis.Isotopy
open scoped Manifold ContDiff Real ComplexConjugate

namespace FarFloer.Signs

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {d : ℕ} {K : Set S} {B : SlideFrame S d K}

omit [CompactSpace S] in
/-- A point of a positive band is in one band only. -/
theorem eq_of_posBand_eq_shell {l j : Fin d} {p q : ℝ × ℝ} (hp : |p.2| < 1) (hq : |q.2| < 1)
    (h : posBand B l p = B.shell j q) : l = j := by
  obtain ⟨p', hp', he⟩ := exists_shell_eq_posBand B l p
  exact B.isBandFamily_shell.eq_of_apply_eq l j p' q (hp'.symm ▸ hp) hq (he.trans h)

omit [CompactSpace S] in
/-- The cosine of a crossing away from the corners and the arc is not the cosine of a zero. -/
theorem cos_sub_topPhase_ne {a : Fin d → Circle → S}
    (haA : Disjoint (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft) (circleSet a))
    (hcor : Disjoint (thinCorners B) (circleSet a)) {l : Fin d} {s : ℝ}
    (hs : posBand B l (s, 0) ∈ circleSet a) :
    (l = B.slid → Real.cos (s - topPhase B l) < 1) ∧
      (l ≠ B.slid → Real.cos (s - topPhase B l) ≠ 0) := by
  have hcorner : ∀ θ ∈ cornerAngles B l, ∀ m : ℤ, ∀ t, B.shell l (t, 0) = posBand B l (s, 0) →
      t = θ + m * (2 * π) → False := fun θ hθ m t he ht => by
    rw [ht, (B.isBandFamily_shell.isBand l).periodic_int] at he
    exact disjoint_left.1 hcor (mem_iUnion.2 ⟨l, θ, hθ, he⟩) hs
  constructor
  · rintro rfl
    refine lt_of_le_of_ne (Real.cos_le_one _) fun h => ?_
    simp only [topPhase, true_or, if_true, sub_neg_eq_add] at h
    obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).1 h
    have e : posBand B B.slid (s, 0) = B.shell B.slid (0 + m * (2 * π), 0) := by
      rw [zero_add, hm]
      simp [posBand, flipBand]
    rw [e, (B.isBandFamily_shell.isBand B.slid).periodic_int] at hs
    refine disjoint_left.1 haA ⟨(B.shape.oldRight : ℂ), left_mem_segment _ _ _, ?_⟩ hs
    have := B.shape.old_lt
    simp only [B.shell_slid, roundBand, heightClamp_of_abs_le (y := (0 : ℝ)) (by simp), roundPoint,
      roundRadius, mul_zero, zero_add, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.sqrt_sq (show (0 : ℝ) ≤ (B.shape.oldRight - B.shape.oldLeft) / 2 by linarith)]
    congr 1
    push_cast
    ring
  · intro hl h
    obtain ⟨m, hm⟩ := Real.cos_eq_zero_iff.1 h
    by_cases hk : l = B.kept
    · subst hk
      simp only [topPhase, or_true, if_true, sub_neg_eq_add] at hm
      rcases Int.even_or_odd' m with ⟨n, rfl | rfl⟩
      · refine hcorner (π / 2) (by simp [cornerAngles, B.kept_ne]) n (s + π) ?_
          (by push_cast at hm; linarith)
        simp [posBand, flipBand]
      · refine hcorner (-(π / 2)) (by simp [cornerAngles, B.kept_ne]) (n + 1) (s + π) ?_
          (by push_cast at hm ⊢; linarith)
        simp [posBand, flipBand]
    · simp only [topPhase, hl, hk, or_self, if_false, sub_neg_eq_add] at hm
      obtain ⟨α, e, hcase, hval⟩ := exists_orientedBand_eq (B.shell l)
      have he : B.shell l (s + α, 0) = posBand B l (s, 0) := by simp [posBand, hl, hk, hval]
      rcases hcase with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;>
        rcases Int.even_or_odd' m with ⟨n, rfl | rfl⟩
      · exact hcorner 0 (by simp [cornerAngles, hl, hk]) n _ he (by push_cast at hm ⊢; linarith)
      · exact hcorner π (by simp [cornerAngles, hl, hk]) n _ he (by push_cast at hm ⊢; linarith)
      · exact hcorner π (by simp [cornerAngles, hl, hk]) n _ he (by push_cast at hm ⊢; linarith)
      · exact hcorner 0 (by simp [cornerAngles, hl, hk]) (n + 1) _ he
          (by push_cast at hm ⊢; linarith)

variable [PreconnectedSpace S]

/-- **The regions of a thin slide.** -/
theorem exists_thinRegions {a : Fin d → Circle → S} (ha : IsCurveFamily a)
    (hae : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a k))
    (hb : IsCurveFamily B.coreCurve) (hab : Crosses a B.coreCurve)
    (haA : Disjoint (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft) (circleSet a))
    (hcor : Disjoint (thinCorners B) (circleSet a)) :
    ∃ U : S → Set S, (∀ p ∈ circleSet a ∩ circleSet B.coreCurve, U p ∈ 𝓝 p) ∧
      ∀ᶠ ν in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ), IsThinParam B ν η ∧
        (∀ l, thinTop B ν η l ∈ range (B.coreCurve l) ∩ range (thinFamily B ν η l) ∧
          thinBottom B ν η l ∈ range (B.coreCurve l) ∩ range (thinFamily B ν η l) ∧
          thinTop B ν η l ≠ thinBottom B ν η l) ∧
        ∀ k l, ∀ p ∈ range (a k) ∩ range (B.coreCurve l), ∀ v ∈ U p,
          v ∈ range (a k) ∩ range (thinFamily B ν η l) →
          (l = B.slid → ∃ z ∈ B.window, z.re ≤ B.shape.oldRight + ν * η ∧ B.chart z = v) →
          ∃ (Kr E : Set S) (Φ : S → ℂ) (Ψ : ℂ → S) (χ : OpenPartialHomeomorph S ℂ),
            IsTranslateRegion (circleSet a) (a k) (B.coreCurve l) (thinFamily B ν η l)
              Kr E Φ Ψ χ ∧
            Kr ⊆ posBand B l '' {q | |q.2| < 1} ∧
            (∀ q ∈ Kr, q ∈ circleSet B.coreCurve ∪ circleSet (thinFamily B ν η) →
              q ∈ range (B.coreCurve l) ∪ range (thinFamily B ν η l)) ∧
            thinBottom B ν η l ∉ Kr ∧
            Ψ (-Complex.I) = p ∧ Ψ Complex.I = v ∧ Ψ (-1) = thinTop B ν η l := by
  classical
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real _
  set b := bandCurve B.shell 0
  have hsys := B.isBandFamily_shell.isCircleSystem_waveGraph (v := 0) (by simp)
  have hbe : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b i) :=
    hsys.isSmoothEmbedding_circleDescent
  have hbr : ∀ i, range (b i) = range (B.coreCurve i) := fun i =>
    (B.isBandFamily_shell.range_bandCurve_zero i).trans (B.range_coreCurve i).symm
  have hbexp : ∀ i t, b i (Circle.exp t) = B.shell i (t, 0) := fun i t => by
    rw [show b i (Circle.exp t) = waveGraph B.shell 0 i t from
      Manifold.circleDescent_exp (hsys.periodic i) t]
    simp [waveGraph, wave]
  have hbfam : IsCurveFamily b := Diag.isCurveFamily_of_isSmoothEmbedding hbe fun i j hij => by
    simp only [hbr]
    exact hb.disjoint hij
  have key : ∀ p ∈ circleSet a ∩ circleSet B.coreCurve, ∃ U ∈ 𝓝 p,
      ∀ᶠ ν in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ k l,
        p ∈ range (a k) ∩ range (B.coreCurve l) → ∀ v ∈ U,
          v ∈ range (a k) ∩ range (thinFamily B ν η l) →
          (l = B.slid → ∃ z ∈ B.window, z.re ≤ B.shape.oldRight + ν * η ∧ B.chart z = v) →
          ∃ (Kr E : Set S) (Φ : S → ℂ) (Ψ : ℂ → S) (χ : OpenPartialHomeomorph S ℂ),
            IsTranslateRegion (circleSet a) (a k) (B.coreCurve l) (thinFamily B ν η l)
              Kr E Φ Ψ χ ∧
            Kr ⊆ posBand B l '' {q | |q.2| < 1} ∧
            (∀ q ∈ Kr, q ∈ circleSet B.coreCurve ∪ circleSet (thinFamily B ν η) →
              q ∈ range (B.coreCurve l) ∪ range (thinFamily B ν η l)) ∧
            thinBottom B ν η l ∉ Kr ∧
            Ψ (-Complex.I) = p ∧ Ψ Complex.I = v ∧ Ψ (-1) = thinTop B ν η l := by
    rintro p ⟨hpa, hpb⟩
    obtain ⟨k₀, u₀, hu₀⟩ := mem_iUnion.1 hpa
    obtain ⟨l₀, hl₀⟩ := mem_iUnion.1 hpb
    obtain ⟨s₀, hs₀⟩ := (range_posBand_zero B l₀).symm.subset hl₀
    set G := posBand B l₀
    have hG : IsBand G := isBand_posBand B l₀
    set φ := topPhase B l₀
    obtain ⟨hx1, hx0⟩ := cos_sub_topPhase_ne haA hcor (hs₀.symm ▸ hpa)
    set x := Real.cos (s₀ - φ)
    -- the interval of the cosines of the zeros
    obtain ⟨c₁, c₂, h₁, h₁', h₂, h₁₂, hxc, hcs, hc0⟩ : ∃ c₁ c₂ : ℝ, -1 < c₁ ∧ c₁ < 1 ∧ c₂ ≤ 1 ∧
        c₁ ≤ c₂ ∧ x ∉ Icc c₁ c₂ ∧ (l₀ = B.slid → x < c₁ ∧ c₂ = 1) ∧
        (l₀ ≠ B.slid → c₁ < 0 ∧ 0 < c₂) := by
      by_cases hl : l₀ = B.slid
      · have hx := hx1 hl
        refine ⟨(max x 0 + 1) / 2, 1, ?_, ?_, le_rfl, ?_, fun h => ?_, fun _ => ⟨?_, rfl⟩,
          fun h => absurd hl h⟩ <;>
          first
            | linarith [le_max_left x 0, le_max_right x 0, max_lt hx one_pos]
            | linarith [h.1, le_max_left x 0, le_max_right x 0, max_lt hx one_pos]
      · have hx := abs_pos.2 (hx0 hl)
        have hx1' := Real.abs_cos_le_one (s₀ - φ)
        refine ⟨-(|x| / 2), |x| / 2, by linarith, by linarith, by linarith, by linarith,
          fun h => ?_, fun h => absurd h hl, fun _ => ⟨by linarith, by linarith⟩⟩
        have := abs_le.2 h
        linarith
    obtain ⟨α, e, he, hval⟩ := exists_posBand_eq (B := B) l₀
    set β : Circle → S := fun u => b l₀ (u * Circle.exp α) with hβdef
    have hβ : ∀ s, β (Circle.exp s) = G (s, 0) := fun s => by
      simp only [hβdef, G]
      rw [← Circle.exp_add, hbexp, hval, mul_zero]
    have hβr : range β = range (B.coreCurve l₀) := by
      rw [← hbr]
      exact Surjective.range_comp (fun u => ⟨u * (Circle.exp α)⁻¹, by simp⟩) _
    have hβ1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => β (Circle.exp θ) := by
      simp only [hβdef, ← Circle.exp_add]
      exact (hbfam.contMDiff l₀).comp (contDiff_id.add contDiff_const).contMDiff
    have hshell := B.isBandFamily_shell.isBand l₀
    have htr : (conj (velocity (a k₀) u₀) * velocity β (Circle.exp s₀)).im ≠ 0 := by
      have e1 : velocity β (Circle.exp s₀) = bandDeriv (B.shell l₀) (s₀ + α, 0) (1, 0) :=
        hshell.velocity_eq hβ1 (q := fun s => (s + α, 0))
          (((hasDerivAt_id s₀).add_const α).prodMk (hasDerivAt_const s₀ (0 : ℝ)))
          (Eventually.of_forall fun s => by rw [hβ]; simp only [G, hval, mul_zero])
      have e2 : velocity (b l₀) (Circle.exp (s₀ + α)) =
          bandDeriv (B.shell l₀) (s₀ + α, 0) (1, 0) :=
        hshell.velocity_eq (hbfam.contMDiff l₀) (q := fun s => (s, 0))
          ((hasDerivAt_id (s₀ + α)).prodMk (hasDerivAt_const (s₀ + α) (0 : ℝ)))
          (Eventually.of_forall (hbexp l₀))
      rw [e1, ← e2]
      refine transverse_of_range_eq (hae k₀) (B.isSmoothEmbedding_coreCurve l₀) (hbe l₀) (hbr l₀)
        (hab k₀ l₀) ?_
      rw [hu₀, hbexp, ← hs₀]
      simp only [G, hval, mul_zero]
    obtain ⟨N, hN, τ, hτ, hreg⟩ := exists_phaseRegion hG (isPositive_posBand B l₀) ha k₀ hβ1 hβ
      (φ := φ) (hu₀.trans hs₀.symm) htr h₁ h₁' h₂ h₁₂ hxc
    have hlimν : ∀ᶠ ν in 𝓝[>] (0 : ℝ), l₀ = B.slid → c₁ < (1 - ν) / (1 + ν) := by
      have ht : Tendsto (fun ν : ℝ => (1 - ν) / (1 + ν)) (𝓝 0) (𝓝 1) := by
        have h0 : ContinuousAt (fun ν : ℝ => (1 - ν) / (1 + ν)) 0 :=
          (continuousAt_const.sub continuousAt_id).div₀ (continuousAt_const.add continuousAt_id)
            (by simp)
        simpa using h0.tendsto
      exact ((ht.eventually (eventually_gt_nhds h₁')).filter_mono nhdsWithin_le_nhds).mono
        fun ν hν _ => hν
    refine ⟨N, hs₀ ▸ hN, ?_⟩
    filter_upwards [hlimν, eventually_thinGraphs ha haA, self_mem_nhdsWithin]
      with ν hνc ⟨hν2, hgr⟩ hν0
    have hc : ∀ᶠ η in 𝓝[>] (0 : ℝ), topCos B ν η l₀ ∈ Icc c₁ 1 ∧
        (l₀ ≠ B.slid → topCos B ν η l₀ ≤ c₂) := by
      have ht := (tendsto_topCos B hν0 l₀).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      split_ifs at ht with hl
      · have : (1 - ν) / (1 + ν) < 1 := by
          rw [div_lt_one] <;> linarith [show (0 : ℝ) < ν from hν0]
        filter_upwards [ht.eventually (Ioo_mem_nhds (hνc hl) this)] with η hη
        exact ⟨⟨hη.1.le, hη.2.le⟩, fun h => absurd hl h⟩
      · obtain ⟨g1, g2⟩ := hc0 hl
        filter_upwards [ht.eventually (Ioo_mem_nhds g1 g2)] with η hη
        exact ⟨⟨hη.1.le, hη.2.le.trans h₂⟩, fun _ => hη.2.le⟩
    filter_upwards [hgr τ hτ, hc] with η ⟨P, hall⟩ ⟨⟨hc1, hc1'⟩, hc2⟩ k l hkl v hvN hv hleft
    obtain rfl : k = k₀ := by
      by_contra h
      exact disjoint_left.1 (ha.disjoint h) hkl.1 ⟨u₀, hu₀⟩
    obtain rfl : l = l₀ := by
      by_contra h
      exact disjoint_left.1 (hb.disjoint h) hkl.2 hl₀
    obtain ⟨⟨hh1, hper, hval', hder⟩, ⟨hcI, hccut, hsign, hslope⟩, hgthin, hthin, hslid, hleftg⟩ :=
      hall l
    set h := posHeight B ν η l
    have hsmall : ∀ s, |h s| < τ ∧ |h s| < 1 := fun s =>
      ⟨(hval' s).trans_le (min_le_left _ _), (hval' s).trans_le (min_le_right _ _)⟩
    set γ := Manifold.circleDescent fun s => G (s, h s)
    have hγper : Periodic (fun s => G (s, h s)) (2 * π) := fun s => by
      simp only [hper s, hG.periodic]
    have hγ : ∀ s, γ (Circle.exp s) = G (s, h s) := Manifold.circleDescent_exp hγper
    have hγr : range γ = range fun s => G (s, h s) := Manifold.range_circleDescent hγper
    have hvγ : v ∈ range γ := by
      rw [hγr]
      by_cases hl : l = B.slid
      · obtain ⟨z, hzw, hzr, rfl⟩ := hleft hl
        exact hleftg hl z hzw hzr ⟨mem_iUnion.2 ⟨k, hv.1⟩, hv.2⟩
      · exact hthin hl hv.2
    have hcc : topCos B ν η l ∈ Icc c₁ c₂ := ⟨hc1, by
      by_cases hl : l = B.slid
      · rw [(hcs hl).2]; exact hcI.2.le
      · exact hc2 hl⟩
    obtain ⟨Kr, E, Φ, Ψ, χ, hR, hK, hbot, hxI, hI, hy⟩ := hreg h hh1 hper
      (fun s => (hsmall s).1) hder _ hcc hcI.2 hsign hslope γ hγ v ⟨hv.1, hvγ⟩ hvN
    set I : Set ℝ := {s | l = B.slid → Real.cos (s - φ) < cutCos ν}
    have hI' : IsOpen I := by
      by_cases hl : l = B.slid
      · simp only [I, hl, true_implies]
        exact isOpen_lt (Real.continuous_cos.comp (continuous_id.sub continuous_const))
          continuous_const
      · simp [I, hl]
    have hKI : Kr ⊆ G '' {q | q.1 ∈ I ∧ q.2 ∈ uIcc 0 (h q.1) ∧ |q.2| < 1} := fun q hq => by
      obtain ⟨q', ⟨hq1, hq2, hq3⟩, rfl⟩ := hK hq
      exact ⟨q', ⟨fun hl => (hq1 (hcs hl).1).trans_lt (hccut hl), hq2, hq3⟩, rfl⟩
    have hthinc := (thinFamily_spec P).1
    have hside : ∀ q ∈ Kr, q ∈ range (B.coreCurve l) ∪ range (thinFamily B ν η l) →
        q ∈ range β ∪ range γ := by
      intro q hq hm
      rcases hm with hm | hm
      · exact Or.inl (hβr.symm ▸ hm)
      refine Or.inr ?_
      rw [hγr]
      by_cases hl : l = B.slid
      · obtain ⟨q', ⟨hq1, hq2, -⟩, rfl⟩ := hKI hq
        exact hslid hl q'.1 q'.2 (hq1 hl).le hq2 hm
      · exact hthin hl hm
    refine ⟨Kr, E, Φ, Ψ, χ, isTranslateRegion_of_graphs hG (isPositive_posBand B l) hR
      (hh1.differentiable one_ne_zero) hper (fun s => (hsmall s).2) hβ hγ hI'
      (hKI.trans (image_mono fun q hq => ⟨hq.1, hq.2.2⟩)) (hb.contMDiff l) (hb.injective l)
      (hb.velocity_ne_zero l) (hthinc.contMDiff l) (hthinc.injective l)
      (hthinc.velocity_ne_zero l) (fun s _ => (range_posBand_zero B l).subset ⟨s, rfl⟩)
      (fun s hs => hgthin s fun hl => (hs hl).le) hside,
      hKI.trans (image_mono fun q hq => hq.2.2), fun q hq hm => ?_, hbot, hxI.trans hs₀, hI, hy⟩
    obtain ⟨⟨s, y⟩, ⟨hsI, hy', hy1⟩, rfl⟩ := hKI hq
    have hone : ∀ {j : Fin d} {r : ℝ × ℝ}, |r.2| < 1 → B.shell j r = G (s, y) → j = l :=
      fun hr hjr => (eq_of_posBand_eq_shell hy1 hr hjr.symm).symm
    rcases hm with hm | hm
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hm
      rw [B.range_coreCurve] at hj
      obtain ⟨θ, hθ⟩ := hj
      obtain rfl := hone (r := (θ, 0)) (by simp) hθ
      exact Or.inl (by rw [B.range_coreCurve]; exact ⟨θ, hθ⟩)
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hm
      by_cases hjl : j = l
      · exact Or.inr (hjl ▸ hj)
      exfalso
      by_cases hjs : j = B.slid
      · subst hjs
        by_cases hk : l = B.kept
        · subst hk
          rw [thinFamily_slid, range_comp] at hj
          obtain ⟨z, hz, hze⟩ := hj
          have hw : roundPoint ((B.shape.keptLeft + B.shape.keptRight) / 2)
              ((B.shape.keptRight - B.shape.keptLeft) / 2) B.δ (s + π, -y) ∈ B.window := by
            have hy1' : |-y| < 1 := by simpa using hy1
            have := roundPoint_mem_window B (l := B.kept) (Or.inr rfl) (s + π) (y := -y)
              (by linarith)
            simpa [coreRadius, B.kept_ne] using this
          have hGq : G (s, y) = B.chart (roundPoint ((B.shape.keptLeft + B.shape.keptRight) / 2)
              ((B.shape.keptRight - B.shape.keptLeft) / 2) B.δ (s + π, -y)) := by
            have hy1' : |-y| ≤ 1 := by simpa using hy1.le
            simp [G, posBand, flipBand, B.shell_kept, roundBand, heightClamp_of_abs_le hy1']
          have hzW : z ∈ B.window := P.range_thinCurve_subset (s := 1) ⟨zero_le_one, le_rfl⟩
            (by obtain ⟨u, rfl⟩ := hz; exact ⟨u, by simp [thinCurve, movingProfile, profileMap]⟩)
          obtain rfl := B.isDisc.injOn (B.window_subset hzW) (B.window_subset hw)
            (hze.trans hGq)
          have hlt := thinForm_neg_of_between P (u := s + π) (y := -y) (by
            have : y ∈ uIcc 0 (-translateHeight B ν (1 / 2) 0 B.kept (η, s + π)) := by
              simpa [h, posHeight] using hy'
            rcases mem_uIcc.1 this with h' | h' <;>
              exact mem_uIcc.2 (by first
                | exact Or.inl ⟨by linarith [h'.1, h'.2], by linarith [h'.1, h'.2]⟩
                | exact Or.inr ⟨by linarith [h'.1, h'.2], by linarith [h'.1, h'.2]⟩))
          obtain ⟨-, hzero⟩ := (mem_range_profileCurve_iff (by
            linarith [B.shape.old_lt, B.shape.oldRight_lt, B.shape.kept_lt])
            (fun x _ => P.slidProfile_pos x) _).1 hz
          rw [thinForm, hzero] at hlt
          linarith
        · have hl : ¬(l = B.slid ∨ l = B.kept) := not_or.2 ⟨fun e => hjl e.symm, hk⟩
          obtain ⟨q', hq', he'⟩ := exists_shell_eq_posBand B l (s, y)
          exact disjoint_left.1 ((range_subset_pants P (l := l)).2 hl).2
            ⟨q', ⟨mem_univ _, abs_lt.1 (hq'.symm ▸ hy1)⟩, he'⟩
            (((range_subset_pants P (l := B.slid)).1 (Or.inl rfl)).2 hj)
      · obtain ⟨s', hs'⟩ := (hall j).2.2.2.1 hjs hj
        obtain ⟨r, hr, hre⟩ := exists_shell_eq_posBand B j (s', posHeight B ν η j s')
        refine hjl (hone (r := r) (hr.symm ▸ ((hall j).1.2.2.1 s').trans_le (min_le_right _ _)) ?_)
        exact hre.trans hs'
  choose! U hU hev using key
  refine ⟨U, hU, ?_⟩
  have hfin : (circleSet a ∩ circleSet B.coreCurve).Finite := finite_curves_inter ha hb hab
  filter_upwards [hfin.eventually_all.2 hev, eventually_thinGraphs ha haA] with ν hp ⟨_, hgr⟩
  filter_upwards [hfin.eventually_all.2 hp, hgr 1 one_pos] with η hp' ⟨P, hall⟩
  refine ⟨P, fun l => ?_, fun k l p hkl => hp' p
    ⟨mem_iUnion.2 ⟨k, hkl.1⟩, mem_iUnion.2 ⟨l, hkl.2⟩⟩ k l hkl⟩
  obtain ⟨⟨-, -, hsm, -⟩, ⟨hcI, hccut, hsign, -⟩, hgthin, -⟩ := hall l
  set t := Real.arccos (topCos B ν η l)
  have hcos := Real.cos_arccos hcI.1.le hcI.2.le
  have ht : 0 < t := Real.arccos_pos.2 hcI.2
  have htπ : t < π := lt_of_le_of_ne (Real.arccos_le_pi _) fun e => by
    have := hcI.1; rw [show Real.arccos (topCos B ν η l) = π from e, Real.cos_pi] at hcos; linarith
  have hmem : ∀ u : ℝ, Real.cos (u - topPhase B l) = topCos B ν η l →
      posBand B l (u, 0) ∈ range (B.coreCurve l) ∩ range (thinFamily B ν η l) := fun u hu => by
    obtain ⟨h1, h2⟩ := hsign u
    have h0 : posHeight B ν η l u = 0 := le_antisymm
      (not_lt.1 fun h' => (h1.1 h').ne hu) (not_lt.1 fun h' => (h2.1 h').ne hu.symm)
    exact ⟨(range_posBand_zero B l).subset ⟨u, rfl⟩,
      h0 ▸ hgthin u fun hl => hu.le.trans (hccut hl).le⟩
  refine ⟨hmem _ (by rw [add_sub_cancel_left]; exact hcos),
    hmem _ (by rw [sub_sub_cancel_left, Real.cos_neg]; exact hcos), fun he => ?_⟩
  have := (isBand_posBand B l).eq_of_abs_lt (by simp) (by simp) he (by
    rw [abs_lt]; constructor <;> simp <;> linarith)
  simp only [Prod.mk.injEq, and_true] at this
  linarith

end FarFloer.Signs

end
