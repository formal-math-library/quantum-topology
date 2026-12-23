/-
The coefficients of a chart family deep in the ends of a triangle.
-/
import Canon.Lemmas.FloerAnalysis.TR.IndexBridge.Bridge
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedCoeff
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedIntertwiner
import Canon.Lemmas.FloerAnalysis.TRI.TriangleChart

/-!
# Chart families deep in the ends of a triangle

Deep in an end a chart family along a triangle does not depend on the time of that end and its
zero section is the vertex.  So its fibre derivative `D` at the zero section depends on the
abscissa `a` alone, and in a coordinate `τ` of the end with complex derivative `m` the term of
order zero has the fibre derivative `D⁻¹ D'` at the zero section, for every structure.

## Main results

* `FloerAnalysis.IsTriangleChart.endEquiv_static`: the family on a class of an end.
* `FloerAnalysis.contDiffOn_fibreDeriv_of_const`: the fibre derivative where the section is
  constant.
* `FloerAnalysis.exists_end_derivative`: the derivative of the term of order zero.
-/

open Set Filter Metric HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

open Gauge GLUB IndexBridge

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))}

/-- The chart family is differentiable on its source. -/
theorem mdifferentiableAt_of_contMDiffOn (hV : IsOpen V)
    (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ Φ V)
    {q : (ℝ × ℝ) × (Fin d → ℂ)} (hq : q ∈ V) :
    MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ q :=
  (hΦ.contMDiffAt (hV.mem_nhds hq)).mdifferentiableAt (by simp)

namespace IsTriangleChart

variable {Tα Tβ Tγ : Set X} {x y v : X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {W : Set ((ℝ × ℝ) × X)}
  {ρ R : ℝ}

/-- Deep in an end the family, its fibre derivative and the multiplication by `i` read in it
depend only on the class of the point in the end. -/
theorem endEquiv_static (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R) {R' : ℝ} (hR : R < R')
    {p p' : ℝ × ℝ} (hp : p ∈ triangleStrip) (hp' : p' ∈ triangleStrip) (he : EndEquiv R' p p')
    {w : Fin d → ℂ} (hw : w ∈ ball (0 : Fin d → ℂ) ρ) :
    Φ (p, w) = Φ (p', w) ∧ fibreDeriv Φ (p, w) = fibreDeriv Φ (p', w) ∧
      chartI Φ (p, w) = chartI Φ (p', w) := by
  have key : ∀ w ∈ ball (0 : Fin d → ℂ) ρ, Φ (p, w) = Φ (p', w) := fun w hw => by
    have hq : (p, w) ∈ V := h.subset_source (mk_mem_prod hp hw)
    rcases he with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · have := (h.static_pos (p, w) p'.2 hq (by simp only; linarith) (by linarith)).2
      simpa only [h3, Prod.mk.eta] using this
    · have := (h.static_neg (p, w) p'.2 hq (by simp only; linarith) (by linarith)).2
      simpa only [h3, Prod.mk.eta] using this
    · exact (h.static_corner (p, w) p' hq hp hp' (by simp only; linarith) (by linarith) h3).2
  have hd : ∀ z ∈ triangleStrip,
      flatDeriv (E := Fin d → ℂ) (fun u => Φ (z, u)) w = fibreDeriv Φ (z, w) := fun z hz =>
    (flatDeriv_slice (mdifferentiableAt_of_contMDiffOn h.isOpen_source h.contMDiffOn
      (h.subset_source (mk_mem_prod hz hw)))).2
  have hD : fibreDeriv Φ (p, w) = fibreDeriv Φ (p', w) := by
    rw [← hd p hp, ← hd p' hp']
    exact Filter.EventuallyEq.mfderiv_eq (eventually_of_mem (isOpen_ball.mem_nhds hw) key)
  refine ⟨key w hw, hD, ?_⟩
  rw [chartI_eq, chartI_eq, hD]

end IsTriangleChart

/-- Along a path on which the zero section is constant the fibre derivative is smooth. -/
theorem contDiffOn_fibreDeriv_of_const [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] (hV : IsOpen V)
    (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ Φ V) {ψ : ℝ → ℝ × ℝ}
    {s : Set ℝ} {z : X} (hψ : ContDiffOn ℝ ∞ ψ s) (hψV : ∀ a ∈ s, (ψ a, 0) ∈ V)
    (hz : ∀ a ∈ s, Φ (ψ a, 0) = z) :
    ContDiffOn ℝ ∞ (fun a => fibreDeriv Φ (ψ a, 0)) s := by
  have : IsManifold 𝓘(ℝ, Fin d → ℂ) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  set U := V ∩ Φ ⁻¹' (chartAt (Fin d → ℂ) z).source
  have hUo : IsOpen U := hΦ.continuousOn.isOpen_inter_preimage hV
    (chartAt (Fin d → ℂ) z).open_source
  have hgs : ContDiffOn ℝ ∞ (extChartAt 𝓘(ℝ, Fin d → ℂ) z ∘ Φ) U :=
    contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (I := 𝓘(ℝ, Fin d → ℂ))).comp
      (hΦ.mono inter_subset_left) fun w hw => hw.2)
  have hmem : ∀ a ∈ s, (ψ a, (0 : Fin d → ℂ)) ∈ U := fun a ha => ⟨hψV a ha, by
    simp only [mem_preimage, hz a ha]; exact mem_chart_source _ _⟩
  refine (((hgs.fderiv_of_isOpen hUo le_rfl).clm_comp (contDiffOn_const
    (c := ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ)))).comp
    (hψ.prodMk contDiffOn_const) hmem).congr fun a ha => ?_
  refine ContinuousLinearMap.ext fun w => ?_
  symm
  refine (fderiv_extChartAt_comp (mdifferentiableAt_of_contMDiffOn hV hΦ (hψV a ha))
    (hmem a ha).2 _).trans ?_
  exact mfderiv_extChartAt_apply (hz a ha) _

/-- **The term of order zero in an end.** If along `τ (s, ·)` the family does not depend on the
time and along `τ (·, t)` the zero section is constant, and `τ` has the complex derivative `m`, the
term of order zero in the coordinate `τ` has the fibre derivative `D⁻¹ D'` at the zero section,
where `D` is the fibre derivative of the family along `τ (·, t)`. -/
theorem exists_end_derivative [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] (hV : IsOpen V)
    (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ Φ V)
    (hinv : ∀ q ∈ V, (fibreDeriv Φ q).IsInvertible) {τ : ℝ × ℝ → ℝ × ℝ} {s t : ℝ} {m : ℂ} {z : X}
    (hs : s ∈ Icc (0 : ℝ) 1) (hτ : HasFDerivAt τ (planeMul m) (s, t))
    (hτV : ∀ a ∈ Icc (0 : ℝ) 1, (τ (a, t), (0 : Fin d → ℂ)) ∈ V)
    (hz : ∀ a ∈ Icc (0 : ℝ) 1, Φ (τ (a, t), 0) = z)
    (hstat : ∀ᶠ w in 𝓝 (0 : Fin d → ℂ),
      (fun t' => Φ (τ (s, t'), w)) =ᶠ[𝓝 t] fun _ => Φ (τ (s, t), w)) :
    ∃ D' : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      HasDerivWithinAt (fun a => fibreDeriv Φ (τ (a, t), 0)) D' (Icc 0 1) s ∧
      ∀ J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X,
        (m.im = 0 ∨ ∀ w u, flatPath J (τ (s, t)).1 w (flatPath J (τ (s, t)).1 w u) = -u) →
          HasFDerivAt (fun w => Punctured.cornerFactor (chartA Φ J (τ (s, t), w)) m
            (chartB Φ J (τ (s, t), w)))
            (Ring.inverse (fibreDeriv Φ (τ (s, t), 0)) * D') 0 := by
  have : IsManifold 𝓘(ℝ, Fin d → ℂ) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  set q₀ : (ℝ × ℝ) × (Fin d → ℂ) := (τ (s, t), 0) with hq₀
  set g := extChartAt 𝓘(ℝ, Fin d → ℂ) z ∘ Φ with hg
  set U := V ∩ Φ ⁻¹' (chartAt (Fin d → ℂ) z).source with hU
  have hUo : IsOpen U := hΦ.continuousOn.isOpen_inter_preimage hV
    (chartAt (Fin d → ℂ) z).open_source
  have hmem : ∀ a ∈ Icc (0 : ℝ) 1, (τ (a, t), (0 : Fin d → ℂ)) ∈ U := fun a ha =>
    ⟨hτV a ha, by rw [mem_preimage, hz a ha]; exact mem_chart_source _ _⟩
  have hq₀U : q₀ ∈ U := hmem s hs
  have hgs : ContDiffOn ℝ ∞ g U :=
    contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (I := 𝓘(ℝ, Fin d → ℂ))).comp
      (hΦ.mono inter_subset_left) fun q hq => hq.2)
  set H := fderiv ℝ g with hH
  have hHd : HasFDerivAt H (fderiv ℝ H q₀) q₀ :=
    (((hgs.fderiv_of_isOpen hUo (m := ∞) le_rfl).contDiffAt (hUo.mem_nhds hq₀U)).differentiableAt
      (by simp)).hasFDerivAt
  have hsymm : ∀ a b, fderiv ℝ H q₀ a b = fderiv ℝ H q₀ b a := fun a b =>
    ((hgs.contDiffAt (hUo.mem_nhds hq₀U)).isSymmSndFDerivAt
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top) a b)
  set e : (ℝ × ℝ) × (Fin d → ℂ) := (planeMul m (1, 0), 0) with he
  set inrE := ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ) with hinr
  have hL : ∀ q ∈ U, ∀ w, H q w = (show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) z) (Φ q))
        (flatDeriv Φ q w) := fun q hq w =>
    fderiv_extChartAt_comp (mdifferentiableAt_of_contMDiffOn hV hΦ hq.1) hq.2 w
  have hfix : ∀ a ∈ Icc (0 : ℝ) 1,
      (H (τ (a, t), 0)).comp inrE = fibreDeriv Φ (τ (a, t), 0) := fun a ha => by
    refine ContinuousLinearMap.ext fun w => (hL _ (hmem a ha) _).trans ?_
    exact mfderiv_extChartAt_apply (hz a ha) _
  set D' : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := (fderiv ℝ H q₀ e).comp inrE with hD'
  have hline : HasDerivAt (fun a : ℝ => (τ (a, t), (0 : Fin d → ℂ))) e s :=
    (hτ.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))).prodMk
      (hasDerivAt_const s _)
  have hDd : HasDerivWithinAt (fun a => fibreDeriv Φ (τ (a, t), 0)) D' (Icc 0 1) s := by
    have h1 := hHd.comp_hasDerivAt s hline
    have h2 : HasDerivAt (fun a => (H (τ (a, t), 0)).comp inrE) D' s :=
      (((ContinuousLinearMap.compL ℝ (Fin d → ℂ) ((ℝ × ℝ) × (Fin d → ℂ)) (Fin d → ℂ)).flip
        inrE).hasFDerivAt.comp_hasDerivAt s h1)
    exact h2.hasDerivWithinAt.congr_of_mem (fun a ha => (hfix a ha).symm) hs
  refine ⟨D', hDd, fun J hJ => ?_⟩
  have hvert : HasFDerivAt (fun w : Fin d → ℂ => (τ (s, t), w)) inrE 0 :=
    hasFDerivAt_prodMk_right (τ (s, t)) 0
  have hGe : HasFDerivAt (fun w : Fin d → ℂ => H (τ (s, t), w) e) D' 0 := by
    have h1 := (hHd.comp (0 : Fin d → ℂ) hvert).clm_apply
      (hasFDerivAt_const e (0 : Fin d → ℂ))
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    simp [hD', hsymm e]
  have hGe0 : H q₀ e = 0 := by
    have h1 := ((hgs.contDiffAt (hUo.mem_nhds hq₀U)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt s hline
    refine (uniqueDiffOn_Icc zero_lt_one s hs).eq_deriv (Icc (0 : ℝ) 1) h1.hasDerivWithinAt
      ((hasDerivWithinAt_const s (Icc (0 : ℝ) 1) (extChartAt 𝓘(ℝ, Fin d → ℂ) z z)).congr_of_mem
        (fun a ha => ?_) hs)
    simp [hg, hz a ha]
  set A : (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun w =>
    ((H (τ (s, t), w)).comp inrE).inverse with hA
  have hA0 : A 0 = Ring.inverse (fibreDeriv Φ q₀) := by
    simp only [hA]
    rw [hfix s hs, ContinuousLinearMap.ringInverse_eq_inverse]
  have hinv₀ : ((H q₀).comp inrE).IsInvertible := by
    rw [hfix s hs]
    exact hinv _ hq₀U.1
  have hAd : DifferentiableAt ℝ A 0 := by
    have h1 : DifferentiableAt ℝ (fun w : Fin d → ℂ => (H (τ (s, t), w)).comp inrE) 0 :=
      (hHd.comp (0 : Fin d → ℂ) hvert).differentiableAt.clm_comp (differentiableAt_const _)
    exact ((hinv₀.contDiffAt_map_inverse (n := ∞)).differentiableAt (by simp)).comp
      (0 : Fin d → ℂ) h1
  have hprod := hAd.hasFDerivAt.clm_apply hGe
  refine (hprod.congr_of_eventuallyEq ?_).congr_fderiv ?_
  · filter_upwards [hvert.continuousAt.preimage_mem_nhds (hUo.mem_nhds hq₀U), hstat]
      with w hw hk
    have hw' : (τ (s, t), w) ∈ U := hw
    have hb : baseDeriv Φ (τ (s, t), w) (planeMul m (0, 1)) = 0 := by
      have hcurve : HasFDerivAt (fun a : ℝ => ((τ (s, a), w) : (ℝ × ℝ) × (Fin d → ℂ)))
          (ContinuousLinearMap.toSpanSingleton ℝ (planeMul m (0, 1), (0 : Fin d → ℂ))) t :=
        ((hτ.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))).prodMk
          (hasDerivAt_const t w)).hasFDerivAt
      have hc := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)))
        (I'' := 𝓘(ℝ, Fin d → ℂ)) t (mdifferentiableAt_of_contMDiffOn hV hΦ hw'.1)
        hcurve.differentiableAt.mdifferentiableAt
      rw [mfderiv_eq_fderiv, hcurve.fderiv] at hc
      have hk' := hk.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Fin d → ℂ))
      rw [mfderiv_const] at hk'
      have h2 := DFunLike.congr_fun (hc.symm.trans hk') (1 : ℝ)
      refine Eq.trans ?_ h2
      exact congrArg (mfderiv 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ (τ (s, t), w))
        (one_smul ℝ (planeMul m (0, 1), (0 : Fin d → ℂ))).symm
    have hgr : (H (τ (s, t), w)).comp inrE = ((show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from
        mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) z)
          (Φ (τ (s, t), w)))).comp (fibreDeriv Φ (τ (s, t), w)) :=
      ContinuousLinearMap.ext fun u => hL _ hw' _
    have hf := hinv _ hw'.1
    have hLi : ((show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from mfderiv 𝓘(ℝ, Fin d → ℂ)
        𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) z) (Φ (τ (s, t), w)))).IsInvertible :=
      isInvertible_mfderiv_extChartAt (I := 𝓘(ℝ, Fin d → ℂ))
        (by rw [extChartAt_source]; exact hw'.2)
    -- the expression in the end is the inverse of the fibre derivative at the derivative in `s`
    have hfac : Punctured.cornerFactor (chartA Φ J (τ (s, t), w)) m
        (chartB Φ J (τ (s, t), w)) =
        (fibreDeriv Φ (τ (s, t), w)).inverse (baseDeriv Φ (τ (s, t), w) (planeMul m (1, 0))) := by
      have e1 : planeMul m (1, 0) = m.re • ((1 : ℝ), (0 : ℝ)) + m.im • ((0 : ℝ), (1 : ℝ)) := by
        simp
      have e2 : planeMul m (0, 1) = (-m.im) • ((1 : ℝ), (0 : ℝ)) + m.re • ((0 : ℝ), (1 : ℝ)) := by
        simp
      rw [e2, map_add, map_smul, map_smul] at hb
      simp only [Punctured.cornerFactor_apply, GLUB.chartA, GLUB.chartB,
        ContinuousLinearMap.comp_apply, hf.self_apply_inverse]
      rw [← map_smul, ← map_smul, ← map_sub, e1]
      congr 1
      simp only [map_add, map_smul]
      generalize baseDeriv Φ (τ (s, t), w) (1, 0) = b₁ at hb ⊢
      generalize baseDeriv Φ (τ (s, t), w) (0, 1) = b₂ at hb ⊢
      generalize hP : flatPath J (τ (s, t)).1 (Φ (τ (s, t), w)) = P
      have hPm : m.im • P (P b₂) = -(m.im • b₂) := by
        rcases hJ with h0 | h0
        · simp [h0]
        · rw [← hP, h0, smul_neg]
      have h3 : (-m.im) • P b₁ + m.re • P b₂ = 0 := by
        rw [← map_smul, ← map_smul, ← map_add, hb, map_zero]
      rw [smul_add m.im, hPm]
      linear_combination (norm := module) h3
    rw [hfac]
    simp only [hA, hgr]
    refine (hLi.comp hf).bijective.1 ?_
    rw [(hLi.comp hf).self_apply_inverse, ContinuousLinearMap.comp_apply, hf.self_apply_inverse]
    exact (hL _ hw' _).symm
  · rw [show H (τ (s, t), (0 : Fin d → ℂ)) e = 0 from hGe0]
    ext w : 1
    simp [hA0, hq₀]

end FloerAnalysis
