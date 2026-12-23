/-
A chart family along a triangle at its ends.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Family.EndBounds
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberRepFamily
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedDecay

/-!
# A chart family along a triangle at its ends

Deep in each end a chart family depends only on the abscissa of the end coordinate, so it is there
one of compactly many fibre maps: the map and the frame of the representative of a small section
are close to those of the zero section uniformly in the point.

## Main results

* `FarFloer.Signs.exists_norm_chart_sub_le`: the map and the frame near the zero section.
* `FarFloer.Signs.exists_static_time`, `FarFloer.Signs.exists_static_corner`: the abscissae at the
  three ends.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Filter HeegaardFloer FloerAnalysis Complex
open FarFloer.ContactIndependence (cornerPoint)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Tα Tβ Tγ : Set X} {x y v z : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ R : ℝ} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  (hc : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
include hc

/-- **The map and the frame near the zero section.**  Where the fibre map is one of those over the
compact arc `e`, on which the zero section is `z`, a small value gives in the chart at `z` a map
close to `z` and a frame close to that of the zero section. -/
theorem exists_norm_chart_sub_le [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {e : ℝ → ℝ × ℝ}
    (he : ContinuousOn e (Icc 0 1)) (hmem : MapsTo e (Icc 0 1) FloerAnalysis.triangleStrip)
    (hz : ∀ s ∈ Icc (0 : ℝ) 1, Φ (e s, 0) = z) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ (f : ℝ × ℝ → Fin d → ℂ), ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ FloerAnalysis.triangleStrip,
      (∀ w ∈ ball (0 : Fin d → ℂ) ρ, Φ (p, w) = Φ (e s, w)) → ‖f p‖ ≤ η →
      (triangleRep Φ K f).map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source ∧
        ‖extChartAt 𝓘(ℝ, Fin d → ℂ) z ((triangleRep Φ K f).map p) -
          extChartAt 𝓘(ℝ, Fin d → ℂ) z z‖ ≤ ε ∧
        ‖(triangleRep Φ K f).frameInChart z p -
          (triangleRep Φ K fun _ => 0).frameInChart z p‖ ≤ ε := by
  set g := extChartAt 𝓘(ℝ, Fin d → ℂ) z ∘ Φ with hgdef
  set U := V ∩ Φ ⁻¹' (chartAt (Fin d → ℂ) z).source with hUdef
  have hU : IsOpen U := hc.contMDiffOn.continuousOn.isOpen_inter_preimage hc.isOpen_source
    (chartAt (Fin d → ℂ) z).open_source
  have hg : ContDiffOn ℝ ∞ g U := contMDiffOn_iff_contDiffOn.1
    ((contMDiffOn_extChartAt (I := 𝓘(ℝ, Fin d → ℂ))).comp
      (hc.contMDiffOn.mono inter_subset_left) fun _ hq => hq.2)
  have h0U : ∀ s ∈ Icc (0 : ℝ) 1, (e s, (0 : Fin d → ℂ)) ∈ U := fun s hs =>
    ⟨hc.zero_mem (hmem hs), by rw [mem_preimage, hz s hs]; exact mem_chart_source _ z⟩
  obtain ⟨η₀, hη₀, hη₀ρ, hη₀U⟩ : ∃ η₀ > 0, η₀ < ρ ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ w : Fin d → ℂ,
      ‖w‖ ≤ η₀ → (e s, w) ∈ U := by
    have key : ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), ∀ s ∈ Icc (0 : ℝ) 1, s ∈ Icc (0 : ℝ) 1 →
        (e s, w) ∈ U := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
      have hcw : ContinuousWithinAt (fun a : (Fin d → ℂ) × ℝ => (e a.2, a.1))
          (univ ×ˢ Icc 0 1) (0, s) :=
        ((he s hs).comp continuousWithinAt_snd fun a ha => ha.2).prodMk continuousWithinAt_fst
      have h := hcw.preimage_mem_nhdsWithin (hU.mem_nhds (h0U s hs))
      rw [mem_nhdsWithin_iff_eventually] at h
      exact h.mono fun a ha hs' => ha ⟨mem_univ _, hs'⟩
    obtain ⟨η, hη, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 key
    exact ⟨min η (ρ / 2), lt_min hη (half_pos hc.radius_pos),
      (min_le_right _ _).trans_lt (half_lt_self hc.radius_pos),
      fun s hs w hw => h (mem_closedBall_zero_iff.2 (hw.trans (min_le_left _ _))) s hs hs⟩
  set O := closedBall (0 : Fin d → ℂ) η₀ with hOdef
  have hO : O ∈ 𝓝 (0 : Fin d → ℂ) := closedBall_mem_nhds 0 hη₀
  have hin : MapsTo (fun a : ℝ × (Fin d → ℂ) => (e a.1, a.2)) (Icc (0 : ℝ) 1 ×ˢ O) U :=
    fun a ha => hη₀U a.1 ha.1 a.2 (mem_closedBall_zero_iff.1 ha.2)
  have hemb : ContinuousOn (fun a : ℝ × (Fin d → ℂ) => (e a.1, a.2)) (Icc (0 : ℝ) 1 ×ˢ O) :=
    (he.comp continuousOn_fst fun a ha => ha.1).prodMk continuousOn_snd
  have hFm : ContinuousOn (fun a : ℝ × (Fin d → ℂ) => g (e a.1, a.2)) (Icc (0 : ℝ) 1 ×ˢ O) :=
    hg.continuousOn.comp hemb hin
  have hFf : ContinuousOn (fun a : ℝ × (Fin d → ℂ) => (fderiv ℝ g (e a.1, a.2)).comp
      (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ))) (Icc (0 : ℝ) 1 ×ˢ O) :=
    ((hg.fderiv_of_isOpen (m := ∞) hU le_rfl).continuousOn.comp hemb hin).clm_comp
      continuousOn_const
  obtain ⟨η₁, hη₁, hm⟩ :=
    Continuation.exists_norm_sub_le_near (F := fun s w => g (e s, w)) hO hFm hε
  obtain ⟨η₂, hη₂, hf'⟩ := Continuation.exists_norm_sub_le_near (F := fun s w =>
    (fderiv ℝ g (e s, w)).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ))) hO hFf hε
  refine ⟨min η₀ (min η₁ η₂), lt_min hη₀ (lt_min hη₁ hη₂), fun f s hs p hp hstat hfp => ?_⟩
  have h0 : ‖(0 : Fin d → ℂ)‖ ≤ η₀ := by rw [norm_zero]; exact hη₀.le
  have hfp0 : ‖f p‖ ≤ η₀ := hfp.trans (min_le_left _ _)
  -- the fibre map at the point is that over the arc
  have key : ∀ (f : ℝ × ℝ → Fin d → ℂ), ‖f p‖ ≤ η₀ →
      (triangleRep Φ K f).map p ∈ (chartAt (Fin d → ℂ) z).source ∧
      extChartAt 𝓘(ℝ, Fin d → ℂ) z ((triangleRep Φ K f).map p) = g (e s, f p) ∧
      (triangleRep Φ K f).frameInChart z p =
        (fderiv ℝ g (e s, f p)).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ)) := by
    intro f hf
    have hfρ : f p ∈ ball (0 : Fin d → ℂ) ρ := mem_ball_zero_iff.2 (hf.trans_lt hη₀ρ)
    have hesU := hη₀U s hs (f p) hf
    have hpV : (p, f p) ∈ V := hc.subset_source ⟨hp, hfρ⟩
    have hsrc : Φ (p, f p) ∈ (chartAt (Fin d → ℂ) z).source := hstat _ hfρ ▸ hesU.2
    refine ⟨hsrc, congrArg (extChartAt 𝓘(ℝ, Fin d → ℂ) z) (hstat _ hfρ),
      ContinuousLinearMap.ext fun w => ?_⟩
    have e₁ : (triangleRep Φ K f).frameInChart z p w = fderiv ℝ g (p, f p) (0, w) :=
      (GLUB.fderiv_extChartAt_comp ((hc.contMDiffOn.contMDiffAt
        (hc.isOpen_source.mem_nhds hpV)).mdifferentiableAt (by simp)) hsrc _).symm
    have hd : ∀ a ∈ U, HasFDerivAt (fun w => g (a.1, w))
        ((fderiv ℝ g a).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ))) a.2 :=
      fun a ha => HasFDerivAt.comp (g := g) a.2
        ((hg.contDiffAt (hU.mem_nhds ha)).differentiableAt (by simp)).hasFDerivAt
        (hasFDerivAt_prodMk_right a.1 a.2)
    have e₂ : (fun w => g (p, w)) =ᶠ[𝓝 (f p)] fun w => g (e s, w) := by
      filter_upwards [isOpen_ball.mem_nhds hfρ] with w hw
      exact congrArg (extChartAt 𝓘(ℝ, Fin d → ℂ) z) (hstat w hw)
    rw [e₁]
    exact DFunLike.congr_fun ((hd (p, f p) ⟨hpV, hsrc⟩).fderiv.symm.trans
      (e₂.fderiv_eq.trans (hd _ hesU).fderiv)) w
  obtain ⟨k₁, k₂, k₃⟩ := key f hfp0
  obtain ⟨-, -, k₃'⟩ := key (fun _ => 0) h0
  refine ⟨by rwa [extChartAt_source], ?_, ?_⟩
  · rw [k₂, show extChartAt 𝓘(ℝ, Fin d → ℂ) z z = g (e s, 0) from
      (congrArg (extChartAt 𝓘(ℝ, Fin d → ℂ) z) (hz s hs)).symm]
    exact hm s hs _ (hfp.trans ((min_le_right _ _).trans (min_le_left _ _)))
  · rw [k₃, k₃']
    exact hf' s hs _ (hfp.trans ((min_le_right _ _).trans (min_le_right _ _)))

/-- The abscissae at the ends of the strip. -/
theorem exists_static_time (σ : ℤˣ) {z : X}
    (hzero : ∀ q : ℝ × ℝ, (q, (0 : Fin d → ℂ)) ∈ V → R < ((σ : ℤ) : ℝ) * q.2 → Φ (q, 0) = z)
    (hstat : ∀ (q : (ℝ × ℝ) × (Fin d → ℂ)) (t : ℝ), q ∈ V → R < ((σ : ℤ) : ℝ) * q.1.2 →
      R < ((σ : ℤ) : ℝ) * t → ((q.1.1, t), q.2) ∈ V ∧ Φ q = Φ ((q.1.1, t), q.2)) :
    ∃ e : ℝ → ℝ × ℝ, ContinuousOn e (Icc 0 1) ∧
      MapsTo e (Icc 0 1) FloerAnalysis.triangleStrip ∧ (∀ s ∈ Icc (0 : ℝ) 1, Φ (e s, 0) = z) ∧
      ∀ p ∈ HeegaardFloer.strip, R + 1 ≤ ((σ : ℤ) : ℝ) * p.2 →
        ∀ w ∈ ball (0 : Fin d → ℂ) ρ, Φ (p, w) = Φ (e p.1, w) := by
  set c : ℝ := ((σ : ℤ) : ℝ) with hc'
  have hcc : c * c = 1 := by rcases Int.units_eq_one_or σ with h | h <;> simp [hc', h]
  have hR : R < c * (c * (R + 1)) := by
    rw [← mul_assoc, hcc, one_mul]
    exact lt_add_one R
  have hR0 := hc.time_nonneg
  have hT : ∀ p ∈ HeegaardFloer.strip, R < c * p.2 → p ∈ FloerAnalysis.triangleStrip :=
    fun p hp hp' => ⟨hp, fun h => by
      rw [mem_singleton_iff.1 h, Prod.snd_zero, mul_zero] at hp'
      linarith⟩
  refine ⟨fun s => (s, c * (R + 1)), (by fun_prop), fun s hs => hT _ ⟨hs, mem_univ _⟩ hR,
    fun s hs => hzero _ (hc.zero_mem (hT _ ⟨hs, mem_univ _⟩ hR)) hR, fun p hp hpR w hw => ?_⟩
  exact (hstat (p, w) _ (hc.subset_source ⟨hT p hp (lt_of_lt_of_le (lt_add_one R) hpR), hw⟩)
    (lt_of_lt_of_le (lt_add_one R) hpR) hR).2

/-- The abscissae at the middle corner. -/
theorem exists_static_corner : ∃ e : ℝ → ℝ × ℝ, ContinuousOn e (Icc 0 1) ∧
    MapsTo e (Icc 0 1) FloerAnalysis.triangleStrip ∧ (∀ s ∈ Icc (0 : ℝ) 1, Φ (e s, 0) = y) ∧
    ∀ q ∈ HeegaardFloer.strip, q.2 ≤ -(R + 1) - 3 → ∃ s ∈ Icc (0 : ℝ) 1,
      ∀ w ∈ ball (0 : Fin d → ℂ) ρ, Φ (cornerPoint q, w) = Φ (e s, w) := by
  have hR0 := hc.time_nonneg
  set t₀ := -(R + 1)
  have ht₀ : t₀ < 0 := by simp only [t₀]; linarith
  have hdeep : Real.exp (2 * π * t₀) < 1 / 12 := by
    have h := Real.exp_le_exp.2 (show 2 * π * t₀ ≤ -(π + π) by
      simp only [t₀]; nlinarith [Real.pi_pos])
    have h4 : 4 ≤ Real.exp π := by
      have := Real.add_one_le_exp π
      linarith [Real.pi_gt_three]
    rw [Real.exp_neg, Real.exp_add] at h
    refine h.trans_lt ?_
    rw [inv_lt_comm₀ (by positivity) (by norm_num)]
    nlinarith
  set e : ℝ → ℝ × ℝ := fun s => holoMap (cornerInv 0) (s, t₀)
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, e s ∈ FloerAnalysis.triangleStrip ∧
      cornerCoord (e s) = (s, t₀) := fun s hs => by
    refine ⟨puncturedStrip_zero ▸ (Punctured.cornerInv_mem isSpaced_zero (c := 0)
      (Finset.mem_singleton_self 0) (y := (s, t₀)) ⟨hs, mem_univ _⟩ hdeep).1, ?_⟩
    have hsymm : equivRealProdCLM.symm (holoMap (cornerInv 0) (s, t₀)) =
        cornerInv 0 (equivRealProdCLM.symm (s, t₀)) :=
      ContinuousLinearEquiv.symm_apply_apply _ _
    have hne : Complex.exp (-(π * I * equivRealProdCLM.symm (s, t₀))) ≠ 1 := fun h => by
      have h' := congrArg (‖·‖) h
      simp [Complex.norm_exp, equivRealProdCLM_symm_apply, Real.pi_ne_zero, ht₀.ne] at h'
    show equivRealProdCLM (cornerMap 0 (equivRealProdCLM.symm (e s))) = (s, t₀)
    rw [show equivRealProdCLM.symm (e s) = _ from hsymm, (Punctured.cornerMap_cornerInv_closed
      (by simpa [equivRealProdCLM_symm_apply] using hs) hne).1,
      ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨e, fun s _ => ((Punctured.contDiffAt_cornerInv (c := 0) (y := (s, t₀)) (n := 0)
      ht₀).continuousAt.comp (f := fun s : ℝ => (s, t₀)) (by fun_prop)).continuousWithinAt,
    fun s hs => (hmem s hs).1, fun s hs => hc.zero_corner _ (hmem s hs).1 (by
      rw [(hmem s hs).2]
      exact neg_lt_neg (lt_add_one R)), fun q hq hqt => ?_⟩
  have hqR : q.2 ≤ -|R + 1| - 3 := by rwa [abs_of_nonneg (by linarith)]
  have hp := (cornerPoint_mem hq (by linarith)).1
  have hsize := (corner_deep (R := R + 1) hqR).1
  have hlt : (cornerCoord (cornerPoint q)).2 < -R := by
    have e : (cornerCoord (cornerPoint q)).2 =
        (cornerMap 0 (equivRealProdCLM.symm (cornerPoint q))).im := by
      simp [cornerCoord, holoMap, equivRealProdCLM_apply]
    rw [e, im_cornerMap, cornerExp_zero]
    rw [cornerSize_zero] at hsize
    have hpos : 0 < ‖ContactIndependence.halfPlanePoint (cornerPoint q) - 1‖ :=
      norm_pos_iff.2 (sub_ne_zero.2 (halfPlanePoint_ne_one hp))
    have h := Real.log_le_log (by positivity) hsize
    rw [Real.log_pow, Real.log_exp] at h
    rw [div_lt_iff₀ Real.pi_pos]
    push_cast at h
    nlinarith [Real.pi_pos]
  have hs : (cornerCoord (cornerPoint q)).1 ∈ Icc (0 : ℝ) 1 :=
    (Punctured.mapsTo_holoMap_cornerMap (c := 0) hp.1).1
  refine ⟨_, hs, fun w hw => (hc.static_corner (cornerPoint q, w) _ (hc.subset_source ⟨hp, hw⟩)
    hp (hmem _ hs).1 hlt (by rw [(hmem _ hs).2]; exact neg_lt_neg (lt_add_one R))
    (by rw [(hmem _ hs).2])).2⟩

end FarFloer.Signs

end
