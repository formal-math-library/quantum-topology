/-
The change between two frames along one map, moved in time, acts on decaying sections.
-/
import Canon.HeegaardFloer.Holomorphic.Orientation
import Canon.Lemmas.Analysis.EndomorphismInverse
import Canon.Lemmas.FloerAnalysis.Orientation.BoundedDeriv
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Changing the frame of a representative

## Main definitions

* `FloerAnalysis.Orientation.IsLinearizedAt`: the linearised equation at one point.

## Main results

* `FloerAnalysis.Orientation.contDiffWithinAt_frameInChart`: the frame read in a chart is smooth.
* `FloerAnalysis.Orientation.reframe_mem_stripTargets`,
  `FloerAnalysis.Orientation.reframe_mem_stripSections`: between frames with smooth limits the
  change of frame carries decaying sections to decaying sections.
* `FloerAnalysis.Orientation.reframe_reframe`: the changes in the two directions are inverse.
-/

open scoped Manifold ContDiff Topology Pointwise
open Set Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X}

/-- At the point `p` the operator of `r` for the path `J` carries `ξ` to the derivative at the map
of the equation of `J`, in the chart there. -/
abbrev IsLinearizedAt (r : StripRep d X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (ξ : ℝ × ℝ → Fin d → ℂ) (p : ℝ × ℝ) : Prop :=
  r.frame p (r.operator J ξ p) =
    fderiv ℝ (fun p' => r.frameInChart (r.map p) p' (ξ p')) p (1, 0) +
      (show Fin d → ℂ from J p.1 (r.map p)
        (fderiv ℝ (fun p' => r.frameInChart (r.map p) p' (ξ p')) p (0, 1))) +
      fderiv ℝ (fun z => pathInChart 𝓘(ℝ, Fin d → ℂ) J (r.map p) (p.1, z))
          (extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map p)) (r.frame p (ξ p))
        (fderiv ℝ (fun p' => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map p')) p (0, 1))

/-- The second component in the trivialisation at `z` is the derivative of the chart at `z`. -/
theorem trivializationAt_snd_eq {z q : X} (hq : q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source)
    (v : Fin d → ℂ) :
    (trivializationAt (Fin d → ℂ) (TangentSpace 𝓘(ℝ, Fin d → ℂ)) z
        (⟨q, v⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X)).2 =
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) z) q :
        (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) v := by
  rw [extChartAt_source] at hq
  have h : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
      (extChartAt 𝓘(ℝ, Fin d → ℂ) z) q := mdifferentiableAt_extChartAt hq
  rw [TangentBundle.trivializationAt_apply, h.mfderiv]
  rfl

/-- The frame of a smooth representative, read in a chart, is smooth. -/
theorem contDiffWithinAt_frameInChart {r : StripRep d X} {φ : WhitneyClass Tα Tβ x y}
    (hr : r.IsOver φ) {z : X} {p : ℝ × ℝ} (hp : p ∈ HeegaardFloer.strip)
    (hz : r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) :
    ContDiffWithinAt ℝ ∞ (r.frameInChart z) HeegaardFloer.strip p ∧
      ∀ᶠ q in 𝓝[HeegaardFloer.strip] p, r.map q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source := by
  have hsm := hr.2.2.1
  have hev : ∀ᶠ q in 𝓝[HeegaardFloer.strip] p,
      r.map q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source := by
    have h1 : ContinuousWithinAt (fun q => r.map q) HeegaardFloer.strip p := by
      have h2 := (hsm.continuousOn (p, 0) ⟨hp, mem_univ _⟩)
      have h3 : ContinuousWithinAt
          (fun a : (ℝ × ℝ) × (Fin d → ℂ) => r.map a.1) (HeegaardFloer.strip ×ˢ univ) (p, 0) :=
        (FiberBundle.continuous_proj (Fin d → ℂ)
          (TangentSpace 𝓘(ℝ, Fin d → ℂ) : X → Type _)).continuousAt.comp_continuousWithinAt h2
      exact h3.comp (f := fun q => (q, (0 : Fin d → ℂ)))
        (continuous_id.prodMk continuous_const).continuousWithinAt
        fun q hq => ⟨hq, mem_univ _⟩
    exact h1.eventually_mem ((isOpen_extChartAt_source z).mem_nhds hz)
  refine ⟨?_, hev⟩
  obtain ⟨u, huo, hpu, hu⟩ := mem_nhdsWithin.1 hev
  have hS : ContDiffOn ℝ ∞ (r.frameInChart z) (HeegaardFloer.strip ∩ u) := by
    refine contDiffOn_clm_apply.2 fun v q hq => ?_
    have hsrc : r.map q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source := hu ⟨hq.2, hq.1⟩
    have h1 := hsm.mono (prod_mono inter_subset_left Subset.rfl) (q, v)
      (show (q, v) ∈ (HeegaardFloer.strip ∩ u) ×ˢ univ from ⟨hq, mem_univ _⟩)
    have h2 := ((trivializationAt (Fin d → ℂ) (TangentSpace 𝓘(ℝ, Fin d → ℂ))
        z).contMDiffWithinAt_iff (IM := 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)))
        (IB := 𝓘(ℝ, Fin d → ℂ)) (by
          rw [Bundle.Trivialization.mem_source, TangentBundle.trivializationAt_baseSet]
          rwa [extChartAt_source] at hsrc)).1 h1
    have h3 : ContDiffWithinAt ℝ ∞
        (fun a : (ℝ × ℝ) × (Fin d → ℂ) => (trivializationAt (Fin d → ℂ)
          (TangentSpace 𝓘(ℝ, Fin d → ℂ)) z
          (⟨r.map a.1, r.frame a.1 a.2⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X)).2)
        ((HeegaardFloer.strip ∩ u) ×ˢ univ) (q, v) :=
      contMDiffWithinAt_iff_contDiffWithinAt.1 h2.2
    refine (h3.comp (f := fun q' => (q', v)) q (contDiffWithinAt_id.prodMk contDiffWithinAt_const)
      fun q' hq' => ⟨hq', mem_univ _⟩).congr (fun q' hq' => ?_) ?_
    · exact (trivializationAt_snd_eq (hu ⟨hq'.2, hq'.1⟩) _).symm
    · exact (trivializationAt_snd_eq hsrc _).symm
  exact ((hS p ⟨hp, hpu⟩).mono_of_mem_nhdsWithin
    (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (huo.mem_nhds hpu))))

/-- The change of frame as a field of linear maps. -/
def frameChange (r r' : StripRep d X) (c : ℝ) (p : ℝ × ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  (r'.coframe p).comp (r.frame (p.1, p.2 - c))

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The change of frame applies the field of linear maps to the shifted section. -/
theorem reframe_eq (r r' : StripRep d X) (c : ℝ) (ξ : ℝ × ℝ → Fin d → ℂ) (p : ℝ × ℝ) :
    r.reframe r' c ξ p = frameChange r r' c p (stripShift c ξ p) :=
  rfl

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The frame read in a chart is invertible over the strip, inside the chart. -/
theorem frameInChart_inverse {r : StripRep d X} {z : X} {p : ℝ × ℝ}
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    (hinv : (r.frame p).comp (r.coframe p) = ContinuousLinearMap.id ℝ _ ∧
      (r.coframe p).comp (r.frame p) = ContinuousLinearMap.id ℝ _)
    (hz : r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) :
    IsUnit (r.frameInChart z p) := by
  have hA : ((mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) z)
      (r.map p)) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).IsInvertible :=
    isInvertible_mfderiv_extChartAt hz
  obtain ⟨e₀, he₀⟩ := hA
  obtain ⟨e, he⟩ : ∃ e : (Fin d → ℂ) ≃L[ℝ] (Fin d → ℂ), (e : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) =
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) z) (r.map p) :=
    ⟨e₀, he₀⟩
  refine ⟨⟨r.frameInChart z p, (r.coframe p).comp (e.symm : (Fin d → ℂ) →L[ℝ] Fin d → ℂ), ?_, ?_⟩,
    rfl⟩
  · ext v : 1
    simp only [StripRep.frameInChart, ← he]
    have := DFunLike.congr_fun hinv.1 (e.symm v)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
    show e (r.frame p (r.coframe p (e.symm v))) = v
    rw [this, e.apply_symm_apply]
  · ext v : 1
    simp only [StripRep.frameInChart, ← he]
    show r.coframe p (e.symm (e (r.frame p v))) = v
    rw [e.symm_apply_apply]
    exact DFunLike.congr_fun hinv.2 v

variable {r r' : StripRep d X} {φ : WhitneyClass Tα Tβ x y} {c : ℝ}

/-- A point of the strip moved in time stays in the strip. -/
theorem shift_mem_strip {p : ℝ × ℝ} (hp : p ∈ HeegaardFloer.strip) (c : ℝ) :
    (p.1, p.2 - c) ∈ HeegaardFloer.strip :=
  ⟨hp.1, mem_univ _⟩

/-- In a chart the change of frame is the inverse of one frame followed by the other. -/
theorem frameChange_eq_chart (hr' : r'.IsOver φ) {z : X} {p : ℝ × ℝ}
    (hp : p ∈ HeegaardFloer.strip) (hm : r'.map p = r.map (p.1, p.2 - c))
    (hz : r'.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) :
    frameChange r r' c p =
      Ring.inverse (r'.frameInChart z p) * r.frameInChart z (p.1, p.2 - c) := by
  have hu := frameInChart_inverse (hr'.2.1 p hp) hz
  have h : r.frameInChart z (p.1, p.2 - c) = r'.frameInChart z p * frameChange r r' c p := by
    ext v : 1
    have := DFunLike.congr_fun (hr'.2.1 p hp).1 (r.frame (p.1, p.2 - c) v)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
    show (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) z)
        (r.map (p.1, p.2 - c)) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (r.frame (p.1, p.2 - c) v) =
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) z) (r'.map p) :
        (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (r'.frame p (r'.coframe p (r.frame (p.1, p.2 - c) v)))
    rw [this, hm]
  rw [h, ← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]

/-- The change of frame is smooth on the strip. -/
theorem contDiffOn_frameChange (hr : r.IsOver φ) (hr' : r'.IsOver φ)
    (hm : ∀ p ∈ HeegaardFloer.strip, r'.map p = r.map (p.1, p.2 - c)) :
    ContDiffOn ℝ ∞ (frameChange r r' c) HeegaardFloer.strip := by
  intro p hp
  set z := r'.map p with hz
  have hzs : r'.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source := mem_extChartAt_source z
  obtain ⟨h', hev⟩ := contDiffWithinAt_frameInChart hr' hp hzs
  have hzs' : r.map (p.1, p.2 - c) ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source := hm p hp ▸ hzs
  obtain ⟨h, -⟩ := contDiffWithinAt_frameInChart hr (shift_mem_strip hp c) hzs'
  obtain ⟨u, hu⟩ := frameInChart_inverse (hr'.2.1 p hp) hzs
  have hc : ContDiffWithinAt ℝ ∞ (fun q : ℝ × ℝ => r.frameInChart z (q.1, q.2 - c))
      HeegaardFloer.strip p :=
    h.comp (f := fun q : ℝ × ℝ => (q.1, q.2 - c)) p
      (contDiffWithinAt_fst.prodMk (contDiffWithinAt_snd.sub contDiffWithinAt_const))
      fun q hq => shift_mem_strip hq c
  have hi : ContDiffWithinAt ℝ ∞ (fun q => Ring.inverse (r'.frameInChart z q))
      HeegaardFloer.strip p :=
    (hu ▸ u.contDiffAt_ringInverse : ContDiffAt ℝ ∞ Ring.inverse (r'.frameInChart z p))
      |>.comp_contDiffWithinAt p h'
  refine (hi.clm_comp hc).congr_of_eventuallyEq ?_ (frameChange_eq_chart hr' hp (hm p hp) hzs)
  filter_upwards [hev, self_mem_nhdsWithin] with q hq hqs
  exact frameChange_eq_chart hr' hqs (hm q hqs) hq

/-- A frame with a smooth limit at an end has, in the chart there, bounded derivatives near the
end, with values in a compact set of invertible maps. -/
theorem exists_hasBoundedDeriv_end (hr : r.IsOver φ) {z : X} {σ : ℤˣ} (he : r.HasEnd z σ)
    (hl : ∃ l, ContDiffOn ℝ ∞ l (Icc 0 1) ∧ ConvergesAtEnd (r.frameInChart z) l σ) :
    ∃ R : ℝ, (∀ p ∈ endRegion σ R, r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) ∧
      HasBoundedDeriv (r.frameInChart z) (endRegion σ R) ∧
      ∃ K : Set ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)), IsCompact K ∧ K ⊆ {a | IsUnit a} ∧
        MapsTo (r.frameInChart z) (endRegion σ R) K := by
  obtain ⟨l, hls, hlc⟩ := hl
  obtain ⟨l₀, l₀', hinv, -, ⟨R₀, hR₀⟩, -, hfr, -⟩ := he
  set S := {p : ℝ × ℝ | r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source}
  have hσ : ((σ : ℤ) : ℝ) * ((σ : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  have hlim : ∀ g : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), ConvergesAtEnd (r.frameInChart z) g σ →
      ∀ ε > 0, ∃ R : ℝ, ∀ p ∈ HeegaardFloer.strip, R ≤ ((σ : ℤ) : ℝ) * p.2 →
        ‖r.frameInChart z p - g p.1‖ < ε := by
    intro g hg ε hε
    obtain ⟨δ, hδ, C, R, hR⟩ := hg 0
    obtain ⟨M, hM⟩ := (Filter.Tendsto.eventually
      ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hδ)).const_mul |C|)
      (gt_mem_nhds (show |C| * 0 < ε by simpa using hε))).exists_forall_of_atTop
    refine ⟨max R M, fun p hp hpR => ?_⟩
    have h1 := hR p hp ((le_max_left _ _).trans hpR)
    rw [norm_iteratedFDerivWithin_zero] at h1
    refine (h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_nonneg _))).trans_lt ?_
    have habs : ((σ : ℤ) : ℝ) * p.2 ≤ |p.2| := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [le_abs_self, neg_le_abs]
    have := hM |p.2| ((le_max_right _ _).trans (hpR.trans habs))
    simpa [neg_mul] using this
  have heq : ∀ s ∈ Icc (0 : ℝ) 1, l s = l₀ s := by
    intro s hs
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨R₁, h₁⟩ := hlim l hlc (ε / 2) (half_pos hε)
    obtain ⟨R₂, h₂⟩ := hlim l₀ hfr (ε / 2) (half_pos hε)
    have ht : ((σ : ℤ) : ℝ) * (((σ : ℤ) : ℝ) * max R₁ R₂) = max R₁ R₂ := by
      rw [← mul_assoc, hσ, one_mul]
    have a := h₁ (s, ((σ : ℤ) : ℝ) * max R₁ R₂) ⟨hs, mem_univ _⟩
      (by simp only [ht]; exact le_max_left _ _)
    have b := h₂ (s, ((σ : ℤ) : ℝ) * max R₁ R₂) ⟨hs, mem_univ _⟩
      (by simp only [ht]; exact le_max_right _ _)
    rw [dist_eq_norm]
    have := norm_sub_le_norm_sub_add_norm_sub (l s)
      (r.frameInChart z (s, ((σ : ℤ) : ℝ) * max R₁ R₂)) (l₀ s)
    have := norm_sub_rev (l s) (r.frameInChart z (s, ((σ : ℤ) : ℝ) * max R₁ R₂))
    simp only at a b
    linarith
  have hunit : l '' Icc (0 : ℝ) 1 ⊆ {a | IsUnit a} := by
    rintro a ⟨s, hs, rfl⟩
    rw [heq s hs]
    exact ⟨⟨l₀ s, l₀' s, (hinv s hs).1, (hinv s hs).2⟩, rfl⟩
  have hlK : IsCompact (l '' Icc (0 : ℝ) 1) :=
    isCompact_Icc.image_of_continuousOn hls.continuousOn
  obtain ⟨η, hη, hηu⟩ := hlK.exists_cthickening_subset_open Units.isOpen hunit
  obtain ⟨R₁, hR₁⟩ := hlim l hlc η hη
  refine ⟨max R₀ R₁, fun p hp => hR₀ p hp.1 ((le_max_left _ _).trans hp.2.le), ⟨?_, ?_⟩,
    Metric.cthickening η (l '' Icc (0 : ℝ) 1), hlK.cthickening, hηu, fun p hp => ?_⟩
  · exact fun p hp => (contDiffWithinAt_frameInChart hr hp.1
      (hR₀ p hp.1 ((le_max_left _ _).trans hp.2.le))).1.mono inter_subset_left
  · intro n
    obtain ⟨δ, hδ, C, R, hR⟩ := hlc n
    have hL : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => l q.1) HeegaardFloer.strip :=
      hls.comp contDiff_fst.contDiffOn fun q hq => hq.1
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hls.continuousOn_iteratedFDerivWithin (m := n) (by exact_mod_cast le_top)
        (uniqueDiffOn_Icc zero_lt_one))
    have hfst : (ContinuousLinearMap.fst ℝ ℝ ℝ : ℝ × ℝ → ℝ) ⁻¹' Icc (0 : ℝ) 1 =
        HeegaardFloer.strip := by
      ext ⟨s, t⟩
      simp [HeegaardFloer.strip]
    have hLn : ∀ p ∈ HeegaardFloer.strip,
        ‖iteratedFDerivWithin ℝ n (fun q : ℝ × ℝ => l q.1) HeegaardFloer.strip p‖ ≤
          |B| * ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ^ n := by
      intro p hp
      have h := (ContinuousLinearMap.fst ℝ ℝ ℝ).iteratedFDerivWithin_comp_right hls
        (uniqueDiffOn_Icc zero_lt_one) (hfst ▸ uniqueDiffOn_strip) (x := p) hp.1 (i := n)
        (by exact_mod_cast le_top)
      rw [hfst] at h
      rw [show (fun q : ℝ × ℝ => l q.1) = l ∘ ⇑(ContinuousLinearMap.fst ℝ ℝ ℝ) from rfl, h]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      gcongr
      exact (hB _ hp.1).trans (le_abs_self B)
    obtain ⟨B', hB'⟩ := ((isCompact_Icc.prod isCompact_Icc :
        IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-(|R| + |max R₀ R₁|)) (|R| + |max R₀ R₁|))).inter_right
        (isClosed_le continuous_const (continuous_const.mul continuous_snd) :
          IsClosed {p : ℝ × ℝ | max R₀ R₁ ≤ ((σ : ℤ) : ℝ) * p.2})).exists_bound_of_continuousOn
      (f := iteratedFDerivWithin ℝ n (r.frameInChart z) HeegaardFloer.strip) (by
        intro q hq
        refine ((contDiffWithinAt_frameInChart hr ⟨hq.1.1, mem_univ _⟩ (hR₀ q ⟨hq.1.1, mem_univ _⟩
          ((le_max_left _ _).trans hq.2))).1.continuousWithinAt_iteratedFDerivWithin
          uniqueDiffOn_strip (by exact_mod_cast le_top) ⟨hq.1.1, mem_univ _⟩).mono ?_
        exact fun w hw => ⟨hw.1.1, mem_univ _⟩)
    refine ⟨max (|C| + |B| * ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ^ n) B', fun p hp => ?_⟩
    rw [iteratedFDerivWithin_endRegion hp]
    by_cases hpR : R ≤ ((σ : ℤ) : ℝ) * p.2
    · refine le_trans ?_ (le_max_left _ _)
      have hF := (contDiffWithinAt_frameInChart hr hp.1
        (hR₀ p hp.1 ((le_max_left _ _).trans hp.2.le))).1.of_le
          (show (n : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)
      have hG := (hL p hp.1).of_le (show (n : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)
      have hsub := iteratedFDerivWithin_add_apply (f := fun q => r.frameInChart z q - l q.1)
        (g := fun q : ℝ × ℝ => l q.1) (hF.sub hG) hG uniqueDiffOn_strip hp.1
      rw [show ((fun q => r.frameInChart z q - l q.1) + fun q : ℝ × ℝ => l q.1) =
        r.frameInChart z from funext fun q => sub_add_cancel _ _] at hsub
      rw [hsub]
      refine (norm_add_le _ _).trans (add_le_add ((hR p hp.1 hpR).trans ?_) (hLn p hp.1))
      refine (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_nonneg _)).trans ?_
      exact mul_le_of_le_one_right (abs_nonneg C)
        (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg p.2]))
    · refine (hB' p ⟨⟨hp.1.1, ?_⟩,
        show max R₀ R₁ ≤ ((σ : ℤ) : ℝ) * p.2 from le_of_lt hp.2⟩).trans (le_max_right _ _)
      have h1 : max R₀ R₁ < ((σ : ℤ) : ℝ) * p.2 := hp.2
      have h2 := not_le.1 hpR
      have h3 := neg_abs_le (max R₀ R₁)
      have h4 := le_abs_self R
      rcases Int.units_eq_one_or σ with rfl | rfl <;>
        simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul, neg_mul]
          at h1 h2 <;>
        constructor <;> linarith [abs_nonneg R, abs_nonneg (max R₀ R₁)]
  · refine Metric.mem_cthickening_of_dist_le _ (l p.1) η _ (mem_image_of_mem l hp.1.1) ?_
    rw [dist_eq_norm]
    exact (hR₁ p hp.1 ((le_max_right _ _).trans hp.2.le)).le

/-- Bounds at an end for a function moved in time. -/
theorem hasBoundedDeriv_shift_end {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {σ : ℤˣ} {R R' : ℝ} (hf : HasBoundedDeriv f (endRegion σ R))
    (h : ∀ p ∈ endRegion σ R', (p.1, p.2 - c) ∈ endRegion σ R) :
    HasBoundedDeriv (fun p => f (p.1, p.2 - c)) (endRegion σ R') := by
  have he : (fun p : ℝ × ℝ => f (p.1, p.2 - c)) = fun p => f (p + ((0 : ℝ), -c)) := by
    funext p
    simp [sub_eq_add_neg, Prod.add_def]
  refine ⟨hf.1.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contDiffOn h,
    fun n => ?_⟩
  obtain ⟨C, hC⟩ := hf.2 n
  refine ⟨C, fun p hp => ?_⟩
  rw [iteratedFDerivWithin_endRegion hp, he, iteratedFDerivWithin_comp_add_right n, vadd_strip,
    show p + ((0 : ℝ), -c) = (p.1, p.2 - c) by simp [sub_eq_add_neg, Prod.add_def],
    ← iteratedFDerivWithin_endRegion (h p hp)]
  exact hC _ (h p hp)

/-- Between frames with smooth limits the change of frame has bounded derivatives. -/
theorem hasBoundedDeriv_frameChange (hr : r.IsSmoothlyOver φ) (hr' : r'.IsSmoothlyOver φ)
    (hm : ∀ p ∈ HeegaardFloer.strip, r'.map p = r.map (p.1, p.2 - c)) :
    HasBoundedDeriv (frameChange r r' c) HeegaardFloer.strip := by
  have key : ∀ (z : X) (σ : ℤˣ), r.HasEnd z σ →
      (∃ l, ContDiffOn ℝ ∞ l (Icc 0 1) ∧ ConvergesAtEnd (r.frameInChart z) l σ) →
      r'.HasEnd z σ →
      (∃ l, ContDiffOn ℝ ∞ l (Icc 0 1) ∧ ConvergesAtEnd (r'.frameInChart z) l σ) →
      ∃ R, HasBoundedDeriv (frameChange r r' c) (endRegion σ R) := by
    intro z σ he hl he' hl'
    obtain ⟨R, -, hb, -⟩ := exists_hasBoundedDeriv_end hr.1 he hl
    obtain ⟨R', hsrc, hb', K, hK, hKu, hmaps⟩ := exists_hasBoundedDeriv_end hr'.1 he' hl'
    have hsub : endRegion σ (max (R + |c|) R') ⊆ endRegion σ R' := fun p hp =>
      ⟨hp.1, show R' < _ from (le_max_right _ _).trans_lt hp.2⟩
    refine ⟨max (R + |c|) R', ?_⟩
    have hshift : ∀ p ∈ endRegion σ (max (R + |c|) R'), (p.1, p.2 - c) ∈ endRegion σ R := by
      intro p hp
      refine ⟨shift_mem_strip hp.1 c, show R < ((σ : ℤ) : ℝ) * (p.2 - c) from ?_⟩
      have h1 : R + |c| < ((σ : ℤ) : ℝ) * p.2 := (le_max_left _ _).trans_lt hp.2
      rcases Int.units_eq_one_or σ with rfl | rfl <;>
        simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul, neg_mul]
          at h1 ⊢ <;> linarith [le_abs_self c, neg_abs_le c]
    have hb'' : HasBoundedDeriv (r'.frameInChart z) (endRegion σ (max (R + |c|) R')) := by
      refine ⟨hb'.1.mono hsub, fun n => ?_⟩
      obtain ⟨C, hC⟩ := hb'.2 n
      refine ⟨C, fun p hp => ?_⟩
      rw [iteratedFDerivWithin_endRegion hp, ← iteratedFDerivWithin_endRegion (hsub hp)]
      exact hC p (hsub hp)
    have hprod := (hb''.inverse (uniqueDiffOn_endRegion _ _) hK hKu (hmaps.mono_left hsub)).bilinear
      (ContinuousLinearMap.compL ℝ (Fin d → ℂ) (Fin d → ℂ) (Fin d → ℂ))
      (hasBoundedDeriv_shift_end hb hshift) (uniqueDiffOn_endRegion _ _)
    exact hprod.congr fun p hp =>
      frameChange_eq_chart hr'.1 hp.1 (hm p hp.1) (hsrc p (hsub hp))
  obtain ⟨R₁, h₁⟩ := key y 1 hr.1.2.2.2.2.2.2 (hr.2 _ _ hr.1.2.2.2.2.2.2)
    hr'.1.2.2.2.2.2.2 (hr'.2 _ _ hr'.1.2.2.2.2.2.2)
  obtain ⟨R₂, h₂⟩ := key x (-1) hr.1.2.2.2.2.2.1 (hr.2 _ _ hr.1.2.2.2.2.2.1)
    hr'.1.2.2.2.2.2.1 (hr'.2 _ _ hr'.1.2.2.2.2.2.1)
  exact hasBoundedDeriv_of_ends (contDiffOn_frameChange hr.1 hr'.1 hm) h₁ h₂

/-- Between frames with smooth limits the change of frame keeps decaying sections. -/
theorem reframe_mem_stripTargets (hr : r.IsSmoothlyOver φ) (hr' : r'.IsSmoothlyOver φ)
    (hm : ∀ p ∈ HeegaardFloer.strip, r'.map p = r.map (p.1, p.2 - c))
    {ξ : ℝ × ℝ → Fin d → ℂ} (hξ : ξ ∈ stripTargets d) : r.reframe r' c ξ ∈ stripTargets d :=
  clm_apply_mem_stripTargets (hasBoundedDeriv_frameChange hr hr' hm)
    (stripShift_mem_stripTargets c hξ)

/-- Between frames with smooth limits the change of frame keeps the sections real on the edges. -/
theorem reframe_mem_stripSections (hr : r.IsSmoothlyOver φ) (hr' : r'.IsSmoothlyOver φ)
    (hm : ∀ p ∈ HeegaardFloer.strip, r'.map p = r.map (p.1, p.2 - c))
    {ξ : ℝ × ℝ → Fin d → ℂ} (hξ : ξ ∈ stripSections d) : r.reframe r' c ξ ∈ stripSections d := by
  refine ⟨reframe_mem_stripTargets hr hr' hm hξ.1, fun t => ?_⟩
  have key : ∀ s ∈ Icc (0 : ℝ) 1, ∀ T : Set X,
      r.frame (s, t - c) '' realVectors d = tangentVectors T (r.map (s, t - c)) →
      r'.frame (s, t) '' realVectors d = tangentVectors T (r'.map (s, t)) →
      ξ (s, t - c) ∈ realVectors d → r.reframe r' c ξ (s, t) ∈ realVectors d := by
    intro s hs T h h' hξs
    have hmem : r.frame (s, t - c) (ξ (s, t - c)) ∈ r'.frame (s, t) '' realVectors d := by
      rw [h', hm (s, t) ⟨hs, mem_univ _⟩, ← h]
      exact mem_image_of_mem _ hξs
    obtain ⟨w, hw, hwe⟩ := hmem
    show r'.coframe (s, t) (r.frame (s, t - c) (ξ (s, t - c))) ∈ realVectors d
    rw [← hwe]
    have := DFunLike.congr_fun (hr'.1.2.1 (s, t) ⟨hs, mem_univ _⟩).2 w
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
    rwa [this]
  exact ⟨key 0 (left_mem_Icc.2 zero_le_one) Tβ (hr.1.2.2.2.2.1 (t - c)).2 (hr'.1.2.2.2.2.1 t).2
      (hξ.2 (t - c)).1,
    key 1 (right_mem_Icc.2 zero_le_one) Tα (hr.1.2.2.2.2.1 (t - c)).1 (hr'.1.2.2.2.2.1 t).1
      (hξ.2 (t - c)).2⟩

/-- The changes of frame in the two directions are inverse. -/
theorem reframe_reframe (hr : r.IsOver φ) (hr' : r'.IsOver φ)
    {ξ : ℝ × ℝ → Fin d → ℂ} (hξ : ∀ p ∉ HeegaardFloer.strip, ξ p = 0) :
    r'.reframe r (-c) (r.reframe r' c ξ) = ξ := by
  funext p
  by_cases hp : p ∈ HeegaardFloer.strip
  · show r.coframe p (r'.frame (p.1, p.2 - -c) (r'.coframe (p.1, p.2 - -c)
      (r.frame (p.1, p.2 - -c - c) (ξ (p.1, p.2 - -c - c))))) = ξ p
    have h1 := DFunLike.congr_fun (hr'.2.1 (p.1, p.2 - -c) (shift_mem_strip hp _)).1
      (r.frame (p.1, p.2 - -c - c) (ξ (p.1, p.2 - -c - c)))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
    rw [h1, show (p.1, p.2 - -c - c) = p from Prod.ext rfl (by ring)]
    exact DFunLike.congr_fun (hr.2.1 p hp).2 (ξ p)
  · have h0 : ξ (p.1, p.2 - -c - c) = 0 := hξ _ fun h => hp ⟨h.1, mem_univ _⟩
    show r.coframe p (r'.frame (p.1, p.2 - -c) (r'.coframe (p.1, p.2 - -c)
      (r.frame (p.1, p.2 - -c - c) (ξ (p.1, p.2 - -c - c))))) = ξ p
    rw [h0, hξ p hp]
    simp

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The change of frame as a linear map of sections. -/
theorem reframe_add_smul (ξ η : ℝ × ℝ → Fin d → ℂ) (a : ℝ) :
    r.reframe r' c (ξ + η) = r.reframe r' c ξ + r.reframe r' c η ∧
      r.reframe r' c (a • ξ) = a • r.reframe r' c ξ :=
  ⟨funext fun p => by simp [StripRep.reframe], funext fun p => by simp [StripRep.reframe]⟩

end FloerAnalysis.Orientation
