/-
The sign of a rigid disk does not depend on the disk of the orbit, the frame or the framing.
-/
import Canon.HeegaardFloer.Holomorphic.Orientation
import Canon.Lemmas.FloerAnalysis.Orientation.FrameChange
import Canon.Lemmas.FloerAnalysis.Orientation.OrbitShift
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# The sign of a rigid disk

Two linearisations along disks of one orbit differ by a change of frame moved in time, which
carries framings to framings and velocities to velocities; so they give one sign.

## Main results

* `FloerAnalysis.Orientation.hasDiskSign_unique`: a disk has at most one sign.
* `FloerAnalysis.Orientation.existsUnique_hasDiskSign`: a rigid disk has exactly one sign.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer SingularInstanton

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}

/-- The strip is in the closure of its interior part. -/
theorem strip_subset_closure_interior :
    HeegaardFloer.strip ⊆ closure (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := by
  rw [closure_prod_eq, closure_Ioo zero_ne_one, closure_univ]
  rfl

section

variable {x y : X} {φ : WhitneyClass Tα Tβ x y} {r r' : StripRep d X} {c : ℝ}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- Along a smooth representative and for a smooth path the operator of a section is continuous
up to the edges. -/
theorem continuousOn_operator (hr : r.IsOver φ) (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    {ξ : ℝ × ℝ → Fin d → ℂ} (hξ : ContDiffOn ℝ ∞ ξ HeegaardFloer.strip) :
    ContinuousOn (r.operator J ξ) HeegaardFloer.strip := by
  have hD := hξ.continuousOn_fderivWithin uniqueDiffOn_strip (by simp)
  refine ContinuousOn.congr (f := fun p => fderivWithin ℝ ξ HeegaardFloer.strip p (1, 0) +
    r.coframe p (J p.1 (r.map p)
      (r.frame p (fderivWithin ℝ ξ HeegaardFloer.strip p (0, 1)))) + r.potential p (ξ p))
    ?_ (fun p hp => by simp only [StripRep.operator, if_pos hp])
  refine ((hD.clm_apply continuousOn_const).add ?_).add
    (hr.2.2.2.1.continuousOn.clm_apply hξ.continuousOn)
  intro p hp
  set z := r.map p
  have hzs : r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source := mem_extChartAt_source z
  obtain ⟨hfic, hev⟩ := contDiffWithinAt_frameInChart hr hp hzs
  obtain ⟨u, hu⟩ := frameInChart_inverse (hr.2.1 p hp) hzs
  have hT : ContinuousOn (fun q => (⟨r.map q, J q.1 (r.map q)
      (r.frame q (fderivWithin ℝ ξ HeegaardFloer.strip q (0, 1)))⟩ :
        TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) HeegaardFloer.strip :=
    hJ.2.continuousOn.comp (continuousOn_fst.prodMk (hr.2.2.1.continuousOn.comp
      (continuousOn_id.prodMk (hD.clm_apply continuousOn_const)) fun q hq => ⟨hq, mem_univ _⟩))
      fun q hq => ⟨hq.1, mem_univ _⟩
  have hsrc : (⟨r.map p, J p.1 (r.map p)
      (r.frame p (fderivWithin ℝ ξ HeegaardFloer.strip p (0, 1)))⟩ :
        TangentBundle 𝓘(ℝ, Fin d → ℂ) X) ∈
      (trivializationAt (Fin d → ℂ) (TangentSpace 𝓘(ℝ, Fin d → ℂ)) z).source := by
    rw [Bundle.Trivialization.mem_source, TangentBundle.trivializationAt_baseSet]
    rwa [extChartAt_source] at hzs
  have he := (trivializationAt (Fin d → ℂ) (TangentSpace 𝓘(ℝ, Fin d → ℂ)) z).continuousAt hsrc
  have h1 := (continuous_snd.continuousAt.comp he).comp_continuousWithinAt
    (f := fun q => (⟨r.map q, J q.1 (r.map q)
      (r.frame q (fderivWithin ℝ ξ HeegaardFloer.strip q (0, 1)))⟩ :
        TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) (hT p hp)
  have hi : ContinuousWithinAt (fun q => Ring.inverse (r.frameInChart z q))
      HeegaardFloer.strip p :=
    ((hu ▸ (contDiffAt_ringInverse (n := ∞) ℝ u).continuousAt :
      ContinuousAt Ring.inverse (r.frameInChart z p)).comp_continuousWithinAt
        hfic.continuousWithinAt)
  have hval : ∀ q ∈ HeegaardFloer.strip, r.map q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source →
      ∀ w : Fin d → ℂ, r.coframe q w = Ring.inverse (r.frameInChart z q)
        ((trivializationAt (Fin d → ℂ) (TangentSpace 𝓘(ℝ, Fin d → ℂ)) z
          (⟨r.map q, w⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X)).2) := by
    intro q hq hqs w
    have hU := frameInChart_inverse (hr.2.1 q hq) hqs
    have h2 : r.frameInChart z q (r.coframe q w) =
        (trivializationAt (Fin d → ℂ) (TangentSpace 𝓘(ℝ, Fin d → ℂ)) z
          (⟨r.map q, w⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X)).2 := by
      rw [trivializationAt_snd_eq hqs]
      have := DFunLike.congr_fun (hr.2.1 q hq).1 w
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
      show (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) z) (r.map q) :
        (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (r.frame q (r.coframe q w)) = _
      rw [this]
    rw [← h2]
    exact (DFunLike.congr_fun (Ring.inverse_mul_cancel _ hU) (r.coframe q w)).symm
  refine (hi.clm_apply h1).congr_of_eventuallyEq ?_ (hval p hp hzs _)
  filter_upwards [hev, self_mem_nhdsWithin] with q hq hqs
  exact hval q hqs hq _

/-- A function of the strip moved in time has the moved derivative. -/
theorem fderiv_moved {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ × ℝ → F) (c : ℝ)
    (p : ℝ × ℝ) : fderiv ℝ (fun q : ℝ × ℝ => f (q.1, q.2 - c)) p =
      fderiv ℝ f (p.1, p.2 - c) := by
  have he : (fun q : ℝ × ℝ => f (q.1, q.2 - c)) = fun q => f (q + ((0 : ℝ), -c)) := by
    funext q
    simp [sub_eq_add_neg, Prod.add_def]
  rw [he, fderiv_comp_add_right]
  simp [sub_eq_add_neg, Prod.add_def]

/-- At a point where the two operators are linearised, the change of frame carries the one to the
other. -/
theorem operator_reframe_apply (hr : r.IsSmoothlyOver φ) (hr' : r'.IsSmoothlyOver φ)
    (hm : ∀ p ∈ HeegaardFloer.strip, r'.map p = r.map (p.1, p.2 - c)) {ξ : ℝ × ℝ → Fin d → ℂ}
    {p : ℝ × ℝ} (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (h : IsLinearizedAt r J ξ (p.1, p.2 - c)) (h' : IsLinearizedAt r' J (r.reframe r' c ξ) p) :
    r'.operator J (r.reframe r' c ξ) p = r.reframe r' c (r.operator J ξ) p := by
  have hps : p ∈ HeegaardFloer.strip := ⟨Ioo_subset_Icc_self hp.1, mem_univ _⟩
  have hη : (fun q => r'.frameInChart (r'.map p) q (r.reframe r' c ξ q)) =ᶠ[𝓝 p]
      fun q => (fun q₀ => r.frameInChart (r'.map p) q₀ (ξ q₀)) (q.1, q.2 - c) := by
    filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds hp] with q hq
    have hqs : q ∈ HeegaardFloer.strip := ⟨Ioo_subset_Icc_self hq.1, mem_univ _⟩
    show (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) (r'.map p))
        (r'.map q) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
        (r'.frame q (r'.coframe q (r.frame (q.1, q.2 - c) (ξ (q.1, q.2 - c))))) = _
    have := DFunLike.congr_fun (hr'.1.2.1 q hqs).1 (r.frame (q.1, q.2 - c) (ξ (q.1, q.2 - c)))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
    rw [this, hm q hqs]
    rfl
  have hu : (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) (r'.map p) (r'.map q)) =ᶠ[𝓝 p]
      fun q => (fun q₀ => extChartAt 𝓘(ℝ, Fin d → ℂ) (r'.map p) (r.map q₀)) (q.1, q.2 - c) := by
    filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds hp] with q hq
    show extChartAt 𝓘(ℝ, Fin d → ℂ) (r'.map p) (r'.map q) = _
    rw [hm q ⟨Ioo_subset_Icc_self hq.1, mem_univ _⟩]
  have hfr : r'.frame p (r.reframe r' c ξ p) = r.frame (p.1, p.2 - c) (ξ (p.1, p.2 - c)) :=
    DFunLike.congr_fun (hr'.1.2.1 p hps).1 _
  have key : r'.frame p (r'.operator J (r.reframe r' c ξ) p) =
      r.frame (p.1, p.2 - c) (r.operator J ξ (p.1, p.2 - c)) := by
    rw [show r'.frame p _ = _ from h', show r.frame _ _ = _ from h, hη.fderiv_eq, hu.fderiv_eq,
      fderiv_moved (fun q₀ => r.frameInChart (r'.map p) q₀ (ξ q₀)) c p,
      fderiv_moved (fun q₀ => extChartAt 𝓘(ℝ, Fin d → ℂ) (r'.map p) (r.map q₀)) c p, hfr,
      hm p hps]
  have h3 := DFunLike.congr_fun (hr'.1.2.1 p hps).2 (r'.operator J (r.reframe r' c ξ) p)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h3
  rw [← h3, key]
  rfl

/-- The change of frame carries the one linearised operator to the other. -/
theorem operator_reframe (hr : r.IsSmoothlyOver φ) (hr' : r'.IsSmoothlyOver φ)
    (hm : ∀ p ∈ HeegaardFloer.strip, r'.map p = r.map (p.1, p.2 - c))
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hl : r.IsLinearization J)
    (hl' : r'.IsLinearization J) {ξ : ℝ × ℝ → Fin d → ℂ} (hξ : ξ ∈ stripSections d) :
    ∀ p ∈ HeegaardFloer.strip,
      r'.operator J (r.reframe r' c ξ) p = r.reframe r' c (r.operator J ξ) p := by
  have hg := reframe_mem_stripSections hr hr' hm hξ
  have hcont : ContinuousOn (r.reframe r' c (r.operator J ξ)) HeegaardFloer.strip :=
    (contDiffOn_frameChange hr.1 hr'.1 hm).continuousOn.clm_apply
      ((continuousOn_operator hr.1 hJ hξ.1.2.1).comp
        (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousOn
        fun q hq => shift_mem_strip hq c)
  exact EqOn.of_subset_closure (s := Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (fun p hp => operator_reframe_apply hr hr' hm hp (hl ξ hξ _ ⟨hp.1, mem_univ _⟩)
      (hl' _ hg p hp))
    (continuousOn_operator hr'.1 hJ hg.1.2.1) hcont
    (prod_mono Ioo_subset_Icc_self Subset.rfl) strip_subset_closure_interior

/-- The change of frame carries a framing to a framing. -/
theorem isFraming_transport (hr : r.IsSmoothlyOver φ) (hr' : r'.IsSmoothlyOver φ)
    (hm : ∀ p ∈ HeegaardFloer.strip, r'.map p = r.map (p.1, p.2 - c))
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hl : r.IsLinearization J)
    (hl' : r'.IsLinearization J) {b : StripBorder d}
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d)) :
    (b.transport (r.reframe r' c) (r'.reframe r (-c))).IsFraming (r'.operator J)
      (stripSections d) (stripTargets d) (stripForms d) := by
  have hm' : ∀ p ∈ HeegaardFloer.strip, r.map p = r'.map (p.1, p.2 - -c) := fun p hp => by
    rw [hm _ (shift_mem_strip hp _)]
    congr 1
    exact Prod.ext rfl (by ring)
  have hlin : ∀ ξ η : ℝ × ℝ → Fin d → ℂ, r'.reframe r (-c) (ξ + η) =
      r'.reframe r (-c) ξ + r'.reframe r (-c) η := fun ξ η =>
    (reframe_add_smul (r := r') (r' := r) (c := -c) ξ η 0).1
  have hop : ∀ ξ ∈ stripSections d, r'.operator J (r.reframe r' c ξ) =
      r.reframe r' c (r.operator J ξ) := fun ξ hξ => funext fun p => by
    by_cases hp : p ∈ HeegaardFloer.strip
    · exact operator_reframe hr hr' hm hJ hl hl' hξ p hp
    · have hp' : (p.1, p.2 - c) ∉ HeegaardFloer.strip := fun h => hp ⟨h.1, mem_univ _⟩
      simp [StripRep.operator, StripRep.reframe, hp, hp']
  have hinv : ∀ ξ ∈ stripTargets d, r.reframe r' c (r'.reframe r (-c) ξ) = ξ := fun ξ hξ => by
    have := reframe_reframe (r := r') (r' := r) (c := -c) hr'.1 hr.1 hξ.1
    rwa [neg_neg] at this
  obtain ⟨m, n, ψ, Q, M⟩ := b
  obtain ⟨hψ, hQ, hadd, hsmul, hsol⟩ := hb
  refine ⟨fun j => reframe_mem_stripTargets hr hr' hm (hψ j), fun i => ?_,
    fun u hu v hv => ?_, fun a u hu => ?_, fun f hf w => ?_⟩
  · obtain ⟨p, ℓ, hp, hq⟩ := hQ i
    refine ⟨(p.1, p.2 - -c), ℓ.comp (frameChange r' r (-c) p), shift_mem_strip hp _, ?_⟩
    funext u
    exact congrFun hq (r'.reframe r (-c) u)
  · show Q (r'.reframe r (-c) (u + v)) = Q (r'.reframe r (-c) u) + Q (r'.reframe r (-c) v)
    rw [hlin]
    exact hadd _ (reframe_mem_stripSections hr' hr hm' hu) _
      (reframe_mem_stripSections hr' hr hm' hv)
  · show Q (r'.reframe r (-c) (a • u)) = a • Q (r'.reframe r (-c) u)
    rw [(reframe_add_smul (r := r') (r' := r) (c := -c) u u a).2]
    exact hsmul a _ (reframe_mem_stripSections hr' hr hm' hu)
  · have hf' := reframe_mem_stripTargets hr' hr hm' hf
    obtain ⟨⟨ξ, q⟩, ⟨hξ, hξe⟩, huniq⟩ := hsol (r'.reframe r (-c) f) hf' w
    have hsum : ∀ q' : Fin m → ℝ, r.reframe r' c (∑ j, q' j • ψ j) =
        ∑ j, q' j • r.reframe r' c (ψ j) := fun q' => by
      funext p
      simp [StripRep.reframe, Finset.sum_apply, map_sum, map_smul]
    refine ⟨(r.reframe r' c ξ, q), ⟨reframe_mem_stripSections hr hr' hm hξ, ?_⟩, ?_⟩
    · refine Prod.ext ?_ ?_
      · show r'.operator J (r.reframe r' c ξ) + ∑ j, q j • r.reframe r' c (ψ j) = f
        have h1 : r.operator J ξ + ∑ j, q j • ψ j = r'.reframe r (-c) f := congrArg Prod.fst hξe
        rw [hop ξ hξ, ← hsum, ← (reframe_add_smul (r := r) (r' := r') (c := c) _ _ 0).1, h1,
          hinv f hf]
      · show Q (r'.reframe r (-c) (r.reframe r' c ξ)) + M.mulVec q = w
        rw [reframe_reframe hr.1 hr'.1 hξ.1.1]
        exact congrArg Prod.snd hξe
    · rintro ⟨η, q'⟩ ⟨hη, hηe⟩
      have hη' := reframe_mem_stripSections hr' hr hm' hη
      have h := huniq (r'.reframe r (-c) η, q') ⟨hη', Prod.ext ?_ ?_⟩
      · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
        simp only at h1 h2
        rw [h2, ← h1, hinv η hη.1]
      · show r.operator J (r'.reframe r (-c) η) + ∑ j, q' j • ψ j = r'.reframe r (-c) f
        have h1 : r'.operator J η + ∑ j, q' j • r.reframe r' c (ψ j) = f :=
          congrArg Prod.fst hηe
        rw [← h1, hlin]
        congr 1
        · have hev := hop _ hη'
          rw [hinv η hη.1] at hev
          rw [hev, reframe_reframe hr.1 hr'.1 fun p hp => by simp [StripRep.operator, hp]]
        · refine ((congrArg (r'.reframe r (-c)) (hsum q')).symm.trans ?_).symm
          refine reframe_reframe hr.1 hr'.1 fun p hp => ?_
          simp only [Finset.sum_apply, Pi.smul_apply]
          exact Finset.sum_eq_zero fun j _ => by rw [show ψ j p = 0 from (hψ j).1 p hp, smul_zero]
      · show Q (r'.reframe r (-c) η) + M.mulVec q' = w
        exact congrArg Prod.snd hηe

/-- The change of frame carries the velocity to the velocity. -/
theorem reframe_velocity (hr : r.IsSmoothlyOver φ) (hr' : r'.IsSmoothlyOver φ)
    (hm : ∀ p ∈ HeegaardFloer.strip, r'.map p = r.map (p.1, p.2 - c))
    {v v' : ℝ × ℝ → Fin d → ℂ} (hv : v ∈ stripSections d) (hv' : v' ∈ stripSections d)
    (h : r.IsTranslationVelocity J v) (h' : r'.IsTranslationVelocity J v') :
    r.reframe r' c v = v' := by
  have hg := reframe_mem_stripSections hr hr' hm hv
  have he : EqOn (r.reframe r' c v) v' HeegaardFloer.strip := by
    refine EqOn.of_subset_closure (s := Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (fun p hp => ?_)
      hg.1.2.1.continuousOn hv'.1.2.1.continuousOn
      (prod_mono Ioo_subset_Icc_self Subset.rfl) strip_subset_closure_interior
    have hps : p ∈ HeegaardFloer.strip := ⟨Ioo_subset_Icc_self hp.1, mem_univ _⟩
    have hp₀ : (p.1, p.2 - c) ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨hp.1, mem_univ _⟩
    have hu : (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) (r'.map p) (r'.map q)) =ᶠ[𝓝 p]
        fun q => (fun q₀ => extChartAt 𝓘(ℝ, Fin d → ℂ) (r'.map p) (r.map q₀))
          (q.1, q.2 - c) := by
      filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds hp] with q hq
      show extChartAt 𝓘(ℝ, Fin d → ℂ) (r'.map p) (r'.map q) = _
      rw [hm q ⟨Ioo_subset_Icc_self hq.1, mem_univ _⟩]
    have e : r.frame (p.1, p.2 - c) (v (p.1, p.2 - c)) = r'.frame p (v' p) := by
      rw [h.1 _ hp₀, h'.1 p hp, hu.fderiv_eq,
        fderiv_moved (fun q₀ => extChartAt 𝓘(ℝ, Fin d → ℂ) (r'.map p) (r.map q₀)) c p,
        hm p hps]
    show r'.coframe p (r.frame (p.1, p.2 - c) (v (p.1, p.2 - c))) = v' p
    rw [e]
    exact DFunLike.congr_fun (hr'.1.2.1 p hps).2 (v' p)
  funext p
  by_cases hp : p ∈ HeegaardFloer.strip
  · exact he hp
  · rw [hg.1.1 p hp, hv'.1.1 p hp]

end

section

variable {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {x y : ↥(Tα ∩ Tβ)}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {φ : WhitneyClass Tα Tβ (x : X) y}

/-- A disk has at most one sign: none of the choices in its definition matters. -/
theorem hasDiskSign_unique (o : CoherentOrientation 𝒥 Tα Tβ)
    {O : Set C(Metric.closedBall (0 : ℂ) 1, X)} {ε ε' : ℤ} (h : o.HasDiskSign J φ O ε)
    (h' : o.HasDiskSign J φ O ε') : ε = ε' := by
  obtain ⟨hJ, hO, u, hu, r, b, hr, hmap, hlin, hm0, hn1, hb, ⟨v, hv, hvel, hpos⟩, rfl⟩ := h
  obtain ⟨-, -, u', hu', r', b', hr', hmap', hlin', hm0', hn1', hb', ⟨v', hv', hvel', hpos'⟩,
    rfl⟩ := h'
  obtain ⟨u₀, hu₀, rfl⟩ := hO
  have hJc := hu₀.1
  obtain ⟨c, hc⟩ := exists_time_of_isTranslate_pair hu hu'
  have hm : ∀ p ∈ HeegaardFloer.strip, r'.map p = r.map (p.1, p.2 - c) := fun p hp => by
    rw [hmap' p hp, hc p hp, hmap _ (shift_mem_strip hp c)]
  set b'' := b.transport (r.reframe r' c) (r'.reframe r (-c)) with hb''
  have hF := isFraming_transport hr hr' hm hJc hlin hlin' hb
  have hsign : o.sign φ J r' b'' = o.sign φ J r b :=
    o.sign_reframe φ J r (r', c) b hJ hr.1 hr'.1 hm
      (fun ξ hξ => operator_reframe hr hr' hm hJc hlin hlin' hξ) hb
  have hvv := reframe_velocity hr hr' hm hv hv' hvel hvel'
  have hpos'' : ∀ i, 0 < b''.Q v' i := by
    obtain ⟨m, n, ψ, Q, M⟩ := b
    intro i
    show 0 < Q (r'.reframe r (-c) v') i
    rw [← hvv, reframe_reframe hr.1 hr'.1 hv.1.1]
    exact hpos i
  have hcount : b''.m = 0 ∧ b''.n = 1 := by
    obtain ⟨m, n, ψ, Q, M⟩ := b
    exact ⟨hm0, hn1⟩
  have hrel : relSign (r'.operator J) (stripSections d) (stripTargets d) (stripForms d) b'' b' = 1 :=
    relSign_eq_one_of_pos (U0 := sectionSubmodule d) (T0 := targetSubmodule d)
      (isLinearMap_operator r' J) hF hb' hcount.1 hcount.2 hm0' hn1' hv' hvel'.2 hpos'' hpos'
  rw [← hsign, o.sign_mul_relSign φ J r' b'' b' hJ hr'.1 hF hb', hrel, mul_one]

/-- An orbit with the sign `ε` is counted as `ε`. -/
theorem diskSign_eq (o : CoherentOrientation 𝒥 Tα Tβ)
    {O : Set C(Metric.closedBall (0 : ℂ) 1, X)} {ε : ℤ} (h : o.HasDiskSign J φ O ε) :
    o.diskSign J φ O = ε := by
  obtain ⟨hJ, -, u, -, r, b, hr, -, -, -, -, hb, -, hε⟩ := id h
  rcases o.sign_eq_one_or φ J r b hJ hr.1 hb with e | e <;> rw [hε] at e <;> subst e
  · simp [CoherentOrientation.diskSign, h]
  · have h1 : ¬ o.HasDiskSign J φ O 1 := fun h' => by
      have := hasDiskSign_unique o h h'
      norm_num at this
    simp [CoherentOrientation.diskSign, h, h1]

/-- In every system a rigid disk, one whose linearised operator is onto with the velocity
spanning the kernel, has exactly one sign. -/
theorem existsUnique_hasDiskSign (o : CoherentOrientation 𝒥 Tα Tβ) (hJ : J ∈ 𝒥)
    {u : C(Metric.closedBall (0 : ℂ) 1, X)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ) (r : StripRep d X)
    (hr : r.IsSmoothlyOver φ)
    (hmap : ∀ p ∈ HeegaardFloer.strip, r.map p = diskExtension u (stripPoint p))
    (hlin : r.IsLinearization J) {v : ℝ × ℝ → Fin d → ℂ} (hv : v ∈ stripSections d)
    (hvel : r.IsTranslationVelocity J v) (hv0 : v ≠ 0)
    (honto : SurjOn (r.operator J) (stripSections d) (stripTargets d))
    (hker : ∀ ξ ∈ stripSections d, r.operator J ξ = 0 → ∃ a : ℝ, ξ = a • v) :
    ∃! ε : ℤ, o.HasDiskSign J φ {w | IsTranslate u w} ε := by
  obtain ⟨p₀, hp₀⟩ := Function.ne_iff.1 hv0
  have hp₀s : p₀ ∈ HeegaardFloer.strip := by
    by_contra h
    exact hp₀ (hv.1.1 p₀ h)
  obtain ⟨ℓ₀, -, hℓ₀⟩ := exists_dual_vector ℝ (v p₀) (norm_ne_zero_iff.2 hp₀)
  have hℓ : 0 < ℓ₀ (v p₀) := by
    rw [hℓ₀]
    simpa using norm_pos_iff.2 hp₀
  let b : StripBorder d := ⟨0, 1, Fin.elim0, fun ξ _ => ℓ₀ (ξ p₀), 0⟩
  have hadd : ∀ ξ ∈ stripSections d, ∀ η ∈ stripSections d,
      r.operator J (ξ + η) = r.operator J ξ + r.operator J η := fun ξ hξ η hη =>
    (isLinearMap_operator r J).map_add ⟨ξ, hξ⟩ ⟨η, hη⟩
  have hsmul : ∀ (a : ℝ), ∀ ξ ∈ stripSections d, r.operator J (a • ξ) = a • r.operator J ξ :=
    fun a ξ hξ => (isLinearMap_operator r J).map_smul a ⟨ξ, hξ⟩
  have hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) := by
    refine ⟨fun j => j.elim0, fun _ => ⟨p₀, ℓ₀, hp₀s, rfl⟩, fun ξ _ η _ => funext fun _ => ?_,
      fun a ξ _ => funext fun _ => ?_, fun f hf w => ?_⟩
    · show ℓ₀ ((ξ + η) p₀) = ℓ₀ (ξ p₀) + ℓ₀ (η p₀)
      simp
    · show ℓ₀ ((a • ξ) p₀) = a * ℓ₀ (ξ p₀)
      simp
    · obtain ⟨ξ₁, hξ₁, hf₁⟩ := honto hf
      set a := (w 0 - ℓ₀ (ξ₁ p₀)) / ℓ₀ (v p₀) with ha
      have hmem : ξ₁ + a • v ∈ stripSections d :=
        (sectionSubmodule d).add_mem hξ₁ ((sectionSubmodule d).smul_mem a hv)
      have hav : a • v ∈ stripSections d := (sectionSubmodule d).smul_mem a hv
      refine ⟨(ξ₁ + a • v, Fin.elim0), ⟨hmem, Prod.ext ?_ ?_⟩, ?_⟩
      · show r.operator J (ξ₁ + a • v) + _ = f
        rw [hadd _ hξ₁ _ hav, hsmul a v hv, hvel.2, hf₁]
        simp [b]
      · funext i
        obtain rfl : i = 0 := Subsingleton.elim i 0
        show ℓ₀ ((ξ₁ + a • v) p₀) + _ = w 0
        simp [b, Border.M, ha, div_mul_cancel₀ _ hℓ.ne']
      · rintro ⟨η, q⟩ ⟨hη, hηe⟩
        have h1 : r.operator J η = f := by
          simpa [Border.extend, b] using congrArg Prod.fst hηe
        have h2 : ℓ₀ (η p₀) = w 0 := by
          simpa [Border.extend, b, Border.Q, Border.M] using congrFun (congrArg Prod.snd hηe) 0
        have hneg : -ξ₁ ∈ stripSections d := (sectionSubmodule d).neg_mem hξ₁
        obtain ⟨e, he⟩ := hker (η + -ξ₁) ((sectionSubmodule d).add_mem hη hneg) (by
          rw [hadd _ hη _ hneg, h1, ← neg_one_smul ℝ ξ₁, hsmul (-1) ξ₁ hξ₁, hf₁]
          simp)
        have hη' : η = ξ₁ + e • v := by
          rw [← he]
          abel
        have hea : e = a := by
          rw [ha, eq_div_iff hℓ.ne', ← h2, hη']
          simp
        refine Prod.ext ?_ (funext fun i => i.elim0)
        rw [hη', hea]
  have key : o.HasDiskSign J φ {w | IsTranslate u w} (o.sign φ J r b) := by
    refine ⟨hJ, ⟨u, hu, rfl⟩, u, ⟨0, by simp, fun z z' h => ?_⟩, r, b, hr, hmap, hlin, rfl, rfl,
      hb, ⟨v, hv, hvel, fun _ => hℓ⟩, rfl⟩
    have : z' = z := Subtype.ext (by simpa using h)
    rw [this]
  exact ⟨_, key, fun ε hε => hasDiskSign_unique o hε key⟩

end

end FloerAnalysis.Orientation
