/-
The orientation of an invertible operator in one dimension that commutes with translations.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.StripLogarithm
import Canon.Lemmas.FloerApplications.Signs.StillRep
import Canon.Lemmas.FloerAnalysis.Naturality.TransverseCrossing
import Canon.Lemmas.FloerAnalysis.Orientation.Coherent
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Insertion.Intertwining
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.StaticRep
import Canon.Lemmas.FloerApplications.ContactIndependence.TimeFreeSign.Basic

/-!
# Operators that commute with translations

Let a representative over the class of a constant disc in dimension one have, for the complex
structure, an operator that commutes with translations in the time and is invertible.  Its
coefficients then do not depend on the time, and its frame is the limit frame times a function
without zeros that is real on the edges and has positive limits.  A logarithm of this function
deforms the frame into one that does not depend on the time, with the operator unchanged.  So
every coherent system orients the empty framing positively.

## Main results

* `FarFloer.ContactIndependence.coefficients_eq_of_shift`: the coefficients are constant in time.
* `FarFloer.ContactIndependence.sign_noBorder_of_shift`: the sign is one.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open Bundle (TotalSpace)

noncomputable section

namespace FarFloer.ContactIndependence

section Coefficients

variable {d : ℕ}

/-- An operator that commutes with translations has coefficients that do not depend on the
time. -/
theorem coefficients_eq_of_shift {A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hA : ContinuousOn A strip) (hB : ContinuousOn B strip)
    (h : ∀ ξ ∈ stripSections d, ∀ c : ℝ,
      fieldOperator A B (stripShift c ξ) = stripShift c (fieldOperator A B ξ))
    {p : ℝ × ℝ} (hp : p ∈ strip) (c : ℝ) :
    A p = A (p.1, p.2 - c) ∧ B p = B (p.1, p.2 - c) := by
  have hmove : MapsTo (fun q : ℝ × ℝ => (q.1, q.2 - c)) strip strip := fun q hq =>
    ⟨hq.1, mem_univ _⟩
  have hm : ContinuousOn (fun q : ℝ × ℝ => (q.1, q.2 - c)) strip := by fun_prop
  suffices key : ∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      A q = A (q.1, q.2 - c) ∧ B q = B (q.1, q.2 - c) by
    have hcl : strip ⊆ closure (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := by
      rw [closure_prod_eq, closure_Ioo zero_ne_one, closure_univ]
      rfl
    have hsub : Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ⊆ strip := fun q hq =>
      ⟨Ioo_subset_Icc_self hq.1, hq.2⟩
    exact ⟨Set.EqOn.of_subset_closure (fun q hq => (key q hq).1) hA (hA.comp hm hmove) hsub hcl hp,
      Set.EqOn.of_subset_closure (fun q hq => (key q hq).2) hB (hB.comp hm hmove) hsub hcl hp⟩
  intro q hq
  have hqs : q ∈ strip := ⟨Ioo_subset_Icc_self hq.1, hq.2⟩
  set q' : ℝ × ℝ := (q.1, q.2 - c)
  have hq' : q' ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨hq.1, mem_univ _⟩
  have hq's : q' ∈ strip := ⟨Ioo_subset_Icc_self hq.1, mem_univ _⟩
  -- the two operators at a function near the two points
  have hval : ∀ g : ℝ × ℝ → Fin d → ℂ, ContDiff ℝ ∞ g →
      fderiv ℝ g q' (1, 0) + A q (fderiv ℝ g q' (0, 1)) + B q (g q') =
        fderiv ℝ g q' (1, 0) + A q' (fderiv ℝ g q' (0, 1)) + B q' (g q') := fun g hg => by
    obtain ⟨ξ, hξ, hev⟩ := exists_section_eventuallyEq hq' hg
    have hs : Tendsto (fun x : ℝ × ℝ => (x.1, x.2 - c)) (𝓝 q) (𝓝 q') :=
      (by fun_prop : Continuous fun x : ℝ × ℝ => (x.1, x.2 - c)).tendsto q
    have hev' : stripShift c ξ =ᶠ[𝓝 q] fun x => g (x.1, x.2 - c) := hs.eventually hev
    have hd : HasFDerivAt (fun x : ℝ × ℝ => g (x.1, x.2 - c)) (fderiv ℝ g q') q := by
      have h1 : HasFDerivAt (fun x : ℝ × ℝ => (x.1, x.2 - c))
          (ContinuousLinearMap.id ℝ (ℝ × ℝ)) q := by
        simpa using ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := q)).prodMk
          (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := q)).sub_const c)
      exact ((hg.differentiable (by simp) q').hasFDerivAt.comp q h1).congr_fderiv (by simp)
    have e := congrFun (h ξ hξ c) q
    rw [fieldOperator_apply _ _ _ hqs, show stripShift c (fieldOperator A B ξ) q =
      fieldOperator A B ξ q' from rfl, fieldOperator_apply _ _ _ hq's,
      (hev'.filter_mono nhdsWithin_le_nhds).fderivWithin_eq hev'.self_of_nhds,
      (hev.filter_mono nhdsWithin_le_nhds).fderivWithin_eq hev.self_of_nhds,
      hd.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_strip q hqs),
      fderivWithin_eq_fderiv (uniqueDiffOn_strip q' hq's) (hg.differentiable (by simp) q'),
      hev'.self_of_nhds, hev.self_of_nhds] at e
    exact e
  constructor
  · refine ContinuousLinearMap.ext fun v => ?_
    have hg : ContDiff ℝ ∞ fun x : ℝ × ℝ => (x.2 - q'.2) • v :=
      (contDiff_snd.sub contDiff_const).smul contDiff_const
    have hd : HasFDerivAt (fun x : ℝ × ℝ => (x.2 - q'.2) • v)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v) q' :=
      ((hasFDerivAt_snd.sub_const q'.2).smul_const v)
    simpa [hd.fderiv] using hval _ hg
  · exact ContinuousLinearMap.ext fun v => by simpa using hval _ (contDiff_const (c := v))

end Coefficients

section Dimension

/-- The vector of `ℂ¹` with the entry one. -/
abbrev unitVector : Fin 1 → ℂ := fun _ => 1

/-- A complex linear map of `ℂ¹` multiplies by the value at one. -/
theorem eq_smul_of_commute {V : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)} (hV : Commute V (Gauge.mulI 1))
    (v : Fin 1 → ℂ) : V v = V unitVector 0 • v := by
  have e : v = (v 0).re • unitVector + (v 0).im • (Complex.I • unitVector) := funext fun k => by
    rw [Subsingleton.elim k 0]
    simp [Complex.re_add_im]
  have hI := commute_mulI_iff.1 hV unitVector
  conv_lhs => rw [e]
  simp only [map_add, map_smul, hI]
  funext k
  rw [Subsingleton.elim k 0]
  simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  linear_combination V unitVector 0 * Complex.re_add_im (v 0)

/-- A nonzero multiple of an invertible map is invertible. -/
theorem isUnit_smul_clm {d : ℕ} {l : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hl : IsUnit l) {c : ℂ}
    (hc : c ≠ 0) : IsUnit (c • l) := by
  obtain ⟨hi, hs⟩ := ContinuousLinearMap.isUnit_iff_bijective.1 hl
  refine ContinuousLinearMap.isUnit_iff_bijective.2
    ⟨fun u v huv => hi (smul_right_injective _ hc huv), fun v => ?_⟩
  obtain ⟨u, hu⟩ := hs (c⁻¹ • v)
  exact ⟨u, (congrArg (c • ·) hu).trans (smul_inv_smul₀ hc v)⟩

/-- Two maps that are complex multiples of one map differ by a complex linear one. -/
theorem commute_mul_inverse {M L : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)} (hL : IsUnit L)
    (h : Ring.inverse M * Gauge.mulI 1 * M = Ring.inverse L * Gauge.mulI 1 * L) (hM : IsUnit M) :
    Commute (M * Ring.inverse L) (Gauge.mulI 1) := by
  show _ * _ = _ * _
  calc M * Ring.inverse L * Gauge.mulI 1
      = M * (Ring.inverse L * Gauge.mulI 1 * L) * Ring.inverse L := by
        simp only [mul_assoc, Ring.mul_inverse_cancel _ hL, mul_one]
    _ = M * (Ring.inverse M * Gauge.mulI 1 * M) * Ring.inverse L := by rw [h]
    _ = Gauge.mulI 1 * (M * Ring.inverse L) := by
        simp only [← mul_assoc, Ring.mul_inverse_cancel _ hM, one_mul]

end Dimension

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin 1 → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin 1 → ℂ) ∞ X] {Tα Tβ : Set X} {x : X}

/-- Over a constant map the frame read in the chart at its value is the frame. -/
theorem frameInChart_of_eq (r : StripRep 1 X) {p : ℝ × ℝ} (hp : r.map p = x) :
    r.frameInChart x p = r.frame p := by
  rw [frameInChart_eq, hp]
  show (mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) (extChartAt 𝓘(ℝ, Fin 1 → ℂ) x) x :
    (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)).comp (r.frame p) = _
  rw [TorusCrossing.mfderiv_extChartAt_self]
  exact ContinuousLinearMap.id_comp _

/-- The representative with its frame multiplied by `exp (-τ w)`. -/
def twistRep (r : StripRep 1 X) (w : ℝ × ℝ → ℂ) (τ : ℝ) : StripRep 1 X :=
  (r.map, fun p => Complex.exp (-(τ : ℂ) * w p) • r.frame p,
    fun p => (r.coframe p).comp
      (Complex.exp ((τ : ℂ) * w p) • ContinuousLinearMap.id ℝ (Fin 1 → ℂ)),
    r.potential)

/-- The inverse of a multiple cancels. -/
theorem inverse_mul_smul {d : ℕ} {l l' : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hl : IsUnit l) {c : ℂ}
    (hc : c ≠ 0) : Ring.inverse (c • l) * (c • l') = Ring.inverse l * l' := by
  have e : c • l' = (c • l) * (Ring.inverse l * l') := by
    refine ContinuousLinearMap.ext fun v => ?_
    show c • l' v = c • l (Ring.inverse l (l' v))
    rw [show l (Ring.inverse l (l' v)) = l' v from
      DFunLike.congr_fun (Ring.mul_inverse_cancel l hl) (l' v)]
  rw [e, Ring.inverse_mul_cancel_left _ _ (isUnit_smul_clm hl hc)]

/-- The twisted representative has the limit multiplied by the exponential as its end. -/
theorem hasEnd_twistRep {r : StripRep 1 X} {φ : WhitneyClass Tα Tβ x x} (hr : r.IsOver φ)
    (hmap : ∀ p ∈ strip, r.map p = x) {σ : ℤˣ} (he : r.HasEnd x σ) {w : ℝ × ℝ → ℂ} {c : ℂ}
    (hw : EndLimit w (fun _ => c) σ) (τ : ℝ) : (twistRep r w τ).HasEnd x σ := by
  obtain ⟨R, l, hR, hl, hm, hf, hpot⟩ := exists_rep_end hr he
  set e : ℂ := Complex.exp (-(τ : ℂ) * c)
  have hf' : EndLimit ((twistRep r w τ).frameInChart x) (fun s => e • l s) σ :=
    ((hw.prodMk hf).comp_contDiff
      (Φ := fun a : ℂ × ((Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) => Complex.exp (-(τ : ℂ) * a.1) • a.2)
      ((Complex.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).smul contDiff_snd)).congr
      (T₀ := 0) fun p hp _ => by
        rw [frameInChart_of_eq _ (show (twistRep r w τ).map p = x from hmap p hp),
          frameInChart_of_eq r (hmap p hp)]
        rfl
  refine hasEnd_of_endLimits hR (fun s hs => isUnit_smul_clm (hl s hs) (Complex.exp_ne_zero _)) hm
    hf' (hpot.congr_limit fun s hs => ?_)
  have hd := ((hf.contDiffOn_limit.differentiableOn (by simp)) s hs).hasDerivWithinAt
  show _ * derivWithin (fun u => e • l u) (Icc 0 1) s = _
  rw [(hd.fun_const_smul e).derivWithin (uniqueDiffOn_Icc zero_lt_one s hs),
    inverse_mul_smul (hl s hs) (Complex.exp_ne_zero _)]

/-- The twisted representative lies over the class of the first. -/
theorem isOver_twistRep {r : StripRep 1 X} {φ : WhitneyClass Tα Tβ x x} (hr : r.IsOver φ)
    (hmap : ∀ p ∈ strip, r.map p = x) {w : ℝ × ℝ → ℂ} (hw : ContDiffOn ℝ ∞ w strip)
    (hwe : ∀ t, (w (0, t)).im = 0 ∧ (w (1, t)).im = 0) {c c' : ℂ}
    (hc : EndLimit w (fun _ => c) 1) (hc' : EndLimit w (fun _ => c') (-1)) (τ : ℝ) :
    (twistRep r w τ).IsOver φ := by
  have hfr : ContDiffOn ℝ ∞ r.frame strip := fun p hp =>
    (contDiffWithinAt_frameInChart hr hp (by rw [hmap p hp]; exact mem_extChartAt_source x)).1
      |>.congr (fun q hq => (frameInChart_of_eq r (hmap q hq)).symm)
        (frameInChart_of_eq r (hmap p hp)).symm
  have himage : ∀ p, (w p).im = 0 → (Complex.exp (-(τ : ℂ) * w p) • r.frame p) '' realVectors 1 =
      r.frame p '' realVectors 1 := by
    intro p hp
    have e : Complex.exp (-(τ : ℂ) * w p) = ((Real.exp (-τ * (w p).re) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]
      congr 1
      exact Complex.ext (by simp) (by simp [hp])
    have happ : ∀ v, (Complex.exp (-(τ : ℂ) * w p) • r.frame p) v =
        r.frame p (Real.exp (-τ * (w p).re) • v) := fun v => by
      rw [map_smul, e, smul_apply, Complex.coe_smul]
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨_, fun k => by
        rw [Pi.smul_apply, Complex.smul_im, hv k, smul_zero], (happ v).symm⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨(Real.exp (-τ * (w p).re))⁻¹ • v, fun k => by
        rw [Pi.smul_apply, Complex.smul_im, hv k, smul_zero],
        (happ _).trans (by rw [smul_inv_smul₀ (Real.exp_pos _).ne'])⟩
  refine ⟨hr.1, fun p hp => ⟨ContinuousLinearMap.ext fun v => ?_,
    ContinuousLinearMap.ext fun v => ?_⟩,
    contMDiffOn_tangent_of_chart (contMDiffOn_const.congr hmap) fun p hp z _ => ?_,
    hr.2.2.2.1, fun t => ⟨(himage (1, t) (hwe t).2).trans (hr.2.2.2.2.1 t).1,
      (himage (0, t) (hwe t).1).trans (hr.2.2.2.2.1 t).2⟩,
    hasEnd_twistRep hr hmap hr.2.2.2.2.2.1 hc' τ, hasEnd_twistRep hr hmap hr.2.2.2.2.2.2 hc τ⟩
  · show Complex.exp (-(τ : ℂ) * w p) •
      r.frame p (r.coframe p (Complex.exp ((τ : ℂ) * w p) • v)) = v
    rw [show r.frame p (r.coframe p (Complex.exp ((τ : ℂ) * w p) • v)) =
      Complex.exp ((τ : ℂ) * w p) • v from DFunLike.congr_fun (hr.2.1 p hp).1 _, smul_smul,
      ← Complex.exp_add]
    simp
  · show r.coframe p (Complex.exp ((τ : ℂ) * w p) • Complex.exp (-(τ : ℂ) * w p) • r.frame p v) = v
    rw [smul_smul, ← Complex.exp_add]
    simpa using DFunLike.congr_fun (hr.2.1 p hp).2 v
  · refine ((contDiffWithinAt_const (c := chartDeriv (d := 1) z x)).clm_comp
      ((((contDiffWithinAt_const (c := -(τ : ℂ))).mul (hw p hp)).cexp).smul (hfr p hp))).congr
        (fun q hq => ?_) ?_
    · show chartDeriv z (r.map q) * _ = _
      rw [hmap q hq]
      rfl
    · show chartDeriv z (r.map p) * _ = _
      rw [hmap p hp]
      rfl

omit [IsManifold 𝓘(ℝ, Fin 1 → ℂ) ∞ X] in
/-- For the complex structure the twist keeps the operator. -/
theorem operator_twistRep {J : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) X}
    (hI : ∀ (s : ℝ) (y : X) (v : Fin 1 → ℂ), (show Fin 1 → ℂ from J s y v) = Complex.I • v)
    (r : StripRep 1 X) (w : ℝ × ℝ → ℂ) (τ : ℝ) :
    (twistRep r w τ).operator J = r.operator J := by
  funext ξ p
  by_cases hp : p ∈ strip
  case neg => simp only [StripRep.operator, if_neg hp]
  simp only [StripRep.operator, if_pos hp]
  refine congrArg (fun u => _ + u + _) ?_
  show r.coframe p (Complex.exp ((τ : ℂ) * w p) • (show Fin 1 → ℂ from J p.1 (r.map p)
      (Complex.exp (-(τ : ℂ) * w p) • r.frame p _))) =
    r.coframe p (show Fin 1 → ℂ from J p.1 (r.map p) (r.frame p _))
  erw [hI, hI]
  rw [smul_smul, smul_smul, mul_comm (Complex.exp _) Complex.I, mul_assoc, ← Complex.exp_add]
  simp

/-- The twists vary continuously, uniformly up to the ends. -/
theorem isContinuousFamily_twistRep {r : StripRep 1 X} {φ : WhitneyClass Tα Tβ x x}
    (hr : r.IsOver φ) (hmap : ∀ p ∈ strip, r.map p = x) {w : ℝ × ℝ → ℂ}
    (hw : ContDiffOn ℝ ∞ w strip) {c c' : ℂ} (hc : EndLimit w (fun _ => c) 1)
    (hc' : EndLimit w (fun _ => c') (-1)) :
    StripRep.IsContinuousFamily (twistRep r w) x x := by
  have hfr : ContinuousOn r.frame strip := fun p hp =>
    ((contDiffWithinAt_frameInChart hr hp
      (by rw [hmap p hp]; exact mem_extChartAt_source x)).1.continuousWithinAt).congr
        (fun q hq => (frameInChart_of_eq r (hmap q hq)).symm)
        (frameInChart_of_eq r (hmap p hp)).symm
  suffices hu : ∀ (σ : ℤˣ) (c₀ : ℂ), r.HasEnd x σ → EndLimit w (fun _ => c₀) σ →
      StripRep.HasUniformEnd (twistRep r w) x σ by
    refine ⟨?_, hr.2.2.2.1.continuousOn.comp continuous_snd.continuousOn fun _ ha => ha.2,
      hu (-1) c' hr.2.2.2.2.2.1 hc', hu 1 c hr.2.2.2.2.2.2 hc⟩
    have hv : ContinuousOn (fun a : ℝ × (ℝ × ℝ) × (Fin 1 → ℂ) =>
        Complex.exp (-(a.1 : ℂ) * w a.2.1) • r.frame a.2.1 a.2.2)
        (Icc 0 1 ×ˢ (strip ×ˢ univ)) :=
      ((Complex.continuous_ofReal.comp continuous_fst).neg.continuousOn.mul
        (hw.continuousOn.comp (continuous_fst.comp continuous_snd).continuousOn
          fun a ha => ha.2.1)).cexp.smul
        ((hfr.comp (continuous_fst.comp continuous_snd).continuousOn fun a ha => ha.2.1).clm_apply
          (continuous_snd.comp continuous_snd).continuousOn)
    refine (((FiberBundle.totalSpaceMk_isInducing (Fin 1 → ℂ)
      (TangentSpace 𝓘(ℝ, Fin 1 → ℂ) : X → Type _) x).continuous.comp_continuousOn hv)).congr
        fun a ha => ?_
    show (⟨r.map a.2.1, _⟩ : TangentBundle 𝓘(ℝ, Fin 1 → ℂ) X) = _
    rw [hmap a.2.1 ha.2.1]
    rfl
  intro σ c₀ he hw₀ ε hε
  obtain ⟨R, l, -, -, -, hf, hp⟩ := exists_rep_end hr he
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ ({c₀} : Set ℂ) ×ˢ (l '' Icc 0 1)) :=
    isCompact_Icc.prod (isCompact_singleton.prod
      (isCompact_Icc.image_of_continuousOn hf.contDiffOn_limit.continuousOn))
  let Φ : ℝ × ℂ × ((Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) :=
    fun a => Complex.exp (-(a.1 : ℂ) * a.2.1) • a.2.2
  have hΦ : Continuous Φ := by fun_prop
  obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_uniformity_dist.1
    (hK.uniformContinuousAt_of_continuousAt Φ (fun a _ => hΦ.continuousAt)
      (Metric.dist_mem_uniformity (show (0 : ℝ) < ε / 2 by positivity)))
  obtain ⟨T₁, hT₁⟩ := hw₀.exists_norm_sub_le (half_pos hδ)
  obtain ⟨T₂, hT₂⟩ := hf.exists_norm_sub_le (half_pos hδ)
  obtain ⟨T₃, hT₃⟩ := hp.exists_norm_sub_le (show (0 : ℝ) < ε / 4 by positivity)
  refine ⟨max T₁ (max T₂ T₃), fun τ hτ s hs t t' ht ht' => ?_⟩
  simp only [max_le_iff] at ht ht'
  have hm : ∀ u : ℝ, (twistRep r w τ).map (s, u) = x := fun u => hmap (s, u) ⟨hs, mem_univ _⟩
  have hnear : ∀ u : ℝ, ‖w (s, u) - c₀‖ ≤ δ / 2 →
      ‖r.frameInChart x (s, u) - l s‖ ≤ δ / 2 →
      dist (Φ (τ, c₀, l s)) ((twistRep r w τ).frameInChart x (s, u)) < ε / 2 := fun u h₁ h₂ => by
    rw [frameInChart_of_eq _ (hm u)]
    refine hδ' (a := (τ, c₀, l s)) (b := (τ, w (s, u), r.frame (s, u))) ?_
      ⟨hτ, rfl, mem_image_of_mem l hs⟩
    rw [frameInChart_of_eq r (hmap (s, u) ⟨hs, mem_univ _⟩)] at h₂
    rw [Prod.dist_eq, Prod.dist_eq]
    simp only [dist_self]
    rw [dist_eq_norm, dist_eq_norm]
    rw [norm_sub_rev c₀, norm_sub_rev (l s)]
    refine max_lt hδ (max_lt ?_ ?_) <;> linarith
  have hps : ∀ u : ℝ, (s, u) ∈ strip := fun u => ⟨hs, mem_univ _⟩
  refine ⟨by rw [hm]; exact mem_extChartAt_source x, by rw [hm, hm]; simpa using hε, ?_, ?_⟩
  · rw [← dist_eq_norm]
    refine lt_of_le_of_lt (dist_triangle_left _ _ (Φ (τ, c₀, l s))) ?_
    linarith [hnear t (hT₁ _ (hps t) ht.1) (hT₂ _ (hps t) ht.2.1),
      hnear t' (hT₁ _ (hps t') ht'.1) (hT₂ _ (hps t') ht'.2.1)]
  · refine lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _
      (Ring.inverse (l s) * derivWithin l (Icc 0 1) s) _) ?_
    rw [norm_sub_rev (Ring.inverse (l s) * derivWithin l (Icc 0 1) s)]
    show ‖r.potential (s, t) - _‖ + ‖r.potential (s, t') - _‖ < ε
    linarith [hT₃ _ (hps t) ht.2.2, hT₃ _ (hps t') ht'.2.2]

/-- Along the constant path of one operator a framing is transported to itself with the sign
one. -/
theorem transportSign_const_one {d : ℕ}
    {D : (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ}
    (hlin : IsLinearMap ℝ fun v : sectionSubmodule d => D v) {b : StripBorder d}
    (hb : b.IsFraming D (stripSections d) (stripTargets d) (stripForms d)) :
    TransportSign (fun _ : ℝ => D) (stripSections d) (stripTargets d) (stripForms d) b b 1 := by
  refine ⟨fun _ _ => IsLinearOn.of_isLinearMap (T0 := targetSubmodule d) hlin, 0, ![0, 1],
    fun _ => b, rfl, rfl, Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; simp,
    fun _ _ _ => hb, fun _ _ _ _ => ⟨continuousOn_const, fun q _ => continuousOn_const⟩, ?_⟩
  have h1 : relSign D (stripSections d) (stripTargets d) (stripForms d) b b = 1 :=
    relSign_self hb (sectionSubmodule d).zero_mem (targetSubmodule d).zero_mem hlin.map_zero
  show _ * _ * _ = (1 : ℤ)
  erw [h1]
  simp

/-- The frame along a constant map of a representative whose operator for the complex structure
commutes with translations is the limit frame times a function without zeros that is real on the
edges and has nonzero constant limits. -/
theorem exists_frameFactor {J : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) X}
    (hI : ∀ (s : ℝ) (y : X) (v : Fin 1 → ℂ), (show Fin 1 → ℂ from J s y v) = Complex.I • v)
    {r : StripRep 1 X} {φ : WhitneyClass Tα Tβ x x} (hr : r.IsOver φ)
    (hmap : ∀ p ∈ strip, r.map p = x)
    (hA : ∀ p ∈ strip, ∀ c : ℝ, lead r J p = lead r J (p.1, p.2 - c))
    (hB : ∀ p ∈ strip, ∀ c : ℝ, r.potential p = r.potential (p.1, p.2 - c)) :
    ∃ (l : ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) (ψ : ℝ × ℝ → ℂ) (C : ℂ),
      ContDiffOn ℝ ∞ ψ strip ∧ (∀ p ∈ strip, ψ p ≠ 0) ∧
      (∀ t, (ψ (0, t)).im = 0 ∧ (ψ (1, t)).im = 0) ∧
      EndLimit ψ (fun _ => 1) 1 ∧ EndLimit ψ (fun _ => C) (-1) ∧ C ≠ 0 ∧
      ∀ p ∈ strip, r.frame p = ψ p • l p.1 := by
  obtain ⟨-, lp, -, hlp, -, hfp, hpp⟩ := exists_rep_end hr hr.2.2.2.2.2.2
  obtain ⟨-, lm, -, hlm, -, hfm, hpm⟩ := exists_rep_end hr hr.2.2.2.2.2.1
  have hu : ∀ p ∈ strip, IsUnit (r.frame p) ∧ Ring.inverse (r.frame p) = r.coframe p := fun p hp =>
    let u : ((Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ))ˣ :=
      ⟨r.frame p, r.coframe p, (hr.2.1 p hp).1, (hr.2.1 p hp).2⟩
    ⟨u.isUnit, Ring.inverse_unit u⟩
  have hfc : ∀ p ∈ strip, r.frameInChart x p = r.frame p := fun p hp =>
    frameInChart_of_eq r (hmap p hp)
  have hF : ContDiffOn ℝ ∞ r.frame strip := fun p hp =>
    (contDiffWithinAt_frameInChart hr hp (by rw [hmap p hp]; exact mem_extChartAt_source x)).1
      |>.congr (fun q hq => (hfc q hq).symm) (hfc p hp).symm
  -- the complex structure in the frame is that in the limit frames
  have hlead : ∀ p ∈ strip, lead r J p = Ring.inverse (r.frame p) * Gauge.mulI 1 * r.frame p :=
    fun p hp => by
    rw [(hu p hp).2]
    refine ContinuousLinearMap.ext fun v => ?_
    show r.coframe p (show Fin 1 → ℂ from J p.1 (r.map p) (r.frame p v)) = _
    erw [hI]
    rfl
  have hlim : ∀ (σ : ℤˣ) (l : ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)),
      EndLimit (r.frameInChart x) l σ → (∀ s ∈ Icc (0 : ℝ) 1, IsUnit (l s)) →
      ∀ p ∈ strip, lead r J p = Ring.inverse (l p.1) * Gauge.mulI 1 * l p.1 := by
    intro σ l hf hl p hp
    have h1 := tendsto_of_endLimit (((hf.inverse hl).mul (EndLimit.const (Gauge.mulI 1) σ)).mul hf)
      hp.1
    refine tendsto_nhds_unique (tendsto_const_nhds.congr fun t => ?_) h1
    rw [hA p hp (p.2 - ((σ : ℤ) : ℝ) * t), sub_sub_cancel,
      hlead (p.1, ((σ : ℤ) : ℝ) * t) ⟨hp.1, mem_univ _⟩]
    simp only [hfc (p.1, ((σ : ℤ) : ℝ) * t) ⟨hp.1, mem_univ _⟩]
  have hpot : ∀ (σ : ℤˣ) (l : ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)),
      EndLimit r.potential (fun s => Ring.inverse (l s) * derivWithin l (Icc 0 1) s) σ →
      ∀ p ∈ strip, r.potential p = Ring.inverse (l p.1) * derivWithin l (Icc 0 1) p.1 := by
    intro σ l hf p hp
    refine tendsto_nhds_unique (tendsto_const_nhds.congr fun t => ?_) (tendsto_of_endLimit hf hp.1)
    rw [hB p hp (p.2 - ((σ : ℤ) : ℝ) * t), sub_sub_cancel]
  set Ψ : ℝ × ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) :=
    fun p => r.frame p * Ring.inverse (lp p.1) with hΨdef
  have hΨ : ∀ p ∈ strip, ∀ v, Ψ p v = Ψ p unitVector 0 • v := fun p hp =>
    eq_smul_of_commute (commute_mul_inverse (hlp p.1 hp.1)
      ((hlead p hp).symm.trans (hlim 1 lp hfp hlp p hp)) (hu p hp).1)
  -- the ratio of the two limit frames does not move
  set N : ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) := fun s => lm s * Ring.inverse (lp s) with hNdef
  have hNd : DifferentiableOn ℝ N (Icc 0 1) :=
    (hfm.contDiffOn_limit.mul (contDiffOn_inverse hfp.contDiffOn_limit hlp)).differentiableOn
      (by simp)
  have hN : ∀ s ∈ Icc (0 : ℝ) 1, N s = N 0 := by
    refine constant_of_derivWithin_zero hNd fun s hs => ?_
    have hs' : s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs
    have hus := uniqueDiffOn_Icc zero_lt_one s hs'
    have hp : (s, (0 : ℝ)) ∈ strip := ⟨hs', mem_univ _⟩
    have hprod : derivWithin lm (Icc 0 1) s =
        derivWithin N (Icc 0 1) s * lp s + N s * derivWithin lp (Icc 0 1) s := by
      rw [← ((hNd s hs').hasDerivWithinAt.mul ((hfp.contDiffOn_limit.differentiableOn (by simp))
        s hs').hasDerivWithinAt).derivWithin hus]
      exact derivWithin_congr (fun u hu => by
          show lm u = lm u * Ring.inverse (lp u) * lp u
          rw [mul_assoc, Ring.inverse_mul_cancel _ (hlp u hu), mul_one])
        (by
          show lm s = lm s * Ring.inverse (lp s) * lp s
          rw [mul_assoc, Ring.inverse_mul_cancel _ (hlp s hs'), mul_one])
    have e : derivWithin lm (Icc 0 1) s = N s * derivWithin lp (Icc 0 1) s := by
      have e' := (hpot (-1) lm hpm (s, 0) hp).symm.trans (hpot 1 lp hpp (s, 0) hp)
      rw [← Ring.mul_inverse_cancel_left (lm s) (derivWithin lm (Icc 0 1) s) (hlm s hs'), e']
      exact (mul_assoc _ _ _).symm
    rw [e, eq_comm, add_eq_right] at hprod
    simpa [mul_assoc, Ring.mul_inverse_cancel _ (hlp s hs')] using
      congrArg (· * Ring.inverse (lp s)) hprod
  set ψ : ℝ × ℝ → ℂ := fun p => Ψ p unitVector 0
  set C : ℂ := N 0 unitVector 0
  have hframe : ∀ p ∈ strip, r.frame p = ψ p • lp p.1 := fun p hp => by
    refine ContinuousLinearMap.ext fun v => ?_
    show r.frame p v = ψ p • lp p.1 v
    rw [← hΨ p hp]
    show _ = r.frame p (Ring.inverse (lp p.1) (lp p.1 v))
    rw [show Ring.inverse (lp p.1) (lp p.1 v) = v from
      DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hlp p.1 hp.1)) v]
  have hsmooth : ContDiffOn ℝ ∞ Ψ strip :=
    hF.mul ((contDiffOn_inverse hfp.contDiffOn_limit hlp).comp contDiff_fst.contDiffOn
      fun p hp => hp.1)
  have hval : ContDiff ℝ ∞ fun V : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) => V unitVector 0 :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) 0).comp
      (ContinuousLinearMap.apply ℝ (Fin 1 → ℂ) unitVector)).contDiff
  have hψend : ∀ (σ : ℤˣ) (l : ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)),
      EndLimit (r.frameInChart x) l σ →
      EndLimit ψ (fun s => (l s * Ring.inverse (lp s)) unitVector 0) σ := fun σ l hf =>
    ((hf.mul (EndLimit.of_fst (contDiffOn_inverse hfp.contDiffOn_limit hlp) σ)).comp_contDiff
      hval).congr (T₀ := 0) fun p hp _ => by
        show (r.frame p * _) unitVector 0 = _
        rw [hfc p hp]
  have hp1 : EndLimit ψ (fun _ => 1) 1 := (hψend 1 lp hfp).congr_limit fun s hs => by
    show 1 = (lp s * Ring.inverse (lp s)) unitVector 0
    rw [Ring.mul_inverse_cancel _ (hlp s hs)]
    rfl
  have hne : ∀ p ∈ strip, ψ p ≠ 0 := fun p hp h => by
    have h1 := (ContinuousLinearMap.isUnit_iff_bijective.1 (hu p hp).1).1
      (show r.frame p unitVector = r.frame p 0 by rw [hframe p hp, h]; simp)
    simpa using congrFun h1 0
  refine ⟨lp, ψ, C, hval.comp_contDiffOn hsmooth, hne, ?_, hp1,
    (hψend (-1) lm hfm).congr_limit fun s hs => by
      show N 0 unitVector 0 = (N s) unitVector 0
      rw [hN s hs], ?_, hframe⟩
  · -- the frame keeps the tangent lines at the edges
    have hedge : ∀ {e : ℝ}, e ∈ Icc (0 : ℝ) 1 →
        (∀ t t' : ℝ, r.frame (e, t) '' realVectors 1 = r.frame (e, t') '' realVectors 1) →
        ∀ t, (ψ (e, t)).im = 0 := fun {e} he himg t => by
      have hquot : ∀ t', ∃ a : ℝ, ψ (e, t) = (a : ℂ) * ψ (e, t') := fun t' => by
        obtain ⟨v, hv, hveq⟩ := (himg t t').le (mem_image_of_mem (r.frame (e, t))
          (show unitVector ∈ realVectors 1 from fun _ => rfl))
        refine ⟨(v 0).re, ?_⟩
        have hv' : v = (v 0).re • unitVector := funext fun k => by
          rw [Subsingleton.elim k 0]
          exact Complex.ext (by simp) (by simp [hv 0])
        rw [hframe _ ⟨he, mem_univ _⟩, hframe _ ⟨he, mem_univ _⟩, hv', smul_apply, smul_apply,
          map_smul, ← Complex.coe_smul, smul_smul] at hveq
        rw [mul_comm]
        refine (smul_left_injective ℂ (m := lp e unitVector) ?_ hveq).symm
        intro h0
        have := (ContinuousLinearMap.isUnit_iff_bijective.1 (hlp e he)).1
          (show lp e unitVector = lp e 0 by rw [map_zero]; exact h0)
        simpa using congrFun this 0
      have h1 : Tendsto (fun u => ψ (e, u)) atTop (𝓝 1) := by
        simpa using tendsto_of_endLimit hp1 he
      have h2 : Tendsto (fun u => (ψ (e, t) / ψ (e, u)).im) atTop (𝓝 (ψ (e, t) / 1).im) :=
        (Complex.continuous_im.tendsto _).comp (tendsto_const_nhds.div h1 one_ne_zero)
      rw [← div_one (ψ (e, t))]
      refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr fun u => ?_)
      obtain ⟨a, ha⟩ := hquot u
      rw [ha, mul_div_cancel_right₀ _ (hne _ ⟨he, mem_univ _⟩), Complex.ofReal_im]
    refine fun t => ⟨hedge (left_mem_Icc.2 zero_le_one) (fun t t' => ?_) t,
      hedge (right_mem_Icc.2 zero_le_one) (fun t t' => ?_) t⟩
    · rw [(hr.2.2.2.2.1 t).2, (hr.2.2.2.2.1 t').2, hmap _ ⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩,
        hmap _ ⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩]
    · rw [(hr.2.2.2.2.1 t).1, (hr.2.2.2.2.1 t').1,
        hmap _ ⟨right_mem_Icc.2 zero_le_one, mem_univ _⟩,
        hmap _ ⟨right_mem_Icc.2 zero_le_one, mem_univ _⟩]
  · intro hC
    have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have hNc : Commute (N 0) (Gauge.mulI 1) := commute_mul_inverse (hlp 0 h01)
      ((hlim (-1) lm hfm hlm (0, 0) ⟨h01, mem_univ _⟩).symm.trans
        (hlim 1 lp hfp hlp (0, 0) ⟨h01, mem_univ _⟩)) (hlm 0 h01)
    have h1 := (ContinuousLinearMap.isUnit_iff_bijective.1
      ((hlm 0 h01).mul (hlp 0 h01).ringInverse)).1
      (show N 0 unitVector = N 0 0 by
        rw [map_zero, eq_smul_of_commute hNc, show N 0 unitVector 0 = 0 from hC, zero_smul])
    simpa using congrFun h1 0

omit x in
/-- **An invertible operator that commutes with translations is oriented positively.**  Over the
class of a constant disc in dimension one every system gives the empty framing the sign one. -/
theorem sign_noBorder_of_shift {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) X)}
    (o : CoherentOrientation 𝒥 Tα Tβ) {x : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) x}
    {J : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) X} (hJ : J ∈ 𝒥)
    (hac : IsAlmostComplexPath 𝓘(ℝ, Fin 1 → ℂ) J)
    (hI : ∀ (s : ℝ) (y : X) (v : Fin 1 → ℂ), (show Fin 1 → ℂ from J s y v) = Complex.I • v)
    {r : StripRep 1 X} (hr : r.IsOver φ) (hmap : ∀ p ∈ strip, r.map p = (x : X))
    (hshift : ∀ ξ ∈ stripSections 1, ∀ c : ℝ,
      r.operator J (stripShift c ξ) = stripShift c (r.operator J ξ))
    (hb : (noBorder 1).IsFraming (r.operator J) (stripSections 1) (stripTargets 1)
      (stripForms 1)) : o.sign φ J r (noBorder 1) = 1 := by
  obtain ⟨hlA, hlB⟩ := hasUniformDerivBounds_coefficients hr hac
  have hcoef : ∀ p ∈ strip, ∀ c : ℝ, lead r J p = lead r J (p.1, p.2 - c) ∧
      r.potential p = r.potential (p.1, p.2 - c) := fun p hp c => by
    refine coefficients_eq_of_shift (hlA.1 ()).continuousOn (hlB.1 ()).continuousOn
      (fun ξ hξ c => ?_) hp c
    rw [← operator_eq_fieldOperator]
    exact hshift ξ hξ c
  obtain ⟨l, ψ, C, hψ, hne, hre, hp1, hm1, hC, hframe⟩ := exists_frameFactor hI hr hmap
    (fun p hp c => (hcoef p hp c).1) fun p hp c => (hcoef p hp c).2
  obtain ⟨-, -, w, hw, hexp, hwe, hwp, hwm⟩ := exists_logarithm hψ hne hre hp1 hm1 hC
  have hov := isOver_twistRep hr hmap hw hwe hwp hwm
  have h0 : twistRep r w 0 = r := by
    refine Prod.ext rfl (Prod.ext (funext fun p => ?_) (Prod.ext (funext fun p => ?_) rfl))
    · show Complex.exp (-((0 : ℝ) : ℂ) * w p) • r.frame p = r.frame p
      simp
    · show (r.coframe p).comp (Complex.exp (((0 : ℝ) : ℂ) * w p) •
        ContinuousLinearMap.id ℝ (Fin 1 → ℂ)) = r.coframe p
      simp
  -- the twists carry the sign to a frame that does not move
  have htr := o.sign_transport φ (fun _ => J) (twistRep r w) (noBorder 1) (noBorder 1) 1
    (fun τ _ => ⟨hJ, hov τ⟩) continuousOn_const
    (isContinuousFamily_twistRep hr hmap hw hwp hwm) (by rw [h0]; exact hb)
    (by rw [operator_twistRep hI]; exact hb)
    (by
      simp only [operator_twistRep hI]
      exact transportSign_const_one (isLinearMap_operator r J) hb)
  rw [h0, one_mul] at htr
  set r₁ := twistRep r w 1 with hr₁
  set q : StripRep 1 X := (fun p => r₁.map (max 0 (min 1 p.1), 0),
    fun p => r₁.frame (max 0 (min 1 p.1), 0), fun p => r₁.coframe (max 0 (min 1 p.1), 0),
    fun p => r₁.potential (max 0 (min 1 p.1), 0))
  have hfr : ∀ p ∈ strip, r₁.frame p = l p.1 := fun p hp => by
    show Complex.exp (-((1 : ℝ) : ℂ) * w p) • r.frame p = l p.1
    rw [hframe p hp, smul_smul, ← hexp p hp, ← Complex.exp_add]
    simp
  have hagree : ∀ p ∈ strip, Signs.AgreeAt q r₁ p p := fun p hp => by
    have hz : ((p.1, (0 : ℝ)) : ℝ × ℝ) ∈ strip := ⟨hp.1, mem_univ _⟩
    have hc : ((max 0 (min 1 p.1), 0) : ℝ × ℝ) = (p.1, 0) := by simp [hp.1.1, hp.1.2]
    have hfe : r₁.frame (p.1, 0) = r₁.frame p := (hfr _ hz).trans (hfr p hp).symm
    refine ⟨?_, ?_, ?_, ?_⟩
    · show r₁.map _ = _
      rw [hc]
      exact (hmap _ hz).trans (hmap p hp).symm
    · show r₁.frame _ = _
      rw [hc, hfe]
    · show r₁.coframe _ = _
      rw [hc]
      exact left_inv_eq_right_inv (M := (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ))
        (((hov 1).2.1 _ hz).2.trans rfl) (hfe ▸ ((hov 1).2.1 p hp).1)
    · show r₁.potential _ = _
      rw [hc]
      have := (hcoef p hp p.2).2
      rw [sub_self] at this
      exact this.symm
  have hq : q.IsOver φ := Signs.isOver_congr_strip (hov 1) hagree
  have hop : q.operator J = r.operator J := by
    rw [operator_eq_fieldOperator q, ← operator_twistRep hI r w 1, operator_eq_fieldOperator]
    exact Signs.fieldOperator_congr_strip (K := fun _ => J) hagree
  have hid : ∀ ξ ∈ stripSections 1, ∀ p ∈ strip,
      q.operator J (r₁.reframe q 0 ξ) p = r₁.reframe q 0 (r₁.operator J ξ) p := by
    have hre' : ∀ η : ℝ × ℝ → Fin 1 → ℂ, ∀ p ∈ strip, r₁.reframe q 0 η p = η p := fun η p hp => by
      simp only [StripRep.reframe, sub_zero, (hagree p hp).2.2.1]
      exact DFunLike.congr_fun ((hov 1).2.1 p hp).2 (η p)
    intro ξ hξ p hp
    rw [hop, hre' _ p hp, operator_twistRep hI]
    simp only [StripRep.operator, if_pos hp]
    rw [fderivWithin_congr (fun p' hp' => hre' ξ p' hp') (hre' ξ p hp), hre' ξ p hp]
  have hsr := o.sign_reframe φ J r₁ (q, 0) (noBorder 1) hJ (hov 1) hq
    (fun p hp => by rw [sub_zero]; exact (hagree p hp).1) hid
    (by rw [operator_twistRep hI]; exact hb)
  rw [eq_noBorder (b := (noBorder 1).transport _ _) rfl rfl] at hsr
  rw [← htr, ← hsr]
  exact sign_noBorder o hJ hq (fun p t => ⟨rfl, rfl, rfl, rfl⟩) (by rw [hop]; exact hb)

end FarFloer.ContactIndependence

end
