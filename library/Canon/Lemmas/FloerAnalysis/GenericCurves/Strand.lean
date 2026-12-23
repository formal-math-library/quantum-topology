/-
Variations of a disc with one complex parameter over a part of the strip, and functionals that
annihilate the linearised equation.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.SmoothSections
import Canon.Lemmas.FloerAnalysis.GenericCurves.Variation
import Canon.Lemmas.FloerAnalysis.TR.DualDensity
import Mathlib.Analysis.Complex.Hadamard

/-!
# Variations of a disc with one complex parameter

Let a disc have a family of variations with one complex parameter over an open set `O` of the strip,
holomorphic inside and with the edges in two lines.  The velocity of the variations turns complex
functions on `O` into fields along the disc, and the Cauchy-Riemann operator into the linearised
equation.  So a functional that annihilates the linearised equation gives a functional on complex
functions that annihilates the Cauchy-Riemann operator.

## Main definitions and results

* `FloerAnalysis.GenericCurves.IsStrand`: the variations.
* `FloerAnalysis.GenericCurves.strandField`: their velocity in a chart family along the disc.
* `FloerAnalysis.GenericCurves.IsStrand.exists_functional`: the functional on complex functions.
* `FloerAnalysis.GenericCurves.IsStrand.apply_eq_zero`: its value at a function whose edge values
  are those of a field that the given functional annihilates.
-/

open Set Metric Filter MeasureTheory HeegaardFloer FloerAnalysis.TR Complex
open Complex.HadamardThreeLines (verticalStrip verticalClosedStrip)
open FloerAnalysis.NICE (planePoint)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis.GenericCurves

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {Tα Tβ : Set X} {x y : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
  {u : C(closedBall (0 : ℂ) 1, X)} {ξ : StripSections d p} {O : Set ℂ} {G : ℝ × ℝ → ℂ → X}

/-- Bookkeeping for this folder: a family `G` of variations of the disc `u` over the points of `O`
in the strip, with one complex parameter.  It is smooth up to the edges and holomorphic inside;
on the edge `s = 1` real parameters move the disc in `Tα`, and on the edge `s = 0` those of the
line of angle one radian move it in `Tβ`. -/
structure IsStrand (Tα Tβ : Set X) (u : C(closedBall (0 : ℂ) 1, X)) (O : Set ℂ)
    (G : ℝ × ℝ → ℂ → X) : Prop where
  smooth : ∀ q ∈ strip, planePoint q ∈ O → ContMDiffWithinAt 𝓘(ℝ, (ℝ × ℝ) × ℂ)
    𝓘(ℝ, Fin d → ℂ) ∞ (fun a : (ℝ × ℝ) × ℂ => G a.1 a.2) (strip ×ˢ univ) (q, 0)
  value : ∀ q ∈ strip, planePoint q ∈ O → G q 0 = stripForm u q
  holomorphic : ∀ q ∈ openStrip, planePoint q ∈ O → ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, Fin d → ℂ) ω
    (fun a : ℂ × ℂ => G (a.1.re, a.1.im) a.2) (planePoint q, 0)
  edge_one : ∀ t : ℝ, planePoint (1, t) ∈ O → ∀ᶠ r : ℝ in 𝓝 0, G (1, t) r ∈ Tα
  edge_zero : ∀ t : ℝ, planePoint (0, t) ∈ O → ∀ᶠ r : ℝ in 𝓝 0, G (0, t) (r * exp I) ∈ Tβ

/-- The velocity of the variations in a chart family along the disc. -/
def strandField (Ψ : (ℝ × ℝ) × X → Fin d → ℂ) (G : ℝ × ℝ → ℂ → X) (q : ℝ × ℝ) :
    ℂ →L[ℝ] (Fin d → ℂ) :=
  fderiv ℝ (fun z => Ψ (q, G q z)) 0

/-- The variations in the chart family are smooth up to the edges. -/
theorem IsStrand.contDiffWithinAt (hG : IsStrand (d := d) Tα Tβ u O G)
    (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hξ : IsSectionOf Φ ρ ξ u) {q : ℝ × ℝ} (hq : q ∈ strip)
    (hqO : planePoint q ∈ O) :
    ContDiffWithinAt ℝ ∞ (fun a : (ℝ × ℝ) × ℂ => Ψ (a.1, G a.1 a.2)) (strip ×ˢ univ) (q, 0) := by
  have h1 : (q, G q 0) ∈ W := by
    rw [hG.value q hq hqO]
    exact (hξ.eq_inverse h hq).1
  exact ((h.contMDiffOn_inverse.contMDiffAt (h.isOpen_target.mem_nhds h1)).comp_contMDiffWithinAt
    (q, (0 : ℂ)) (contDiff_fst.contDiffAt.contMDiffAt.contMDiffWithinAt.prodMk (hG.smooth q hq hqO))
    ).contDiffWithinAt

/-- The velocity of the variations is smooth up to the edges. -/
theorem IsStrand.contDiffOn_strandField (hG : IsStrand (d := d) Tα Tβ u O G)
    (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hξ : IsSectionOf Φ ρ ξ u) :
    ContDiffOn ℝ ∞ (strandField Ψ G) (strip ∩ planePoint ⁻¹' O) := fun q hq => by
  have h1 := ContDiffWithinAt.fderivWithin (f := fun q z => Ψ (q, G q z)) (g := fun _ => (0 : ℂ))
    (m := ∞) (hG.contDiffWithinAt h hξ hq.1 hq.2) contDiffWithinAt_const uniqueDiffOn_univ le_rfl
    hq.1 (fun _ _ => mem_univ _)
  simp only [fderivWithin_univ] at h1
  exact h1.mono inter_subset_left

/-- The variations in the chart family are differentiable in the parameter. -/
theorem IsStrand.differentiableAt (hG : IsStrand (d := d) Tα Tβ u O G)
    (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hξ : IsSectionOf Φ ρ ξ u) {q : ℝ × ℝ} (hq : q ∈ strip)
    (hqO : planePoint q ∈ O) : DifferentiableAt ℝ (fun z => Ψ (q, G q z)) 0 :=
  (((hG.contDiffWithinAt h hξ hq hqO).comp (0 : ℂ) (t := strip ×ˢ univ) (s := univ)
    (f := fun z : ℂ => (q, z)) (contDiff_prodMk_right q).contDiffAt.contDiffWithinAt
    fun _ _ => ⟨hq, mem_univ _⟩).contDiffAt univ_mem).differentiableAt (by simp)

/-- A direction that moves an edge point of the disc in the torus of the edge has real velocity. -/
private lemma strandField_mem_real (hG : IsStrand (d := d) Tα Tβ u O G)
    (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hξ : IsSectionOf Φ ρ ξ u) {q : ℝ × ℝ} (hq : q ∈ strip)
    (hqO : planePoint q ∈ O) {T : Set X}
    (hT : ∀ v ∈ ball (0 : Fin d → ℂ) ρ, Φ (q, v) ∈ T → v ∈ realVectors d) {w : ℂ}
    (hw : ∀ᶠ r : ℝ in 𝓝 0, G q (r * w) ∈ T) (r : ℝ) :
    strandField Ψ G q (r * w) ∈ CR.realSubspace d := by
  have hd := (hG.differentiableAt h hξ hq hqO).hasFDerivAt
  have hline : HasDerivAt (fun r : ℝ => (r : ℂ) * w) w 0 := by
    simpa using (ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const w
  have h1 : HasDerivAt (fun r : ℝ => Ψ (q, G q (r * w))) (strandField Ψ G q w) 0 :=
    hd.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hcont : ContinuousAt (fun r : ℝ => G q (r * w)) 0 := by
    have h2 : ContinuousWithinAt (fun a : (ℝ × ℝ) × ℂ => G a.1 a.2) (strip ×ˢ univ)
        (q, ((0 : ℝ) : ℂ) * w) := by
      rw [ofReal_zero, zero_mul]
      exact (hG.smooth q hq hqO).continuousWithinAt
    exact (continuousWithinAt_univ _ _).1 (h2.comp (f := fun r : ℝ => (q, (r : ℂ) * w))
      (s := univ) (x := 0) (by fun_prop) fun _ _ => ⟨hq, mem_univ _⟩)
  have h0 := hξ.eq_inverse h hq
  rw [← hG.value q hq hqO] at h0
  have hz : G q ((0 : ℝ) * w) = G q 0 := by simp
  have h2 : ∀ᶠ r : ℝ in 𝓝 0, Ψ (q, G q (r * w)) ∈ realVectors d := by
    have hW : ∀ᶠ r : ℝ in 𝓝 0, (q, G q (r * w)) ∈ W :=
      (continuousAt_const.prodMk hcont).eventually (h.isOpen_target.mem_nhds (by
        simp only [hz]
        exact h0.1))
    have hρ : ∀ᶠ r : ℝ in 𝓝 0, Ψ (q, G q (r * w)) ∈ ball (0 : Fin d → ℂ) ρ :=
      h1.continuousAt.eventually (isOpen_ball.mem_nhds (by
        simp only [hz, h0.2]
        exact hξ.mem_ball q))
    filter_upwards [hW, hρ, hw] with r hr1 hr2 hr3
    exact hT _ hr2 (by rwa [(h.right_inv _ hr1).2])
  have h3 : ∀ k, (strandField Ψ G q w k).im = 0 := fun k => by
    have h4 : HasDerivAt (fun r : ℝ => (Ψ (q, G q (r * w)) k).im) (strandField Ψ G q w k).im 0 :=
      (imCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_pi.1 h1 k))
    refine h4.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [h2] with r hr
    exact hr k
  have h5 : strandField Ψ G q (r * w) = r • strandField Ψ G q w := by
    rw [← map_smul, real_smul]
  rw [h5]
  exact Submodule.smul_mem _ _ h3

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]

/-- Inside the strip the velocity of the variations carries the Cauchy-Riemann operator of a
function to the linearised equation. -/
theorem IsStrand.linearExpr_eq (hG : IsStrand (d := d) Tα Tβ u O G) (hO : IsOpen O)
    (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) (complexStructurePath X) u)
    (hξ : IsSectionOf Φ ρ ξ u) {q : ℝ × ℝ} (hq : q ∈ openStrip) (hqO : planePoint q ∈ O)
    {M : ℝ × ℝ → ℂ} (hM : DifferentiableAt ℝ M q) :
    linearExpr Φ (complexStructurePath X) (CR.rep ξ) (fun a => strandField Ψ G a (M a)) q =
      strandField Ψ G q (fderiv ℝ M q (1, 0) + I * fderiv ℝ M q (0, 1)) := by
  have hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath X) :=
    ComplexStructurePath.isAlmostComplexPath_smul_I
  obtain ⟨-, -, -, heq⟩ := GLUB.exists_section_of_disc hJ.1 h.isOpen_source h.contMDiffOn
    h.isInvertible h.contMDiffOn_inverse h.right_inv hhol fun q hq => (hξ.eq_inverse h hq).1
  have hnh : ∀ q ∈ openStrip, strip ∈ 𝓝 q := fun q hq =>
    mem_of_superset (isOpen_openStrip.mem_nhds hq) fun b hb =>
      ⟨Ioo_subset_Icc_self hb.1, mem_univ _⟩
  have hev : CR.rep ξ =ᶠ[𝓝 q] fun a => Ψ (a, stripForm u a) :=
    Filter.eventually_of_mem (hnh q hq) fun a ha => (hξ.eq_inverse h ha).2.symm
  have hG' : ∀ a : ℝ × ℝ, (fun z => Ψ (a, G ((planePoint a).re, (planePoint a).im) z)) =
      fun z => Ψ (a, G a z) := fun a => by simp
  have key := linearExpr_variation h hξ hq (by
    rw [hev.fderiv_eq, hev.eq_of_nhds]
    exact heq q hq.1) (F := fun ζ z => G (ζ.re, ζ.im) z) (hG.holomorphic q hq hqO) (by
      have hc : Continuous (planePoint : ℝ × ℝ → ℂ) := by fun_prop
      filter_upwards [hnh q hq, hc.continuousAt.eventually (hO.mem_nhds hqO)] with a ha haO
      simpa using hG.value a ha haO) hM
  simp only [hG'] at key
  exact key

omit [Fact (1 ≤ p)] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The points of the strip as complex numbers: the norms in `L^p` agree. -/
lemma eLpNorm_comp_planePoint {f : ℂ → ℂ} (hf : Continuous f) :
    eLpNorm (fun q => f (planePoint q)) p (volume.restrict strip) =
      eLpNorm f p (volume.restrict (verticalClosedStrip 0 1)) := by
  have hmp : MeasurePreserving Complex.equivRealProdCLM.symm (volume : Measure (ℝ × ℝ)) volume :=
    Complex.volume_preserving_equiv_real_prod.symm _
  have hs : Complex.equivRealProdCLM.symm ⁻¹' verticalClosedStrip 0 1 = strip := by
    ext q
    simp [verticalClosedStrip, strip, Complex.equivRealProdCLM_symm_apply]
  have h1 := hmp.restrict_preimage (s := verticalClosedStrip 0 1)
    (measurableSet_Icc.preimage measurable_re)
  rw [hs] at h1
  rw [← eLpNorm_comp_measurePreserving hf.aestronglyMeasurable h1]
  simp only [Function.comp_def, Complex.equivRealProdCLM_symm_apply]

/-- A smooth function with compact support gives, with the velocity of the variations, a smooth
field with the same support, and the linearised equation at it comes from the Cauchy-Riemann
operator. -/
theorem IsStrand.field_props (hG : IsStrand (d := d) Tα Tβ u O G) (hO : IsOpen O)
    (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) (complexStructurePath X) u)
    (hξ : IsSectionOf Φ ρ ξ u) {χ : ℂ → ℂ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχO : tsupport χ ⊆ O) :
    (∀ q, planePoint q ∉ tsupport χ →
      (fun q => strandField Ψ G q (χ (planePoint q))) =ᶠ[𝓝 q] fun _ => 0) ∧
    ContDiffOn ℝ ∞ (fun q => strandField Ψ G q (χ (planePoint q))) strip ∧
    (∃ T : ℝ, ∀ q ∈ strip, T ≤ |q.2| → strandField Ψ G q (χ (planePoint q)) = 0) ∧
    ∀ f : ℂ → ℂ, (∀ ζ, f ζ = fderiv ℝ χ ζ 1 + I * fderiv ℝ χ ζ I) →
      (fun q => strandField Ψ G q (f (planePoint q))) =ᵐ[volume.restrict strip]
        linearExpr Φ (complexStructurePath X) (CR.rep ξ)
          fun q => strandField Ψ G q (χ (planePoint q)) := by
  have hpe : (planePoint : ℝ × ℝ → ℂ) = Complex.equivRealProdCLM.symm :=
    funext fun q => (Complex.equivRealProdCLM_symm_apply q).symm
  have hpp : Continuous (planePoint : ℝ × ℝ → ℂ) := by fun_prop
  have hσ0 : ∀ q, planePoint q ∉ tsupport χ →
      (fun q => strandField Ψ G q (χ (planePoint q))) =ᶠ[𝓝 q] fun _ => 0 := fun q hq => by
    filter_upwards [hpp.continuousAt.eventually ((isClosed_tsupport _).isOpen_compl.mem_nhds hq)]
      with q' hq'
    rw [image_eq_zero_of_notMem_tsupport hq', map_zero]
  refine ⟨hσ0, fun q hq => ?_, ?_, fun f hf => ?_⟩
  · by_cases hqχ : planePoint q ∈ tsupport χ
    · refine ContDiffWithinAt.clm_apply (((hG.contDiffOn_strandField h hξ q
        ⟨hq, hχO hqχ⟩).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds
          (hpp.continuousAt.eventually (hO.mem_nhds (hχO hqχ))))))) ?_
      rw [hpe]
      exact (hχ.comp Complex.equivRealProdCLM.symm.contDiff).contDiffWithinAt
    · exact (contDiffAt_const.congr_of_eventuallyEq (hσ0 q hqχ)).contDiffWithinAt
  · obtain ⟨T, hT⟩ := hχc.isCompact.isBounded.subset_closedBall 0
    refine ⟨T + 1, fun q _ hqT => (hσ0 q fun hq => ?_).eq_of_nhds⟩
    have h2 := (abs_im_le_norm (planePoint q)).trans (mem_closedBall_zero_iff.1 (hT hq))
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
      zero_add] at h2
    linarith
  · have hint : interior strip = openStrip := by
      rw [strip, interior_prod_eq, interior_univ, interior_Icc, openStrip]
    have hae : ∀ᵐ q ∂(volume.restrict strip), q ∈ openStrip := by
      rw [← restrict_interior_strip, ← hint]
      exact ae_restrict_mem isOpen_interior.measurableSet
    filter_upwards [hae] with q hq
    by_cases hqO : planePoint q ∈ O
    · have hM : HasFDerivAt (fun q => χ (planePoint q))
          ((fderiv ℝ χ (planePoint q)).comp (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)) q := by
        rw [hpe]
        exact (hχ.differentiable (by simp) _).hasFDerivAt.comp q
          Complex.equivRealProdCLM.symm.hasFDerivAt
      rw [hG.linearExpr_eq hO h hhol hξ hq hqO hM.differentiableAt, hM.fderiv, hf]
      simp [Complex.equivRealProdCLM_symm_apply]
    · have hqχ : planePoint q ∉ tsupport χ := fun h => hqO (hχO h)
      rw [hf, fderiv_of_notMem_tsupport ℝ hqχ, linearExpr, (hσ0 q hqχ).fderiv_eq,
        (hσ0 q hqχ).eq_of_nhds]
      simp

/-- A functional that kills the linearised equation gives, with the velocity of the variations, a
functional on complex test functions that kills the Cauchy-Riemann operator. -/
theorem IsStrand.exists_functional (hG : IsStrand (d := d) Tα Tβ u O G) (hO : IsOpen O)
    (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) (complexStructurePath X) u)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y) (hξ : IsSectionOf Φ ρ ξ u) {C : ℝ}
    (hC : ∀ q ∈ strip, planePoint q ∈ O → ‖strandField Ψ G q‖ ≤ C) {q₀ : ℝ × ℝ}
    (hq₀ : q₀ ∈ strip → planePoint q₀ ∉ O)
    {l : Lp (Fin d → ℂ) p (volume.restrict strip) →L[ℝ] ℝ}
    (hl : ∀ η : StripSections d p, (∀ᶠ q in 𝓝[strip] q₀, CR.rep η q = 0) →
      l (linearisation Φ (complexStructurePath X) ξ η) = 0) :
    ∃ L : continuousTests ℂ O →ₗ[ℝ] ℝ,
      (∀ f : continuousTests ℂ O, ∃ hm : MemLp
        (fun q => strandField Ψ G q ((f : ℂ → ℂ) (planePoint q))) p (volume.restrict strip),
          L f = l (hm.toLp _)) ∧
      (∀ f : continuousTests ℂ O, |L f| ≤
        ‖l‖ * |C| * (eLpNorm (f : ℂ → ℂ) p (volume.restrict (verticalClosedStrip 0 1))).toReal) ∧
      ∀ χ : ℂ → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ O →
        (∀ t : ℝ, (χ (1 + t * I)).im = 0) →
        (∀ t : ℝ, (χ (t * I) * exp (-(((1 : ℝ) : ℂ) * I))).im = 0) →
        ∀ f : continuousTests ℂ O,
          (∀ ζ, (f : ℂ → ℂ) ζ = fderiv ℝ χ ζ 1 + I * fderiv ℝ χ ζ I) → L f = 0 := by
  have hpe : (planePoint : ℝ × ℝ → ℂ) = Complex.equivRealProdCLM.symm :=
    funext fun q => (Complex.equivRealProdCLM_symm_apply q).symm
  have hpp : Continuous (planePoint : ℝ × ℝ → ℂ) := by fun_prop
  have hTs : ∀ q ∈ strip, planePoint q ∈ O → ContDiffWithinAt ℝ ∞ (strandField Ψ G) strip q :=
    fun q hq hqO => (hG.contDiffOn_strandField h hξ q ⟨hq, hqO⟩).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (hpp.continuousAt.eventually (hO.mem_nhds hqO))))
  have hle : ∀ f : continuousTests ℂ O, ∀ q ∈ strip,
      ‖strandField Ψ G q ((f : ℂ → ℂ) (planePoint q))‖ ≤ |C| * ‖(f : ℂ → ℂ) (planePoint q)‖ :=
    fun f q hq => by
      by_cases hqO : planePoint q ∈ O
      · exact ((strandField Ψ G q).le_opNorm _).trans (mul_le_mul_of_nonneg_right
          ((hC q hq hqO).trans (le_abs_self C)) (norm_nonneg _))
      · rw [image_eq_zero_of_notMem_tsupport fun h => hqO (f.2.2.2 h), map_zero, norm_zero]
        positivity
  have hmem : ∀ f : continuousTests ℂ O, MemLp
      (fun q => strandField Ψ G q ((f : ℂ → ℂ) (planePoint q))) p (volume.restrict strip) :=
    fun f => by
      have hf : MemLp (fun q => (f : ℂ → ℂ) (planePoint q)) p (volume.restrict strip) := by
        refine ⟨(f.2.1.comp hpp).aestronglyMeasurable, ?_⟩
        rw [eLpNorm_comp_planePoint f.2.1]
        exact (f.2.1.memLp_of_hasCompactSupport f.2.2.1).restrict _ |>.2
      refine hf.of_le_mul (c := |C|) (ContinuousOn.aestronglyMeasurable (fun q hq => ?_)
        (measurableSet_Icc.prod MeasurableSet.univ)) ?_
      · by_cases hqf : planePoint q ∈ tsupport (f : ℂ → ℂ)
        · exact ((hTs q hq (f.2.2.2 hqf)).continuousWithinAt).clm_apply
            (f.2.1.comp hpp).continuousWithinAt
        · refine (continuousWithinAt_const (b := (0 : Fin d → ℂ))).congr_of_eventuallyEq ?_ ?_
          · filter_upwards [nhdsWithin_le_nhds (hpp.continuousAt.eventually
              ((isClosed_tsupport _).isOpen_compl.mem_nhds hqf))] with q' hq'
            rw [image_eq_zero_of_notMem_tsupport hq', map_zero]
          · rw [image_eq_zero_of_notMem_tsupport hqf, map_zero]
      · filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with q hq
        exact hle f q hq
  let L : continuousTests ℂ O →ₗ[ℝ] ℝ :=
    { toFun := fun f => l ((hmem f).toLp _)
      map_add' := fun f g => by
        rw [← map_add, ← MemLp.toLp_add]
        exact congrArg l (MemLp.toLp_congr _ _
          (.of_forall fun q => map_add (strandField Ψ G q) _ _))
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← map_smul, ← MemLp.toLp_const_smul]
        exact congrArg l (MemLp.toLp_congr _ _
          (.of_forall fun q => map_smul (strandField Ψ G q) _ _)) }
  refine ⟨L, fun f => ⟨hmem f, rfl⟩, fun f => ?_, fun χ hχ hχc hχO h1 h0 f hf => ?_⟩
  · -- the bound
    refine (l.le_opNorm _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg l)
    rw [Lp.norm_toLp, ← ENNReal.toReal_ofReal (abs_nonneg C), ← ENNReal.toReal_mul,
      ← eLpNorm_comp_planePoint f.2.1]
    refine ENNReal.toReal_mono ?_ (eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ p)
    · rw [eLpNorm_comp_planePoint f.2.1]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        ((f.2.1.memLp_of_hasCompactSupport f.2.2.1).restrict _).2.ne
    · filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with q hq
      exact hle f q hq
  · -- the functional kills the range
    obtain ⟨hσ0, hσs, ⟨T, hT⟩, hae⟩ := hG.field_props hO h hhol hξ hχ hχc hχO
    set σ : ℝ × ℝ → Fin d → ℂ := fun q => strandField Ψ G q (χ (planePoint q)) with hσ
    have hr : ∀ t : ℝ, σ (0, t) ∈ CR.realSubspace d ∧ σ (1, t) ∈ CR.realSubspace d := fun t => by
      have e0 : planePoint (0, t) = t * I := by simp [planePoint]
      have e1 : planePoint (1, t) = 1 + t * I := by simp [planePoint]
      constructor
      · by_cases htO : planePoint (0, t) ∈ O
        · have h2 : χ (planePoint (0, t)) =
              ((χ (t * I) * exp (-(((1 : ℝ) : ℂ) * I))).re : ℝ) * exp I := by
            have h3 := Complex.ext (z := χ (t * I) * exp (-(((1 : ℝ) : ℂ) * I)))
              (w := ((χ (t * I) * exp (-(((1 : ℝ) : ℂ) * I))).re : ℝ)) rfl (by simpa using h0 t)
            rw [← h3, mul_assoc, ← exp_add, e0]
            simp
          rw [hσ]
          simp only [h2]
          exact strandField_mem_real hG h hξ ⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩ htO
            (fun v hv => (h.edge_zero t v hv).1) (hG.edge_zero t htO) _
        · rw [(hσ0 _ fun h => htO (hχO h)).eq_of_nhds]
          exact zero_mem _
      · by_cases htO : planePoint (1, t) ∈ O
        · have h2 : χ (planePoint (1, t)) = ((χ (1 + t * I)).re : ℝ) * 1 := by
            rw [mul_one, e1]
            exact Complex.ext (by simp) (by simpa using h1 t)
          rw [hσ]
          simp only [h2]
          exact strandField_mem_real hG h hξ ⟨⟨zero_le_one, le_rfl⟩, mem_univ _⟩ htO
            (fun v hv => (h.edge_one t v hv).1)
            ((hG.edge_one t htO).mono fun r hr => by rwa [mul_one]) _
        · rw [(hσ0 _ fun h => htO (hχO h)).eq_of_nhds]
          exact zero_mem _
    have hσq₀ : ∀ᶠ q in 𝓝[strip] q₀, σ q = 0 := by
      by_cases hqs : q₀ ∈ strip
      · exact nhdsWithin_le_nhds (hσ0 q₀ fun h => hq₀ hqs (hχO h))
      · have h2 : IsClosed (strip : Set (ℝ × ℝ)) := isClosed_Icc.prod isClosed_univ
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (h2.isOpen_compl.mem_nhds hqs)]
          with q hq hq' using absurd hq hq'
    obtain ⟨hm, hlm⟩ := apply_linearExpr_eq_zero h hp hp' hsm hends hξ hl (hσs.of_le (by simp)) hT
      hr hσq₀
    exact Eq.trans (congrArg l (MemLp.toLp_congr (hmem f) hm (hae f hf))) hlm

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The linearised equation is additive in the field. -/
theorem linearExpr_sub (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (ξ : ℝ × ℝ → Fin d → ℂ)
    {σ τ : ℝ × ℝ → Fin d → ℂ} {q : ℝ × ℝ} (hσ : DifferentiableAt ℝ σ q)
    (hτ : DifferentiableAt ℝ τ q) :
    linearExpr Φ J ξ (fun q => σ q - τ q) q = linearExpr Φ J ξ σ q - linearExpr Φ J ξ τ q := by
  simp only [linearExpr, fderiv_fun_sub hσ hτ, sub_apply, map_sub]
  abel

/-- A functional that kills the linearised equation and its value at a field kills its value at a
variation of the disc with the same values on the edges. -/
theorem IsStrand.apply_eq_zero (hG : IsStrand (d := d) Tα Tβ u O G) (hO : IsOpen O)
    (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) (complexStructurePath X) u)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y) (hξ : IsSectionOf Φ ρ ξ u) {q₀ : ℝ × ℝ}
    (hq₀ : q₀ ∈ strip → planePoint q₀ ∉ O)
    {l : Lp (Fin d → ℂ) p (volume.restrict strip) →L[ℝ] ℝ}
    (hl : ∀ η : StripSections d p, (∀ᶠ q in 𝓝[strip] q₀, CR.rep η q = 0) →
      l (linearisation Φ (complexStructurePath X) ξ η) = 0)
    {χ : ℂ → ℂ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχO : tsupport χ ⊆ O)
    {σ : ℝ × ℝ → Fin d → ℂ} (hσ : ContDiffOn ℝ ∞ σ strip)
    (hσT : ∃ T, ∀ q ∈ strip, T ≤ |q.2| → σ q = 0) (hσq₀ : ∀ᶠ q in 𝓝[strip] q₀, σ q = 0)
    (h0 : ∀ t : ℝ, σ (0, t) = strandField Ψ G (0, t) (χ (t * I)))
    (h1 : ∀ t : ℝ, σ (1, t) = strandField Ψ G (1, t) (χ (1 + t * I)))
    (hlσ : ∀ hm : MemLp (linearExpr Φ (complexStructurePath X) (CR.rep ξ) σ) p
      (volume.restrict strip), l (hm.toLp _) = 0) {f : ℂ → ℂ}
    (hf : ∀ ζ, f ζ = fderiv ℝ χ ζ 1 + I * fderiv ℝ χ ζ I)
    (hm : MemLp (fun q => strandField Ψ G q (f (planePoint q))) p (volume.restrict strip)) :
    l (hm.toLp _) = 0 := by
  obtain ⟨hτ0, hτ, ⟨T, hT⟩, hae⟩ := hG.field_props hO h hhol hξ hχ hχc hχO
  obtain ⟨T', hT'⟩ := hσT
  set τ : ℝ × ℝ → Fin d → ℂ := fun q => strandField Ψ G q (χ (planePoint q)) with hτdef
  have hτq₀ : ∀ᶠ q in 𝓝[strip] q₀, τ q = 0 := by
    by_cases hqs : q₀ ∈ strip
    · exact nhdsWithin_le_nhds (hτ0 q₀ fun h => hq₀ hqs (hχO h))
    · have h2 : IsClosed (strip : Set (ℝ × ℝ)) := isClosed_Icc.prod isClosed_univ
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (h2.isOpen_compl.mem_nhds hqs)]
        with q hq hq' using absurd hq hq'
  have e0 : ∀ t : ℝ, τ (0, t) = σ (0, t) := fun t => by
    rw [h0, hτdef]
    simp [planePoint]
  have e1 : ∀ t : ℝ, τ (1, t) = σ (1, t) := fun t => by
    rw [h1, hτdef]
    simp [planePoint]
  have hτT : ∀ q ∈ strip, T ≤ |q.2| → τ q = 0 := hT
  obtain ⟨hm', hlm⟩ := apply_linearExpr_eq_zero h hp hp' hsm hends hξ hl
    (σ := fun q => τ q - σ q) ((hτ.sub hσ).of_le (by simp)) (T := max T T')
    (fun q hq hqT => by
      rw [hτT q hq ((le_max_left _ _).trans hqT), hT' q hq ((le_max_right _ _).trans hqT),
        sub_zero])
    (fun t => by
      simp only [e0, e1, sub_self]
      exact ⟨zero_mem _, zero_mem _⟩)
    (by filter_upwards [hτq₀, hσq₀] with q hq hq' using by rw [hq, hq', sub_zero])
  have hint : interior strip = openStrip := by
    rw [strip, interior_prod_eq, interior_univ, interior_Icc, openStrip]
  have haes : ∀ᵐ q ∂(volume.restrict strip), q ∈ openStrip := by
    rw [← restrict_interior_strip, ← hint]
    exact ae_restrict_mem isOpen_interior.measurableSet
  have hdiff : ∀ {σ : ℝ × ℝ → Fin d → ℂ}, ContDiffOn ℝ ∞ σ strip → ∀ q ∈ openStrip,
      DifferentiableAt ℝ σ q := fun hσ q hq => (hσ.contDiffAt (mem_of_superset
        (isOpen_openStrip.mem_nhds hq) (hint ▸ interior_subset))).differentiableAt (by simp)
  have hsum : (fun q => strandField Ψ G q (f (planePoint q))) =ᵐ[volume.restrict strip]
      linearExpr Φ (complexStructurePath X) (CR.rep ξ) σ +
        linearExpr Φ (complexStructurePath X) (CR.rep ξ) (fun q => τ q - σ q) := by
    filter_upwards [hae f hf, haes] with q hq hqo
    rw [hq, Pi.add_apply, linearExpr_sub _ _ (hdiff hτ q hqo) (hdiff hσ q hqo), add_sub_cancel]
  have hmσ : MemLp (linearExpr Φ (complexStructurePath X) (CR.rep ξ) σ) p
      (volume.restrict strip) := by
    refine (memLp_congr_ae ?_).1 (hm.sub hm')
    filter_upwards [hsum] with q hq
    rw [Pi.sub_apply, hq, Pi.add_apply, add_sub_cancel_right]
  rw [MemLp.toLp_congr hm (hmσ.add hm') hsum, MemLp.toLp_add hmσ hm', map_add, hlσ hmσ, hlm,
    add_zero]

end FloerAnalysis.GenericCurves
