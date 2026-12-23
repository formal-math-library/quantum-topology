/-
The representative of a section in a chart family along a triangle lies over its class.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.SectionOfZero
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedIntertwiner
import Canon.Lemmas.FloerAnalysis.TRI.TriangleEndDerivative
import Canon.Lemmas.FloerApplications.Signs.Triangle.Family.ConstantFamily
import Canon.Lemmas.FloerApplications.Signs.Triangle.Realisation.TriangleField
import Canon.Lemmas.FloerApplications.Signs.Triangle.StaticEnd
import Canon.Lemmas.FloerApplications.Signs.Triangle.TriangleRep

/-!
# The ends of representatives from charts along triangles

Deep in each of the three ends a chart family along a triangle depends only on the abscissa of
that end.  At the middle corner this abscissa is that of the coordinate at the puncture, which
differs from the coordinate of the corner by a change tending to a translation.  Hence the
representative of a section that decays at the three ends has its ends at the three generators,
also in the coordinates of the middle corner, and lies over the class of its triangle.

## Main results

* `FarFloer.Signs.cornerCoord_cornerPoint`: the coordinate at the puncture at a point given in the
  coordinates of the middle corner.
* `FarFloer.Signs.ends_triangleRep`, `FarFloer.Signs.ends_cornerRep_triangleRep`: the ends and the
  limits of the structures.
* `FarFloer.Signs.isContinuousTriangleFamily_triangleRep`: the constant family is continuous.
* `FarFloer.Signs.isOverTriangle_triangleRep`: the representative lies over the class.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter ContinuousLinearMap HeegaardFloer
open FloerAnalysis FloerAnalysis.Orientation
open Complex (I equivRealProdCLM slitPlane)
open FarFloer.ContactIndependence (frameStructure scaleBy cornerPoint
  cornerDerivative cornerRep triangleSections IsOverTriangle IsContinuousTriangleFamily
  HasUniformStructure)

noncomputable section

namespace FarFloer.Signs

/-! ### The coordinate at the puncture -/

/-- **The coordinate at the puncture.**  At the point with coordinates `q` at the middle corner it
is `q` moved by `arg (1 + u) / π` and `(log 2 - log |1 + u|) / π`, `u` the inverse of the half plane
point, and its derivative times that of the change of coordinates is `(1 + u)⁻¹`. -/
theorem cornerCoord_cornerPoint {q : ℝ × ℝ} (hs : q ∈ HeegaardFloer.strip) (hq : q.2 < 0) :
    cornerCoord (cornerPoint q) =
        (q.1 + (Complex.log (1 + (ContactIndependence.halfPlanePoint q)⁻¹)).im / Real.pi,
          q.2 + (Real.log 2 - Real.log ‖1 + (ContactIndependence.halfPlanePoint q)⁻¹‖) / Real.pi) ∧
      cornerDerivative q * cornerDeriv 0 (equivRealProdCLM.symm (cornerPoint q)) =
        (1 + (ContactIndependence.halfPlanePoint q)⁻¹)⁻¹ := by
  have hw0 : ContactIndependence.halfPlanePoint q ≠ 0 := Complex.exp_ne_zero _
  have hwp := ContactIndependence.add_one_ne_zero hq
  have hwm := ContactIndependence.sub_one_ne_zero hq
  set w := ContactIndependence.halfPlanePoint q with hw
  set u := w⁻¹ with hu
  have hun : ‖u‖ = Real.exp (Real.pi * q.2) := by
    rw [hu, norm_inv, hw, ContactIndependence.norm_halfPlanePoint, ← Real.exp_neg, neg_neg]
  have hu1 : ‖u‖ < 1 := hun ▸ Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
  have hure : 0 < (1 + u).re := by
    have := (Complex.re_le_norm (-u)).trans_lt (by rwa [norm_neg])
    simp at this ⊢
    linarith
  have hu0 : 1 + u ≠ 0 := fun h => by simp [h] at hure
  have hexp : cornerExp 0 (equivRealProdCLM.symm (cornerPoint q)) = (w - 1) / (w + 1) := by
    rw [hw, ← ContactIndependence.halfPlanePoint_cornerPoint hq,
      ContactIndependence.halfPlanePoint, cornerExp]
    congr 1
    simp [Complex.equivRealProdCLM_symm_apply]
    ring
  have hmul : cornerDerivative q * cornerDeriv 0 (equivRealProdCLM.symm (cornerPoint q)) =
      (1 + u)⁻¹ := by
    have hsq : w ^ 2 - 1 ≠ 0 := by
      rw [show w ^ 2 - 1 = (w - 1) * (w + 1) by ring]
      exact mul_ne_zero hwm hwp
    have h1 : (1 : ℂ) - (w - 1) / (w + 1) = 2 / (w + 1) := by field_simp; ring
    rw [cornerDeriv, hexp, h1, hu]
    show 2 * w / (w ^ 2 - 1) * _ = _
    field_simp
    ring
  refine ⟨?_, hmul⟩
  have hne : cornerExp 0 (equivRealProdCLM.symm (cornerPoint q)) - 1 = -2 * u / (1 + u) := by
    rw [hexp, hu]
    field_simp
    ring
  set L : ℂ := ((Real.log 2 + Real.pi * q.2 - Real.log ‖1 + u‖ : ℝ) : ℂ) +
    ((Real.pi * (1 - q.1) - (Complex.log (1 + u)).im : ℝ) : ℂ) * I with hL
  have heL : Complex.exp L = -2 * u / (1 + u) := by
    have e1 : L = ((Real.log 2 : ℝ) : ℂ) + (((Real.pi * q.2 : ℝ) : ℂ) +
        ((-(Real.pi * q.1) : ℝ) : ℂ) * I + (Real.pi : ℂ) * I) - Complex.log (1 + u) := by
      rw [← Complex.re_add_im (Complex.log (1 + u)), Complex.log_re, hL]
      simp [-Complex.ofNat_log]
      ring
    rw [e1, Complex.exp_sub, Complex.exp_add, Complex.exp_add, Complex.exp_add,
      Complex.exp_log hu0, Complex.exp_pi_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
      Real.exp_log two_pos, ← inv_halfPlanePoint, ← hw, ← hu]
    push_cast
    ring
  have hLim : L.im = Real.pi * (1 - q.1) - (Complex.log (1 + u)).im := by
    simp [hL, -Complex.ofNat_log]
  have harg : (Complex.log (1 + u)).im ≤ 0 ∧ -(Real.pi / 2) < (Complex.log (1 + u)).im := by
    rw [Complex.log_im]
    refine ⟨?_, Complex.neg_pi_div_two_lt_arg_iff.2 (Or.inl hure)⟩
    rcases eq_or_lt_of_le (show (1 + u).im ≤ 0 by
      rw [Complex.add_im, Complex.one_im, zero_add, hu, Complex.inv_im]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (halfPlanePoint_im_nonneg hs))
        (Complex.normSq_nonneg _)) with h | h
    · exact (Complex.arg_eq_zero_iff.2 ⟨hure.le, h⟩).le
    · exact (Complex.arg_neg_iff.2 h).le
  have hle : L.im ≤ Real.pi := by
    by_contra hlt
    push Not at hlt
    have h0 : 0 ≤ (-2 * u / (1 + u)).im := by
      rw [← hne]
      simpa using im_cornerExp_nonneg (c := 0) (z := equivRealProdCLM.symm (cornerPoint q))
        (equivRealProd_symm_mem (cornerPoint_mem hs hq).1).1
    rw [← heL, Complex.exp_im, hLim] at h0
    have hsin : Real.sin (Real.pi * (1 - q.1) - (Complex.log (1 + u)).im) < 0 := by
      have hs2 := Real.sin_neg_of_neg_of_neg_pi_lt
        (x := Real.pi * (1 - q.1) - (Complex.log (1 + u)).im - 2 * Real.pi)
        (by nlinarith [Real.pi_pos, hs.1.1, harg.2]) (by rw [hLim] at hlt; linarith)
      rwa [Real.sin_sub_two_pi] at hs2
    nlinarith [Real.exp_pos L.re]
  have hlog : Complex.log (cornerExp 0 (equivRealProdCLM.symm (cornerPoint q)) - 1) = L := by
    rw [hne, ← heL, Complex.log_exp (by rw [hLim]; nlinarith [Real.pi_pos, hs.1.2, harg.1]) hle]
  refine Prod.ext ?_ ?_
  · show (cornerMap 0 (equivRealProdCLM.symm (cornerPoint q))).re = _
    rw [re_cornerMap, hlog, hLim]
    field_simp
    ring
  · show (cornerMap 0 (equivRealProdCLM.symm (cornerPoint q))).im = _
    rw [im_cornerMap, ← Complex.log_re, hlog]
    simp [hL, -Complex.ofNat_log]
    field_simp
    ring

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- Structures with a limit at an end settle there, as a constant family. -/
theorem hasUniformStructure_const_of_endLimit {r : StripRep d X}
    {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {e : ℝ × ℝ → ℝ × ℝ} {σ : ℤˣ}
    {a : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (h : EndLimit (fun q => frameStructure r K (e q)) a σ) :
    HasUniformStructure (fun _ => r) (fun _ => K) e σ := fun ε hε => by
  obtain ⟨T, hT⟩ := exists_norm_sub_le_of_convergesAtEnd h.convergesAtEnd (ε := ε / 3) (by linarith)
  refine ⟨T, fun _ _ s hs t t' ht ht' => ?_⟩
  have h1 := hT (s, t) ⟨hs, mem_univ _⟩ ht
  have h2 := hT (s, t') ⟨hs, mem_univ _⟩ ht'
  have h3 := norm_sub_le_norm_sub_add_norm_sub (frameStructure r K (e (s, t))) (a s)
    (frameStructure r K (e (s, t')))
  rw [norm_sub_rev (a s)] at h3
  simp only at h1 h2 ⊢
  linarith

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))}

/-- The base derivative in a direction, read in the fibre, is differentiable in the fibre. -/
theorem differentiableAt_fibreBase (hV : IsOpen V)
    (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ Φ V)
    (hinv : ∀ q ∈ V, (GLUB.fibreDeriv Φ q).IsInvertible) {p : ℝ × ℝ} {w₀ : Fin d → ℂ}
    (hp : (p, w₀) ∈ V) (u : ℝ × ℝ) :
    DifferentiableAt ℝ (fun w => (GLUB.fibreDeriv Φ (p, w)).inverse (GLUB.baseDeriv Φ (p, w) u))
      w₀ := by
  set z := Φ (p, w₀)
  set g := extChartAt 𝓘(ℝ, Fin d → ℂ) z ∘ Φ
  set U := V ∩ Φ ⁻¹' (chartAt (Fin d → ℂ) z).source
  have hUo : IsOpen U :=
    hΦ.continuousOn.isOpen_inter_preimage hV (chartAt (Fin d → ℂ) z).open_source
  have hgs : ContDiffOn ℝ ∞ g U :=
    contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (I := 𝓘(ℝ, Fin d → ℂ))).comp
      (hΦ.mono inter_subset_left) fun q hq => hq.2)
  have hpU : (p, w₀) ∈ U := ⟨hp, mem_chart_source _ z⟩
  set inrE := ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ)
  have hchain : ∀ q ∈ U, ∀ v, fderiv ℝ g q v =
      (show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
        (extChartAt 𝓘(ℝ, Fin d → ℂ) z) (Φ q)) (GLUB.flatDeriv Φ q v) := fun q hq v =>
    GLUB.fderiv_extChartAt_comp
      ((hΦ.contMDiffAt (hV.mem_nhds hq.1)).mdifferentiableAt (by simp)) hq.2 v
  have hLi : ∀ q ∈ U, ((fderiv ℝ g q).comp inrE).IsInvertible := fun q hq => by
    rw [show (fderiv ℝ g q).comp inrE = (show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) z) (Φ q)).comp
        (GLUB.fibreDeriv Φ q) from ContinuousLinearMap.ext fun v => hchain q hq _]
    exact (isInvertible_mfderiv_extChartAt (I := 𝓘(ℝ, Fin d → ℂ)) (x := z)
      (by rw [extChartAt_source]; exact hq.2)).comp (hinv q hq.1)
  have hD : ContDiffAt ℝ ∞ (fun w => fderiv ℝ g (p, w)) w₀ :=
    ((hgs.fderiv_of_isOpen hUo le_rfl).contDiffAt (hUo.mem_nhds hpU)).comp w₀
      (contDiffAt_const.prodMk contDiffAt_id)
  have hmain : DifferentiableAt ℝ (fun w => ((fderiv ℝ g (p, w)).comp inrE).inverse
      (fderiv ℝ g (p, w) (u, (0 : Fin d → ℂ)))) w₀ :=
    ((ContDiffAt.comp (g := ContinuousLinearMap.inverse)
      (f := fun w => (fderiv ℝ g (p, w)).comp inrE) w₀
      (hLi _ hpU).contDiffAt_map_inverse (hD.clm_comp contDiffAt_const)).clm_apply
        (hD.clm_apply contDiffAt_const)).differentiableAt (by simp)
  refine hmain.congr_of_eventuallyEq ?_
  filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
    (hUo.mem_nhds hpU)] with w (hw : (p, w) ∈ U)
  refine (hLi _ hw).bijective.1 ?_
  rw [(hLi _ hw).self_apply_inverse, ContinuousLinearMap.comp_apply, hchain _ hw, hchain _ hw]
  congr 1
  exact (hinv _ hw.1).self_apply_inverse _

variable {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {f : ℝ × ℝ → Fin d → ℂ}
  {Tα Tβ Tγ : Set X} {x y v : X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
  (hc : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
  (hsmall : ∀ p ∈ FloerAnalysis.triangleStrip, ‖f p‖ < ρ)
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
include hc hsmall hJ

/-- **The representative where the family depends on an abscissa alone.**  If at `p` the family
is the one at `p₁`, with base derivative `u ↦ Re (m u)` times that in the direction `u₁`, the
representative there is read off at `p₁`. -/
theorem triangleRep_eq_of_static {p p₁ u₁ : ℝ × ℝ} (hp : p ∈ FloerAnalysis.triangleStrip)
    (hp₁ : p₁ ∈ FloerAnalysis.triangleStrip) {m : ℂ} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hK : K (stripPoint p) = J s)
    (hval : ∀ w ∈ ball (0 : Fin d → ℂ) ρ, Φ (p, w) = Φ (p₁, w) ∧
      GLUB.fibreDeriv Φ (p, w) = GLUB.fibreDeriv Φ (p₁, w))
    (hbase : ∀ w ∈ ball (0 : Fin d → ℂ) ρ, ∀ u : ℝ × ℝ, GLUB.baseDeriv Φ (p, w) u =
      (m * equivRealProdCLM.symm u).re • GLUB.baseDeriv Φ (p₁, w) u₁) :
    (triangleRep Φ K f).map p = Φ (p₁, f p) ∧
      (triangleRep Φ K f).frame p = GLUB.fibreDeriv Φ (p₁, f p) ∧
      frameStructure (triangleRep Φ K f) K p = GLUB.chartA Φ (fun _ => J s) (p₁, f p) ∧
      (∀ w, GLUB.chartA Φ (fun _ => J s) (p₁, f p)
        (GLUB.chartA Φ (fun _ => J s) (p₁, f p) w) = -w) ∧
      (triangleRep Φ K f).potential p =
        (ContinuousLinearMap.apply ℝ (Fin d → ℂ)
            (fderivWithin ℝ f HeegaardFloer.strip p (0, 1) - m.im •
              (GLUB.fibreDeriv Φ (p₁, f p)).inverse (GLUB.baseDeriv Φ (p₁, f p) u₁))).comp
          (fderiv ℝ (fun w => GLUB.chartA Φ (fun _ => J s) (p₁, w)) (f p)) +
        (Punctured.cornerFactor (GLUB.chartA Φ (fun _ => J s) (p₁, f p)) m).comp
          (fderiv ℝ (fun w => (GLUB.fibreDeriv Φ (p₁, w)).inverse
            (GLUB.baseDeriv Φ (p₁, w) u₁)) (f p)) := by
  have hw : f p ∈ ball (0 : Fin d → ℂ) ρ := mem_ball_zero_iff.2 (hsmall p hp)
  have hmem : ∀ w ∈ ball (0 : Fin d → ℂ) ρ, (p₁, w) ∈ V := fun w hw =>
    hc.subset_source ⟨hp₁, hw⟩
  have hJs : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) fun _ : ℝ => J s :=
    ⟨fun _ _ q w => hJ.1 s hs q w, hJ.2.comp ((contMDiff_const (c := s)).prodMk
      contMDiff_snd).contMDiffOn fun a _ => ⟨hs, mem_univ _⟩⟩
  have hA : DifferentiableAt ℝ (fun w => GLUB.chartA Φ (fun _ => J s) (p₁, w)) (f p) := by
    have h := (GLUB.contDiffOn_chartA_and_chartB hc.isOpen_source hc.contMDiffOn
      hc.isInvertible hJs).1
    refine ((h.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun w (hw : w ∈ ball (0 : Fin d → ℂ) ρ) => ⟨hmem w hw, hp₁.1.1⟩).contDiffAt
        (isOpen_ball.mem_nhds hw)).differentiableAt (by simp)
  refine ⟨(map_triangleRep p).trans (hval _ hw).1, (frame_triangleRep p).trans (hval _ hw).2,
    ?_, GLUB.chartA_chartA (fun t ht => hJs.1 t ht) hp₁.1.1 (hc.isInvertible _ (hmem _ hw)), ?_⟩
  · rw [frameStructure_triangleRep, triangleLead, trianglePoint,
      ← Orientation.stripPoint_eq_stripMap, hK]
    simp only [GLUB.chartA, (hval _ hw).1, (hval _ hw).2]
    rfl
  · rw [potential_triangleRep, hK]
    exact chartPotential_eq_of_static (P := J s)
      (v := fun w => GLUB.baseDeriv Φ (p₁, w) u₁) (hsmall p hp)
      (fun w hw => hc.isInvertible _ (hmem w hw)) hval hbase hA
        (differentiableAt_fibreBase hc.isOpen_source hc.contMDiffOn hc.isInvertible
        (hmem _ hw) u₁)

/-- **The ends of the strip.**  A representative of a decaying section in a chart family has its
ends at the generators of the family, and the structures read in its frame have limits there. -/
theorem ends_triangleRep {σ : ℤˣ} (hend : EndLimit f (fun _ => 0) σ) {T₀ : ℝ}
    (hK : ∀ q ∈ HeegaardFloer.strip, T₀ ≤ ((σ : ℤ) : ℝ) * q.2 → K (stripPoint q) = J q.1)
    {z : X} (hz : ∀ p ∈ FloerAnalysis.triangleStrip, R < ((σ : ℤ) : ℝ) * p.2 → Φ (p, 0) = z) :
    (triangleRep Φ K f).HasEnd z σ ∧
      ∃ a, EndLimit (frameStructure (triangleRep Φ K f) K) a σ := by
  set τ : ℝ := ((σ : ℤ) : ℝ) with hτ
  have hττ : τ * τ = 1 := by rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [hτ]
  set γ : ℝ → ℝ × ℝ := fun s => (s, τ * (R + 1))
  have hR := hc.time_nonneg
  have hmem : ∀ q ∈ HeegaardFloer.strip, R < τ * q.2 → q ∈ FloerAnalysis.triangleStrip :=
    fun q hq hlt => ⟨hq, fun h0 => by
      rw [mem_singleton_iff.1 h0] at hlt
      simp at hlt
      linarith⟩
  have hγt : τ * (τ * (R + 1)) = R + 1 := by rw [← mul_assoc, hττ, one_mul]
  have hγm : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ FloerAnalysis.triangleStrip := fun s hs =>
    hmem _ ⟨hs, mem_univ _⟩ (by show R < τ * (τ * (R + 1)); rw [hγt]; linarith)
  -- the family is that along the segment
  have hstat : ∀ a ∈ FloerAnalysis.triangleStrip, ∀ w ∈ ball (0 : Fin d → ℂ) ρ, R < τ * a.2 →
      Φ (a, w) = Φ (γ a.1, w) := fun a ha w hw hlt => by
    have hV : (a, w) ∈ V := hc.subset_source ⟨ha, hw⟩
    rcases Int.units_eq_one_or σ with h | h
    · have ht : τ = 1 := by simp [hτ, h]
      simp only [γ, ht, one_mul] at hlt ⊢
      exact (hc.static_pos (a, w) (R + 1) hV hlt (by linarith)).2
    · have ht : τ = -1 := by simp [hτ, h]
      simp only [γ, ht, neg_mul, one_mul] at hlt ⊢
      exact (hc.static_neg (a, w) (-(R + 1)) hV (by show a.2 < -R; linarith) (by linarith)).2
  have hbase : ∀ q ∈ HeegaardFloer.strip, R < τ * q.2 → ∀ w ∈ ball (0 : Fin d → ℂ) ρ,
      ∀ u : ℝ × ℝ, GLUB.baseDeriv Φ (q, w) u = ((1 : ℂ) * equivRealProdCLM.symm u).re •
        GLUB.baseDeriv Φ (γ q.1, w) (deriv γ q.1) := fun q hq hlt w hw u => by
    have hqm := hmem q hq hlt
    have hev : (fun a => Φ (a, w)) =ᶠ[𝓝[HeegaardFloer.strip] q] fun a => Φ (γ a.1, w) := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt (continuous_const (y := R)) (continuous_const.mul continuous_snd)).mem_nhds
          hlt)] with a ha hat
      exact hstat a (hmem a ha hat) w hw hat
    have hd := fun a (ha : a ∈ FloerAnalysis.triangleStrip) =>
      mdifferentiableAt_of_contMDiffOn hc.isOpen_source hc.contMDiffOn
        (hc.subset_source (mk_mem_prod ha hw))
    rw [baseDeriv_eq_of_eventuallyEq (TR.uniqueDiffOn_strip q hq) hq differentiableAt_fst
      (γ := γ) (differentiableAt_id.prodMk (differentiableAt_const _)) (hd q hqm)
      (hd _ (hγm _ hq.1)) hev u, fderiv_fst]
    simp [Complex.equivRealProdCLM_symm_apply]
  have hv₀ : EndLimit (fun q => fderivWithin ℝ f HeegaardFloer.strip q (0, 1)) (fun _ => 0) σ :=
    (hend.fderivWithin_apply (0, 1)).congr_limit fun s _ => by simp
  have hγV : ∀ s ∈ Icc (0 : ℝ) 1, (γ s, (0 : Fin d → ℂ)) ∈ V := fun s hs => hc.zero_mem (hγm s hs)
  have hlate : ∀ q ∈ HeegaardFloer.strip, max T₀ (R + 1) ≤ τ * q.2 →
      (triangleRep Φ K f).map q = Φ (γ q.1, f q) ∧
        (triangleRep Φ K f).frame q = GLUB.fibreDeriv Φ (γ q.1, f q) ∧
        frameStructure (triangleRep Φ K f) K q = GLUB.chartA Φ (fun _ => J q.1) (γ q.1, f q) ∧
        (triangleRep Φ K f).potential q =
          (ContinuousLinearMap.apply ℝ (Fin d → ℂ)
              (fderivWithin ℝ f HeegaardFloer.strip q (0, 1))).comp
            (fderiv ℝ (fun w => GLUB.chartA Φ (fun _ => J q.1) (γ q.1, w)) (f q)) +
          fderiv ℝ (fun w => (GLUB.fibreDeriv Φ (γ q.1, w)).inverse
            (GLUB.baseDeriv Φ (γ q.1, w) (deriv γ q.1))) (f q) := fun q hq hqT => by
    have hlt : R < τ * q.2 := by linarith [(le_max_right _ _).trans hqT]
    have hqm := hmem q hq hlt
    have hval : ∀ w ∈ ball (0 : Fin d → ℂ) ρ, Φ (q, w) = Φ (γ q.1, w) ∧
        GLUB.fibreDeriv Φ (q, w) = GLUB.fibreDeriv Φ (γ q.1, w) := fun w hw => by
      have hle : R + 1 ≤ τ * q.2 := (le_max_right _ _).trans hqT
      have he : EndEquiv (R + 1) q (γ q.1) := by
        rcases Int.units_eq_one_or σ with h | h
        · have ht : τ = 1 := by simp [hτ, h]
          exact Or.inl ⟨by simpa [ht] using hle, by simp [γ, ht], rfl⟩
        · have ht : τ = -1 := by simp [hτ, h]
          exact Or.inr (Or.inl ⟨by simp [ht] at hle; linarith, by simp [γ, ht], rfl⟩)
      exact ⟨(hc.endEquiv_static (by linarith) hqm (hγm _ hq.1) he hw).1,
        (hc.endEquiv_static (by linarith) hqm (hγm _ hq.1) he hw).2.1⟩
    obtain ⟨hm, hf, hfs, -, hpot⟩ := triangleRep_eq_of_static hc hsmall hJ hqm (hγm _ hq.1) hq.1
      (hK q hq ((le_max_left _ _).trans hqT)) hval (hbase q hq hlt)
    refine ⟨hm, hf, hfs, hpot.trans (ContinuousLinearMap.ext fun h => ?_)⟩
    simp [Punctured.cornerFactor_apply]
  refine ⟨?_, _, (endLimit_chartA_curve hc.isOpen_source hc.contMDiffOn hc.isInvertible
    (γ := γ) (S := Prod.fst) (F := f) (contDiff_id.prodMk contDiff_const) hγV
    (EndLimit.of_fst contDiffOn_id σ) hend hJ).congr (T₀ := max T₀ (R + 1))
      fun q hq hqT => (hlate q hq hqT).2.2.1⟩
  refine hasEnd_of_static (z := z) (γ := γ) (S := Prod.fst) (F := f) (T := max T₀ (R + 1))
    hc.isOpen_source hc.contMDiffOn hc.isInvertible (contDiff_id.prodMk contDiff_const) hγV
    (fun s hs => hz _ (hγm s hs) (by show R < τ * (τ * (R + 1)); rw [hγt]; linarith))
    (EndLimit.of_fst contDiffOn_id σ) hend hJ hv₀ (EndLimit.const 1 σ) (EndLimit.const 1 σ)
    fun q hq hqT => ?_
  obtain ⟨hm, hf, -, hpot⟩ := hlate q hq hqT
  refine ⟨hm, hf, hpot.trans (ContinuousLinearMap.ext fun h => ?_)⟩
  simp [Punctured.cornerFactor_apply]

/-- **The middle corner.**  Read in the coordinates of the middle corner the representative of a
section decaying there has its end at the middle generator, and the structures in its frame have
a limit. -/
theorem ends_cornerRep_triangleRep (hf : ContDiffOn ℝ ∞ f FloerAnalysis.triangleStrip)
    (hend : EndLimit (f ∘ cornerPoint) (fun _ => 0) (-1)) {T₀ : ℝ}
    (hK : ∀ q ∈ HeegaardFloer.strip, q.2 ≤ -T₀ → K (stripPoint (cornerPoint q)) = J q.1) :
    (cornerRep (triangleRep Φ K f) K).HasEnd y (-1) ∧
      ∃ a, EndLimit (fun q => frameStructure (triangleRep Φ K f) K (cornerPoint q)) a (-1) := by
  have hR := hc.time_nonneg
  have hM : -(R + 1) < 0 := by linarith
  set γ : ℝ → ℝ × ℝ := fun s => holoMap (cornerInv 0) (s, -(R + 1))
  have hγ : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ FloerAnalysis.triangleStrip ∧
      cornerCoord (γ s) = (s, -(R + 1)) := fun s hs =>
    ⟨(cornerInv_point (w := (s, -(R + 1))) hs hM).1, (cornerInv_point
      (w := (s, -(R + 1))) hs hM).2.1⟩
  have hγd : ContDiff ℝ ∞ γ := contDiff_iff_contDiffAt.2 fun s =>
    ContDiffAt.comp (g := holoMap (cornerInv 0)) (f := fun a : ℝ => (a, -(R + 1))) s
      (FloerAnalysis.contDiffAt_cornerInv (w := (s, -(R + 1))) hM)
      (contDiffAt_id.prodMk contDiffAt_const)
  -- the functions of the inverse of the half plane point
  set u : ℝ × ℝ → ℂ := fun q => (ContactIndependence.halfPlanePoint q)⁻¹
  set η : ℝ × ℝ → ℂ := fun q =>
    2 * Complex.exp ((-(Real.pi * q.1) : ℝ) * I) / (1 - u q ^ 2) with hη
  set ν : ℝ × ℝ → ℂ := fun q => (1 + u q)⁻¹
  set S : ℝ × ℝ → ℝ := fun q => q.1 + (Complex.log (1 + u q)).im / Real.pi
  set B : Set (ℝ × ℂ) := univ ×ˢ ball 0 1
  have hB : IsOpen B := isOpen_univ.prod isOpen_ball
  have hB0 : ∀ s ∈ Icc (0 : ℝ) 1, (s, (0 : ℂ)) ∈ B := fun s _ =>
    ⟨mem_univ _, mem_ball_self one_pos⟩
  have hBne : ∀ a ∈ B, 0 < (1 + a.2).re ∧ (1 - a.2 ^ 2 : ℂ) ≠ 0 := fun a ha => by
    have hn : ‖a.2‖ < 1 := mem_ball_zero_iff.1 ha.2
    refine ⟨?_, fun h => ?_⟩
    · have := (Complex.re_le_norm (-a.2)).trans_lt (by rwa [norm_neg])
      simp at this ⊢
      linarith
    · have h1 : ‖a.2 ^ 2‖ = 1 := by rw [show a.2 ^ 2 = 1 from (sub_eq_zero.1 h).symm, norm_one]
      rw [norm_pow] at h1
      nlinarith [norm_nonneg a.2]
  have hexpd : ContDiff ℝ ∞ fun a : ℝ × ℂ => Complex.exp ((-(Real.pi * a.1) : ℝ) * I) :=
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst).neg).mul
      contDiff_const).cexp
  have hηd : ContDiffOn ℝ ∞ (fun a : ℝ × ℂ =>
      2 * Complex.exp ((-(Real.pi * a.1) : ℝ) * I) / (1 - a.2 ^ 2)) B := by
    simp only [div_eq_mul_inv]
    exact (contDiff_const.mul hexpd).contDiffOn.mul
      ((contDiff_const.sub (contDiff_snd.pow 2)).contDiffOn.inv fun a ha => (hBne a ha).2)
  have hνd : ContDiffOn ℝ ∞ (fun a : ℝ × ℂ => (1 + a.2)⁻¹) B :=
    (contDiff_const.add contDiff_snd).contDiffOn.inv fun a ha h => by
      have := (hBne a ha).1
      rw [h] at this
      simp at this
  have hηne : ∀ a ∈ B, (2 * Complex.exp ((-(Real.pi * a.1) : ℝ) * I) / (1 - a.2 ^ 2) : ℂ) ≠ 0 :=
    fun a ha => div_ne_zero (mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)) (hBne a ha).2
  have hu : EndLimit u (fun _ => 0) (-1) := endLimit_inv_halfPlanePoint
  have hηl := hu.comp (Φ := fun a : ℝ × ℂ =>
    2 * Complex.exp ((-(Real.pi * a.1) : ℝ) * I) / (1 - a.2 ^ 2)) hB
    (hηd.mono inter_subset_right) hB0
  have hνl : EndLimit ν (fun _ => 1) (-1) :=
    (hu.comp (Φ := fun a : ℝ × ℂ => (1 + a.2)⁻¹) hB (hνd.mono inter_subset_right) hB0).congr_limit
      fun s _ => by simp
  have hrel := hu.comp (Φ := fun a : ℝ × ℂ =>
    (2 * Complex.exp ((-(Real.pi * a.1) : ℝ) * I) / (1 - a.2 ^ 2))⁻¹.re) hB
    ((Complex.reCLM.contDiff.comp_contDiffOn (hηd.inv hηne)).mono inter_subset_right) hB0
  have himl := hu.comp (Φ := fun a : ℝ × ℂ =>
    -(2 * Complex.exp ((-(Real.pi * a.1) : ℝ) * I) / (1 - a.2 ^ 2))⁻¹.im) hB
    ((Complex.imCLM.contDiff.comp_contDiffOn (hηd.inv hηne)).neg.mono inter_subset_right) hB0
  have himl' := hu.comp (Φ := fun a : ℝ × ℂ =>
    -((2 * Complex.exp ((-(Real.pi * a.1) : ℝ) * I) / (1 - a.2 ^ 2))⁻¹ * (1 + a.2)⁻¹).im) hB
    ((Complex.imCLM.contDiff.comp_contDiffOn ((hηd.inv hηne).mul hνd)).neg.mono
      inter_subset_right) hB0
  have hS : EndLimit S id (-1) := by
    have hl : ContDiffOn ℝ ∞ (fun a : ℝ × ℂ => a.1 + (Complex.log (1 + a.2)).im / Real.pi) B :=
      fun a ha => (contDiffAt_fst.add ((Complex.imCLM.contDiff.contDiffAt.comp a
        ((((Complex.contDiffAt_log (n := ∞) (x := 1 + a.2) (Or.inl (hBne a ha).1)).restrict_scalars
          ℝ).comp a (contDiffAt_const.add contDiffAt_snd)))).div_const _)).contDiffWithinAt
    exact (hu.comp (Φ := fun a : ℝ × ℂ => a.1 + (Complex.log (1 + a.2)).im / Real.pi) hB
      (hl.mono inter_subset_right) hB0).congr_limit fun s _ => by simp
  have hγV : ∀ s ∈ Icc (0 : ℝ) 1, (γ s, (0 : Fin d → ℂ)) ∈ V := fun s hs =>
    hc.zero_mem (hγ s hs).1
  have hγz : ∀ s ∈ Icc (0 : ℝ) 1, Φ (γ s, 0) = y := fun s hs =>
    hc.zero_corner _ (hγ s hs).1 (by rw [(hγ s hs).2]; show -(R + 1) < -R; linarith)
  have hbl := endLimit_curveBase hc.isOpen_source hc.contMDiffOn hc.isInvertible hγd hγV hγz hS
    hend
  set bb : ℝ × ℝ → Fin d → ℂ := fun q => (GLUB.fibreDeriv Φ (γ (S q), (f ∘ cornerPoint) q)).inverse
    (GLUB.baseDeriv Φ (γ (S q), (f ∘ cornerPoint) q) (deriv γ (S q)))
  set v₀ : ℝ × ℝ → Fin d → ℂ := fun q =>
    (η q)⁻¹.re • fderivWithin ℝ (f ∘ cornerPoint) HeegaardFloer.strip q (0, 1) +
      -(η q)⁻¹.im • fderivWithin ℝ (f ∘ cornerPoint) HeegaardFloer.strip q (1, 0) +
        -((η q)⁻¹ * ν q).im • bb q
  have hv₀ : EndLimit v₀ (fun _ => 0) (-1) := by
    have hder : ∀ a : ℝ × ℝ, EndLimit
        (fun q => fderivWithin ℝ (f ∘ cornerPoint) HeegaardFloer.strip q a) (fun _ => 0) (-1) :=
      fun a => (hend.fderivWithin_apply a).congr_limit fun s _ => by simp
    exact ((((hrel.smul (hder (0, 1))).add (himl.smul (hder (1, 0)))).add
      (himl'.smul hbl))).congr_limit fun _ _ => by simp
  suffices hlate : ∀ q ∈ HeegaardFloer.strip, max T₀ (R + 3) ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * q.2 →
      (triangleRep Φ K f).map (cornerPoint q) = Φ (γ (S q), f (cornerPoint q)) ∧
        (triangleRep Φ K f).frame (cornerPoint q) =
          GLUB.fibreDeriv Φ (γ (S q), f (cornerPoint q)) ∧
        frameStructure (triangleRep Φ K f) K (cornerPoint q) =
          GLUB.chartA Φ (fun _ => J q.1) (γ (S q), f (cornerPoint q)) ∧
        (cornerRep (triangleRep Φ K f) K).potential q =
          (Punctured.cornerFactor
              (GLUB.chartA Φ (fun _ => J q.1) (γ (S q), f (cornerPoint q))) (η q)).comp
            ((ContinuousLinearMap.apply ℝ (Fin d → ℂ) (v₀ q)).comp
              (fderiv ℝ (fun w => GLUB.chartA Φ (fun _ => J q.1) (γ (S q), w))
                (f (cornerPoint q)))) +
          (Punctured.cornerFactor
              (GLUB.chartA Φ (fun _ => J q.1) (γ (S q), f (cornerPoint q))) (ν q)).comp
            (fderiv ℝ (fun w => (GLUB.fibreDeriv Φ (γ (S q), w)).inverse
              (GLUB.baseDeriv Φ (γ (S q), w) (deriv γ (S q)))) (f (cornerPoint q))) by
    exact ⟨hasEnd_of_static (z := y) (γ := γ) (S := S) (F := f ∘ cornerPoint)
      (T := max T₀ (R + 3)) hc.isOpen_source hc.contMDiffOn hc.isInvertible hγd hγV hγz hS hend hJ
      hv₀ hηl hνl fun q hq hqT => ⟨(hlate q hq hqT).1, (hlate q hq hqT).2.1,
        (hlate q hq hqT).2.2.2⟩,
      _, (endLimit_chartA_curve hc.isOpen_source hc.contMDiffOn hc.isInvertible hγd hγV hS hend
        hJ).congr fun q hq hqT => (hlate q hq hqT).2.2.1⟩
  intro q hq hqT
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hqT
  have hq3 : q.2 ≤ -(R + 3) := by linarith [(le_max_right _ _).trans hqT]
  have hq0 : q.2 < 0 := by linarith
  set p := cornerPoint q
  have hp : p ∈ FloerAnalysis.triangleStrip := (cornerPoint_mem hq hq0).1
  obtain ⟨hcc, hkm⟩ := cornerCoord_cornerPoint hq hq0
  have hS1 : (cornerCoord p).1 = S q := congrArg Prod.fst hcc
  have hSm : S q ∈ Icc (0 : ℝ) 1 := hS1 ▸ cornerCoord_fst_mem hp
  have hlow : (cornerCoord p).2 < -(R + 1) := by
    rw [show (cornerCoord p).2 = _ from congrArg Prod.snd hcc]
    have hun : ‖u q‖ ≤ 1 / 2 := by
      show ‖(ContactIndependence.halfPlanePoint q)⁻¹‖ ≤ 1 / 2
      rw [norm_inv, ContactIndependence.norm_halfPlanePoint, ← Real.exp_neg, neg_neg]
      have h1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        linarith [Real.add_one_le_exp (1 : ℝ)]
      exact (Real.exp_le_exp.2 (by nlinarith [Real.pi_gt_three])).trans h1
    have h2 : (1 / 2 : ℝ) ≤ ‖1 + u q‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-u q)
      rw [sub_neg_eq_add, norm_neg, norm_one] at this
      linarith
    have h3 := Real.log_le_log (by norm_num) h2
    rw [one_div, Real.log_inv] at h3
    have h4 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    show q.2 + (Real.log 2 - Real.log ‖1 + u q‖) / Real.pi < -(R + 1)
    have h5 : (Real.log 2 - Real.log ‖1 + u q‖) / Real.pi ≤ 1 := by
      rw [div_le_one Real.pi_pos]
      linarith [Real.pi_gt_three]
    linarith
  have hval : ∀ w ∈ ball (0 : Fin d → ℂ) ρ, Φ (p, w) = Φ (γ (S q), w) ∧
      GLUB.fibreDeriv Φ (p, w) = GLUB.fibreDeriv Φ (γ (S q), w) := fun w hw => by
    have he : EndEquiv (R + 1) p (γ (S q)) := Or.inr (Or.inr ⟨hlow.le,
      by rw [(hγ _ hSm).2], by rw [(hγ _ hSm).2]; exact hS1⟩)
    exact ⟨(hc.endEquiv_static (by linarith) hp (hγ _ hSm).1 he hw).1,
      (hc.endEquiv_static (by linarith) hp (hγ _ hSm).1 he hw).2.1⟩
  obtain ⟨O, κ, hO, hOs, hκs, hκ⟩ := exists_extension_abscissa
  have hbase : ∀ w ∈ ball (0 : Fin d → ℂ) ρ, ∀ a : ℝ × ℝ, GLUB.baseDeriv Φ (p, w) a =
      (cornerDeriv 0 (equivRealProdCLM.symm p) * equivRealProdCLM.symm a).re •
        GLUB.baseDeriv Φ (γ (S q), w) (deriv γ (S q)) := fun w hw a => by
    have hev : (fun a => Φ (a, w)) =ᶠ[𝓝[FloerAnalysis.triangleStrip] p]
        fun a => Φ (γ (κ a), w) := by
      filter_upwards [self_mem_nhdsWithin,
        (contDiffOn_cornerCoord.continuousOn.snd p hp).eventually_lt continuousWithinAt_const
          (show (cornerCoord p).2 < -R by linarith)] with a ha hlt
      have hka : κ a = (cornerCoord a).1 := (hκ a ha).1
      have hm : κ a ∈ Icc (0 : ℝ) 1 := hka ▸ cornerCoord_fst_mem ha
      exact (hc.static_corner (a, w) _ (hc.subset_source ⟨ha, hw⟩) ha (hγ _ hm).1 hlt
        (by rw [(hγ _ hm).2]; show -(R + 1) < -R; linarith)
        (by rw [(hγ _ hm).2]; exact hka.symm)).2
    have hκp : κ p = S q := (hκ p hp).1.trans hS1
    have hd := fun a (ha : a ∈ FloerAnalysis.triangleStrip) =>
      mdifferentiableAt_of_contMDiffOn hc.isOpen_source hc.contMDiffOn
        (hc.subset_source (mk_mem_prod ha hw))
    rw [baseDeriv_eq_of_eventuallyEq (FloerAnalysis.uniqueDiffOn_triangleStrip p hp) hp
      ((hκs.contDiffAt (hO.mem_nhds (hOs hp))).differentiableAt (by simp)) (γ := γ)
      ((hγd.differentiable (by simp)) _) (hd p hp)
      (by rw [hκp]; exact hd _ (hγ _ hSm).1) hev a, (hκ p hp).2 a, hκp]
  obtain ⟨hm, hfr, hfs, hsq, hpot⟩ := triangleRep_eq_of_static hc hsmall hJ hp (hγ _ hSm).1 hq.1
    (hK q hq (by linarith [(le_max_left _ _).trans hqT])) hval hbase
  refine ⟨hm, hfr, hfs, ?_⟩
  show (scaleBy (starRingEnd ℂ (cornerDerivative q))
    (frameStructure (triangleRep Φ K f) K p)).comp ((triangleRep Φ K f).potential p) = _
  rw [scaleBy_conj, hfs, hpot]
  -- the scale of the derivative
  set k := cornerDerivative q
  set m := cornerDeriv 0 (equivRealProdCLM.symm p)
  set c := Real.exp (Real.pi * q.2)
  have hkc : k = (c : ℂ) * η q := by
    have hw0 : ContactIndependence.halfPlanePoint q ≠ 0 := Complex.exp_ne_zero _
    have h1 : k = 2 * u q / (1 - u q ^ 2) := by
      show 2 * ContactIndependence.halfPlanePoint q /
        (ContactIndependence.halfPlanePoint q ^ 2 - 1) = _
      show _ = 2 * (ContactIndependence.halfPlanePoint q)⁻¹ /
        (1 - ((ContactIndependence.halfPlanePoint q)⁻¹) ^ 2)
      rw [← mul_div_mul_right (2 * (ContactIndependence.halfPlanePoint q)⁻¹)
        (1 - (ContactIndependence.halfPlanePoint q)⁻¹ ^ 2)
        (pow_ne_zero 2 hw0)]
      congr 1 <;> field_simp
    rw [h1, hη]
    simp only [show u q = (c : ℂ) * Complex.exp ((-(Real.pi * q.1) : ℝ) * I) from
      inv_halfPlanePoint q]
    ring
  have hη0 : η q ≠ 0 := by
    intro h
    exact cornerDerivative_ne_zero hq0 (show k = 0 by rw [hkc, h, mul_zero])
  have hkν : k * m = ν q := hkm
  have hmν : (η q)⁻¹ * ν q = (c : ℂ) * m := by
    rw [← hkν, hkc]
    field_simp
  have hfd : DifferentiableWithinAt ℝ f HeegaardFloer.strip p :=
    ((hf p hp).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin _ (isOpen_compl_singleton.mem_nhds hp.2))
  have hinv := congrArg Complex.re (inv_mul_cancel₀ hη0)
  have hinv' := congrArg Complex.im (inv_mul_cancel₀ hη0)
  simp only [Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im] at hinv hinv'
  have hv : v₀ q = c • (fderivWithin ℝ f HeegaardFloer.strip p (0, 1) - m.im •
      (GLUB.fibreDeriv Φ (γ (S q), f p)).inverse
        (GLUB.baseDeriv Φ (γ (S q), f p) (deriv γ (S q)))) := by
    have him : ((η q)⁻¹ * ν q).im = c * m.im := by rw [hmν]; simp
    simp only [v₀, bb, Function.comp_apply, him]
    rw [fderivWithin_comp_cornerPoint hq hq0 hfd, fderivWithin_comp_cornerPoint hq hq0 hfd]
    simp only [show cornerDerivative q = (c : ℂ) * η q from hkc, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    match_scalars
    · linear_combination (c : ℝ) * (-hinv')
    · linear_combination (c : ℝ) * hinv
    · ring
  refine ContinuousLinearMap.ext fun h => ?_
  simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.apply_apply, map_add,
    Punctured.cornerFactor_cornerFactor hsq, hkν, hv, map_smul]
  congr 1
  simp only [Punctured.cornerFactor_apply, hkc, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, smul_apply, ContinuousLinearMap.apply_apply, map_smul, hη]
  module

omit hJ in
/-- **The representative lies over the class** of the triangle of its map, when the family of
structures is, late at the three ends, the paths of the three vertices. -/
theorem isOverTriangle_triangleRep (hf : f ∈ triangleSections d) {R' : ℝ}
    (hab : Punctured.IsPuncturedCoeff {(0 : ℝ)} univ ρ R'
      (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
      (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K))
    {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hJab : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) Jab)
    (hJbc : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) Jbc)
    (hJac : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) Jac) {T₀ : ℝ}
    (hKab : ∀ q ∈ HeegaardFloer.strip, q.2 ≤ -T₀ → K (stripPoint q) = Jab q.1)
    (hKac : ∀ q ∈ HeegaardFloer.strip, T₀ ≤ q.2 → K (stripPoint q) = Jac q.1)
    (hKbc : ∀ q ∈ HeegaardFloer.strip, q.2 ≤ -T₀ → K (stripPoint (cornerPoint q)) = Jbc q.1)
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyTriangle Tα Tβ Tγ x y v u)
    (hmap : ∀ p ∈ ContactIndependence.triangleStrip,
      Φ (p, f p) = diskExtension u (stripPoint p)) :
    IsOverTriangle (triangleRep Φ K f) K
      (Quot.mk _ ⟨u, hu⟩ : TriangleClass Tα Tβ Tγ x y v) := by
  obtain ⟨-, hfs, hfe, hfc⟩ := mem_triangleTargets_iff.1 hf.1
  have hz : ∀ {t : ℝ}, t ≠ 0 → ((0 : ℝ), t) ∈ FloerAnalysis.triangleStrip := fun ht =>
    ⟨⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩, fun h => ht (congrArg Prod.snd (mem_singleton_iff.1 h))⟩
  refine ⟨⟨u, hu, rfl, fun p hp => (map_triangleRep p).trans (hmap p hp)⟩,
    fun p hp => frame_comp_coframe_triangleRep hc hsmall hp,
    contMDiffOn_triangleRep hc hfs hsmall, contDiffOn_potential_triangleRep hfs hsmall hab,
    fun t => ⟨?_, fun ht => ?_, fun ht => ?_⟩, ?_, ?_, ?_⟩
  · exact frame_image_triangleRep hc hsmall
      (p := ((1 : ℝ), t)) ⟨⟨⟨zero_le_one, le_rfl⟩, mem_univ _⟩, fun h => one_ne_zero
        (congrArg Prod.fst (mem_singleton_iff.1 h))⟩ (hf.2 t).2 (hc.edge_one t)
  · exact frame_image_triangleRep hc hsmall (hz ht.ne) (hf.2 t).1 (hc.edge_lower t ht)
  · exact frame_image_triangleRep hc hsmall (hz ht.ne') (hf.2 t).1 (hc.edge_upper t ht)
  · exact (ends_triangleRep hc hsmall hJab (σ := -1) (T₀ := T₀) (hfe (-1))
      (fun q hq h => hKab q hq (by simp at h; linarith))
      fun p hp h => hc.zero_neg p (hc.zero_mem hp) (by simp at h; linarith)).1
  · exact (ends_triangleRep hc hsmall hJac (σ := 1) (T₀ := T₀) (hfe 1)
      (fun q hq h => hKac q hq (by simpa using h))
      fun p hp h => hc.zero_pos p (hc.zero_mem hp) (by simpa using h)).1
  · exact (ends_cornerRep_triangleRep hc hsmall hJbc hfs hfc hKbc).1

omit hJ in
/-- **The constant family is continuous**: the structures settle at the three ends. -/
theorem isContinuousTriangleFamily_triangleRep (hf : f ∈ triangleSections d) {R' : ℝ}
    (hab : Punctured.IsPuncturedCoeff {(0 : ℝ)} univ ρ R'
      (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
      (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K))
    {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hJab : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) Jab)
    (hJbc : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) Jbc)
    (hJac : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) Jac) {T₀ : ℝ}
    (hKab : ∀ q ∈ HeegaardFloer.strip, q.2 ≤ -T₀ → K (stripPoint q) = Jab q.1)
    (hKac : ∀ q ∈ HeegaardFloer.strip, T₀ ≤ q.2 → K (stripPoint q) = Jac q.1)
    (hKbc : ∀ q ∈ HeegaardFloer.strip, q.2 ≤ -T₀ → K (stripPoint (cornerPoint q)) = Jbc q.1)
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyTriangle Tα Tβ Tγ x y v u)
    (hmap : ∀ p ∈ ContactIndependence.triangleStrip,
      Φ (p, f p) = diskExtension u (stripPoint p)) :
    IsContinuousTriangleFamily (fun _ => triangleRep Φ K f) (fun _ => K) x y v := by
  obtain ⟨-, hfs, hfe, hfc⟩ := mem_triangleTargets_iff.1 hf.1
  obtain ⟨-, a₁, h₁⟩ := ends_triangleRep hc hsmall hJab (σ := -1) (T₀ := T₀) (hfe (-1))
    (fun q hq h => hKab q hq (by simp at h; linarith))
    fun p hp h => hc.zero_neg p (hc.zero_mem hp) (by simp at h; linarith)
  obtain ⟨-, a₂, h₂⟩ := ends_triangleRep hc hsmall hJac (σ := 1) (T₀ := T₀) (hfe 1)
    (fun q hq h => hKac q hq (by simpa using h))
    fun p hp h => hc.zero_pos p (hc.zero_mem hp) (by simpa using h)
  obtain ⟨-, a₃, h₃⟩ := ends_cornerRep_triangleRep hc hsmall hJbc hfs hfc hKbc
  exact isContinuousTriangleFamily_const
    (isOverTriangle_triangleRep hc hsmall hf hab hJab hJbc hJac hKab hKac hKbc hu hmap)
    (hasUniformStructure_const_of_endLimit (e := id) h₁)
    (hasUniformStructure_const_of_endLimit (e := id) h₂)
    (hasUniformStructure_const_of_endLimit h₃)

end FarFloer.Signs
