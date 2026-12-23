/-
Right-hand sides and equations of a border of the strip read at the middle corner of the triangle.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.BorderNear
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.Fields

/-!
# Borders read at the middle corner, for any leading field

A border of the strip is read at the middle corner in the coordinates of the leading field there.
Its vectors are good right-hand sides of the triangle, which move continuously with the field,
and its equations evaluate on the triangle.

## Main definitions

* `FarFloer.Signs.cornerVector`, `FarFloer.Signs.cornerPull`: the maps of a border of the strip
  read at the middle corner.

## Main results

* `FarFloer.Signs.cornerVector_mem`: the vectors are good.
* `FarFloer.Signs.continuousOn_tgt_cornerVector`: they move continuously with the field.
* `FarFloer.Signs.cornerPull_form`: the equations are those of the triangle.
-/

open MeasureTheory Set Filter Topology
open HeegaardFloer hiding halfPlanePoint
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Orientation
open FarFloer.ContactIndependence (triangleStrip triangleWeight triangleTargets triangleForms
  cornerPoint cornerCoordinate cornerDerivative scaleBy cornerCoordinate_cornerPoint)
open FarFloer.ContactIndependence.TriangleOrientation (cornerBorder stripPointAtCorner)
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ}

/-- A right-hand side on the strip read at the middle corner of the triangle, in the coordinates
of the field `A` there, and cut off away from the corner. -/
def cornerVector (A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (T : ℝ)
    (v : ℝ × ℝ → Fin d → ℂ) : ℝ × ℝ → Fin d → ℂ :=
  triangleStrip.indicator fun p =>
    (Real.smoothTransition (-1 - (cornerCoordinate p).2) * triangleWeight p) •
      scaleBy (conj (cornerDerivative (cornerCoordinate p)))⁻¹ (A (stripPointAtCorner T p))
        (v (stripPointAtCorner T p))

/-- An unknown of the triangle read on the strip at the middle corner. -/
def cornerPull (T : ℝ) (ξ : ℝ × ℝ → Fin d → ℂ) : ℝ × ℝ → Fin d → ℂ :=
  fun q => ξ (cornerPoint (q.1, q.2 - 2 * T))

/-- A function on the strip with a limit at an end keeps it when translated. -/
theorem endLimit_translate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {l : ℝ → F} {σ : ℤˣ} (hf : ContDiffOn ℝ ∞ f strip) (h : EndLimit f l σ)
    (c : ℝ) : EndLimit (fun q => f (q.1, q.2 - c)) l σ :=
  endLimit_of_convergesAtEnd (R := 0)
    ((hf.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contDiffOn
      fun _ hp => ⟨hp.1, mem_univ _⟩).mono fun _ hq => hq.1)
    h.contDiffOn_limit (convergesAtEnd_translate h.convergesAtEnd c)

variable {A A' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {v : ℝ × ℝ → Fin d → ℂ} {T : ℝ}

/-- **The vectors read at the middle corner are good right-hand sides.** -/
theorem cornerVector_mem {a : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hA : ContDiffOn ℝ ∞ A strip)
    (hAl : EndLimit A a (-1)) (hv : v ∈ stripTargets d) (T : ℝ) :
    cornerVector A T v ∈ triangleTargets d := by
  set g : ℝ × ℝ → Fin d → ℂ := fun p =>
    (Real.smoothTransition (-1 - (cornerCoordinate p).2) * triangleWeight p) •
      scaleBy (conj (cornerDerivative (cornerCoordinate p)))⁻¹ (A (stripPointAtCorner T p))
        (v (stripPointAtCorner T p)) with hgdef
  show triangleStrip.indicator g ∈ triangleTargets d
  have hzero : ∀ p, -1 ≤ (cornerCoordinate p).2 → g p = 0 := fun p h => by
    simp [hgdef, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 h)]
  obtain ⟨B, hB⟩ := exists_abs_snd_cornerPoint_le
  refine mem_triangleTargets_iff.2 ⟨fun p hp => indicator_of_notMem hp _, ?_, fun σ => ?_, ?_⟩
  · intro p hp
    refine ContDiffWithinAt.congr (f := g) ?_ (fun x hx => indicator_of_mem hx _)
      (indicator_of_mem hp _)
    rcases lt_or_ge p.1 (1 / 2) with hs | hs
    · set S := triangleStrip ∩ {x : ℝ × ℝ | x.1 < 1 / 2}
      have hS : S ∈ 𝓝[triangleStrip] p := inter_mem_nhdsWithin _
        ((isOpen_Iio.preimage continuous_fst).mem_nhds hs)
      have hq : ∀ x ∈ S, (cornerCoordinate x).2 < 0 :=
        fun x hx => (cornerCoordinate_mem hx.1 hx.2).2
      have hk : ContDiffOn ℝ ∞ (fun x => (conj (cornerDerivative (cornerCoordinate x)))⁻¹) S :=
        (Complex.conjCLE.contDiff.comp_contDiffOn
          (contDiffOn_cornerDerivative.comp contDiffOn_cornerCoordinate hq)).inv
            fun x hx => by simpa using cornerDerivative_ne_zero (hq x hx)
      have hm : MapsTo (stripPointAtCorner T) S strip :=
        fun x hx => ⟨(cornerCoordinate_mem hx.1 hx.2).1.1, mem_univ _⟩
      have hst : ContDiffOn ℝ ∞ (stripPointAtCorner T) S :=
        (contDiff_fst.comp_contDiffOn contDiffOn_cornerCoordinate).prodMk
          ((contDiff_snd.comp_contDiffOn contDiffOn_cornerCoordinate).add contDiffOn_const)
      have hρ : ContDiffOn ℝ ∞ triangleWeight S := fun x hx =>
        (contDiffAt_triangleWeight hx.1.2).contDiffWithinAt
      have hsc : ContDiffOn ℝ ∞ (fun x => scaleBy
          (conj (cornerDerivative (cornerCoordinate x)))⁻¹ (A (stripPointAtCorner T x))) S :=
        ((Complex.reCLM.contDiff.comp_contDiffOn hk).smul contDiffOn_const).add
          ((Complex.imCLM.contDiff.comp_contDiffOn hk).smul (hA.comp hst hm))
      have hg : ContDiffOn ℝ ∞ g S :=
        ((Real.smoothTransition.contDiff.comp_contDiffOn ((contDiffOn_const (c := (-1 : ℝ))).sub
          (contDiff_snd.comp_contDiffOn contDiffOn_cornerCoordinate))).mul hρ).smul
            (hsc.clm_apply (hv.2.1.comp hst hm))
      exact (hg p (mem_of_mem_nhdsWithin hp hS)).mono_of_mem_nhdsWithin hS
    · refine (contDiffWithinAt_const (c := (0 : Fin d → ℂ))).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [eventually_neg_one_le_of_half_le hp hs] with x hx
        exact hzero x hx
      · exact hzero p ((eventually_neg_one_le_of_half_le hp hs).self_of_nhdsWithin hp)
  · refine (EndLimit.const 0 σ).congr (T₀ := |B| + 1) fun p hp ht => ?_
    have hp2 : |B| + 1 ≤ |p.2| := ht.trans (by
      rw [← abs_of_nonneg ((abs_nonneg B).trans (by linarith) : (0 : ℝ) ≤ ((σ : ℤ) : ℝ) * p.2),
        abs_mul, abs_coe_units, one_mul])
    by_cases hpt : p ∈ triangleStrip
    swap
    · rw [indicator_of_notMem hpt]
    rw [indicator_of_mem hpt, hzero]
    by_contra h
    obtain ⟨e, hq⟩ := cornerPoint_of_lt_neg_one hpt (not_le.1 h)
    have := hB _ hq (not_le.1 h).le
    rw [e] at this
    linarith [le_abs_self B]
  · obtain ⟨l, -, hm, -⟩ := exists_endLimit_cornerFactor
    have hmc := hm.comp_contDiff (Φ := fun z : ℂ => conj z) Complex.conjCLE.contDiff
    have hA' := endLimit_translate hA hAl (-(2 * T))
    have hv' : EndLimit (fun q => v (q.1, q.2 - -(2 * T))) (fun _ => 0) (-1) := by
      refine endLimit_translate hv.2.1 (endLimit_of_convergesAtEnd (R := 0)
        (hv.2.1.mono fun q hq => hq.1) contDiffOn_const fun n => ?_) _
      obtain ⟨k, hk, C, hC⟩ := hv.2.2 n
      exact ⟨k, hk, C, 0, fun q hq _ => by simpa using hC q hq⟩
    refine (((hmc.prodMk (hA'.prodMk hv')).comp_contDiff
      (Φ := fun a : ℂ × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) × (Fin d → ℂ) =>
        a.1.re • a.2.2 + a.1.im • a.2.1 a.2.2)
      (((Complex.reCLM.contDiff.comp contDiff_fst).smul (contDiff_snd.comp contDiff_snd)).add
        ((Complex.imCLM.contDiff.comp contDiff_fst).smul
          ((contDiff_fst.comp contDiff_snd).clm_apply (contDiff_snd.comp contDiff_snd))))).congr
        (T₀ := 3) fun q hq ht => ?_).congr_limit fun _ _ => by simp
    have hq3 : q.2 ≤ -3 := by simp at ht; linarith
    have hq0 : q.2 < 0 := by linarith
    rw [Function.comp_apply, indicator_of_mem (cornerPoint_mem hq hq0).1]
    simp only [hgdef, stripPointAtCorner, cornerCoordinate_cornerPoint hq0 hq.1,
      Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ -1 - q.2 by linarith), one_mul,
      sub_neg_eq_add]
    simp [scaleBy, map_div₀, Complex.div_re, Complex.div_im, Complex.inv_re, Complex.inv_im,
      smul_add, smul_smul, Complex.normSq_conj]
    module

/-- The lead of a representative for a smooth path gives good vectors. -/
theorem cornerVector_lead_mem {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X} {φ : WhitneyClass Tα Tβ x y}
    {r' : StripRep d X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hr : r'.IsOver φ) (hv : v ∈ stripTargets d)
    (T : ℝ) : cornerVector (lead r' J) T v ∈ triangleTargets d := by
  obtain ⟨l, -, -, h⟩ := exists_endLimit_lead hJ hr hr.2.2.2.2.2.1
  exact cornerVector_mem ((hasUniformDerivBounds_coefficients hr hJ).1.1 ()) h hv T

/-- The vectors for two fields differ by at most the distance of the fields times those for the
field `i`. -/
theorem norm_cornerVector_sub_le {C : ℝ} (hC : ∀ q ∈ strip, ‖A q - A' q‖ ≤ C) (T : ℝ)
    (v : ℝ × ℝ → Fin d → ℂ) (p : ℝ × ℝ) :
    ‖cornerVector A T v p - cornerVector A' T v p‖ ≤
      C * ‖cornerVector (fun _ => Gauge.mulI d) T v p‖ := by
  by_cases hp : p ∈ triangleStrip
  swap
  · simp [cornerVector, indicator_of_notMem hp]
  simp only [cornerVector, indicator_of_mem hp]
  by_cases h : -1 ≤ (cornerCoordinate p).2
  · simp [Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 h)]
  set q := stripPointAtCorner T p
  have hq : q ∈ strip := ⟨(cornerPoint_of_lt_neg_one hp (not_le.1 h)).2.1, mem_univ _⟩
  set z := (conj (cornerDerivative (cornerCoordinate p)))⁻¹
  have e : scaleBy z (A q) (v q) - scaleBy z (A' q) (v q) = z.im • (A q - A' q) (v q) := by
    simp [scaleBy, smul_sub]
  rw [← smul_sub, e, norm_smul, norm_smul, norm_smul, scaleBy_mulI_apply, norm_smul,
    Real.norm_eq_abs z.im]
  have h1 : |z.im| * ‖(A q - A' q) (v q)‖ ≤ C * (‖z‖ * ‖v q‖) :=
    (mul_le_mul (Complex.abs_im_le_norm z) (((A q - A' q).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hC q hq) (norm_nonneg _))) (norm_nonneg _)
        (norm_nonneg _)).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans_eq (by ring)

/-- **The vectors move continuously with the field.** -/
theorem continuousOn_tgt_cornerVector {A : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {K : Set ℝ} {e : ℝ → TriangleE d} (hA : IsSupContinuous A K) (hv : v ∈ stripTargets d)
    (hm : ∀ τ ∈ K, cornerVector (A τ) T v ∈ triangleTargetSubmodule d)
    (he : ∀ τ ∈ K, ∀ h : cornerVector (A τ) T v ∈ triangleTargetSubmodule d,
      e τ = (triangleSpaces d).tgt ⟨_, h⟩) :
    ContinuousOn e K := by
  have hi : cornerVector (fun _ => Gauge.mulI d) T v ∈ triangleTargetSubmodule d :=
    cornerVector_mem contDiffOn_const (EndLimit.const _ _) hv T
  set F : TriangleE d := (triangleSpaces d).tgt ⟨_, hi⟩
  refine fun τ₀ hτ₀ => Metric.continuousWithinAt_iff'.2 fun ε hε => ?_
  filter_upwards [hA τ₀ hτ₀ _ (show 0 < ε / (‖F‖ + 1) by positivity), self_mem_nhdsWithin]
    with τ hτ hτK
  rw [he τ hτK (hm τ hτK), he τ₀ hτ₀ (hm τ₀ hτ₀), dist_eq_norm]
  refine (Lp.norm_le_mul_norm_of_ae_le_mul (c := ε / (‖F‖ + 1)) (g := F) ?_).trans_lt ?_
  · filter_upwards [Lp.coeFn_sub ((triangleSpaces d).tgt ⟨_, hm τ hτK⟩)
      ((triangleSpaces d).tgt ⟨_, hm τ₀ hτ₀⟩),
      triangleTargetEmb_ae_eq (p := 4) four_ne_top ⟨_, hm τ hτK⟩,
      triangleTargetEmb_ae_eq (p := 4) four_ne_top ⟨_, hm τ₀ hτ₀⟩,
      triangleTargetEmb_ae_eq (p := 4) four_ne_top ⟨_, hi⟩] with p h₁ h₂ h₃ h₄
    rw [h₁, Pi.sub_apply]
    change ‖(triangleTargetEmb four_ne_top ⟨_, hm τ hτK⟩ : TriangleE d) p -
        (triangleTargetEmb four_ne_top ⟨_, hm τ₀ hτ₀⟩ : TriangleE d) p‖ ≤
      ε / (‖F‖ + 1) * ‖(triangleTargetEmb four_ne_top ⟨_, hi⟩ : TriangleE d) p‖
    rw [h₂, h₃, h₄, ← smul_sub, norm_smul, norm_smul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (norm_cornerVector_sub_le hτ T v p) (norm_nonneg _)
  · calc ε / (‖F‖ + 1) * ‖F‖ < ε / (‖F‖ + 1) * (‖F‖ + 1) :=
          mul_lt_mul_of_pos_left (lt_add_one _) (by positivity)
      _ = ε := by field_simp

/-- **An equation of the strip read at the middle corner** is one of the triangle, given by the
evaluation at the image of its point. -/
theorem cornerPull_form {y : ℝ × ℝ} (hy : y ∈ strip) (hT : y.2 < 2 * T)
    (ℓ : (Fin d → ℂ) →L[ℝ] ℝ) :
    (fun ξ => ℓ (cornerPull T ξ y)) ∈ triangleForms d ∧
      ∀ u : triangleSectionSubmodule d, ℓ (cornerPull T u y) =
        ℓ.comp (triangleEval two_lt_four four_ne_top (cornerPoint (y.1, y.2 - 2 * T)))
          ((triangleSpaces d).emb u) := by
  refine ⟨⟨_, ℓ, (cornerPoint_mem (q := (y.1, y.2 - 2 * T)) ⟨hy.1, mem_univ _⟩
    (show y.2 - 2 * T < 0 by linarith)).1, rfl⟩, fun u => ?_⟩
  rw [ContinuousLinearMap.comp_apply, triangleEval_apply]
  exact congrArg ℓ (congrFun (rep_triangleSectionEmb two_lt_four four_ne_top u) _).symm

end FarFloer.Signs
