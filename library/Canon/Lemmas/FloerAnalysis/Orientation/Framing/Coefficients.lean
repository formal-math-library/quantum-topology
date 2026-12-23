/-
The coefficients of the operator of a representative over a class of Whitney disks.
-/
import Canon.Lemmas.Analysis.EndomorphismInverse
import Canon.Lemmas.FloerAnalysis.CONT.PathCoefficients
import Canon.Lemmas.FloerAnalysis.GLUB.ChartEquation
import Canon.Lemmas.FloerAnalysis.Orientation.FrameChange
import Canon.Lemmas.FloerAnalysis.Orientation.Model.DecayCalculus
import Canon.Lemmas.FloerAnalysis.REG.StripDisc
import Canon.Lemmas.FloerAnalysis.Transverse.StripBounds

/-!
# Coefficients of the operators of representatives

The map of a representative over a class is a disk that is smooth up to the edges with exponential
ends.  The two coefficients of its operator, the almost complex structure read in the frame and
the potential, are smooth on the strip with bounded derivatives of all orders.

## Main definitions

* `FloerAnalysis.Orientation.lead r J`: the almost complex structure read in the frame.

## Main results

* `FloerAnalysis.Orientation.exists_disc_of_isOver`: the disk.
* `FloerAnalysis.Orientation.hasUniformDerivBounds_coefficients`: the bounds.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer HeegaardFloer.PathCoefficients

noncomputable section

namespace FloerAnalysis.Orientation


variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Bounded derivatives are uniform bounds for one map. -/
theorem HasBoundedDeriv.uniform {f : ℝ × ℝ → F} {s : Set (ℝ × ℝ)} (hf : HasBoundedDeriv f s) :
    HasUniformDerivBounds ⊤ (fun _ : Unit => f) s :=
  ⟨fun _ => hf.1.of_le le_rfl, fun n _ => (hf.2 n).imp fun _ hC _ => hC⟩

/-- Uniform bounds for one map are bounded derivatives. -/
theorem hasBoundedDeriv_of_uniform {f : ℝ × ℝ → F} {s : Set (ℝ × ℝ)}
    (hf : HasUniformDerivBounds ⊤ (fun _ : Unit => f) s) : HasBoundedDeriv f s :=
  ⟨(hf.1 ()).of_le le_rfl, fun n => (hf.2 n le_top).imp fun _ hC => hC ()⟩

/-- A map that is smooth far out at an end and converges there with all derivatives to a smooth
function of `s` has bounded derivatives far out. -/
theorem exists_hasBoundedDeriv_of_convergesAtEnd {f : ℝ × ℝ → F} {l : ℝ → F} {σ : ℤˣ} {R₀ : ℝ}
    (hf : ∀ p ∈ endRegion σ R₀, ContDiffWithinAt ℝ ∞ f strip p) (hl : ContDiffOn ℝ ∞ l (Icc 0 1))
    (hlim : ConvergesAtEnd f l σ) :
    ∀ n : ℕ, ∃ R C : ℝ, ∀ p ∈ endRegion σ (max R R₀), ‖iteratedFDerivWithin ℝ n f strip p‖ ≤ C := by
  intro n
  have hL := Transverse.hasUniformDerivBounds_comp_fst hl
  obtain ⟨δ, hδ, C, R, hC⟩ := hlim n
  obtain ⟨C', hC'⟩ := hL.2 n le_top
  refine ⟨R, |C| + C', fun p hp => ?_⟩
  have hpR : max R R₀ < ((σ : ℤ) : ℝ) * p.2 := hp.2
  have hF := (hf p ⟨hp.1, show R₀ < _ from (le_max_right _ _).trans_lt hpR⟩).of_le
    (show (n : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)
  have hG := (((hL.1 ()).of_le le_rfl : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => l q.1) strip) p hp.1).of_le
    (show (n : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)
  have hsub := iteratedFDerivWithin_add_apply (f := fun q => f q - l q.1)
    (g := fun q : ℝ × ℝ => l q.1) (hF.sub hG) hG uniqueDiffOn_strip hp.1
  rw [show ((fun q => f q - l q.1) + fun q : ℝ × ℝ => l q.1) = f from
    funext fun q => sub_add_cancel _ _] at hsub
  rw [hsub]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hC' () p hp.1))
  refine (hC p hp.1 ((le_max_left _ _).trans hpR.le)).trans
    ((mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_nonneg _)).trans ?_)
  exact mul_le_of_le_one_right (abs_nonneg C)
    (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg p.2]))

/-- A map that is smooth far out at an end, converging there to a smooth function of `s`, has
bounded derivatives on the part of the strip beyond any such time. -/
theorem hasBoundedDeriv_endRegion {f : ℝ × ℝ → F} {l : ℝ → F} {σ : ℤˣ} {R₀ : ℝ}
    (hf : ∀ p ∈ endRegion σ R₀, ContDiffWithinAt ℝ ∞ f strip p) (hl : ContDiffOn ℝ ∞ l (Icc 0 1))
    (hlim : ConvergesAtEnd f l σ) {R₁ : ℝ} (hR : R₀ < R₁) :
    HasBoundedDeriv f (endRegion σ R₁) := by
  have hsub : endRegion σ R₁ ⊆ endRegion σ R₀ := fun p hp => ⟨hp.1, show R₀ < _ from hR.trans hp.2⟩
  refine ⟨fun p hp => (hf p (hsub hp)).mono inter_subset_left, fun n => ?_⟩
  obtain ⟨R, C, hC⟩ := exists_hasBoundedDeriv_of_convergesAtEnd hf hl hlim n
  set S : Set (ℝ × ℝ) := (Icc (0 : ℝ) 1 ×ˢ Icc (-(|R| + |R₁| + |R₀|)) (|R| + |R₁| + |R₀|)) ∩
    {p | R₁ ≤ ((σ : ℤ) : ℝ) * p.2} with hS
  have hSsub : S ⊆ endRegion σ R₀ := fun p hp =>
    ⟨⟨hp.1.1, mem_univ _⟩, show R₀ < _ from hR.trans_le hp.2⟩
  have hScp : IsCompact S := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_const (continuous_const.mul continuous_snd))
  obtain ⟨C', hC'⟩ := hScp.exists_bound_of_continuousOn
    (f := iteratedFDerivWithin ℝ n f strip) fun q hq =>
      ((hf q (hSsub hq)).continuousWithinAt_iteratedFDerivWithin uniqueDiffOn_strip
        (by exact_mod_cast le_top) (hSsub hq).1).mono fun w hw => ⟨hw.1.1, mem_univ _⟩
  refine ⟨max C C', fun p hp => ?_⟩
  rw [iteratedFDerivWithin_endRegion hp]
  by_cases h : max R R₀ < ((σ : ℤ) : ℝ) * p.2
  · exact (hC p ⟨hp.1, h⟩).trans (le_max_left _ _)
  · refine (hC' p ⟨⟨hp.1.1, ?_⟩, show R₁ ≤ _ from le_of_lt hp.2⟩).trans (le_max_right _ _)
    have h1 : R₁ < ((σ : ℤ) : ℝ) * p.2 := hp.2
    have h2 := not_lt.1 h
    have h4 : max R R₀ ≤ |R| + |R₀| :=
      max_le ((le_abs_self R).trans (le_add_of_nonneg_right (abs_nonneg _)))
        ((le_abs_self R₀).trans (le_add_of_nonneg_left (abs_nonneg _)))
    rcases Int.units_eq_one_or σ with rfl | rfl <;>
      simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul, neg_mul]
        at h1 h2 <;>
      constructor <;> linarith [abs_nonneg R, abs_nonneg R₀, neg_abs_le R₁, abs_nonneg R₁]

/-- Bounds at an end, read in the half strip. -/
theorem hasBoundedDerivs_comp_endMap {f : ℝ × ℝ → F} {σ : ℤˣ} {R T : ℝ}
    (hf : HasBoundedDeriv f (endRegion σ R)) (hT : R < T) :
    HasBoundedDerivs (f ∘ Transverse.endMap σ) T := by
  have hE : ∀ p ∈ endRegion 1 R, Transverse.endMap σ p ∈ endRegion σ R := by
    intro p hp
    refine ⟨Transverse.endMap_mem_strip σ hp.1, ?_⟩
    show R < ((σ : ℤ) : ℝ) * (Transverse.endMap σ p).2
    have h : R < ((1 : ℤˣ) : ℤ) * p.2 := hp.2
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simpa [Transverse.endMap_apply] using h
  have hsub : halfStrip T ⊆ endRegion 1 R := fun p hp =>
    ⟨⟨hp.1, mem_univ _⟩, by show R < ((1 : ℤˣ) : ℤ) * p.2; simpa using hT.trans_le hp.2⟩
  have hg : ContDiffOn ℝ ∞ (f ∘ Transverse.endMap σ) (endRegion 1 R) :=
    hf.1.comp (Transverse.endMap σ).toContinuousLinearEquiv.contDiff.contDiffOn hE
  refine ⟨hg.mono hsub, fun n => ?_⟩
  obtain ⟨C, hC⟩ := hf.2 n
  refine ⟨C, fun p hp => ?_⟩
  rw [iteratedFDerivWithin_subset hsub (uniqueDiffOn_halfStrip T) (uniqueDiffOn_endRegion _ _)
    (hg.of_le (by exact_mod_cast le_top)) hp, iteratedFDerivWithin_endRegion (hsub hp),
    Transverse.norm_iteratedFDerivWithin_endMap f σ n (hsub hp).1,
    ← iteratedFDerivWithin_endRegion (hE p (hsub hp))]
  exact hC _ (hE p (hsub hp))

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The almost complex structure along the map, read in the frame. -/
def lead (r : StripRep d X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (p : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  (r.coframe p).comp ((GLUB.flatPath J p.1 (r.map p)).comp (r.frame p))

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X}
  {φ : WhitneyClass Tα Tβ x y} {r : StripRep d X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- The lead squares to minus one. -/
theorem lead_lead (hr : r.IsOver φ) (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) {p : ℝ × ℝ}
    (hp : p ∈ strip) (v : Fin d → ℂ) : lead r J p (lead r J p v) = -v := by
  have h1 := DFunLike.congr_fun (hr.2.1 p hp).1 (GLUB.flatPath J p.1 (r.map p) (r.frame p v))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
  simp only [lead, ContinuousLinearMap.comp_apply, h1]
  rw [show GLUB.flatPath J p.1 (r.map p) (GLUB.flatPath J p.1 (r.map p) (r.frame p v)) =
    -r.frame p v from hJ.1 p.1 hp.1 (r.map p) (r.frame p v), map_neg]
  exact congrArg Neg.neg (DFunLike.congr_fun (hr.2.1 p hp).2 v)

/-- The lead is the coefficient of the path in a chart, conjugated by the frame read there. -/
theorem lead_eq_chart (hr : r.IsOver φ) {z : X} {p : ℝ × ℝ} (hp : p ∈ strip)
    (hz : r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) :
    lead r J p = Ring.inverse (r.frameInChart z p) *
      coefficients J z (p.1, extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map p)) * r.frameInChart z p := by
  have hu := frameInChart_inverse (hr.2.1 p hp) hz
  suffices h : r.frameInChart z p * lead r J p =
      coefficients J z (p.1, extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map p)) * r.frameInChart z p by
    rw [mul_assoc, ← h, ← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
  set e := extChartAt 𝓘(ℝ, Fin d → ℂ) z with he
  have hl : e.symm (e (r.map p)) = r.map p := e.left_inv hz
  have hinv := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓘(ℝ, Fin d → ℂ)) hz
  rw [show range (𝓘(ℝ, Fin d → ℂ) : (Fin d → ℂ) → (Fin d → ℂ)) = univ by simp,
    mfderivWithin_univ] at hinv
  ext v : 1
  have h1 := DFunLike.congr_fun (hr.2.1 p hp).1 (GLUB.flatPath J p.1 (r.map p) (r.frame p v))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
  have h2 := DFunLike.congr_fun hinv (r.frame p v)
  set D : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) e (r.map p) with hD
  set D' : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) e.symm (e (r.map p)) with hD'
  have hc : coefficients J z (p.1, e (r.map p)) =
      D.comp ((GLUB.flatPath J p.1 (r.map p)).comp D') := by
    rw [hD, hD']
    simp only [coefficients]
    rw [hl]
    rfl
  rw [hc]
  show D (r.frame p (r.coframe p (GLUB.flatPath J p.1 (r.map p) (r.frame p v)))) =
    D (GLUB.flatPath J p.1 (r.map p) (D' (D (r.frame p v))))
  rw [h1, show D' (D (r.frame p v)) = r.frame p v from h2]

/-- The map of a representative over a class is smooth on the strip. -/
theorem contMDiffOn_map (hr : r.IsOver φ) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ r.map strip :=
  ((Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, Fin d → ℂ) : X → Type _)).comp_contMDiffOn
    hr.2.2.1).comp (f := fun q : ℝ × ℝ => (q, (0 : Fin d → ℂ)))
      (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn fun _ hq => ⟨hq, mem_univ _⟩

/-- At an end the map, read in the chart there less the limit, is smooth, has bounded derivatives
and decays. -/
theorem exists_map_end (hr : r.IsOver φ) {z : X} {σ : ℤˣ} (he : r.HasEnd z σ) :
    ∃ R : ℝ, (∀ p ∈ endRegion σ R, r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) ∧
      HasBoundedDeriv (fun p => extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map p)) (endRegion σ R) ∧
      ∃ δ > 0, ∃ C : ℝ, ∀ p ∈ endRegion σ R,
        ‖extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map p) - extChartAt 𝓘(ℝ, Fin d → ℂ) z z‖ ≤
          C * Real.exp (-δ * |p.2|) := by
  obtain ⟨l, l', -, -, ⟨R₀, hR₀⟩, hc, -, -⟩ := he
  have hsrc : ∀ p ∈ endRegion σ R₀, r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source :=
    fun p hp => hR₀ p hp.1 (le_of_lt hp.2)
  have hsm : ∀ p ∈ endRegion σ R₀,
      ContDiffWithinAt ℝ ∞ (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map q)) strip p := fun p hp =>
    contMDiffWithinAt_iff_contDiffWithinAt.1
      ((contMDiffAt_extChartAt'
        (by simpa [extChartAt_source] using hsrc p hp)).comp_contMDiffWithinAt
        p (contMDiffOn_map hr p hp.1))
  obtain ⟨δ, hδ, C, R, hC⟩ := hc 0
  refine ⟨max (R₀ + 1) R, fun p hp => hsrc p ⟨hp.1, show R₀ < _ from
    (lt_add_one R₀).trans ((le_max_left _ R).trans_lt hp.2)⟩,
    hasBoundedDeriv_endRegion hsm contDiffOn_const hc
      ((lt_add_one R₀).trans_le (le_max_left _ _)), δ, hδ, C, fun p hp => ?_⟩
  have h := hC p hp.1 ((le_max_right _ _).trans (le_of_lt hp.2))
  rwa [norm_iteratedFDerivWithin_zero] at h

/-- **The disk.**  The map of a representative over a class is the strip form of a disk of the
class that is smooth up to the boundary with exponential ends. -/
theorem exists_disc_of_isOver (hr : r.IsOver φ) :
    ∃ u : C(Metric.closedBall (0 : ℂ) 1, X), ∃ h : IsWhitneyDisk Tα Tβ x y u,
      Quot.mk _ ⟨u, h⟩ = φ ∧ (∀ p ∈ strip, r.map p = stripForm u p) ∧
      IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u ∧ HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y := by
  obtain ⟨u, h, hφ, hu⟩ := hr.1
  have hform : ∀ p ∈ strip, r.map p = stripForm u p := fun p hp => by
    rw [hu p hp, stripForm, HeegaardFloer.stripPoint, HeegaardFloer.stripMap]
    ring_nf
  refine ⟨u, h, hφ, hform, StripDisc.isSmoothUpToBoundary_of_stripForm
    ((contMDiffOn_map hr).congr fun p hp => (hform p hp).symm), ?_⟩
  have key : ∀ {σ : ℤˣ} {z : X}, r.HasEnd z σ →
      ConvergesExponentially 𝓘(ℝ, Fin d → ℂ)
        (fun q => stripForm u (q.1, ((σ : ℤ) : ℝ) * q.2)) z := by
    intro σ z he
    obtain ⟨R, hsrc, hb, δ, hδ, C, hC⟩ := exists_map_end hr he
    set e := extChartAt 𝓘(ℝ, Fin d → ℂ) z
    set c := e z
    set T := max (R + 1) 0
    have hRT : R < T := (lt_add_one R).trans_le (le_max_left _ _)
    have hmem : ∀ q ∈ halfStrip T, Transverse.endMap σ q ∈ endRegion σ R := fun q hq => by
      refine ⟨Transverse.endMap_mem_strip σ ⟨hq.1, mem_univ _⟩, ?_⟩
      show R < ((σ : ℤ) : ℝ) * (Transverse.endMap σ q).2
      rcases Int.units_eq_one_or σ with rfl | rfl <;>
        simpa [Transverse.endMap_apply] using hRT.trans_le hq.2
    have heq : EqOn (fun q => e (stripForm u (q.1, ((σ : ℤ) : ℝ) * q.2)))
        ((fun p => e (r.map p)) ∘ Transverse.endMap σ) (halfStrip T) := fun q hq => by
      simp only [Function.comp_apply, hform _ (hmem q hq).1]
      rw [Transverse.endMap_apply]
    have hbd : HasBoundedDerivs ((fun p => e (r.map p) - c) ∘ Transverse.endMap σ) T :=
      hasBoundedDerivs_comp_endMap
        (hasBoundedDeriv_of_uniform (hb.uniform.sub
          (HasUniformDerivBounds.of_const (c := fun _ : Unit => c) (C := ‖c‖) fun _ => le_rfl)
          (uniqueDiffOn_endRegion _ _))) hRT
    have hdec : ∀ q ∈ halfStrip T, ‖((fun p => e (r.map p) - c) ∘ Transverse.endMap σ) q‖ ≤
        |C| * Real.exp (-δ * (q.2 - T)) := fun q hq => by
      have ht : 0 ≤ q.2 := (le_max_right _ _).trans hq.2
      refine (hC _ (hmem q hq)).trans ((mul_le_mul_of_nonneg_right (le_abs_self C)
        (Real.exp_nonneg _)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
          (abs_nonneg C)))
      have : |(Transverse.endMap σ q).2| = q.2 := by
        rcases Int.units_eq_one_or σ with rfl | rfl <;>
          simp [Transverse.endMap_apply, abs_of_nonneg ht]
      rw [this]
      nlinarith [le_max_right (R + 1) (0 : ℝ)]
    obtain ⟨δ', hδ', hrate⟩ := exists_rate_forall_iteratedFDerivWithin_le hbd hδ hdec
    refine ⟨δ', hδ', T, fun q hq => ?_, ?_, fun n => ?_⟩
    · have h := hsrc _ (hmem q hq)
      rw [Transverse.endMap_apply, hform (q.1, ((σ : ℤ) : ℝ) * q.2) ⟨hq.1, mem_univ _⟩] at h
      exact h
    · exact ((hasBoundedDerivs_comp_endMap hb hRT).1).congr heq
    · obtain ⟨D, hD⟩ := hrate n
      refine ⟨D, fun q hq => ?_⟩
      rw [iteratedFDerivWithin_congr (f := (fun p => e (r.map p) - c) ∘ Transverse.endMap σ)
        (fun w hw => congrArg (· - c) (heq hw)) hq]
      exact hD q hq
  obtain ⟨-, -, -, -, -, hx, hy⟩ := hr
  refine ⟨?_, ?_⟩
  · simpa using key hx
  · simpa using key hy

/-- **The coefficients.**  The lead and the potential have bounded derivatives of all orders. -/
theorem hasUniformDerivBounds_coefficients (hr : r.IsOver φ)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) :
    HasUniformDerivBounds ⊤ (fun _ : Unit => lead r J) strip ∧
      HasUniformDerivBounds ⊤ (fun _ : Unit => r.potential) strip := by
  have hcoef := (isAlmostComplexPath_iff_contDiffOn_coefficients.1 hJ).2
  have hAs : ContDiffOn ℝ ∞ (lead r J) strip := by
    intro p hp
    set z := r.map p
    obtain ⟨hF, hev⟩ := contDiffWithinAt_frameInChart hr hp (mem_extChartAt_source z)
    obtain ⟨u, hu⟩ := frameInChart_inverse (hr.2.1 p hp) (mem_extChartAt_source z)
    have hi : ContDiffWithinAt ℝ ∞ (fun q => Ring.inverse (r.frameInChart z q)) strip p :=
      (hu ▸ u.contDiffAt_ringInverse : ContDiffAt ℝ ∞ Ring.inverse (r.frameInChart z p))
        |>.comp_contDiffWithinAt p hF
    have hg : ContDiffWithinAt ℝ ∞
        (fun q : ℝ × ℝ => (q.1, extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map q))) strip p :=
      contDiffWithinAt_fst.prodMk (contMDiffWithinAt_iff_contDiffWithinAt.1
        (contMDiffAt_extChartAt.comp_contMDiffWithinAt p (contMDiffOn_map hr p hp)))
    have hC : ContDiffWithinAt ℝ ∞
        (fun q : ℝ × ℝ => coefficients J z (q.1, extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map q)))
          strip p := by
      refine (hcoef z _ ⟨hp.1, mem_extChartAt_target z⟩).comp_of_preimage_mem_nhdsWithin p hg ?_
      filter_upwards [hev, self_mem_nhdsWithin] with q hq hqs
      exact ⟨hqs.1, (extChartAt 𝓘(ℝ, Fin d → ℂ) z).map_source hq⟩
    refine ((hi.clm_comp hC).clm_comp hF).congr_of_eventuallyEq ?_ (lead_eq_chart hr hp
      (mem_extChartAt_source z))
    filter_upwards [hev, self_mem_nhdsWithin] with q hq hqs using lead_eq_chart hr hqs hq
  have key : ∀ (z : X) (σ : ℤˣ), r.HasEnd z σ → ∃ R, HasBoundedDeriv (lead r J) (endRegion σ R) ∧
      HasBoundedDeriv r.potential (endRegion σ R) := by
    intro z σ he
    obtain ⟨R₁, hsrc, hb, δ, hδ, C, hC⟩ := exists_map_end hr he
    obtain ⟨l, l', hinv, hls, hsrc₀, hc, hfr, hpot⟩ := he
    obtain ⟨R₂, -, hbF, K, hK, hKu, hKm⟩ := exists_hasBoundedDeriv_end hr
      ⟨l, l', hinv, hls, hsrc₀, hc, hfr, hpot⟩ ⟨l, hls, hfr⟩
    set e := extChartAt 𝓘(ℝ, Fin d → ℂ) z
    set c := e z
    obtain ⟨ρ, hρ, hρt⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      ((isOpen_extChartAt_target (I := 𝓘(ℝ, Fin d → ℂ)) z).mem_nhds (mem_extChartAt_target z))
    obtain ⟨R₃, hR₃⟩ : ∃ R₃ : ℝ, ∀ p ∈ endRegion σ (max R₁ R₃), ‖e (r.map p) - c‖ < ρ := by
      obtain ⟨M, hM⟩ := eventually_atTop.1 ((show Tendsto (fun t => |C| * Real.exp (-δ * t)) atTop
        (𝓝 0) by simpa using (Real.tendsto_exp_atBot.comp
          ((tendsto_id (α := ℝ)).const_mul_atTop_of_neg
            (neg_neg_of_pos hδ))).const_mul |C|).eventually
            (gt_mem_nhds hρ))
      refine ⟨M, fun p hp => ?_⟩
      have hp2 : max R₁ M < ((σ : ℤ) : ℝ) * p.2 := hp.2
      have habs : ((σ : ℤ) : ℝ) * p.2 ≤ |p.2| := by
        rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [le_abs_self, neg_le_abs]
      refine ((hC p ⟨hp.1, show R₁ < _ from (le_max_left _ _).trans_lt hp2⟩).trans
        (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_nonneg _))).trans_lt
          (hM _ (((le_max_right _ _).trans hp2.le).trans habs))
    set R := max (max (max R₁ R₃) R₂) (R₁ + 1)
    have hsub : ∀ {R' : ℝ}, R' ≤ R → endRegion σ R ⊆ endRegion σ R' := fun h p hp =>
      ⟨hp.1, show _ < _ from h.trans_lt hp.2⟩
    have hu := uniqueDiffOn_endRegion σ R
    have hmono : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {g : ℝ × ℝ → G} {R' : ℝ},
        R' ≤ R → HasBoundedDeriv g (endRegion σ R') → HasBoundedDeriv g (endRegion σ R) :=
      fun {G} _ _ {g R'} h hg => ⟨hg.1.mono (hsub h), fun n => (hg.2 n).imp fun C hC p hp => by
        rw [iteratedFDerivWithin_endRegion hp, ← iteratedFDerivWithin_endRegion (hsub h hp)]
        exact hC p (hsub h hp)⟩
    have hbF' := hmono ((le_max_right _ R₂).trans (le_max_left _ _)) hbF
    have hb' := hmono (((le_max_left R₁ R₃).trans (le_max_left _ R₂)).trans (le_max_left _ _)) hb
    have hCb : HasBoundedDeriv (fun p => coefficients J z (p.1, e (r.map p))) (endRegion σ R) := by
      have hball : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ Metric.ball c ρ) :=
        (uniqueDiffOn_Icc zero_lt_one).prod Metric.isOpen_ball.uniqueDiffOn
      have hG : HasUniformDerivBounds ⊤ (fun _ : Unit => coefficients J z)
          (Icc (0 : ℝ) 1 ×ˢ Metric.ball c ρ) :=
        .of_contDiffOn_isCompact ((hcoef z).of_le le_rfl)
          ((uniqueDiffOn_Icc zero_lt_one).prod (isOpen_extChartAt_target z).uniqueDiffOn)
          (isCompact_Icc.prod (isCompact_closedBall c ρ)) (prod_mono Subset.rfl hρt)
          (prod_mono Subset.rfl Metric.ball_subset_closedBall) hball
      have hfst := (Transverse.hasUniformDerivBounds_comp_fst (l := id) contDiffOn_id).mono
        inter_subset_left hu uniqueDiffOn_strip
      exact hasBoundedDeriv_of_uniform (hG.comp (hfst.prodMk hb'.uniform hu) hball hu
        fun _ p hp => (⟨hp.1.1, mem_ball_iff_norm.2 (hR₃ p (hsub
          ((le_max_left _ R₂).trans (le_max_left _ _)) hp))⟩ :
            (p.1, e (r.map p)) ∈ Icc (0 : ℝ) 1 ×ˢ Metric.ball c ρ))
    have hsrc' : ∀ p ∈ endRegion σ R, r.map p ∈ e.source := fun p hp =>
      hsrc p (hsub (((le_max_left R₁ R₃).trans (le_max_left _ R₂)).trans (le_max_left _ _)) hp)
    refine ⟨R, ?_, ?_⟩
    · have hmul := ContinuousLinearMap.compL ℝ (Fin d → ℂ) (Fin d → ℂ) (Fin d → ℂ)
      refine (((hbF'.inverse hu hK hKu (hKm.mono_left
        (hsub ((le_max_right _ R₂).trans (le_max_left _ _))))).bilinear
          (ContinuousLinearMap.compL ℝ (Fin d → ℂ) (Fin d → ℂ) (Fin d → ℂ)) hCb hu).bilinear
          (ContinuousLinearMap.compL ℝ (Fin d → ℂ) (Fin d → ℂ) (Fin d → ℂ)) hbF' hu).congr
        fun p hp => lead_eq_chart hr hp.1 (hsrc' p hp)
    · refine hasBoundedDeriv_endRegion (fun p hp => hr.2.2.2.1 p hp.1) ?_ hpot
        ((lt_add_one R₁).trans_le (le_max_right _ _))
      have hl' : ContDiffOn ℝ ∞ l' (Icc 0 1) := by
        refine ContDiffOn.congr (f := fun s => Ring.inverse (l s)) (fun s hs => ?_) fun s hs => ?_
        · have hd : ContDiffAt ℝ ∞ Ring.inverse (l s) :=
            Units.contDiffAt_ringInverse ⟨l s, l' s, (hinv s hs).1, (hinv s hs).2⟩
          exact hd.comp_contDiffWithinAt s (hls s hs)
        · exact (Ring.inverse_unit
            (⟨l s, l' s, (hinv s hs).1, (hinv s hs).2⟩ : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))ˣ)).symm
      exact hl'.clm_comp (hls.derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)
  obtain ⟨-, -, -, hps, -, hx, hy⟩ := id hr
  obtain ⟨R₁, hA₁, hB₁⟩ := key y 1 hy
  obtain ⟨R₂, hA₂, hB₂⟩ := key x (-1) hx
  exact ⟨(hasBoundedDeriv_of_ends hAs hA₁ hA₂).uniform,
    (hasBoundedDeriv_of_ends hps hB₁ hB₂).uniform⟩

end FloerAnalysis.Orientation
