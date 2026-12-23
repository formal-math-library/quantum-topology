import Canon.HeegaardFloer.Holomorphic.Moduli
import Canon.Lemmas.HeegaardFloer.PathCoefficients
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The equation of a strip read in a chart family

Let `Φ : (ℝ × ℝ) × E → X` be smooth with invertible derivative along `E`: a family of inverse
charts along a strip.  The map `p ↦ Φ (p, ξ p)` satisfies `∂u/∂s + J_s ∂u/∂t = 0` exactly when
`∂ξ/∂s + a (p, ξ) ∂ξ/∂t + b (p, ξ) = 0`, for the coefficients `a` and `b` of this file.

## Main statements

* `FloerAnalysis.GLUB.contDiffOn_chartA_and_chartB`: the coefficients are smooth up to the edges of
  the strip.
* `FloerAnalysis.GLUB.equation_iff_chart_equation`: the two equations agree.
* `FloerAnalysis.GLUB.chartA_congr_translate`, `chartB_congr_translate`: charts that agree up to
  a translation of the strip have translated coefficients; this is exact concatenation.
* `FloerAnalysis.GLUB.chartB_eq_zero`: `b = 0` where the reference map is constant.
-/

open scoped Manifold ContDiff Topology
open Set ContinuousLinearMap HeegaardFloer.PathCoefficients

noncomputable section

namespace FloerAnalysis.GLUB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X]

/-- The derivative of a map of a vector space into the manifold, with values in the model
space. -/
def flatDeriv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (f : G → X) (x : G) :
    G →L[ℝ] E :=
  mfderiv 𝓘(ℝ, G) 𝓘(ℝ, E) f x

/-- The structure `J_s` at a point, as an endomorphism of the model space. -/
def flatPath (J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (s : ℝ)
    (x : X) : E →L[ℝ] E :=
  J s x

/-- The derivative at `q` of a chart family along the fibre. -/
def fibreDeriv (Φ : (ℝ × ℝ) × E → X) (q : (ℝ × ℝ) × E) : E →L[ℝ] E :=
  (flatDeriv Φ q).comp
    (inr ℝ (ℝ × ℝ) E)

/-- The derivative at `q` of a chart family along the strip. -/
def baseDeriv (Φ : (ℝ × ℝ) × E → X) (q : (ℝ × ℝ) × E) : ℝ × ℝ →L[ℝ] E :=
  (flatDeriv Φ q).comp
    (inl ℝ (ℝ × ℝ) E)

/-- The coefficient of `∂ξ/∂t` of the equation read in a chart family. -/
def chartA (Φ : (ℝ × ℝ) × E → X) (J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ]
    TangentSpace 𝓘(ℝ, E) x) (q : (ℝ × ℝ) × E) : E →L[ℝ] E :=
  (fibreDeriv Φ q).inverse.comp
    ((flatPath J q.1.1 (Φ q)).comp (fibreDeriv Φ q))

/-- The term of order zero of the equation read in a chart family. -/
def chartB (Φ : (ℝ × ℝ) × E → X) (J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ]
    TangentSpace 𝓘(ℝ, E) x) (q : (ℝ × ℝ) × E) : E :=
  (fibreDeriv Φ q).inverse
    (baseDeriv Φ q (1, 0) + (flatPath J q.1.1 (Φ q)) (baseDeriv Φ q (0, 1)))

variable {Φ : (ℝ × ℝ) × E → X}
  {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- The derivative of `p ↦ Φ (p, ξ p)`. -/
theorem mfderiv_chart_section {ξ : ℝ × ℝ → E} {p : ℝ × ℝ}
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × E) 𝓘(ℝ, E) Φ (p, ξ p)) (hξ : DifferentiableAt ℝ ξ p)
    (w : ℝ × ℝ) :
    flatDeriv (fun p => Φ (p, ξ p)) p w =
      baseDeriv Φ (p, ξ p) w + fibreDeriv Φ (p, ξ p) (fderiv ℝ ξ p w) := by
  have hg : HasFDerivAt (fun p : ℝ × ℝ => (p, ξ p))
      ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod (fderiv ℝ ξ p)) p :=
    (hasFDerivAt_id p).prodMk hξ.hasFDerivAt
  have h := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, (ℝ × ℝ) × E)) (I'' := 𝓘(ℝ, E)) p hΦ
    hg.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, hg.fderiv] at h
  have hsplit : ∀ (L : (ℝ × ℝ) × E →L[ℝ] E) (v : E), L (w, v) = L (w, 0) + L (0, v) :=
    fun L v => by rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  exact (ContinuousLinearMap.ext_iff.1 h w).trans (hsplit (flatDeriv Φ (p, ξ p)) _)

/-- The equation of a holomorphic strip, read in a chart family. -/
theorem equation_iff_chart_equation {ξ : ℝ × ℝ → E} {p : ℝ × ℝ}
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × E) 𝓘(ℝ, E) Φ (p, ξ p)) (hξ : DifferentiableAt ℝ ξ p)
    (hf : (fibreDeriv Φ (p, ξ p)).IsInvertible) :
    (flatDeriv (fun p => Φ (p, ξ p)) p (1, 0)) +
        (flatPath J p.1 (Φ (p, ξ p)))
          (flatDeriv (fun p => Φ (p, ξ p)) p (0, 1)) = 0 ↔
      fderiv ℝ ξ p (1, 0) + chartA Φ J (p, ξ p) (fderiv ℝ ξ p (0, 1)) + chartB Φ J (p, ξ p) =
        0 := by
  rw [mfderiv_chart_section hΦ hξ, mfderiv_chart_section hΦ hξ]
  refine Iff.trans ?_ (hf.bijective.1.eq_iff' (map_zero _))
  simp only [chartA, chartB, comp_apply, map_add, hf.self_apply_inverse]
  constructor <;> intro h <;> refine Eq.trans ?_ h <;> abel

/-- Translated charts have translated first derivatives. -/
theorem mfderiv_congr_translate {Φ' : (ℝ × ℝ) × E → X} {τ : ℝ} {q : (ℝ × ℝ) × E}
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × E) 𝓘(ℝ, E) Φ (q.1 + (0, τ), q.2))
    (h : Φ' =ᶠ[𝓝 q] fun q => Φ (q.1 + (0, τ), q.2)) (w : (ℝ × ℝ) × E) :
    (flatDeriv Φ' q w : E) = flatDeriv Φ (q.1 + (0, τ), q.2) w := by
  have hg : HasFDerivAt (fun q : (ℝ × ℝ) × E => (q.1 + (0, τ), q.2))
      (ContinuousLinearMap.id ℝ ((ℝ × ℝ) × E)) q :=
    (hasFDerivAt_id q).add_const (((0 : ℝ), τ), (0 : E)) |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => by simp [Prod.ext_iff])
  have hc := mfderiv_comp (I := 𝓘(ℝ, (ℝ × ℝ) × E)) (I' := 𝓘(ℝ, (ℝ × ℝ) × E))
    (I'' := 𝓘(ℝ, E)) q hΦ hg.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, hg.fderiv] at hc
  show mfderiv 𝓘(ℝ, (ℝ × ℝ) × E) 𝓘(ℝ, E) Φ' q w = _
  rw [h.mfderiv_eq]
  exact ContinuousLinearMap.ext_iff.1 hc w

/-- Translated charts have the translated coefficient of `∂ξ/∂t`. -/
theorem chartA_congr_translate {Φ' : (ℝ × ℝ) × E → X} {τ : ℝ} {q : (ℝ × ℝ) × E}
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × E) 𝓘(ℝ, E) Φ (q.1 + (0, τ), q.2))
    (h : Φ' =ᶠ[𝓝 q] fun q => Φ (q.1 + (0, τ), q.2)) :
    chartA Φ' J q = chartA Φ J (q.1 + (0, τ), q.2) := by
  have hf : fibreDeriv Φ' q = fibreDeriv Φ (q.1 + (0, τ), q.2) :=
    ContinuousLinearMap.ext fun w => mfderiv_congr_translate hΦ h _
  simp only [chartA, hf]
  rw [h.eq_of_nhds]
  simp

/-- Translated charts have the translated term of order zero. -/
theorem chartB_congr_translate {Φ' : (ℝ × ℝ) × E → X} {τ : ℝ} {q : (ℝ × ℝ) × E}
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × E) 𝓘(ℝ, E) Φ (q.1 + (0, τ), q.2))
    (h : Φ' =ᶠ[𝓝 q] fun q => Φ (q.1 + (0, τ), q.2)) :
    chartB Φ' J q = chartB Φ J (q.1 + (0, τ), q.2) := by
  have hf : fibreDeriv Φ' q = fibreDeriv Φ (q.1 + (0, τ), q.2) :=
    ContinuousLinearMap.ext fun w => mfderiv_congr_translate hΦ h _
  have hb : baseDeriv Φ' q = baseDeriv Φ (q.1 + (0, τ), q.2) :=
    ContinuousLinearMap.ext fun w => mfderiv_congr_translate hΦ h _
  simp only [chartB, hf, hb]
  rw [h.eq_of_nhds]
  simp

/-- The term of order zero vanishes where the section `v` of the chart family is constant along
the strip. -/
theorem chartB_eq_zero {p : ℝ × ℝ} {v : E} {y : X}
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × E) 𝓘(ℝ, E) Φ (p, v))
    (h : ∀ᶠ p' in 𝓝 p, Φ (p', v) = y) : chartB Φ J (p, v) = 0 := by
  have hz : baseDeriv Φ (p, v) = 0 := by
    refine ContinuousLinearMap.ext fun w => ?_
    have h1 := mfderiv_chart_section (ξ := fun _ => v) hΦ (differentiableAt_const v) w
    have h2 : (fun p' => Φ (p', v)) =ᶠ[𝓝 p] fun _ => y := h
    rw [flatDeriv, h2.mfderiv_eq, mfderiv_const] at h1
    simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, map_zero, add_zero] at h1
    exact h1.symm
  simp [chartB, hz]

variable [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The chart family in the coordinates of a chart of the manifold. -/
theorem fderiv_extChartAt_comp {x₀ : X} {q : (ℝ × ℝ) × E}
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × E) 𝓘(ℝ, E) Φ q)
    (hq : Φ q ∈ (chartAt E x₀).source) (w : (ℝ × ℝ) × E) :
    fderiv ℝ (extChartAt 𝓘(ℝ, E) x₀ ∘ Φ) q w =
      (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) (Φ q))
        (flatDeriv Φ q w) := by
  have : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have h := mfderiv_comp (I := 𝓘(ℝ, (ℝ × ℝ) × E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E)) q
    (mdifferentiableAt_extChartAt (I := 𝓘(ℝ, E)) hq) hΦ
  rw [mfderiv_eq_fderiv] at h
  exact ContinuousLinearMap.ext_iff.1 h w

/-- In a chart of the manifold the coefficients are made from the derivative of the chart family
and the coefficients of the path. -/
theorem chart_coefficients_eq {x₀ : X} {q : (ℝ × ℝ) × E}
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × E) 𝓘(ℝ, E) Φ q)
    (hq : Φ q ∈ (chartAt E x₀).source) (hf : (fibreDeriv Φ q).IsInvertible) :
    let g := extChartAt 𝓘(ℝ, E) x₀ ∘ Φ
    ((fderiv ℝ g q).comp (inr ℝ (ℝ × ℝ) E)).IsInvertible ∧
      chartA Φ J q = ((fderiv ℝ g q).comp (inr ℝ (ℝ × ℝ) E)).inverse.comp
        ((coefficients J x₀ (q.1.1, g q)).comp ((fderiv ℝ g q).comp (inr ℝ (ℝ × ℝ) E))) ∧
      chartB Φ J q = ((fderiv ℝ g q).comp (inr ℝ (ℝ × ℝ) E)).inverse
        (fderiv ℝ g q ((1, 0), 0) +
          coefficients J x₀ (q.1.1, g q) (fderiv ℝ g q ((0, 1), 0))) := by
  intro g
  have : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  set L : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) (Φ q) with hL
  have hLinv : L.IsInvertible :=
    isInvertible_mfderiv_extChartAt (I := 𝓘(ℝ, E)) (by rwa [extChartAt_source])
  have hgr : (fderiv ℝ g q).comp (inr ℝ (ℝ × ℝ) E) = L.comp (fibreDeriv Φ q) :=
    ContinuousLinearMap.ext fun v => fderiv_extChartAt_comp hΦ hq _
  have hgl : ∀ w, fderiv ℝ g q (w, 0) = L (baseDeriv Φ q w) := fun w =>
    fderiv_extChartAt_comp hΦ hq _
  have hinv : ((fderiv ℝ g q).comp (inr ℝ (ℝ × ℝ) E)).IsInvertible := hgr ▸ hLinv.comp hf
  have hback : ∀ v, ((fderiv ℝ g q).comp (inr ℝ (ℝ × ℝ) E)).inverse (L v) =
      (fibreDeriv Φ q).inverse v := fun v => by
    refine hinv.bijective.1 ?_
    rw [hinv.self_apply_inverse, hgr, comp_apply, hf.self_apply_inverse]
  have hco : ∀ v, coefficients J x₀ (q.1.1, g q) (L v) =
      L ((flatPath J q.1.1 (Φ q)) v) := fun v => by
    have hs : (extChartAt 𝓘(ℝ, E) x₀).symm (g q) = Φ q :=
      (extChartAt 𝓘(ℝ, E) x₀).left_inv (by rwa [extChartAt_source])
    have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓘(ℝ, E))
      (x := x₀) (y := Φ q) (by rwa [extChartAt_source])
    rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at h
    show mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀)
        ((extChartAt 𝓘(ℝ, E) x₀).symm (g q))
        (J q.1.1 ((extChartAt 𝓘(ℝ, E) x₀).symm (g q))
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (g q) (L v))) = _
    rw [hs]
    exact congrArg (fun w => L ((flatPath J q.1.1 (Φ q)) w))
      (ContinuousLinearMap.ext_iff.1 h v)
  refine ⟨hinv, ?_, ?_⟩
  · ext v
    rw [hgr]
    simp only [chartA, comp_apply, hco]
    rw [← hgr, hback]
  · rw [hgl, hgl, hco, ← map_add, hback]
    rfl

/-- The coefficients of the equation in a smooth chart family are smooth up to the edges. -/
theorem contDiffOn_chartA_and_chartB [FiniteDimensional ℝ E] {V : Set ((ℝ × ℝ) × E)}
    (hV : IsOpen V) (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × E) 𝓘(ℝ, E) ∞ Φ V)
    (hinv : ∀ q ∈ V, (fibreDeriv Φ q).IsInvertible)
    (hJ : HeegaardFloer.IsAlmostComplexPath 𝓘(ℝ, E) J) :
    ContDiffOn ℝ ∞ (chartA Φ J) (V ∩ {q | q.1.1 ∈ Icc (0 : ℝ) 1}) ∧
      ContDiffOn ℝ ∞ (chartB Φ J) (V ∩ {q | q.1.1 ∈ Icc (0 : ℝ) 1}) := by
  suffices h : ∀ q₀ ∈ V ∩ {q | q.1.1 ∈ Icc (0 : ℝ) 1}, ∃ U : Set ((ℝ × ℝ) × E), IsOpen U ∧
      q₀ ∈ U ∧ ContDiffOn ℝ ∞ (chartA Φ J) (V ∩ {q | q.1.1 ∈ Icc (0 : ℝ) 1} ∩ U) ∧
        ContDiffOn ℝ ∞ (chartB Φ J) (V ∩ {q | q.1.1 ∈ Icc (0 : ℝ) 1} ∩ U) by
    constructor <;> refine contDiffOn_of_locally_contDiffOn fun q hq => ?_ <;>
      obtain ⟨U, hU, hqU, h₁, h₂⟩ := h q hq
    exacts [⟨U, hU, hqU, h₁⟩, ⟨U, hU, hqU, h₂⟩]
  rintro q₀ ⟨hq₀, -⟩
  set x₀ := Φ q₀
  set U := V ∩ Φ ⁻¹' (chartAt E x₀).source
  have hU : IsOpen U := hΦ.continuousOn.isOpen_inter_preimage hV (chartAt E x₀).open_source
  set g := extChartAt 𝓘(ℝ, E) x₀ ∘ Φ
  have hg : ContDiffOn ℝ ∞ g U :=
    contMDiffOn_iff_contDiffOn.1
      ((contMDiffOn_extChartAt (I := 𝓘(ℝ, E))).comp (hΦ.mono inter_subset_left) fun q hq => hq.2)
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ g) U := hg.fderiv_of_isOpen hU le_rfl
  have hfib : ContDiffOn ℝ ∞ (fun q => (fderiv ℝ g q).comp (inr ℝ (ℝ × ℝ) E)) U :=
    hd.clm_comp contDiffOn_const
  have hmd : ∀ q ∈ U, MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × E) 𝓘(ℝ, E) Φ q := fun q hq =>
    (hΦ.contMDiffAt (hV.mem_nhds hq.1)).mdifferentiableAt (by simp)
  have hinvd : ContDiffOn ℝ ∞
      (fun q => ((fderiv ℝ g q).comp (inr ℝ (ℝ × ℝ) E)).inverse) U := fun q hq =>
    ContDiffAt.comp_contDiffWithinAt (g := ContinuousLinearMap.inverse) q
      (chart_coefficients_eq (J := J) (hmd q hq) hq.2 (hinv q hq.1)).1.contDiffAt_map_inverse
      (hfib q hq)
  set O := V ∩ {q : (ℝ × ℝ) × E | q.1.1 ∈ Icc (0 : ℝ) 1} ∩ U
  have hsub : O ⊆ U := inter_subset_right
  have hco : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × E => coefficients J x₀ (q.1.1, g q)) O :=
    (contDiffOn_coefficients hJ.2 x₀).comp
      ((contDiff_fst.comp contDiff_fst).contDiffOn.prodMk (hg.mono hsub)) fun q hq =>
        ⟨hq.1.2, (extChartAt 𝓘(ℝ, E) x₀).map_source (by rw [extChartAt_source]; exact hq.2.2)⟩
  refine ⟨U, hU, ⟨hq₀, mem_chart_source E _⟩, ?_, ?_⟩
  · exact ((hinvd.mono hsub).clm_comp (hco.clm_comp (hfib.mono hsub))).congr fun q hq =>
      (chart_coefficients_eq (hmd q hq.2) hq.2.2 (hinv q hq.1.1)).2.1
  · exact ((hinvd.mono hsub).clm_apply (((hd.mono hsub).clm_apply contDiffOn_const).add
      (hco.clm_apply ((hd.mono hsub).clm_apply contDiffOn_const)))).congr fun q hq =>
      (chart_coefficients_eq (hmd q hq.2) hq.2.2 (hinv q hq.1.1)).2.2

end FloerAnalysis.GLUB
