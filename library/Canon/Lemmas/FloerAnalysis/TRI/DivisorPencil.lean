/-
The multiplicities at all points of a small disc from one section of lines of unordered tuples.
-/
import Canon.HeegaardFloer.Holomorphic.SymmetricProduct
import Canon.Lemmas.HeegaardFloer.DivisorLift
import Canon.Lemmas.HeegaardFloer.Degree
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Lagrange

/-!
# The divisors of the points near a point

The vectors `(x, max (r - |x|) 0)`, with `x` the coordinate about a point `p`, collapse the
surface onto a sphere, with degree one.  So one section of the lines of the unordered tuples at
`p` knows the divisor of every point `pencilPoint p κ` of the disc: it is the zero set of the
linear form `pencilEval κ`, the value at `-κ` of the polynomial that the vector interpolates, and
the multiplicity there is the winding of that form along the boundary.

## Main results

* `FloerAnalysis.pencilEval_smul_tupleVec`: the form on a vector of a tuple.
* `FloerAnalysis.pencilForm_eq_zero_iff`: the zero of the form on the surface.
* `FloerAnalysis.hasWinding_pencilEval`: the winding of the form is the multiplicity.
-/

noncomputable section

namespace FloerAnalysis

open HeegaardFloer HeegaardFloer.DivisorLift HeegaardFloer.ModelDisk Complex Metric Set Filter
open scoped Topology Manifold ContDiff

variable {d : ℕ}

/-- The linear form that sends the values at `0, …, d` of a polynomial of degree at most `d` to
its value at `-κ`. -/
def pencilEval (κ : ℂ) (G : Fin (d + 1) → ℂ) : ℂ :=
  ∑ i, (Lagrange.basis Finset.univ (fun j : Fin (d + 1) => ((j : ℕ) : ℂ)) i).eval (-κ) * G i

/-- On the vector of a tuple of vectors the form is the product of the values of the linear
forms of the vectors. -/
theorem pencilEval_smul_tupleVec (κ a : ℂ) (v : Fin d → ℂ × ℂ) :
    pencilEval κ (a • tupleVec v) = a * ∏ k, ((v k).1 - κ * (v k).2) := by
  classical
  set P : Polynomial ℂ := ∏ k, (Polynomial.C (v k).1 + Polynomial.C (v k).2 * Polynomial.X)
    with hP
  have hinj : Set.InjOn (fun j : Fin (d + 1) => ((j : ℕ) : ℂ))
      (↑(Finset.univ : Finset (Fin (d + 1)))) :=
    fun i _ j _ h => Fin.ext (Nat.cast_injective (R := ℂ) h)
  have hle : P.natDegree ≤ d := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => 1) fun k _ => ?_).trans (by simp)
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
  have hdeg : P.degree < ((Finset.univ : Finset (Fin (d + 1))).card : ℕ) :=
    lt_of_le_of_lt Polynomial.degree_le_natDegree
      (by rw [Finset.card_univ, Fintype.card_fin]; exact_mod_cast Nat.lt_succ_of_le hle)
  have hev : ∀ t : ℂ, P.eval t = ∏ k, ((v k).1 + t * (v k).2) := fun t => by
    simp only [hP, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    exact Finset.prod_congr rfl fun k _ => by ring
  have hint := congrArg (Polynomial.eval (-κ)) (Lagrange.eq_interpolate hinj hdeg)
  rw [hev, Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at hint
  simp only [pencilEval, Pi.smul_apply, smul_eq_mul]
  rw [show (∏ k, ((v k).1 - κ * (v k).2)) = ∏ k, ((v k).1 + -κ * (v k).2) from
    Finset.prod_congr rfl fun k _ => by ring, hint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, hev, tupleVec]
  ring

/-- The form is continuous. -/
theorem continuous_pencilEval (κ : ℂ) : Continuous (pencilEval (d := d) κ) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The linear form of `κ` on the vector at `p` of a point of the surface. -/
def pencilForm (p : S) (κ : ℂ) (s : S) : ℂ := (pointPair p s).1 - κ * (pointPair p s).2

/-- The coordinate about `p` of the point where the form of `κ` vanishes. -/
def pencilCoord (p : S) (κ : ℂ) : ℂ := κ * ((radius p / (1 + ‖κ‖) : ℝ) : ℂ)

/-- The point of the disc about `p` where the form of `κ` vanishes. -/
def pencilPoint (p : S) (κ : ℂ) : S :=
  (chartAt ℂ p).symm (chartAt ℂ p p + pencilCoord p κ)

/-- The coordinate of the zero of the form is inside the disc. -/
theorem norm_pencilCoord (p : S) (κ : ℂ) :
    ‖pencilCoord p κ‖ = ‖κ‖ * (radius p / (1 + ‖κ‖)) := by
  rw [pencilCoord, norm_mul, Complex.norm_of_nonneg (by positivity [radius_pos p])]

/-- The zero of the form lies in the target of the chart. -/
theorem pencilCoord_add_mem (p : S) (κ : ℂ) :
    chartAt ℂ p p + pencilCoord p κ ∈ (chartAt ℂ p).target := by
  refine (exists_radius p).choose_spec.2 ?_
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_pencilCoord,
    mul_div_assoc', div_le_iff₀ (by positivity)]
  change ‖κ‖ * radius p ≤ radius p * (1 + ‖κ‖)
  nlinarith [radius_pos p, norm_nonneg κ]

/-- The chart at `p` sends the zero of the form to its coordinate. -/
theorem chartAt_pencilPoint (p : S) (κ : ℂ) :
    chartAt ℂ p (pencilPoint p κ) = chartAt ℂ p p + pencilCoord p κ :=
  (chartAt ℂ p).right_inv (pencilCoord_add_mem p κ)

/-- The zero of the form is in the domain of the chart at `p`. -/
theorem pencilPoint_mem_source (p : S) (κ : ℂ) :
    pencilPoint p κ ∈ (chartAt ℂ p).source :=
  (chartAt ℂ p).map_target (pencilCoord_add_mem p κ)

/-- The form of `κ` vanishes exactly at the point of `κ`. -/
theorem pencilForm_eq_zero_iff (p : S) (κ : ℂ) {s : S} :
    pencilForm p κ s = 0 ↔ s = pencilPoint p κ := by
  have hr := radius_pos p
  have h1 : (0 : ℝ) < 1 + ‖κ‖ := by positivity
  refine ⟨fun h => ?_, ?_⟩
  · by_cases hs : s ∈ (chartAt ℂ p).source
    · simp only [pencilForm, pointPair, if_pos hs, sub_eq_zero] at h
      set x := chartAt ℂ p s - chartAt ℂ p p with hx
      have hx' : ‖x‖ = ‖κ‖ * max (radius p - ‖x‖) 0 := by
        conv_lhs => rw [h]
        rw [norm_mul, Complex.norm_of_nonneg (le_max_right _ _)]
      have hlt : ‖x‖ < radius p := by
        by_contra hc
        rw [max_eq_right (by linarith), mul_zero] at hx'
        linarith
      rw [max_eq_left (by linarith)] at hx' h
      have hval : radius p - ‖x‖ = radius p / (1 + ‖κ‖) := by
        rw [eq_div_iff h1.ne']
        linarith
      rw [hval] at h
      rw [pencilPoint, pencilCoord, ← h, add_sub_cancel]
      exact ((chartAt ℂ p).left_inv hs).symm
    · simp [pencilForm, pointPair, if_neg hs] at h
  · rintro rfl
    simp only [pencilForm, pointPair, if_pos (pencilPoint_mem_source p κ), chartAt_pencilPoint,
      add_sub_cancel_left, norm_pencilCoord]
    have hval : radius p - ‖κ‖ * (radius p / (1 + ‖κ‖)) = radius p / (1 + ‖κ‖) := by
      field_simp
      ring
    rw [hval, max_eq_left (by positivity), pencilCoord, sub_self]

/-- A real linear map of the plane that is the identity plus a rank one map of trace
`c > -1` keeps the orientation. -/
theorem det_id_add_pos {e : ℂ} {c : ℝ} (he : ‖e‖ = 1) (hc : -1 < c) :
    0 < (ContinuousLinearMap.id ℝ ℂ +
      (innerSL ℝ e).smulRight ((c : ℂ) * e)).det := by
  rw [clm_det]
  have hn : e.re * e.re + e.im * e.im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, he, one_pow]
  simp [clmHol, clmAnti, normSq_apply, Complex.inner]
  have : (0 : ℝ) < 1 + c := by linarith
  nlinarith

/-- The composition of two real linear maps of the plane multiplies their determinants. -/
theorem clm_det_comp (L L' : ℂ →L[ℝ] ℂ) : (L.comp L').det = L.det * L'.det :=
  LinearMap.det_comp (L : ℂ →ₗ[ℝ] ℂ) (L' : ℂ →ₗ[ℝ] ℂ)

/-- Near its zero the form, read in the coordinate about `p`, has a derivative that keeps the
orientation. -/
theorem exists_hasFDerivAt_pencilCoord (p : S) (κ : ℂ) :
    ∃ L : ℂ →L[ℝ] ℂ, 0 < L.det ∧ HasFDerivAt
      (fun x : ℂ => x - κ * ((max (radius p - ‖x‖) 0 : ℝ) : ℂ)) L (pencilCoord p κ) := by
  rcases eq_or_ne κ 0 with rfl | hκ
  · refine ⟨ContinuousLinearMap.id ℝ ℂ, ?_, ?_⟩
    · rw [ContinuousLinearMap.det]
      simp
    · simp only [zero_mul, sub_zero]
      exact hasFDerivAt_id _
  have hr := radius_pos p
  set x₀ := pencilCoord p κ with hx₀
  have hκn : 0 < ‖κ‖ := norm_pos_iff.2 hκ
  have hn : ‖x₀‖ = ‖κ‖ * (radius p / (1 + ‖κ‖)) := norm_pencilCoord p κ
  have hn0 : 0 < ‖x₀‖ := hn ▸ by positivity
  have hlt : ‖x₀‖ < radius p := by
    rw [hn, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  set e : ℂ := κ * ((‖κ‖⁻¹ : ℝ) : ℂ) with he
  have he1 : ‖e‖ = 1 := by
    rw [he, norm_mul, Complex.norm_of_nonneg (by positivity), mul_inv_cancel₀ hκn.ne']
  refine ⟨_, det_id_add_pos he1 (c := ‖κ‖) (by linarith), ?_⟩
  have hev : (fun x : ℂ => x - κ * ((radius p - ‖x‖ : ℝ) : ℂ)) =ᶠ[𝓝 x₀]
      fun x : ℂ => x - κ * ((max (radius p - ‖x‖) 0 : ℝ) : ℂ) := by
    filter_upwards [(continuous_norm.tendsto x₀).eventually_lt_const hlt] with x hx
    rw [max_eq_left (by linarith)]
  refine HasFDerivAt.congr_of_eventuallyEq ?_ hev.symm
  have hnorm : HasFDerivAt (fun x : ℂ => ‖x‖) (‖x₀‖⁻¹ • innerSL ℝ x₀) x₀ := by
    have h := (hasFDerivAt_id x₀).norm_sq (F := ℂ)
    have hs := h.sqrt (by positivity : ‖x₀‖ ^ 2 ≠ 0)
    refine (hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).congr_fderiv ?_
    · simp [Real.sqrt_sq (norm_nonneg x)]
    · ext v
      simp [Real.sqrt_sq (norm_nonneg x₀), two_nsmul]
      field_simp
      ring
  have h := (hasFDerivAt_id x₀).sub
    ((ofRealCLM.hasFDerivAt.comp x₀ (hnorm.const_sub (radius p))).const_mul κ)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  have hx : x₀ = ((‖x₀‖ : ℝ) : ℂ) * e := by
    rw [hn, he, hx₀, pencilCoord]
    push_cast
    have : ((‖κ‖ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hκn.ne'
    field_simp
  have hin : (inner ℝ x₀ v : ℝ) = ‖x₀‖ * inner ℝ e v := by
    conv_lhs => rw [hx]
    simp [Complex.inner]
    ring
  have hκc : ((‖κ‖ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hκn.ne'
  have hxc : ((‖x₀‖ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hn0.ne'
  simp [hin, he]
  field_simp

variable [IsManifold 𝓘(ℂ) ω S]

/-- The transition between two charts keeps the orientation. -/
theorem exists_hasFDerivAt_transition {p s : S} (hs : s ∈ (chartAt ℂ p).source) :
    ∃ T : ℂ →L[ℝ] ℂ, 0 < T.det ∧ HasFDerivAt
      (fun ζ => chartAt ℂ p ((chartAt ℂ s).symm ζ)) T (chartAt ℂ s s) := by
  have key : ∀ {a b : S}, s ∈ (chartAt ℂ a).source → s ∈ (chartAt ℂ b).source →
      DifferentiableAt ℂ (fun ζ => chartAt ℂ b ((chartAt ℂ a).symm ζ)) (chartAt ℂ a s) := by
    intro a b ha hb
    have h := (contDiffGroupoid ω 𝓘(ℂ)).compatible (chart_mem_atlas ℂ a) (chart_mem_atlas ℂ b)
    have hc := (mem_groupoid_of_pregroupoid.1 h).1
    simp [contDiffPregroupoid] at hc
    refine (hc.differentiableOn (by simp)).differentiableAt ?_
    refine IsOpen.mem_nhds ?_ ⟨(chartAt ℂ a).map_source ha, ?_⟩
    · exact (chartAt ℂ a).isOpen_inter_preimage_symm (chartAt ℂ b).open_source
    · simpa [(chartAt ℂ a).left_inv ha] using hb
  have hself := mem_chart_source ℂ s
  have h1 := (key hself hs).hasDerivAt
  have h2 := (key hs hself).hasDerivAt
  set a := deriv (fun ζ => chartAt ℂ p ((chartAt ℂ s).symm ζ)) (chartAt ℂ s s)
  have hne : a ≠ 0 := fun h0 => by
    have hval : chartAt ℂ p ((chartAt ℂ s).symm (chartAt ℂ s s)) = chartAt ℂ p s := by
      rw [(chartAt ℂ s).left_inv hself]
    rw [← hval] at h2
    have h3 := h2.comp (chartAt ℂ s s) h1
    have hid : ((fun ζ => chartAt ℂ s ((chartAt ℂ p).symm ζ)) ∘
        fun ζ => chartAt ℂ p ((chartAt ℂ s).symm ζ)) =ᶠ[𝓝 (chartAt ℂ s s)] id := by
      have hev : ∀ᶠ ζ in 𝓝 (chartAt ℂ s s),
          (chartAt ℂ s).symm ζ ∈ (chartAt ℂ p).source :=
        ((chartAt ℂ s).continuousAt_symm ((chartAt ℂ s).map_source hself)).preimage_mem_nhds
          ((chartAt ℂ p).open_source.mem_nhds (by rwa [(chartAt ℂ s).left_inv hself]))
      filter_upwards [hev, (chartAt ℂ s).open_target.mem_nhds ((chartAt ℂ s).map_source hself)]
        with ζ hζ hζt
      simp [(chartAt ℂ p).left_inv hζ, (chartAt ℂ s).right_inv hζt]
    rw [h0, mul_zero] at h3
    exact zero_ne_one ((h3.congr_of_eventuallyEq hid.symm).unique (hasDerivAt_id _))
  refine ⟨a • ContinuousLinearMap.id ℝ ℂ, ?_, ?_⟩
  · rw [clm_det_smul]
    simp [ContinuousLinearMap.det, normSq_pos.2 hne]
  · exact h1.hasFDerivAt.restrictScalars ℝ |>.congr_fderiv (by ext; simp [mul_comm])

/-- The form, read in the chart at its zero, has a derivative that keeps the orientation. -/
theorem exists_hasFDerivAt_pencilForm (p : S) (κ : ℂ) :
    ∃ L : ℂ →L[ℝ] ℂ, 0 < L.det ∧ HasFDerivAt
      (fun ζ => pencilForm p κ ((chartAt ℂ (pencilPoint p κ)).symm ζ)) L
      (chartAt ℂ (pencilPoint p κ) (pencilPoint p κ)) := by
  set s := pencilPoint p κ with hs
  obtain ⟨T, hT, hTd⟩ := exists_hasFDerivAt_transition (pencilPoint_mem_source p κ)
  obtain ⟨H, hH, hHd⟩ := exists_hasFDerivAt_pencilCoord p κ
  refine ⟨H.comp T, by rw [clm_det_comp]; exact mul_pos hH hT, ?_⟩
  have hval : chartAt ℂ p ((chartAt ℂ s).symm (chartAt ℂ s s)) - chartAt ℂ p p =
      pencilCoord p κ := by
    rw [(chartAt ℂ s).left_inv (mem_chart_source ℂ s), hs, chartAt_pencilPoint,
      add_sub_cancel_left]
  rw [← hval] at hHd
  refine (HasFDerivAt.comp (chartAt ℂ s s) hHd (hTd.sub_const (chartAt ℂ p p))).congr_of_eventuallyEq ?_
  have hev : ∀ᶠ ζ in 𝓝 (chartAt ℂ s s), (chartAt ℂ s).symm ζ ∈ (chartAt ℂ p).source :=
    ((chartAt ℂ s).continuousAt_symm
      ((chartAt ℂ s).map_source (mem_chart_source ℂ s))).preimage_mem_nhds
      ((chartAt ℂ p).open_source.mem_nhds (by
        rw [(chartAt ℂ s).left_inv (mem_chart_source ℂ s)]
        exact pencilPoint_mem_source p κ))
  filter_upwards [hev] with ζ hζ
  rw [hs] at hζ
  simp [pencilForm, pointPair, hζ, hs]

end FloerAnalysis
