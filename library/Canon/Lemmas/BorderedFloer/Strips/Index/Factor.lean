/-
The complex line of a branched system in the frames of its charts.
-/
import Canon.Lemmas.BorderedFloer.Strips.Index.BranchedSystem

/-!
# Complex coordinates of a branched system

For a complex structure `a` on a line that turns the real vectors to the positive side,
`c ↦ re c + im c · a 1` identifies `ℂ` with the line.  In these coordinates a change of frame is
multiplication by a complex factor, the factors compose, and they are real over the lines.

## Main definitions and results

* `BorderedFloer.Strips.Index.lineFrame`, `BorderedFloer.Strips.Index.lineCoord`: the coordinates.
* `BorderedFloer.Strips.Index.BranchedSystem.factor`: the factors.
* `BorderedFloer.Strips.Index.BranchedSystem.change_lineFrame`: changes are multiplications.
* `BorderedFloer.Strips.Index.BranchedSystem.smooth_factor`: they are smooth.
-/

open scoped Manifold ContDiff Topology
open Set Filter FloerAnalysis HeegaardFloer
open Complex (equivRealProdCLM)

noncomputable section

namespace BorderedFloer.Strips.Index

/-- The complex coordinates of a line with complex structure `a`. -/
def lineFrame (a : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) : ℂ →L[ℝ] (Fin 1 → ℂ) :=
  Complex.reCLM.smulRight (fun _ => (1 : ℂ)) + Complex.imCLM.smulRight (a fun _ => 1)

/-- The coordinate of a vector. -/
def lineCoord (a : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) (v : Fin 1 → ℂ) : ℂ :=
  (((v 0).re - (v 0).im / (a (fun _ => 1) 0).im * (a (fun _ => 1) 0).re : ℝ) : ℂ) +
    (((v 0).im / (a (fun _ => 1) 0).im : ℝ) : ℂ) * Complex.I

variable {a : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}

/-- The value of the coordinates. -/
@[simp]
theorem lineFrame_apply (a : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) (c : ℂ) :
    lineFrame a c = c.re • (fun _ => (1 : ℂ)) + c.im • a (fun _ => 1) := rfl

/-- The coordinates of a vector give it back. -/
theorem lineFrame_lineCoord (ha : 0 < (a (fun _ => 1) 0).im) (v : Fin 1 → ℂ) :
    lineFrame a (lineCoord a v) = v := by
  funext j
  obtain rfl := Subsingleton.elim j 0
  simp only [lineFrame_apply, lineCoord, Pi.add_apply, Pi.smul_apply, Complex.add_re,
    Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero,
    mul_one, sub_zero, add_zero, Complex.add_im, Complex.mul_im, zero_add]
  refine Complex.ext ?_ ?_ <;> simp [Complex.real_smul]
  field_simp

/-- The coordinates are unique. -/
theorem lineFrame_injective (ha : 0 < (a (fun _ => 1) 0).im) :
    Function.Injective (lineFrame a) := by
  refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
  have h := congrFun hc 0
  simp only [lineFrame_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Complex.real_smul,
    mul_one] at h
  have him : c.im = 0 := by
    have := congrArg Complex.im h
    simp [Complex.mul_im] at this
    exact this.resolve_right ha.ne'
  have hre := congrArg Complex.re h
  simp [him] at hre
  exact Complex.ext hre him

/-- The coordinates of the coordinates. -/
theorem lineCoord_lineFrame (ha : 0 < (a (fun _ => 1) 0).im) (c : ℂ) :
    lineCoord a (lineFrame a c) = c :=
  lineFrame_injective ha (lineFrame_lineCoord ha _)

/-- Real numbers are real vectors. -/
theorem lineFrame_mem_realSubspace {c : ℂ} (hc : c.im = 0) :
    lineFrame a c ∈ CR.realSubspace 1 := fun j => by
  simp [lineFrame_apply, hc, Complex.real_smul]

/-- A real vector has a real coordinate. -/
theorem lineCoord_im_eq_zero {v : Fin 1 → ℂ} (hv : v ∈ CR.realSubspace 1) :
    (lineCoord a v).im = 0 := by
  simp [lineCoord, show (v 0).im = 0 from hv 0]

/-- In the coordinates the structure is multiplication by `i`, and scalars are multiplications. -/
theorem cplxSMul_lineFrame (ha : ∀ v, a (a v) = -v) (c c' : ℂ) :
    cplxSMul a c (lineFrame a c') = lineFrame a (c * c') := by
  simp only [cplxSMul, lineFrame_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    map_add, map_smul, ha, Complex.mul_re, Complex.mul_im, smul_add, smul_smul, smul_neg]
  module

/-- The structure is multiplication by `i`. -/
theorem apply_lineFrame (ha : ∀ v, a (a v) = -v) (c : ℂ) :
    a (lineFrame a c) = lineFrame a (Complex.I * c) := by
  rw [← cplxSMul_lineFrame ha]
  simp [cplxSMul]

namespace BranchedSystem

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] {ι : Type*} [Fintype ι] {g : ℕ} {S S' : Linear.GluingSystem ι 1}
  (D : BranchedSystem X g S S')

/-- The complex coordinates of the line at a point in a chart. -/
def frameAt (k : ι) (q : X) : ℂ →L[ℝ] (Fin 1 → ℂ) :=
  lineFrame (D.lead k (D.toBranchedCharts.coords k q))

/-- The factor of the change of frame from the chart `i` to the chart `k`. -/
def factor (k i : ι) (q : X) : ℂ :=
  lineCoord (D.lead k (D.toBranchedCharts.coords k q)) (D.change k i q fun _ => 1)

/-- The structure at a point of a chart is positive and squares to minus one. -/
theorem lead_coords {k : ι} {q : X} (hk : q ∈ (D.chart k).source) :
    0 < (D.lead k (D.toBranchedCharts.coords k q) (fun _ => 1) 0).im ∧
      ∀ v, D.lead k (D.toBranchedCharts.coords k q)
        (D.lead k (D.toBranchedCharts.coords k q) v) = -v :=
  ⟨D.positive k _ (D.toBranchedCharts.coords_mem_dom hk),
    D.lead_sq k _ (D.toBranchedCharts.coords_mem_dom hk)⟩

/-- **Changes of frame are multiplications** in the coordinates. -/
theorem change_lineFrame {k i : ι} {q : X} (hk : q ∈ (D.chart k).source)
    (hi : q ∈ (D.chart i).source) (c : ℂ) :
    D.change k i q (D.frameAt i q c) = D.frameAt k q (D.factor k i q * c) := by
  obtain ⟨hp, hsq⟩ := D.lead_coords hk
  set A := D.lead k (D.toBranchedCharts.coords k q)
  set L := D.change k i q
  have h1 : lineFrame A (D.factor k i q) = L fun _ => 1 := lineFrame_lineCoord hp _
  have h2 : L (D.lead i (D.toBranchedCharts.coords i q) fun _ => 1) = A (L fun _ => 1) :=
    (congrArg (fun T : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) => T fun _ => 1)
      (D.change_lead k i q hk hi)).symm
  rw [frameAt, frameAt, lineFrame_apply (D.lead i _), map_add, map_smul, map_smul, h2, ← h1,
    mul_comm, ← cplxSMul_lineFrame hsq]
  simp [cplxSMul, A]

/-- A chart to itself has the factor one. -/
theorem factor_self {k : ι} {q : X} (hk : q ∈ (D.chart k).source) : D.factor k k q = 1 := by
  obtain ⟨hp, -⟩ := D.lead_coords hk
  refine lineFrame_injective hp ?_
  rw [factor, lineFrame_lineCoord hp, D.change_self k q hk]
  simp

/-- The factors compose. -/
theorem factor_mul {k i j : ι} {q : X} (hk : q ∈ (D.chart k).source)
    (hi : q ∈ (D.chart i).source) (hj : q ∈ (D.chart j).source) :
    D.factor k i q * D.factor i j q = D.factor k j q := by
  obtain ⟨hp, -⟩ := D.lead_coords hk
  refine lineFrame_injective hp ?_
  show D.frameAt k q _ = D.frameAt k q _
  rw [← D.change_lineFrame hk hi, ← mul_one (D.factor i j q), ← D.change_lineFrame hi hj,
    ← mul_one (D.factor k j q), ← D.change_lineFrame hk hj, ← D.change_comp k i j q hk hi hj]
  rfl

/-- The factors do not vanish. -/
theorem factor_ne_zero {k i : ι} {q : X} (hk : q ∈ (D.chart k).source)
    (hi : q ∈ (D.chart i).source) : D.factor k i q ≠ 0 := fun h => by
  have := D.factor_mul hk hi hk
  rw [h, zero_mul, D.factor_self hk] at this
  exact zero_ne_one this

/-- Over the lines the factors are real. -/
theorem factor_im {k i : ι} {q : X} (hk : q ∈ (D.chart k).source) (hi : q ∈ (D.chart i).source)
    (hb : (D.proj q).re = 0 ∨ (D.proj q).re = 1) : (D.factor k i q).im = 0 :=
  lineCoord_im_eq_zero (D.change_real k i q hk hi hb _ fun _ => Complex.one_im)

/-- The factors are smooth in the coordinates. -/
theorem smooth_factor (k i : ι) :
    ContDiffOn ℝ ∞ (fun x => D.factor k i (D.toBranchedCharts.point k x))
      {x | x ∈ D.toBranchedCharts.dom k ∧
        D.toBranchedCharts.point k x ∈ (D.chart i).source} := by
  set U := {x | x ∈ D.toBranchedCharts.dom k ∧
    D.toBranchedCharts.point k x ∈ (D.chart i).source}
  have happ : ∀ {F : ℝ × ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}, ContDiffOn ℝ ∞ F U →
      ContDiffOn ℝ ∞ (fun x => F x (fun _ => 1) 0) U := fun hF =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) 0).contDiff.comp_contDiffOn
      (hF.clm_apply contDiffOn_const))
  have hA := happ ((D.smooth_coeff k).1.mono fun x hx => hx.1)
  have hL := happ (D.smooth_change k i)
  have hre := Complex.reCLM.contDiff (n := ∞)
  have him := Complex.imCLM.contDiff (n := ∞)
  have hdiv := (him.comp_contDiffOn hL).div (him.comp_contDiffOn hA) fun x hx =>
    (D.positive k x hx.1).ne'
  have key := (Complex.ofRealCLM.contDiff.comp_contDiffOn ((hre.comp_contDiffOn hL).sub
    (hdiv.mul (hre.comp_contDiffOn hA)))).add
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn hdiv).mul
        (contDiffOn_const (c := Complex.I)))
  refine key.congr fun x hx => ?_
  simp only [factor, lineCoord, D.toBranchedCharts.coords_point hx.1, Function.comp_apply,
    Pi.div_apply, Complex.reCLM_apply, Complex.imCLM_apply, Complex.ofRealCLM_apply]

end BranchedSystem

end BorderedFloer.Strips.Index
