/-
The free scalar field on the line in the BV formalism and cut-off Green functionals.
-/
import Canon.FieldTheory.BV.ClassicalTheory
import Canon.FieldTheory.BV.Models.LineLaplacian
import Canon.Lemmas.FieldTheory.BV.CutoffGreen
import Canon.Lemmas.FieldTheory.BV.Power
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The free scalar field on the line

Fields `φ` in degree `0` and `φ⁺` in degree `1`, paired by `1` and `-1`, with the differential
`φ ↦ -φ''`.  The gauge fixing operator moves `φ⁺` to degree `0`, so the Laplacian is minus the
second derivative on both.  The functionals with kernel `|x - y| f(x - y) / 2` in the mixed
components, for an even cut-off `f` equal to one near `0`, are its parametrices.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Finset

noncomputable section

namespace BVTheory.Models

/-- A scalar field and its antifield on the line. -/
abbrev lineFields : FieldBundle 1 Line := trivialBundle 1 ![0, 1]

/-- The matrix of the differential. -/
def lineDifferentialMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]

/-- The matrix of the gauge fixing operator. -/
def lineGaugeMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

/-- The differential `φ ↦ -φ''`. -/
def lineDifferential : FieldOp lineFields := componentOp 1 lineDifferentialMatrix negSecond

/-- The gauge fixing operator. -/
def lineGauge : FieldOp lineFields := componentOp 1 lineGaugeMatrix id

theorem pairingIntegral_line (u v : Line → Fin 2 → ℝ) :
    pairingIntegral (E := lineFields) volume (fun _ => !![0, 1; -1, 0]) u v =
      ∫ x, (u x 0 * v x 1 - u x 1 * v x 0) := by
  simp [pairingIntegral, Fin.sum_univ_two]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)

theorem deriv_ne_zero_of_mfderiv {f : Line → ℝ} {x : Line}
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ f) (h : mfderiv (𝓡 1) 𝓘(ℝ, ℝ) f x ≠ 0) :
    deriv (fun a => f (linePoint a)) (coord x) ≠ 0 := by
  intro h0
  refine h ?_
  rw [mfderiv_eq_fderiv]
  ext y
  have hd : HasFDerivAt f (fderiv ℝ f x) (linePoint (coord x)) := by
    rw [linePoint_coord]
    exact ((contMDiff_iff_contDiff.mp hf).differentiable (by simp) x).hasFDerivAt
  have hp : HasDerivAt linePoint (linePoint 1) (coord x) :=
    (((hasDerivAt_id (coord x)).smul_const (linePoint 1)).congr_deriv (one_smul ℝ _)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun a => PiLp.ext fun i => by fin_cases i; simp [linePoint])
  have h1 := (hd.comp_hasDerivAt (coord x) hp).deriv
  show fderiv ℝ f x y = 0
  have hy : y = coord y • linePoint 1 := PiLp.ext fun i => by fin_cases i; simp [linePoint, coord]
  rw [hy, map_smul, ← h1]
  show coord y • deriv (fun a => f (linePoint a)) (coord x) = 0
  rw [h0, smul_zero]

theorem isFieldOperator_lineDifferential : IsFieldOperator 1 lineDifferential :=
  isFieldOperator_componentOp isDiffOpOfOrder_negSecond
    (by intro a b; fin_cases a <;> fin_cases b <;> simp [lineDifferentialMatrix])

theorem lineDifferential_lineDifferential {u : Line → Fin 2 → ℝ}
    (hu : ContMDiff (𝓡 1) 𝓘(ℝ, Fin 2 → ℝ) ∞ u) : lineDifferential (lineDifferential u) = 0 := by
  rw [lineDifferential,
    componentOp_componentOp isDiffOpOfOrder_negSecond isDiffOpOfOrder_negSecond _ _ hu]
  funext x a
  fin_cases a <;> simp [componentOp, lineDifferentialMatrix]

theorem isEllipticComplex_lineDifferential : IsEllipticComplex lineDifferential where
  isFieldOperator := isFieldOperator_lineDifferential
  apply_apply _ hu := lineDifferential_lineDifferential hu
  exists_orders := by
    have hd : ∀ p : ℤ, FieldOp.onDegree lineDifferential p =
        componentOp 1 (Matrix.of fun a b => if (![0, 1] : Fin 2 → ℤ) b = p then
          lineDifferentialMatrix a b else 0) negSecond := by
      intro p
      funext u x a
      simp only [FieldOp.onDegree, lineDifferential, componentOp]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : (![0, 1] : Fin 2 → ℤ) b = p
      · simp [hb]
      · simp [hb, negSecond]
    refine ⟨fun _ => 2, fun p => ?_, fun x f hf hdf p v _ hv h0 => ?_⟩
    · rw [hd]
      exact isDiffOpOfOrder_componentOp isDiffOpOfOrder_negSecond _
    · have hs : ∀ (p : ℤ) (w : Fin 2 → ℝ) (a : Fin 2),
          (FieldOp.onDegree lineDifferential p).symbol 2 f x w a =
            ∑ b, (if (![0, 1] : Fin 2 → ℤ) b = p then lineDifferentialMatrix a b else 0) *
              (-2 * (deriv (fun t => f (linePoint t)) (coord x) *
                deriv (fun t => f (linePoint t)) (coord x)) * w b) := by
        intro p w a
        rw [hd, FieldOp.symbol]
        erw [iteratedCommutator_componentOp]
        show ∑ b, _ * iteratedCommutator [f, f] negSecond _ x = _
        exact Finset.sum_congr rfl fun b _ => by
          rw [iteratedCommutator_negSecond hf hf contMDiff_const, Matrix.of_apply]
      have hne := deriv_ne_zero_of_mfderiv hf hdf
      set c := -2 * (deriv (fun t => f (linePoint t)) (coord x) *
        deriv (fun t => f (linePoint t)) (coord x))
      have hc : c ≠ 0 := mul_ne_zero (by norm_num) (mul_ne_zero hne hne)
      refine ⟨![v 1 / c, 0], funext fun a => ?_⟩
      rw [hs]
      have h1 := congrFun h0 1
      rw [hs] at h1
      fin_cases a
      · by_cases hp : (0 : ℤ) = p
        · subst hp
          simp [lineDifferentialMatrix, hc] at h1
          simp [lineDifferentialMatrix, h1]
        · simp [lineDifferentialMatrix, hv (0 : Fin 2) (by simpa using hp)]
      · by_cases hp : (1 : ℤ) = p
        · subst hp
          simp [lineDifferentialMatrix]
          field_simp
        · simp [lineDifferentialMatrix, hv (1 : Fin 2) (by simpa using hp)]

/-- The free scalar field on the line. -/
abbrev lineTheory : ClassicalTheory 1 Line where
  bundle := lineFields
  density := volume
  isSmoothPositiveDensity x₀ := by
    refine ⟨fun _ => 1, contDiffOn_const, fun _ _ => one_pos, ?_⟩
    simp [extChartAt, chartAt_self_eq]
  pairing _ := !![0, 1; -1, 0]
  coevaluation _ := !![0, -1; -1, 0]
  contMDiff_pairing _ _ := contMDiff_const
  contMDiff_coevaluation _ _ := contMDiff_const
  pairing_eq _ := by simp
  coevaluation_eq _ := by simp
  pairing_eq_zero x a b h := by fin_cases a <;> fin_cases b <;> simp at h ⊢
  pairing_swap x a b := by fin_cases a <;> fin_cases b <;> simp
  coevaluation_pairing x a c := by
    fin_cases a <;> fin_cases c <;> simp [Fin.sum_univ_two]
  differential := lineDifferential
  isEllipticComplex := isEllipticComplex_lineDifferential
  pairing_differential p u v hu huc hv _ hup := by
    rw [pairingIntegral_line, pairingIntegral_line]
    have e : ∀ (w : Line → Fin 2 → ℝ) (x : Line), lineDifferential w x 0 = 0 ∧
        lineDifferential w x 1 = negSecond (fun y => w y 0) x := fun w x => by
      simp [lineDifferential, componentOp, lineDifferentialMatrix]
    simp only [e, zero_mul, mul_zero, zero_sub, sub_zero]
    have hs := integral_negSecond_mul (contMDiff_component hu 0)
      (huc.comp_left (g := fun w : Fin 2 → ℝ => w 0) rfl) (contMDiff_component hv 0)
    rw [integral_neg, hs]
    by_cases hp : (0 : ℤ) = p
    · subst hp
      simp
    · have hz : ∀ x, u x 0 = 0 := fun x => hup x 0 (by simpa using hp)
      simp [hz]
  interaction := 0
  interaction_eq_zero _ _ := rfl
  isDistribution_interaction k := ⟨fun _ _ _ _ => by simp, fun _ _ _ => by simp, fun _ _ => rfl,
    fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => contDiff_const⟩
  isSymmetric_interaction _ _ _ _ := rfl
  isOfDegree_interaction _ _ _ _ := rfl
  isLocalFunctional_interaction k := ⟨fun _ _ => 0, ⟨0,
    ⟨fun _ _ => contMDiff_const, fun _ _ _ _ => by funext; simp, fun _ _ _ => by funext; simp,
      fun fs hl _ u _ => by
        obtain ⟨f, rfl⟩ := List.length_eq_one_iff.mp hl
        funext x
        simp [iteratedCommutator, commutator]⟩⟩, fun _ _ => by simp⟩
  master_equation m w _ := by
    simp [opDerivation, bracketId, crossId, castFunctional]

/-! ### The gauge fixing operator and formal transposes -/

theorem isFieldOperator_lineGauge : IsFieldOperator (-1) lineGauge :=
  isFieldOperator_componentOp isDiffOpOfOrder_id
    (by intro a b; fin_cases a <;> fin_cases b <;> simp [lineGaugeMatrix])

theorem lineGauge_lineGauge (u : Line → Fin 2 → ℝ) : lineGauge (lineGauge u) = 0 := by
  funext x a
  fin_cases a <;> simp [lineGauge, componentOp, lineGaugeMatrix]

theorem pairingIntegral_lineGauge (p : ℤ) (u v : Line → Fin 2 → ℝ)
    (hu : ∀ x a, lineFields.degree a ≠ p → u x a = 0) :
    pairingIntegral (E := lineFields) volume (fun _ => !![0, 1; -1, 0]) (lineGauge u) v =
      (-1 : ℝ) ^ p *
        pairingIntegral (E := lineFields) volume (fun _ => !![0, 1; -1, 0]) u (lineGauge v) := by
  rw [pairingIntegral_line, pairingIntegral_line]
  by_cases hp : (1 : ℤ) = p
  · subst hp
    rw [← integral_const_mul]
    congr 1
    funext x
    simp [lineGauge, componentOp, lineGaugeMatrix]
  · have hz : ∀ x, u x 1 = 0 := fun x => hu x 1 (by simpa using hp)
    simp [lineGauge, componentOp, lineGaugeMatrix, hz]

/-- The square of the value on the unit vector, as a quadratic form on covectors of the line. -/
def lineMetric (x : Line) : QuadraticForm ℝ (TangentSpace (𝓡 1) x →L[ℝ] ℝ) :=
  (QuadraticMap.sq (R := ℝ)).comp
    (ContinuousLinearMap.apply ℝ ℝ (linePoint 1 : Line)).toLinearMap

theorem mfderiv_linePoint_one {f : Line → ℝ} (hf : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ f) (x : Line) :
    mfderiv (𝓡 1) 𝓘(ℝ, ℝ) f x (linePoint 1) = deriv (fun a => f (linePoint a)) (coord x) := by
  rw [mfderiv_eq_fderiv]
  have hp : HasDerivAt linePoint (linePoint 1) (coord x) :=
    (((hasDerivAt_id (coord x)).smul_const (linePoint 1)).congr_deriv (one_smul ℝ _))
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun a => PiLp.ext fun i => by
        fin_cases i; simp [linePoint])
  have hd : HasFDerivAt f (fderiv ℝ f x) (linePoint (coord x)) := by
    rw [linePoint_coord]
    exact ((contMDiff_iff_contDiff.mp hf).differentiable (by simp) x).hasFDerivAt
  exact ((hd.comp_hasDerivAt (coord x) hp).deriv).symm

/-- Minus the second derivative on both components is a generalised Laplacian. -/
theorem isGeneralisedLaplacian_componentOp_one :
    IsGeneralisedLaplacian (E := lineFields) (componentOp 1 1 negSecond) where
  isFieldOperator := isFieldOperator_componentOp isDiffOpOfOrder_negSecond
    fun a b h => by rw [show a = b from by_contra fun hab => h (Matrix.one_apply_ne hab), add_zero]
  isDiffOp := isDiffOpOfOrder_componentOp isDiffOpOfOrder_negSecond _
  exists_metric x := by
    refine ⟨lineMetric x, fun φ hφ => ?_, fun f hf v => ?_⟩
    · refine mul_self_pos.2 fun h => hφ (ContinuousLinearMap.ext fun (y : Line) => ?_)
      have hy : y = coord y • linePoint 1 :=
        PiLp.ext fun i => by fin_cases i; simp [linePoint, coord]
      show (φ : Line →L[ℝ] ℝ) y = 0
      rw [hy]
      exact ((φ : Line →L[ℝ] ℝ).map_smul _ _).trans
        ((congrArg (fun z : ℝ => coord y • z) h).trans (smul_zero _))
    · funext a
      rw [FieldOp.symbol]
      erw [iteratedCommutator_componentOp]
      show ∑ b, (1 : Matrix (Fin 2) (Fin 2) ℝ) a b * iteratedCommutator [f, f] negSecond _ x =
        -2 * lineMetric x (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) f x) *
          ((1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec v) a
      have hm : lineMetric x (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) f x) =
          deriv (fun a => f (linePoint a)) (coord x) * deriv (fun a => f (linePoint a)) (coord x) :=
        congrArg₂ (fun (a b : ℝ) => a * b) (mfderiv_linePoint_one hf x) (mfderiv_linePoint_one hf x)
      rw [hm]
      simp [iteratedCommutator_negSecond hf hf contMDiff_const, Matrix.one_apply]

/-- The commutator of the differential with the gauge fixing is minus the second derivative. -/
theorem laplacian_eq :
    (fun u => lineDifferential (lineGauge u) + lineGauge (lineDifferential u)) =
      componentOp 1 1 negSecond := by
  funext u x a
  fin_cases a <;>
    simp [lineDifferential, lineGauge, componentOp, lineDifferentialMatrix, lineGaugeMatrix,
      Matrix.one_apply]

/-- A componentwise operator of a symmetric scalar operator has the transposed matrix as formal
transpose. -/
theorem integral_componentOp_mul {r : ℕ} {A : (Line → ℝ) → Line → ℝ}
    (hA : IsDiffOpOfOrder (𝓡 1) r A)
    (hsymm : ∀ u v : Line → ℝ, ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ u → HasCompactSupport u →
      ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ v → ∫ x, A u x * v x = ∫ x, u x * A v x)
    (c : Matrix (Fin 2) (Fin 2) ℝ) {u v : Line → Fin 2 → ℝ}
    (hu : ContMDiff (𝓡 1) 𝓘(ℝ, Fin 2 → ℝ) ∞ u) (huc : HasCompactSupport u)
    (hv : ContMDiff (𝓡 1) 𝓘(ℝ, Fin 2 → ℝ) ∞ v) (hvc : HasCompactSupport v) :
    ∫ x, ∑ a, componentOp 1 c A u x a * v x a =
      ∫ x, ∑ a, u x a * componentOp 1 c.transpose A v x a := by
  have hvk : ∀ a, HasCompactSupport fun x => v x a := fun a =>
    hvc.comp_left (g := fun w : Fin 2 → ℝ => w a) rfl
  have huk : ∀ a, HasCompactSupport fun x => u x a := fun a =>
    huc.comp_left (g := fun w : Fin 2 → ℝ => w a) rfl
  have h1 : ∀ a b, Integrable fun x => c a b * (A (fun y => u y b) x * v x a) := fun a b =>
    (((hA.contMDiff_apply _ (contMDiff_component hu b)).continuous.mul
      (contMDiff_component hv a).continuous).integrable_of_hasCompactSupport
        (hvk a).mul_left).const_mul _
  have h2 : ∀ a b, Integrable fun x => c a b * (u x b * A (fun y => v y a) x) := fun a b =>
    (((contMDiff_component hu b).continuous.mul
      (hA.contMDiff_apply _ (contMDiff_component hv a)).continuous).integrable_of_hasCompactSupport
        (huk b).mul_right).const_mul _
  calc ∫ x, ∑ a, componentOp 1 c A u x a * v x a
      = ∑ a, ∑ b, c a b * ∫ x, A (fun y => u y b) x * v x a := by
        simp only [componentOp, Finset.sum_mul, mul_assoc]
        rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => h1 a b]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [integral_finsetSum _ fun b _ => h1 a b]
        simp only [integral_const_mul]
    _ = ∑ a, ∑ b, c a b * ∫ x, u x b * A (fun y => v y a) x := by
        simp only [fun a b => hsymm _ _ (contMDiff_component hu b) (huk b) (contMDiff_component hv a)]
    _ = ∫ x, ∑ a, u x a * componentOp 1 c.transpose A v x a := by
        simp only [componentOp, Finset.mul_sum, Matrix.transpose_apply]
        rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun a _ =>
          (h2 a b).congr (Filter.Eventually.of_forall fun x => by ring), Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [integral_finsetSum _ fun a _ =>
          (h2 a b).congr (Filter.Eventually.of_forall fun x => by ring)]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← integral_const_mul]
        congr 1
        funext x
        ring

/-! ### Green functionals -/

/-- The pair of points with given coordinates. -/
def pairPoint (p : ℝ × ℝ) : Fin 2 → Line := ![linePoint p.1, linePoint p.2]

theorem contDiff_pairPoint : ContDiff ℝ ∞ pairPoint :=
  contDiff_pi.2 fun i => by
    fin_cases i
    · exact contDiff_linePoint.comp contDiff_fst
    · exact contDiff_linePoint.comp contDiff_snd

/-- The sum of the two mixed components of an array at a pair of points. -/
def mixed (t : Kernel lineFields 2) (x : Fin 2 → Line) : ℝ := t x ![0, 1] + t x ![1, 0]

theorem contDiff_mixed {t : Kernel lineFields 2} (ht : IsSmoothKernel t) :
    ContDiff ℝ ∞ fun p => mixed t (pairPoint p) := by
  have h := contDiff_pi.1 ((isSmoothKernel_iff t).1 ht)
  exact ((h ![0, 1]).comp contDiff_pairPoint).add ((h ![1, 0]).comp contDiff_pairPoint)

/-- The pairs of points at distance at most the outer radius of the cut-off. -/
def band (f : ContDiffBump (0 : ℝ)) : Set (Fin 2 → Line) :=
  {x | |coord (x 0) - coord (x 1)| ≤ f.rOut}

theorem isClosed_band (f : ContDiffBump (0 : ℝ)) : IsClosed (band f) :=
  isClosed_le ((((contDiff_coord.continuous).comp (continuous_apply (0 : Fin 2))).sub
    ((contDiff_coord.continuous).comp (continuous_apply (1 : Fin 2)))).abs) continuous_const

open scoped Classical in
/-- The functional of the kernel `|a - b| f(a - b) / 2` in the mixed components. -/
def lineGreen (f : ContDiffBump (0 : ℝ)) : Functional lineFields 2 := fun t =>
  if IsSmoothKernel t ∧ IsCompact (tsupport t ∩ band f) then
    ∫ p : ℝ × ℝ, CutoffGreen.green f (p.1 - p.2) * mixed t (pairPoint p)
  else 0

variable {f : ContDiffBump (0 : ℝ)}

theorem lineGreen_apply {t : Kernel lineFields 2} (ht : IsSmoothKernel t)
    (hc : IsCompact (tsupport t ∩ band f)) :
    lineGreen f t = ∫ p : ℝ × ℝ, CutoffGreen.green f (p.1 - p.2) * mixed t (pairPoint p) :=
  if_pos ⟨ht, hc⟩

/-- The integrand vanishes outside the coordinates of the support of the array inside the band. -/
theorem green_mul_mixed_eq_zero {t : Kernel lineFields 2} {p : ℝ × ℝ}
    (hp : p ∉ (fun x : Fin 2 → Line => (coord (x 0), coord (x 1))) '' (tsupport t ∩ band f)) :
    CutoffGreen.green f (p.1 - p.2) * mixed t (pairPoint p) = 0 := by
  by_cases h : f.rOut ≤ |p.1 - p.2|
  · rw [CutoffGreen.green_eq_zero f h, zero_mul]
  · have : pairPoint p ∉ tsupport t := fun hm => hp ⟨pairPoint p,
      ⟨hm, by simpa [band, pairPoint, coord_linePoint] using (not_le.1 h).le⟩,
      by simp [pairPoint, coord_linePoint]⟩
    simp [mixed, image_eq_zero_of_notMem_tsupport this]

theorem integrable_green_mixed {t : Kernel lineFields 2} (ht : IsSmoothKernel t)
    (hc : IsCompact (tsupport t ∩ band f)) :
    Integrable fun p : ℝ × ℝ => CutoffGreen.green f (p.1 - p.2) * mixed t (pairPoint p) :=
  (((CutoffGreen.continuous_green f).comp (continuous_fst.sub continuous_snd)).mul
      (contDiff_mixed ht).continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (hc.image (((contDiff_coord.continuous).comp (continuous_apply (0 : Fin 2))).prodMk
      ((contDiff_coord.continuous).comp (continuous_apply (1 : Fin 2))))) fun _ hp =>
        green_mul_mixed_eq_zero hp)

/-- The support of the functional is the band. -/
theorem distSupport_lineGreen : distSupport (lineGreen f) = band f := by
  refine Set.Subset.antisymm (fun x hx => ?_) (fun x hx W hW hxW => ?_)
  · by_contra h
    obtain ⟨s, hs, hsub, hne⟩ := hx (band f)ᶜ (isClosed_band f).isOpen_compl h
    refine hne ?_
    rw [lineGreen_apply hs.1 (hs.2.inter_right (isClosed_band f))]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun p => green_mul_mixed_eq_zero ?_)
    rintro ⟨y, ⟨hy, hy'⟩, -⟩
    exact hsub hy hy'
  · -- move into the open band, off the diagonal
    set a := coord (x 0)
    set b := coord (x 1)
    have hd : a - b ∈ closure (Set.Ioo (-f.rOut) 0 ∪ Set.Ioo 0 f.rOut) := by
      rw [closure_union, closure_Ioo (by linarith [f.rOut_pos]), closure_Ioo f.rOut_pos.ne]
      have := abs_le.1 (show |a - b| ≤ f.rOut from hx)
      rcases le_total (a - b) 0 with h | h
      · exact Or.inl ⟨this.1, h⟩
      · exact Or.inr ⟨h, this.2⟩
    have hopen : IsOpen {d : ℝ | pairPoint (b + d, b) ∈ W} :=
      hW.preimage (contDiff_pairPoint.continuous.comp
        ((continuous_const.add continuous_id).prodMk continuous_const))
    have hmem : a - b ∈ {d : ℝ | pairPoint (b + d, b) ∈ W} := by
      have e : pairPoint (a, b) = x := funext fun i => by
        fin_cases i <;> simp [pairPoint, a, b, linePoint_coord]
      simp [e, hxW]
    obtain ⟨d, hdW, hd'⟩ := mem_closure_iff.1 hd _ hopen hmem
    have hd0 : d ≠ 0 ∧ |d| < f.rOut := by
      rcases hd' with h | h
      · exact ⟨h.2.ne, abs_lt.2 ⟨h.1, by linarith [h.2, f.rOut_pos]⟩⟩
      · exact ⟨h.1.ne', abs_lt.2 ⟨by linarith [h.1, f.rOut_pos], h.2⟩⟩
    obtain ⟨χ, h1, h2, h3, h4, h5⟩ :=
      exists_contDiff_tsupport_subset (n := ⊤) (hW.mem_nhds (show pairPoint (b + d, b) ∈ W from hdW))
    let s : Kernel lineFields 2 := fun y α => χ y * if α = ![0, 1] then 1 else 0
    have hsup : Function.support s ⊆ Function.support χ := fun y hy h =>
      hy (funext fun α => by simp [s, show χ y = 0 from h])
    have hs : IsTestKernel s :=
      ⟨(isSmoothKernel_iff _).2 (contDiff_pi.2 fun α => h3.mul contDiff_const), h2.mono hsup⟩
    refine ⟨s, hs, (closure_mono hsup).trans h1, ?_⟩
    rw [lineGreen_apply hs.1 (hs.2.inter_right (isClosed_band f))]
    refine ne_of_gt ?_
    have hm : ∀ p, mixed s (pairPoint p) = χ (pairPoint p) := fun p => by
      simp [mixed, s, show (![1, 0] : Fin 2 → Fin 2) ≠ ![0, 1] by decide]
    refine (((CutoffGreen.continuous_green f).comp (continuous_fst.sub continuous_snd)).mul
      (contDiff_mixed hs.1).continuous).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.intro ((hs.2.inter_right (isClosed_band f)).image
        (((contDiff_coord.continuous).comp (continuous_apply (0 : Fin 2))).prodMk
          ((contDiff_coord.continuous).comp (continuous_apply (1 : Fin 2))))) fun _ hp =>
            green_mul_mixed_eq_zero hp)
      (fun p => mul_nonneg (CutoffGreen.green_nonneg f _) (hm p ▸ (h4 ⟨_, rfl⟩).1))
      (x := (b + d, b)) ?_
    simp only [Pi.mul_apply, Function.comp_apply, hm, h5, mul_one]
    exact (CutoffGreen.green_pos f (by simpa using hd0.1) (by simpa using hd0.2)).ne'

/-- A compact set of pairs of numbers has a smooth cut-off function. -/
theorem exists_cutoff_real {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    ∃ χ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ χ ∧ IsCompact (tsupport χ) ∧ 0 ≤ χ ∧ ∀ p ∈ K, χ p = 1 := by
  obtain ⟨R, hR, hb⟩ := hK.isBounded.exists_pos_norm_le
  let χ : ContDiffBump (0 : ℝ × ℝ) := ⟨R, R + 1, hR, by linarith⟩
  exact ⟨χ, χ.contDiff, χ.hasCompactSupport, fun p => χ.nonneg,
    fun p hp => χ.one_of_mem_closedBall (by simpa using hb p hp)⟩

/-- The integral of a continuous function against a smooth family with uniformly compact supports
is smooth. -/
theorem contDiff_integral_mul {m : ℕ} {φ : ℝ × ℝ → ℝ} (hφ : Continuous φ)
    {g : EuclideanSpace ℝ (Fin m) → ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ (Function.uncurry g))
    {k : Set (ℝ × ℝ)} (hk : IsCompact k) (h0 : ∀ t p, p ∉ k → g t p = 0) :
    ContDiff ℝ ∞ fun t => ∫ p, φ p * g t p := by
  have hg' : ContDiffOn ℝ ∞ (Function.uncurry fun t p => g t (-p)) (Set.univ ×ˢ Set.univ) :=
    (hg.comp (contDiff_fst.prodMk contDiff_snd.neg)).contDiffOn
  have key := contDiffOn_convolution_right_with_param (μ := (volume : Measure (ℝ × ℝ))) (n := ⊤)
    (ContinuousLinearMap.mul ℝ ℝ) (g := fun t p => g t (-p)) isOpen_univ
    (hk.image (continuous_neg (G := ℝ × ℝ)))
    (fun t p _ hp => h0 t (-p) fun h => hp ⟨-p, h, neg_neg p⟩) hφ.locallyIntegrable hg'
  rw [Set.univ_prod_univ, contDiffOn_univ] at key
  convert key.comp (contDiff_id.prodMk (contDiff_const (c := (0 : ℝ × ℝ)))) using 2 with t
  rw [Function.comp_apply, convolution_def]
  simp

/-- The coordinates of a pair of points. -/
theorem continuous_pairCoord :
    Continuous fun x : Fin 2 → Line => (coord (x 0), coord (x 1)) :=
  ((contDiff_coord.continuous).comp (continuous_apply (0 : Fin 2))).prodMk
    ((contDiff_coord.continuous).comp (continuous_apply (1 : Fin 2)))

theorem mixed_add (s t : Kernel lineFields 2) (x : Fin 2 → Line) :
    mixed (s + t) x = mixed s x + mixed t x := by
  simp [mixed]
  ring

theorem mixed_smul (c : ℝ) (s : Kernel lineFields 2) (x : Fin 2 → Line) :
    mixed (c • s) x = c * mixed s x := by
  simp [mixed, mul_add]

/-- The Green functional of a cut-off is a functional on fields. -/
theorem isDistribution_lineGreen : IsDistribution (lineGreen f) where
  map_add s t hs ht := by
    rw [IsAdmissible, distSupport_lineGreen] at hs ht
    have hsub : tsupport (s + t) ⊆ tsupport s ∪ tsupport t :=
      (tsupport_add s t)
    have hst : IsCompact (tsupport (s + t) ∩ band f) :=
      ((hs.2.union ht.2)).of_isClosed_subset ((isClosed_tsupport _).inter (isClosed_band f))
        ((Set.inter_subset_inter_left _ hsub).trans (Set.union_inter_distrib_right _ _ _).le)
    have hsm : IsSmoothKernel (s + t) :=
      (isSmoothKernel_iff _).2 (((isSmoothKernel_iff s).1 hs.1).add ((isSmoothKernel_iff t).1 ht.1))
    rw [lineGreen_apply hs.1 hs.2, lineGreen_apply ht.1 ht.2, lineGreen_apply hsm hst,
      ← integral_add (integrable_green_mixed hs.1 hs.2) (integrable_green_mixed ht.1 ht.2)]
    simp [mixed_add, mul_add]
  map_smul c s hs := by
    rw [IsAdmissible, distSupport_lineGreen] at hs
    have hsm : IsSmoothKernel (c • s) :=
      (isSmoothKernel_iff _).2 (((isSmoothKernel_iff s).1 hs.1).const_smul c)
    have hcs : IsCompact (tsupport (c • s) ∩ band f) :=
      hs.2.of_isClosed_subset ((isClosed_tsupport _).inter (isClosed_band f))
        (Set.inter_subset_inter_left _ (closure_mono (Function.support_const_smul_subset c s)))
    rw [lineGreen_apply hs.1 hs.2, lineGreen_apply hsm hcs, ← integral_const_mul]
    simp [mixed_smul, mul_left_comm]
  apply_of_not_isAdmissible s hs := by
    rw [IsAdmissible, distSupport_lineGreen] at hs
    exact if_neg hs
  apply_of_disjoint s hs hd := by
    rw [IsAdmissible, distSupport_lineGreen] at hs
    rw [distSupport_lineGreen] at hd
    rw [lineGreen_apply hs.1 hs.2]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun p => green_mul_mixed_eq_zero ?_)
    simp [Set.disjoint_iff_inter_eq_empty.1 hd]
  apply_projectKernel s _ := by rw [projectKernel_trivialBundle]
  contDiff_family m σ hσ hloc := by
    have hs : ∀ t, IsSmoothKernel (σ t) := fun t =>
      hσ.comp (contMDiff_const.prodMk contMDiff_id)
    have hj : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin m) × ℝ × ℝ =>
        mixed (σ q.1) (pairPoint q.2) := by
      have h1 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × ℝ × ℝ) (powModel 1 2) ∞
          fun q : EuclideanSpace ℝ (Fin m) × ℝ × ℝ => pairPoint q.2 :=
        contMDiff_pow_iff.2 fun i =>
          contMDiff_iff_contDiff.2 ((contDiff_pi.1 contDiff_pairPoint i).comp contDiff_snd)
      have h2 := contMDiff_iff_contDiff.1
        (hσ.comp ((contMDiff_iff_contDiff.2 contDiff_fst).prodMk h1))
      exact (contDiff_pi.1 h2 ![0, 1]).add (contDiff_pi.1 h2 ![1, 0])
    refine contDiff_iff_contDiffAt.2 fun t₀ => ?_
    obtain ⟨V, hV, C, hC, hsub⟩ := hloc t₀
    rw [distSupport_lineGreen] at hsub
    obtain ⟨χ, hχ, hχc, -, hχ1⟩ :=
      exists_cutoff_real (hC.image continuous_pairCoord)
    have hG := contDiff_integral_mul
      (φ := fun p : ℝ × ℝ => CutoffGreen.green f (p.1 - p.2))
      ((CutoffGreen.continuous_green f).comp (continuous_fst.sub continuous_snd))
      (g := fun t p => χ p * mixed (σ t) (pairPoint p)) ((hχ.comp contDiff_snd).mul hj) hχc
      (fun t p hp => by simp [image_eq_zero_of_notMem_tsupport hp])
    refine hG.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hV] with t ht
    rw [lineGreen_apply (hs t) (hC.of_isClosed_subset
      ((isClosed_tsupport _).inter (isClosed_band f)) (hsub t ht))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    by_cases hp : p ∈ (fun x : Fin 2 → Line => (coord (x 0), coord (x 1))) '' C
    · simp [hχ1 p hp]
    · have h0 : CutoffGreen.green f (p.1 - p.2) * mixed (σ t) (pairPoint p) = 0 :=
        green_mul_mixed_eq_zero fun h => hp (Set.image_mono (hsub t ht) h)
      simp only
      linear_combination (1 - χ p) * h0

/-- The support of the Green functional is proper. -/
theorem hasProperSupport_lineGreen : HasProperSupport (lineGreen f) := by
  intro j C hC
  rw [distSupport_lineGreen]
  let K := coord '' C
  have hK : IsCompact K := hC.image contDiff_coord.continuous
  have hI : IsCompact (Set.Icc (-f.rOut) f.rOut) := isCompact_Icc
  have hP : IsCompact (Set.pi Set.univ fun _ : Fin 2 => linePoint ''
      (K ∪ ((fun q : ℝ × ℝ => q.1 + q.2) '' (K ×ˢ Set.Icc (-f.rOut) f.rOut)))) :=
    isCompact_univ_pi fun _ => ((hK.union ((hK.prod hI).image
      (continuous_fst.add continuous_snd)))).image contDiff_linePoint.continuous
  refine hP.of_isClosed_subset ((isClosed_band f).inter
    (hC.isClosed.preimage (continuous_apply j))) fun x ⟨hx, hxj⟩ i _ => ?_
  refine ⟨coord (x i), ?_, linePoint_coord _⟩
  have hb := abs_le.1 (show |coord (x 0) - coord (x 1)| ≤ f.rOut from hx)
  by_cases hij : i = j
  · exact Or.inl ⟨x i, hij ▸ hxj, rfl⟩
  · refine Or.inr ⟨(coord (x j), coord (x i) - coord (x j)), ⟨⟨x j, hxj, rfl⟩, ?_⟩, by simp⟩
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact ⟨by simp; linarith [hb.1, hb.2], by simp; linarith [hb.1, hb.2]⟩

/-- The Green functional is symmetric. -/
theorem isSymmetric_lineGreen : IsSymmetric (lineGreen f) := by
  intro π t ht
  have hsm : ∀ π : Equiv.Perm (Fin 2), IsSmoothKernel (reindex π t) := fun π => by
    refine (isSmoothKernel_iff _).2 (contDiff_pi.2 fun α => contDiff_const.mul ?_)
    exact (contDiff_pi.1 ((isSmoothKernel_iff t).1 ht.1) (α ∘ π)).comp
      (contDiff_pi.2 fun i => contDiff_apply ℝ Line (π i))
  rcases (show π = 1 ∨ π = Equiv.swap 0 1 by revert π; decide) with rfl | rfl
  · congr 1
    funext x α
    have h1 : koszulSign (E := lineFields) (1 : Equiv.Perm (Fin 2)) α = 1 := by
      simp [koszulSign, Fin.prod_univ_two]
    simp [reindex, h1]
  · have hcc : HasCompactSupport (reindex (Equiv.swap (0 : Fin 2) 1) t) := by
      refine HasCompactSupport.intro (ht.2.image (continuous_pi fun i =>
        continuous_apply ((Equiv.swap (0 : Fin 2) 1) i))) fun x hx => funext fun α => ?_
      have : x ∘ Equiv.swap (0 : Fin 2) 1 ∉ tsupport t := fun h => hx ⟨_, h, funext fun i => by
        simp⟩
      simp [reindex, image_eq_zero_of_notMem_tsupport this]
    rw [lineGreen_apply (hsm _) (hcc.inter_right (isClosed_band f)),
      lineGreen_apply ht.1 (ht.2.inter_right (isClosed_band f))]
    have e : ∀ p, mixed (reindex (Equiv.swap (0 : Fin 2) 1) t) (pairPoint p) =
        mixed t (pairPoint p.swap) := fun p => by
      have e1 : pairPoint p ∘ Equiv.swap (0 : Fin 2) 1 = pairPoint p.swap :=
        funext fun i => by fin_cases i <;> simp [pairPoint]
      have e2 : (![0, 1] : Fin 2 → Fin 2) ∘ Equiv.swap (0 : Fin 2) 1 = ![1, 0] := by decide
      have e3 : (![1, 0] : Fin 2 → Fin 2) ∘ Equiv.swap (0 : Fin 2) 1 = ![0, 1] := by decide
      simp [mixed, reindex, e1, e2, e3, koszulSign, Fin.prod_univ_two, Equiv.swap_apply_def]
      ring
    simp only [e]
    rw [Measure.volume_eq_prod, ← integral_prod_swap]
    simp only [Prod.swap_swap, Prod.fst_swap, Prod.snd_swap]
    congr 1
    funext p
    rw [← CutoffGreen.green_neg, neg_sub]

/-- The Green functional has degree `-1`. -/
theorem isOfDegree_lineGreen : IsOfDegree (lineGreen f) (-1) := by
  intro t ht h
  rw [lineGreen_apply ht.1 (ht.2.inter_right (isClosed_band f))]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun p => ?_)
  simp [mixed, h _ ![0, 1] (by simp [FieldBundle.wordDegree]),
    h _ ![1, 0] (by simp [FieldBundle.wordDegree])]

/-- The unit vector in the place `i` of a pair of points. -/
def slotUnit (i : Fin 2) : Fin 2 → Line := Pi.single i (linePoint 1)

/-- Minus the second derivative in the place `i`. -/
def slotSecond (i : Fin 2) (F : (Fin 2 → Line) → ℝ) (x : Fin 2 → Line) : ℝ :=
  -fderiv ℝ (fun y => fderiv ℝ F y (slotUnit i)) x (slotUnit i)

theorem hasDerivAt_update (x : Fin 2 → Line) (i : Fin 2) (a : ℝ) :
    HasDerivAt (fun a => Function.update x i (linePoint a)) (slotUnit i) a := by
  refine hasDerivAt_pi.2 fun j => ?_
  by_cases hj : j = i
  · subst hj
    simp only [Function.update_self, slotUnit, Pi.single_eq_same]
    exact (((hasDerivAt_id a).smul_const (linePoint 1)).congr_deriv (one_smul ℝ _))
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => PiLp.ext fun k => by
        fin_cases k; simp [linePoint])
  · simp only [Function.update_of_ne hj, slotUnit, Pi.single_eq_of_ne hj]
    exact hasDerivAt_const a _

theorem contDiff_slotDeriv {F : (Fin 2 → Line) → ℝ} (hF : ContDiff ℝ ∞ F) (i : Fin 2) :
    ContDiff ℝ ∞ fun y => fderiv ℝ F y (slotUnit i) :=
  (hF.fderiv_right (by simp)).clm_apply contDiff_const

theorem contDiff_slotSecond {F : (Fin 2 → Line) → ℝ} (hF : ContDiff ℝ ∞ F) (i : Fin 2) :
    ContDiff ℝ ∞ (slotSecond i F) :=
  (((contDiff_slotDeriv hF i).fderiv_right (by simp)).clm_apply contDiff_const).neg

/-- Minus the second derivative applied in one place of a function of pairs. -/
theorem negSecond_update {F : (Fin 2 → Line) → ℝ} (hF : ContDiff ℝ ∞ F) (i : Fin 2)
    (x : Fin 2 → Line) :
    negSecond (fun y => F (Function.update x i y)) (x i) = slotSecond i F x := by
  have h : ∀ {G : (Fin 2 → Line) → ℝ}, ContDiff ℝ ∞ G → ∀ a,
      deriv (fun a => G (Function.update x i (linePoint a))) a =
        fderiv ℝ G (Function.update x i (linePoint a)) (slotUnit i) := fun {G} hG a =>
    ((hG.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt a (hasDerivAt_update x i a)).deriv
  rw [negSecond, show (deriv fun a => F (Function.update x i (linePoint a))) = fun a =>
    fderiv ℝ F (Function.update x i (linePoint a)) (slotUnit i) from funext (h hF),
    h (contDiff_slotDeriv hF i), linePoint_coord, Function.update_eq_self]
  rfl

theorem slotSecond_zero_pairPoint {F : (Fin 2 → Line) → ℝ} (hF : ContDiff ℝ ∞ F) (p : ℝ × ℝ) :
    slotSecond 0 F (pairPoint p) = -deriv (deriv fun t => F (pairPoint (t, p.2))) p.1 := by
  have e : ∀ a, Function.update (pairPoint p) 0 (linePoint a) = pairPoint (a, p.2) := fun a =>
    funext fun i => by fin_cases i <;> simp [pairPoint]
  rw [← negSecond_update hF]
  simp only [negSecond, e]
  simp [pairPoint, coord_linePoint]

theorem slotSecond_one_pairPoint {F : (Fin 2 → Line) → ℝ} (hF : ContDiff ℝ ∞ F) (p : ℝ × ℝ) :
    slotSecond 1 F (pairPoint p) = -deriv (deriv fun t => F (pairPoint (p.1, t))) p.2 := by
  have e : ∀ a, Function.update (pairPoint p) 1 (linePoint a) = pairPoint (p.1, a) := fun a =>
    funext fun i => by fin_cases i <;> simp [pairPoint]
  rw [← negSecond_update hF]
  simp only [negSecond, e]
  simp [pairPoint, coord_linePoint]

/-- The Green functional on an array whose mixed components are minus a second derivative gives
minus the value on the diagonal, up to the remainder. -/
theorem lineGreen_slotSecond {u : Kernel lineFields 2} (hu : IsTestKernel u) (i : Fin 2)
    {F : (Fin 2 → Line) → ℝ} (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F) (c : ℝ)
    (h : ∀ x, mixed u x = c * slotSecond i F x) :
    lineGreen f u = -c * ((∫ b, F (pairPoint (b, b))) +
      ∫ p : ℝ × ℝ, CutoffGreen.remainder f (p.1 - p.2) * F (pairPoint p)) := by
  have hg : ContDiff ℝ ∞ fun p => F (pairPoint p) := hF.comp contDiff_pairPoint
  have hgc : HasCompactSupport fun p => F (pairPoint p) :=
    HasCompactSupport.intro (hFc.image continuous_pairCoord) fun p hp =>
      show F (pairPoint p) = 0 from image_eq_zero_of_notMem_tsupport fun h' =>
        hp ⟨pairPoint p, h', by simp [pairPoint, coord_linePoint]⟩
  rw [lineGreen_apply hu.1 (hu.2.inter_right (isClosed_band f))]
  simp only [h]
  fin_cases i
  · rw [← CutoffGreen.integral_green_sub_mul_deriv_deriv hg hgc, ← integral_const_mul]
    congr 1
    funext p
    simp only [show (⟨0, by omega⟩ : Fin 2) = 0 from rfl, slotSecond_zero_pairPoint hF]
    ring
  · rw [← CutoffGreen.integral_green_sub_mul_deriv_deriv' hg hgc, ← integral_const_mul]
    congr 1
    funext p
    simp only [show (⟨1, by omega⟩ : Fin 2) = 1 from rfl, slotSecond_one_pairPoint hF]
    ring

end BVTheory.Models
