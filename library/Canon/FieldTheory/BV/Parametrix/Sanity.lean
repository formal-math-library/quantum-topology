import Canon.FieldTheory.BV.Models.DoubletSequence
import Canon.FieldTheory.BV.Models.FreeFieldLine
import Canon.Lemmas.FieldTheory.BV.FreeFieldPoint
import Canon.FieldTheory.BV.Models.LineTaylor
import Canon.FieldTheory.BV.Parametrix
import Canon.Lemmas.FieldTheory.BV.Transpose
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.Pairs
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.Transpose
import Canon.Lemmas.FieldTheory.BV.TransposeExistence
import Canon.Lemmas.FurtherTheory.BV.ParametrixShift
import Canon.Lemmas.FieldTheory.BV.Quantum.Flow.Compose
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.Shrinking
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalLimit.Operators
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.Difference
import Canon.Lemmas.FurtherNotions.BV.PolyDifferential
import Canon.Lemmas.FieldTheory.BV.SymplecticLine

/-!
# Tests for parametrices

The free scalar field on the line.  The cut-off Green functionals are parametrices; their
propagator is `|x - y| f(x - y) / 2`, two of them differ by a smooth kernel and the regularised
kernel is the smooth remainder, of total mass `-1`.  The zero functional is no parametrix, and
a multiple of the gauge fixing operator fixes the gauge exactly if the factor is positive.  The
strips are neighbourhoods of the diagonal and each holds parametrices.  On a point, operators of the wrong degree
or with nonzero square, or not self adjoint, fix no gauge and a parametrix has to be linear,
symmetric, closed and of degree one.  The Green function without cut-off is none, its support
not being proper.  Parametrices with spikes added have propagators that tend
to zero uniformly but not with their second derivatives.  At the natural numbers the couplings of
`0` and `j` do not tend to zero, while their propagators do, but not uniformly on the whole space.
In general the laws hold for every choice of transposes and on smooth kernels say what they say of
the operators.  Every propagator makes one smooth field of each test field.
-/

namespace BVTheory.ParametrixTests

open BVTheory.Models
open scoped Manifold ContDiff Topology
open MeasureTheory Filter

noncomputable section

/-- A transpose of an operator on the fields is one on the fields, of the opposite degree: it
sees only the fields and has values in them. -/
theorem IsTranspose.respects_fields {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} (hμ : IsSmoothPositiveDensity n μ)
    {E : FieldBundle n M} {d : ℤ} {A B : FieldOp E} (hA : IsFieldOperator d A)
    (hB : IsTranspose μ A B) {v : M → Fin E.size → ℝ}
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ v) :
    E.projectField (B v) = B v ∧ B (E.projectField v) = B v := by
  have hT := hA.isFieldOperator_transpose hμ
  have hs := hA.isTranspose_transpose hμ
  rw [BVTheory.IsTranspose.eq_apply hμ hB hs hv,
    BVTheory.IsTranspose.eq_apply hμ hB hs (contMDiff_projectField hv)]
  exact ⟨hT.projectField_apply v hv, hT.apply_projectField v hv⟩

/-- A formal transpose is determined on smooth maps. -/
theorem IsTranspose.apply_eq {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [IsManifold (𝓡 n) ∞ M]
    [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
    [μ.IsOpenPosMeasure] {E : FieldBundle n M} {A B B' : FieldOp E} (h : IsTranspose μ A B)
    (h' : IsTranspose μ A B') {v : M → Fin E.size → ℝ}
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ v) : B v = B' v := by
  obtain ⟨⟨r, hr⟩, he⟩ := h
  obtain ⟨⟨r', hr'⟩, he'⟩ := h'
  exact hr.eq_of_integral_eq hr' (μ := μ)
    (fun u w hu huc hw hwc => (he u w hu huc hw hwc).symm.trans (he' u w hu huc hw hwc)) hv

/-- On a manifold with a smooth positive density the chosen transpose of a differential
operator is a formal transpose: one exists. -/
theorem isTranspose_transpose {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [SecondCountableTopology M]
    [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
    (hμ : IsSmoothPositiveDensity n μ) {E : FieldBundle n M} {r : ℕ} {A : FieldOp E}
    (hA : IsDiffOpOfOrder (𝓡 n) r A) : IsTranspose μ A (transpose μ A) := by
  obtain ⟨B, hB, h⟩ := hA.exists_transpose hμ
  exact Classical.epsilon_spec (p := IsTranspose μ A)
    ⟨B, ⟨r, hB⟩, fun u v hu huc hv _ => h u v hu huc hv⟩

theorem symm_negSecond (u v : Line → ℝ) (hu : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ u)
    (huc : HasCompactSupport u) (hv : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ v) :
    ∫ x, negSecond u x * v x = ∫ x, u x * negSecond v x :=
  integral_negSecond_mul hu huc hv

/-- The transpose of `φ ↦ -φ''` moves the antifield to degree `0`. -/
theorem isTranspose_lineDifferential :
    IsTranspose (E := lineFields) volume lineDifferential
      (componentOp 1 lineDifferentialMatrix.transpose negSecond) :=
  ⟨⟨2, isDiffOpOfOrder_componentOp isDiffOpOfOrder_negSecond _⟩, fun _ _ hu huc hv hvc =>
    integral_componentOp_mul isDiffOpOfOrder_negSecond symm_negSecond _ hu huc hv hvc⟩

theorem isTranspose_lineGauge :
    IsTranspose (E := lineFields) volume lineGauge
      (componentOp 1 lineGaugeMatrix.transpose id) :=
  ⟨⟨0, isDiffOpOfOrder_componentOp isDiffOpOfOrder_id _⟩, fun _ _ hu huc hv hvc =>
    integral_componentOp_mul isDiffOpOfOrder_id (fun _ _ _ _ _ => rfl) _ hu huc hv hvc⟩

theorem isTranspose_laplacian :
    IsTranspose (E := lineFields) volume (componentOp 1 1 negSecond) (componentOp 1 1 negSecond) :=
  ⟨⟨2, isDiffOpOfOrder_componentOp isDiffOpOfOrder_negSecond _⟩, fun _ _ hu huc hv hvc => by
    have h := integral_componentOp_mul isDiffOpOfOrder_negSecond symm_negSecond 1 hu huc hv hvc
    rwa [Matrix.transpose_one] at h⟩

/-- The chosen transpose is the explicit one on smooth maps. -/
theorem transpose_apply {A B : FieldOp lineFields} (h : IsTranspose volume A B)
    {v : Line → Fin 2 → ℝ} (hv : ContMDiff (𝓡 1) 𝓘(ℝ, Fin 2 → ℝ) ∞ v) :
    transpose volume A v = B v :=
  IsTranspose.apply_eq (Classical.epsilon_spec ⟨B, h⟩) h hv

/-- A smooth bump on the line with value one at `0`. -/
theorem exists_line_bump : ∃ χ : Line → ℝ, ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ χ ∧
    HasCompactSupport χ ∧ 0 < ∫ x, χ x * χ x := by
  let χ : ContDiffBump (0 : Line) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨χ, contMDiff_iff_contDiff.2 χ.contDiff, χ.hasCompactSupport, ?_⟩
  exact (χ.continuous.mul χ.continuous).integral_pos_of_hasCompactSupport_nonneg_nonzero
    χ.hasCompactSupport.mul_left (fun x => mul_nonneg χ.nonneg χ.nonneg) (x := 0)
    (by simp [χ.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)])

/-- The gauge fixing operator is not its own transpose. -/
theorem not_isTranspose_lineGauge : ¬IsTranspose (E := lineFields) volume lineGauge lineGauge := by
  intro h
  obtain ⟨χ, hs, hc, hpos⟩ := exists_line_bump
  have hm : ∀ a : Fin 2,
      ContMDiff (𝓡 1) 𝓘(ℝ, Fin 2 → ℝ) ∞ fun x => (Pi.single a (χ x) : Fin 2 → ℝ) := fun a =>
    contMDiff_pi_space.2 fun b => by
      by_cases hb : b = a
      · subst hb; simpa using hs
      · simp only [Pi.single_eq_of_ne hb]; exact contMDiff_const
  have := h.2 _ _ (hm 1) (hc.comp_left (g := fun t : ℝ => (Pi.single 1 t : Fin 2 → ℝ)) (by simp))
    (hm 0) (hc.comp_left (g := fun t : ℝ => (Pi.single 0 t : Fin 2 → ℝ)) (by simp))
  simp [lineGauge, componentOp, lineGaugeMatrix, Fin.sum_univ_two] at this
  exact hpos.ne' this

/-- **Example.** The operator that moves the antifield to degree `0` fixes the gauge of the free
field on the line. -/
def lineGaugeFixing : GaugeFixing lineTheory where
  op := lineGauge
  isFieldOperator := isFieldOperator_lineGauge
  op_op u _ := lineGauge_lineGauge u
  pairing_op p u v _ _ _ _ hu := pairingIntegral_lineGauge p u v hu
  isGeneralisedLaplacian := by
    have h := isGeneralisedLaplacian_componentOp_one
    rw [← laplacian_eq] at h
    exact h

/-- Its Laplacian is minus the second derivative on both components. -/
theorem laplacian_lineGaugeFixing :
    lineGaugeFixing.laplacian = componentOp 1 1 negSecond := laplacian_eq

/-- With the opposite sign, or zero, it fixes no gauge: the Laplacian is not positive. -/
theorem not_gaugeFixing_nonpos {c : ℝ} (hc : c ≤ 0) :
    ¬∃ G : GaugeFixing lineTheory, G.op = componentOp 1 (c • lineGaugeMatrix) id := by
  rintro ⟨G, hG⟩
  have h := G.isGeneralisedLaplacian
  obtain ⟨g, hg, hs⟩ := h.exists_metric (0 : Line)
  have hD : (fun u => lineTheory.differential (G.op u) + G.op (lineTheory.differential u)) =
      componentOp 1 (c • 1) negSecond := by
    rw [hG]
    funext u x a
    show lineDifferential _ x a + componentOp 1 (c • lineGaugeMatrix) id (lineDifferential u) x a = _
    fin_cases a <;>
      simp [lineDifferential, componentOp, lineDifferentialMatrix, lineGaugeMatrix,
        Matrix.one_apply, negSecond, deriv_const_mul_field]
  have hcm : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ coord := contMDiff_iff_contDiff.2 contDiff_coord
  have key := congrFun (hs coord hcm ![1, 0]) 0
  rw [hD] at key
  unfold FieldOp.symbol at key
  erw [iteratedCommutator_componentOp] at key
  change ∑ b, (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 b *
      iteratedCommutator [coord, coord] negSecond (fun _ => (![1, 0] : Fin 2 → ℝ) b) 0 =
    -2 * g (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) coord 0) * ((1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec ![1, 0]) 0
    at key
  have hd : (fun a => coord (linePoint a)) = fun a => a := funext coord_linePoint
  simp [iteratedCommutator_negSecond hcm hcm contMDiff_const, hd, Matrix.one_apply] at key
  have hne : mfderiv (𝓡 1) 𝓘(ℝ, ℝ) coord (0 : Line) ≠ 0 := fun h0 => by
    have := mfderiv_linePoint_one hcm (0 : Line)
    rw [h0] at this
    exact zero_ne_one ((show (0 : ℝ) = deriv (fun a => coord (linePoint a)) (coord 0) from this).trans
      (by simp [hd]))
  have := hg _ hne
  have key' : c * 2 = 2 * g (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) coord (0 : Line)) := by
    simpa [mfderiv_eq_fderiv] using key
  nlinarith

/-- A positive multiple of minus the second derivative is a generalised Laplacian. -/
theorem isGeneralisedLaplacian_smul {c : ℝ} (hc : 0 < c) :
    IsGeneralisedLaplacian (E := lineFields) (componentOp 1 (c • 1) negSecond) where
  isFieldOperator := isFieldOperator_componentOp isDiffOpOfOrder_negSecond fun a b h => by
    rw [show a = b from by_contra fun hab => h (by simp [Matrix.one_apply_ne hab]), add_zero]
  isDiffOp := isDiffOpOfOrder_componentOp isDiffOpOfOrder_negSecond _
  exists_metric x := by
    obtain ⟨g, hg, hs⟩ := isGeneralisedLaplacian_componentOp_one.exists_metric x
    refine ⟨c • g, hg.smul hc, fun f hf v => funext fun a => ?_⟩
    have h := congrArg (c * ·) (congrFun (hs f hf v) a)
    rw [FieldOp.symbol] at h ⊢
    erw [iteratedCommutator_componentOp] at h ⊢
    refine Eq.trans ?_ (h.trans ?_)
    · simp [componentOp, mul_add, mul_assoc]
    · show c * (-2 * g (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) f x) * _) =
        -2 * (c * g (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) f x)) * _
      ring

/-- A multiple of it fixes the gauge exactly if the factor is positive. -/
theorem exists_gaugeFixing_smul_iff (c : ℝ) :
    (∃ G : GaugeFixing lineTheory, G.op = componentOp 1 (c • lineGaugeMatrix) id) ↔ 0 < c := by
  refine ⟨fun h => not_le.1 fun hc => not_gaugeFixing_nonpos hc h,
    fun hc => ⟨⟨componentOp 1 (c • lineGaugeMatrix) id, ?_, ?_, ?_, ?_⟩, rfl⟩⟩
  · exact isFieldOperator_componentOp isDiffOpOfOrder_id
      (by intro a b; fin_cases a <;> fin_cases b <;> simp [lineGaugeMatrix])
  · intro u _
    funext x a
    fin_cases a <;> simp [componentOp, lineGaugeMatrix]
  · intro p u v _ _ _ _ hu
    rw [pairingIntegral_line, pairingIntegral_line]
    by_cases hp : (1 : ℤ) = p
    · subst hp
      rw [← integral_const_mul]
      congr 1
      funext x
      simp [componentOp, lineGaugeMatrix]
      ring
    · have hz : ∀ x, u x 1 = 0 := fun x => hu x 1 (by simpa using hp)
      simp [componentOp, lineGaugeMatrix, hz]
  · have h : (fun u => lineTheory.differential (componentOp 1 (c • lineGaugeMatrix) id u) +
        componentOp 1 (c • lineGaugeMatrix) id (lineTheory.differential u)) =
        componentOp 1 (c • 1) negSecond := by
      funext u x a
      show lineDifferential _ x a +
        componentOp 1 (c • lineGaugeMatrix) id (lineDifferential u) x a = _
      fin_cases a <;>
        simp [lineDifferential, componentOp, lineDifferentialMatrix, lineGaugeMatrix,
          Matrix.one_apply, negSecond, deriv_const_mul_field]
    rw [h]
    exact isGeneralisedLaplacian_smul hc

/-- Self adjointness by partial integration is enough: the free theory of two scalar fields on the
line with the differential `(f, g) ↦ (g', -f')` has a gauge fixing operator of order one. -/
theorem exists_gaugeFixing_orderOne :
    ∃ G : GaugeFixing SymplecticLine.theory, G.op = SymplecticLine.gauge :=
  ⟨⟨_, SymplecticLine.isFieldOperator_gauge, fun _ hu => SymplecticLine.gauge_gauge hu.contDiff,
    fun p _ _ hu huc hv _ => SymplecticLine.pairingIntegral_gauge p hu.contDiff huc hv.contDiff,
    SymplecticLine.isGeneralisedLaplacian_laplacian⟩, rfl⟩

/-! ### Arrays with an operator in one place -/

theorem contMDiff_slice {t : Kernel lineFields 2} (ht : IsSmoothKernel t) (i : Fin 2)
    (x : Fin 2 → Line) (α : Fin 2 → Fin 2) :
    ContMDiff (𝓡 1) 𝓘(ℝ, Fin 2 → ℝ) ∞
      fun y c => t (Function.update x i y) (Function.update α i c) := by
  have hu : ContDiff ℝ ∞ fun y : Line => Function.update x i y := contDiff_pi.2 fun j => by
    by_cases hj : j = i
    · subst hj; simpa using contDiff_fun_id
    · simp only [Function.update_of_ne hj]; exact contDiff_const
  exact contMDiff_iff_contDiff.2 (contDiff_pi.2 fun c =>
    (contDiff_pi.1 ((isSmoothKernel_iff t).1 ht) (Function.update α i c)).comp hu)

theorem applyAt_transpose {A B : FieldOp lineFields} (h : IsTranspose volume A B) (d : ℤ)
    (i : Fin 2) {t : Kernel lineFields 2} (ht : IsSmoothKernel t) :
    applyAt d (transpose volume A) i t = applyAt d B i t := by
  funext x α
  show _ * transpose volume A _ (x i) (α i) = _
  rw [transpose_apply h (contMDiff_slice ht i x α)]
  rfl

theorem contDiff_component {t : Kernel lineFields 2} (ht : IsSmoothKernel t) (α : Fin 2 → Fin 2) :
    ContDiff ℝ ∞ fun x => t x α :=
  contDiff_pi.1 ((isSmoothKernel_iff t).1 ht) α

theorem hasCompactSupport_component {t : Kernel lineFields 2} (ht : IsTestKernel t)
    (α : Fin 2 → Fin 2) : HasCompactSupport fun x => t x α :=
  ht.2.comp_left (g := fun w : (Fin 2 → Fin 2) → ℝ => w α) rfl

theorem applyAt_negSecond (d : ℤ) (c : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2)
    {t : Kernel lineFields 2} (ht : IsSmoothKernel t) (x : Fin 2 → Line) (α : Fin 2 → Fin 2) :
    applyAt d (componentOp 1 c negSecond : FieldOp lineFields) i t x α =
      (-1 : ℝ) ^ (d * ∑ j ∈ Finset.univ.filter (· < i), (![0, 1] : Fin 2 → ℤ) (α j)) *
        ∑ b, c (α i) b * slotSecond i (fun y => t y (Function.update α i b)) x := by
  show _ * componentOp 1 c negSecond _ (x i) (α i) = _
  simp only [componentOp]
  congr 1
  exact Finset.sum_congr rfl fun b _ => by
    rw [negSecond_update (contDiff_component ht _)]

theorem isTestKernel_applyAt_negSecond (d : ℤ) (c : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2)
    {t : Kernel lineFields 2} (ht : IsTestKernel t) :
    IsTestKernel (applyAt d (componentOp 1 c negSecond : FieldOp lineFields) i t) := by
  refine ⟨(isSmoothKernel_iff _).2 (contDiff_pi.2 fun α => ?_), ?_⟩
  · simp only [applyAt_negSecond d c i ht.1]
    exact contDiff_const.mul (ContDiff.sum fun b _ =>
      contDiff_const.mul (contDiff_slotSecond (contDiff_component ht.1 _) i))
  · refine HasCompactSupport.intro ht.2 fun x hx => funext fun α => ?_
    rw [applyAt_negSecond d c i ht.1]
    have : ∀ β, slotSecond i (fun y => t y β) x = 0 := fun β => by
      have hn : x ∉ tsupport fun y => t y β := fun h =>
        hx (closure_mono (show Function.support (fun y => t y β) ⊆ Function.support t from
          fun y hy h0 => hy (congrFun h0 β)) h)
      have h1 : x ∉ tsupport fun y => fderiv ℝ (fun y => t y β) y (slotUnit i) := fun h =>
        hn (tsupport_fderiv_apply_subset ℝ (slotUnit i) h)
      have h2 : x ∉ tsupport fun y =>
          fderiv ℝ (fun z => fderiv ℝ (fun y => t y β) z (slotUnit i)) y (slotUnit i) := fun h =>
        h1 (tsupport_fderiv_apply_subset ℝ (slotUnit i) h)
      simp [slotSecond, image_eq_zero_of_notMem_tsupport h2]
    simp [this]

/-- The propagator does not depend on the transpose chosen: every gauge fixing has one, and
each gives `P(Φ)` on test arrays. -/
theorem propagator_eq_of_isTranspose {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T}
    (Φ : Parametrix G) :
    (∃ B, IsTranspose T.density G.op B) ∧ ∀ B, IsTranspose T.density G.op B →
      ∀ t, IsTestKernel t → propagator Φ t = (1 / 2 : ℝ) * ∑ i, Φ.1 (applyAt 1 B i t) := by
  have hT := G.isFieldOperator.isTranspose_transpose T.isSmoothPositiveDensity
  refine ⟨⟨_, hT⟩, fun B hB t ht => ?_⟩
  show (1 / 2 : ℝ) * _ = _
  congr 1
  exact Finset.sum_congr rfl fun i _ => congrArg Φ.1 (applyAt_congr_op
    (fun _ hu => BVTheory.IsTranspose.eq_apply T.isSmoothPositiveDensity hT hB hu) 1 i ht.1)

theorem sum_word_two (f : (Fin 2 → Fin 2) → ℝ) :
    ∑ α, f α = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  rw [show (Finset.univ : Finset (Fin 2 → Fin 2)) = {![0, 0], ![0, 1], ![1, 0], ![1, 1]} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

theorem updates (b : Fin 2) :
    Function.update (![0, 1] : Fin 2 → Fin 2) 0 b = ![b, 1] ∧
    Function.update (![0, 1] : Fin 2 → Fin 2) 1 b = ![0, b] ∧
    Function.update (![1, 0] : Fin 2 → Fin 2) 0 b = ![b, 0] ∧
    Function.update (![1, 0] : Fin 2 → Fin 2) 1 b = ![1, b] ∧
    Function.update (![0, 0] : Fin 2 → Fin 2) 0 b = ![b, 0] ∧
    Function.update (![0, 0] : Fin 2 → Fin 2) 1 b = ![0, b] := by
  revert b
  decide

/-- The integral over pairs of points in coordinates. -/
theorem integral_pair {h : (Fin 2 → Line) → ℝ} (hh : Continuous h) (hc : HasCompactSupport h) :
    ∫ x : Line, ∫ y : Line, h ![x, y] = ∫ p : ℝ × ℝ, h (pairPoint p) := by
  have hi : Integrable fun p : ℝ × ℝ => h (pairPoint p) :=
    (hh.comp contDiff_pairPoint.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (hc.image continuous_pairCoord) fun p hp =>
        show h (pairPoint p) = 0 from image_eq_zero_of_notMem_tsupport fun h' =>
          hp ⟨pairPoint p, h', by simp [pairPoint, coord_linePoint]⟩)
  simp only [integral_line]
  rw [Measure.volume_eq_prod] at hi ⊢
  exact (integral_prod _ hi).symm

theorem kernelIntegral_line {K t : Kernel lineFields 2} (hK : IsSmoothKernel K)
    (ht : IsTestKernel t) :
    kernelIntegral (E := lineFields) volume K t =
      ∫ p : ℝ × ℝ, (K (pairPoint p) ![0, 0] * t (pairPoint p) ![0, 0] +
        K (pairPoint p) ![0, 1] * t (pairPoint p) ![0, 1] +
        K (pairPoint p) ![1, 0] * t (pairPoint p) ![1, 0] +
        K (pairPoint p) ![1, 1] * t (pairPoint p) ![1, 1]) := by
  have hc : Continuous fun x => ∑ α : Fin 2 → Fin 2, K x α * t x α :=
    continuous_finsetSum _ fun α _ =>
      (contDiff_component hK α).continuous.mul (contDiff_component ht.1 α).continuous
  have hs : HasCompactSupport fun x => ∑ α : Fin 2 → Fin 2, K x α * t x α :=
    HasCompactSupport.intro ht.2 fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]
  rw [kernelIntegral, integral_pair hc hs]
  congr 1
  funext p
  rw [show (Finset.univ : Finset (Fin 2 → Fin 2)) = {![0, 0], ![0, 1], ![1, 0], ![1, 1]} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

theorem diagonalIntegral_line (t : Kernel lineFields 2) :
    diagonalIntegral (E := lineFields) volume (fun _ => !![0, -1; -1, 0]) t =
      -∫ b, mixed t (pairPoint (b, b)) := by
  rw [diagonalIntegral, integral_line, ← integral_neg]
  congr 1
  funext b
  simp [Fin.sum_univ_two, mixed, pairPoint]
  ring

theorem contDiff_mixedField {t : Kernel lineFields 2} (ht : IsSmoothKernel t) :
    ContDiff ℝ ∞ (mixed t) :=
  (contDiff_component ht _).add (contDiff_component ht _)

theorem hasCompactSupport_mixedField {t : Kernel lineFields 2} (ht : IsTestKernel t) :
    HasCompactSupport (mixed t) :=
  (hasCompactSupport_component ht _).add (hasCompactSupport_component ht _)

theorem slotSecond_add {F G : (Fin 2 → Line) → ℝ} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (i : Fin 2) (x : Fin 2 → Line) :
    slotSecond i (fun y => F y + G y) x = slotSecond i F x + slotSecond i G x := by
  simp only [slotSecond]
  rw [show (fun y => fderiv ℝ (fun y => F y + G y) y (slotUnit i)) =
      fun y => fderiv ℝ F y (slotUnit i) + fderiv ℝ G y (slotUnit i) from funext fun y => by
    rw [fderiv_fun_add (hF.differentiable (by simp) y) (hG.differentiable (by simp) y)]; rfl,
    fderiv_fun_add ((contDiff_slotDeriv hF i).differentiable (by simp) x)
      ((contDiff_slotDeriv hG i).differentiable (by simp) x)]
  simp
  ring

variable (f : ContDiffBump (0 : ℝ))

/-- The smooth remainder of a cut-off in the mixed components, with a factor. -/
def remainderKernel (c : ℝ) : Kernel lineFields 2 := fun x α =>
  if α = ![0, 1] ∨ α = ![1, 0] then c * CutoffGreen.remainder f (coord (x 0) - coord (x 1)) else 0

theorem isSmoothKernel_remainderKernel (c : ℝ) : IsSmoothKernel (remainderKernel f c) := by
  refine (isSmoothKernel_iff _).2 (contDiff_pi.2 fun α => ?_)
  simp only [remainderKernel]
  split
  · exact contDiff_const.mul ((CutoffGreen.contDiff_remainder f).comp
      ((contDiff_coord.comp (contDiff_apply ℝ Line (0 : Fin 2))).sub
        (contDiff_coord.comp (contDiff_apply ℝ Line (1 : Fin 2)))))
  · exact contDiff_const

theorem kernelIntegral_remainderKernel (c : ℝ) {t : Kernel lineFields 2} (ht : IsTestKernel t) :
    kernelIntegral (E := lineFields) volume (remainderKernel f c) t =
      c * ∫ p : ℝ × ℝ, CutoffGreen.remainder f (p.1 - p.2) * mixed t (pairPoint p) := by
  rw [kernelIntegral_line (isSmoothKernel_remainderKernel f c) ht, ← integral_const_mul]
  congr 1
  funext p
  simp [remainderKernel, mixed, pairPoint, coord_linePoint,
    show (![0, 0] : Fin 2 → Fin 2) ≠ ![0, 1] by decide,
    show (![0, 0] : Fin 2 → Fin 2) ≠ ![1, 0] by decide,
    show (![1, 1] : Fin 2 → Fin 2) ≠ ![0, 1] by decide,
    show (![1, 1] : Fin 2 → Fin 2) ≠ ![1, 0] by decide]
  ring

/-- **Example.** The cut-off Green functional is a parametrix. -/
theorem isParametrix_lineGreen : IsParametrix lineGaugeFixing (lineGreen f) where
  isDistribution := isDistribution_lineGreen
  isSymmetric := isSymmetric_lineGreen
  isOfDegree := isOfDegree_lineGreen
  hasProperSupport := hasProperSupport_lineGreen
  closed t ht := by
    show ∑ i, lineGreen f (applyAt 1 (transpose volume lineDifferential) i t) = 0
    simp only [applyAt_transpose isTranspose_lineDifferential 1 _ ht.1, Fin.sum_univ_two]
    rw [lineGreen_slotSecond (isTestKernel_applyAt_negSecond 1 _ 0 ht) 0
        (contDiff_component ht.1 ![1, 1]) (hasCompactSupport_component ht _) 1 fun x => ?_,
      lineGreen_slotSecond (isTestKernel_applyAt_negSecond 1 _ 1 ht) 1
        (contDiff_component ht.1 ![1, 1]) (hasCompactSupport_component ht _) (-1) fun x => ?_]
    · ring
    · simp [mixed, applyAt_negSecond 1 _ 1 ht.1, lineDifferentialMatrix, updates, Finset.filter_eq']
    · simp [mixed, applyAt_negSecond 1 _ 0 ht.1, lineDifferentialMatrix, updates]
  exists_smooth := by
    refine ⟨remainderKernel f (-1), isSmoothKernel_remainderKernel f _, fun t ht => ?_⟩
    show lineGreen f (applyAt 0 (transpose volume lineGaugeFixing.laplacian) 0 t) -
      diagonalIntegral (E := lineFields) volume (fun _ => !![0, -1; -1, 0]) t =
        kernelIntegral (E := lineFields) volume _ t
    rw [laplacian_lineGaugeFixing, applyAt_transpose isTranspose_laplacian 0 0 ht.1,
      lineGreen_slotSecond (isTestKernel_applyAt_negSecond 0 _ 0 ht) 0
        (contDiff_mixedField ht.1) (hasCompactSupport_mixedField ht) 1 fun x => ?_,
      diagonalIntegral_line, kernelIntegral_remainderKernel f _ ht]
    · ring
    · show _ = 1 * slotSecond 0 (fun y => t y ![0, 1] + t y ![1, 0]) x
      rw [slotSecond_add (contDiff_component ht.1 _) (contDiff_component ht.1 _)]
      simp [mixed, applyAt_negSecond 0 _ 0 ht.1, Matrix.one_apply, updates]

/-- The parametrix of a cut-off. -/
def lineParametrix : Parametrix lineGaugeFixing := ⟨lineGreen f, isParametrix_lineGreen f⟩

/-- A smooth cut-off of a pair of points near the diagonal. -/
def nearDiagonal (φ ψ : ContDiffBump (0 : ℝ)) : Kernel lineFields 2 := fun x α =>
  if α = ![0, 1] then φ (coord (x 0)) * ψ (coord (x 0) - coord (x 1)) else 0

theorem isTestKernel_nearDiagonal (φ ψ : ContDiffBump (0 : ℝ)) :
    IsTestKernel (nearDiagonal φ ψ) := by
  refine ⟨(isSmoothKernel_iff _).2 (contDiff_pi.2 fun α => ?_), ?_⟩
  · simp only [nearDiagonal]
    split
    · exact (φ.contDiff.comp (contDiff_coord.comp (contDiff_apply ℝ Line (0 : Fin 2)))).mul
        (ψ.contDiff.comp ((contDiff_coord.comp (contDiff_apply ℝ Line (0 : Fin 2))).sub
          (contDiff_coord.comp (contDiff_apply ℝ Line (1 : Fin 2)))))
    · exact contDiff_const
  · refine HasCompactSupport.intro
      ((φ.hasCompactSupport.isCompact.prod ψ.hasCompactSupport.isCompact).image
        (contDiff_pairPoint.continuous.comp
          (continuous_fst.prodMk (continuous_fst.sub continuous_snd)))) fun x hx => funext fun α => ?_
    by_contra h
    simp only [nearDiagonal, Pi.zero_apply] at h
    split at h
    · refine hx ⟨(coord (x 0), coord (x 0) - coord (x 1)), ⟨subset_tsupport _ (left_ne_zero_of_mul h),
        subset_tsupport _ (right_ne_zero_of_mul h)⟩, funext fun i => ?_⟩
      fin_cases i <;> simp [pairPoint, linePoint_coord]
    · exact h rfl

/-- The kernel of the identity is not smooth. -/
theorem not_exists_kernel_diagonal {c : ℝ} (hc : c ≠ 0) :
    ¬∃ k : Kernel lineFields 2, IsSmoothKernel k ∧ ∀ t, IsTestKernel t →
      c * diagonalIntegral (E := lineFields) volume (fun _ => !![0, -1; -1, 0]) t =
        kernelIntegral (E := lineFields) volume k t := by
  rintro ⟨k, hk, h⟩
  let φ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hφ : 0 < ∫ a, φ a := φ.integral_pos
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (-3 : ℝ) 3)).exists_bound_of_continuousOn
      ((contDiff_component hk ![0, 1]).continuous.comp contDiff_pairPoint.continuous).continuousOn
  have hbound : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → |c| * ∫ a, φ a ≤ (|C| * (2 * ε)) * ∫ a, φ a := by
    intro ε hε hε1
    let ψ : ContDiffBump (0 : ℝ) := ⟨ε / 2, ε, by linarith, by linarith⟩
    have ht := isTestKernel_nearDiagonal φ ψ
    have hval := h _ ht
    rw [diagonalIntegral_line, kernelIntegral_line hk ht] at hval
    have hd : ∀ b, mixed (nearDiagonal φ ψ) (pairPoint (b, b)) = φ b := fun b => by
      simp [mixed, nearDiagonal, pairPoint, coord_linePoint,
        show (![1, 0] : Fin 2 → Fin 2) ≠ ![0, 1] by decide,
        ψ.one_of_mem_closedBall (Metric.mem_closedBall_self ψ.rIn_pos.le)]
    simp only [hd] at hval
    have hL : |c| * ∫ a, φ a = ‖c * -∫ a, φ a‖ := by
      rw [norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hφ]
    rw [hL, hval]
    have hi : Integrable (fun p : ℝ × ℝ => |C| * (φ p.1 * ψ (p.1 - p.2))) := by
      refine (continuous_const.mul ((φ.continuous.comp continuous_fst).mul (ψ.continuous.comp
        (continuous_fst.sub continuous_snd)))).integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.intro ((φ.hasCompactSupport.isCompact.prod
        ψ.hasCompactSupport.isCompact).image (continuous_fst.prodMk
          (continuous_fst.sub continuous_snd))) fun p hp => ?_
      by_contra hne
      simp only [Pi.mul_apply, Function.comp_apply, mul_eq_zero, not_or] at hne
      exact hp ⟨(p.1, p.1 - p.2), ⟨subset_tsupport _ hne.2.1, subset_tsupport _ hne.2.2⟩, by simp⟩
    refine (norm_integral_le_of_norm_le hi (Eventually.of_forall fun p => ?_)).trans ?_
    · simp [nearDiagonal, pairPoint, coord_linePoint,
        show (![0, 0] : Fin 2 → Fin 2) ≠ ![0, 1] by decide,
        show (![1, 0] : Fin 2 → Fin 2) ≠ ![0, 1] by decide,
        show (![1, 1] : Fin 2 → Fin 2) ≠ ![0, 1] by decide]
      by_cases hp : φ p.1 * ψ (p.1 - p.2) = 0
      · rcases mul_eq_zero.1 hp with h | h <;> simp [h]
      · have h1 : |p.1| < 2 := by
          by_contra hh
          exact hp (mul_eq_zero_of_left (φ.zero_of_le_dist
            (by simpa [Real.dist_eq, φ] using not_lt.1 hh)) _)
        have h2 : |p.1 - p.2| < ε := by
          by_contra hh
          exact hp (mul_eq_zero_of_right _ (ψ.zero_of_le_dist
            (by simpa [Real.dist_eq, ψ] using not_lt.1 hh)))
        rw [abs_lt] at h1 h2
        have hb := hC p ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        rw [abs_of_nonneg φ.nonneg, abs_of_nonneg ψ.nonneg]
        exact mul_le_mul_of_nonneg_right ((hb : |k (pairPoint p) ![0, 1]| ≤ C).trans (le_abs_self C))
          (mul_nonneg φ.nonneg ψ.nonneg)
    · rw [Measure.volume_eq_prod] at hi ⊢
      rw [integral_prod _ hi]
      simp only [integral_const_mul]
      simp only [fun a : ℝ => integral_sub_left_eq_self (fun z => (ψ : ℝ → ℝ) z) volume a,
        integral_mul_const]
      have hψ : ∫ z, ψ z ≤ 2 * ε := by
        refine (ψ.integral_le_measure_closedBall (μ := volume)).trans (le_of_eq ?_)
        rw [Measure.real, Real.volume_closedBall, ENNReal.toReal_ofReal (by positivity)]
      have := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hψ hφ.le) (abs_nonneg C)
      linarith
  have hε := hbound (min 1 (|c| / (4 * |C| + 4))) (lt_min one_pos
    (div_pos (abs_pos.2 hc) (by positivity))) (min_le_left _ _)
  have h3 : |C| * (2 * min 1 (|c| / (4 * |C| + 4))) < |c| := by
    have h4 : min 1 (|c| / (4 * |C| + 4)) ≤ |c| / (4 * |C| + 4) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h4
    nlinarith [abs_pos.2 hc, abs_nonneg C, le_min zero_le_one
      (le_of_lt (div_pos (abs_pos.2 hc) (by positivity : (0 : ℝ) < 4 * |C| + 4)))]
  nlinarith

/-- Zero is no parametrix: the Laplacian has to be inverted up to a smooth kernel. -/
theorem not_isParametrix_zero : ¬IsParametrix lineGaugeFixing 0 := by
  intro h
  obtain ⟨k, hk, he⟩ := h.exists_smooth
  refine not_exists_kernel_diagonal (c := -1) (by norm_num) ⟨k, hk, fun t ht => ?_⟩
  have := he t ht
  simpa [lineTheory] using this

/-- The propagator of the parametrix is the cut-off `|x - y| / 2` in the field components. -/
theorem propagator_lineParametrix {t : Kernel lineFields 2} (ht : IsTestKernel t) :
    propagator (lineParametrix f) t =
      ∫ p : ℝ × ℝ, CutoffGreen.green f (p.1 - p.2) * t (pairPoint p) ![0, 0] := by
  show (1 / 2 : ℝ) * ∑ i, lineGreen f (applyAt 1 (transpose volume lineGauge) i t) = _
  simp only [applyAt_transpose isTranspose_lineGauge 1 _ ht.1, Fin.sum_univ_two]
  have hu : ∀ i : Fin 2, IsTestKernel
      (applyAt 1 (componentOp 1 lineGaugeMatrix.transpose id : FieldOp lineFields) i t) := fun i => by
    refine ⟨(isSmoothKernel_iff _).2 (contDiff_pi.2 fun α => ?_), HasCompactSupport.intro ht.2
      fun x hx => funext fun α => ?_⟩
    · simp only [applyAt, componentOp, id, Function.update_eq_self]
      exact contDiff_const.mul (ContDiff.sum fun b _ =>
        contDiff_const.mul (contDiff_component ht.1 _))
    · simp [applyAt, componentOp, image_eq_zero_of_notMem_tsupport hx]
  have hm : ∀ (i : Fin 2) (p : ℝ × ℝ),
      mixed (applyAt 1 (componentOp 1 lineGaugeMatrix.transpose id : FieldOp lineFields) i t)
        (pairPoint p) = t (pairPoint p) ![0, 0] := fun i p => by
    fin_cases i <;>
      simp [mixed, applyAt, componentOp, lineGaugeMatrix, updates, Finset.filter_eq']
  simp only [lineGreen_apply (hu _).1 ((hu _).2.inter_right (isClosed_band f)), hm]
  ring

/-- **Example.** The remainder is the regularised kernel: `K_id - Q P` is smooth. -/
theorem isRegularisedKernel_lineParametrix :
    IsRegularisedKernel (lineParametrix f) (remainderKernel f 1) := by
  refine ⟨isSmoothKernel_remainderKernel f 1, fun t ht => ?_⟩
  show diagonalIntegral (E := lineFields) volume (fun _ => !![0, -1; -1, 0]) t -
    ∑ j, propagator (lineParametrix f) (applyAt 1 (transpose volume lineDifferential) j t) =
      kernelIntegral (E := lineFields) volume _ t
  simp only [applyAt_transpose isTranspose_lineDifferential 1 _ ht.1, Fin.sum_univ_two]
  rw [propagator_lineParametrix f (isTestKernel_applyAt_negSecond 1 _ 0 ht),
    propagator_lineParametrix f (isTestKernel_applyAt_negSecond 1 _ 1 ht)]
  have e0 : ∀ x, applyAt 1 (componentOp 1 lineDifferentialMatrix.transpose negSecond :
      FieldOp lineFields) 0 t x ![0, 0] = slotSecond 0 (fun y => t y ![1, 0]) x := fun x => by
    simp [applyAt_negSecond 1 _ 0 ht.1, lineDifferentialMatrix, updates]
  have e1 : ∀ x, applyAt 1 (componentOp 1 lineDifferentialMatrix.transpose negSecond :
      FieldOp lineFields) 1 t x ![0, 0] = slotSecond 1 (fun y => t y ![0, 1]) x := fun x => by
    simp [applyAt_negSecond 1 _ 1 ht.1, lineDifferentialMatrix, updates, Finset.filter_eq']
  have hg : ∀ α, ContDiff ℝ ∞ fun p : ℝ × ℝ => t (pairPoint p) α := fun α =>
    (contDiff_component ht.1 α).comp contDiff_pairPoint
  have hgc : ∀ α, HasCompactSupport fun p : ℝ × ℝ => t (pairPoint p) α := fun α =>
    HasCompactSupport.intro (ht.2.image continuous_pairCoord) fun p hp =>
      show t (pairPoint p) α = 0 from congrFun (image_eq_zero_of_notMem_tsupport fun h' =>
        hp ⟨pairPoint p, h', by simp [pairPoint, coord_linePoint]⟩) α
  simp only [e0, e1, slotSecond_zero_pairPoint (contDiff_component ht.1 _),
    slotSecond_one_pairPoint (contDiff_component ht.1 _), mul_neg, integral_neg]
  rw [CutoffGreen.integral_green_sub_mul_deriv_deriv (hg _) (hgc _),
    CutoffGreen.integral_green_sub_mul_deriv_deriv' (hg _) (hgc _),
    diagonalIntegral_line, kernelIntegral_remainderKernel f _ ht]
  have hdiag : ∀ α, Integrable fun b : ℝ => t (pairPoint (b, b)) α := fun α =>
    ((hg α).continuous.comp (continuous_id.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro ((hgc α).image continuous_fst) fun b hb =>
        show t (pairPoint (b, b)) α = 0 from
          image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × ℝ => t (pairPoint p) α)
            fun h => hb ⟨(b, b), h, rfl⟩)
  have hrem : ∀ α, Integrable fun p : ℝ × ℝ =>
      CutoffGreen.remainder f (p.1 - p.2) * t (pairPoint p) α := fun α =>
    (((CutoffGreen.contDiff_remainder f).continuous.comp (continuous_fst.sub continuous_snd)).mul
      (hg α).continuous).integrable_of_hasCompactSupport (hgc α).mul_left
  simp only [mixed, mul_add]
  rw [integral_add (hdiag _) (hdiag _), integral_add (hrem _) (hrem _)]
  ring

/-- Zero is not the regularised kernel: the remainder has total mass `-1`. -/
theorem not_isRegularisedKernel_zero : ¬IsRegularisedKernel (lineParametrix f) 0 := by
  intro h
  let φ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let ψ : ContDiffBump (0 : ℝ) := ⟨f.rOut + 1, f.rOut + 2, by linarith [f.rOut_pos], by linarith⟩
  have ht := isTestKernel_nearDiagonal φ ψ
  have e := (h.2 _ ht).symm.trans ((isRegularisedKernel_lineParametrix f).2 _ ht)
  have e0 : kernelIntegral (E := lineFields) volume 0 (nearDiagonal φ ψ) = 0 := by
    simp [kernelIntegral]
  rw [e0, kernelIntegral_remainderKernel f 1 ht, one_mul] at e
  have hm : ∀ p : ℝ × ℝ, CutoffGreen.remainder f (p.1 - p.2) *
      mixed (nearDiagonal φ ψ) (pairPoint p) = φ p.1 * CutoffGreen.remainder f (p.1 - p.2) := by
    intro p
    simp only [mixed, nearDiagonal, pairPoint, coord_linePoint, Matrix.cons_val_zero,
      Matrix.cons_val_one, show (![1, 0] : Fin 2 → Fin 2) ≠ ![0, 1] by decide, if_false, if_true,
      add_zero]
    rcases le_or_gt |p.1 - p.2| f.rOut with hp | hp
    · rw [ψ.one_of_mem_closedBall (by
        simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, ψ]
        linarith)]
      ring
    · rw [CutoffGreen.remainder_eq_zero hp]
      ring
  simp only [hm] at e
  have hi : Integrable fun p : ℝ × ℝ => φ p.1 * CutoffGreen.remainder f (p.1 - p.2) := by
    refine ((φ.continuous.comp continuous_fst).mul ((CutoffGreen.contDiff_remainder f).continuous.comp
      (continuous_fst.sub continuous_snd))).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro ((φ.hasCompactSupport.isCompact.prod
      (CutoffGreen.hasCompactSupport_remainder f).isCompact).image (continuous_fst.prodMk
        (continuous_fst.sub continuous_snd))) fun p hp => ?_
    by_contra hne
    simp only [Function.comp_apply, Pi.mul_apply, mul_eq_zero, not_or] at hne
    exact hp ⟨(p.1, p.1 - p.2), ⟨subset_tsupport _ hne.1, subset_tsupport _ hne.2⟩, by simp⟩
  rw [Measure.volume_eq_prod] at e hi
  rw [integral_prod _ hi] at e
  simp only [integral_const_mul,
    fun a : ℝ => integral_sub_left_eq_self (CutoffGreen.remainder f) volume a,
    CutoffGreen.integral_remainder, integral_mul_const] at e
  have := φ.integral_pos (μ := volume)
  linarith

/-- The kernel with the given even profile in the field components. -/
def fieldKernel (k : ℝ → ℝ) : Kernel lineFields 2 := fun x α =>
  if α = ![0, 0] then k (coord (x 0) - coord (x 1)) else 0

theorem isSmoothKernel_fieldKernel {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) :
    IsSmoothKernel (fieldKernel k) := by
  refine (isSmoothKernel_iff _).2 (contDiff_pi.2 fun α => ?_)
  simp only [fieldKernel]
  split
  · exact hk.comp ((contDiff_coord.comp (contDiff_apply ℝ Line (0 : Fin 2))).sub
      (contDiff_coord.comp (contDiff_apply ℝ Line (1 : Fin 2))))
  · exact contDiff_const

theorem contDiff_green_sub (f g : ContDiffBump (0 : ℝ)) :
    ContDiff ℝ ∞ fun z => CutoffGreen.green g z - CutoffGreen.green f z := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  rcases eq_or_ne z 0 with rfl | hz
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [f.eventuallyEq_one, g.eventuallyEq_one] with y hy hy'
    simp [CutoffGreen.green, hy, hy']
  · exact ((((contDiffAt_norm ℝ hz).div_const 2).mul g.contDiffAt)).sub
      (((contDiffAt_norm ℝ hz).div_const 2).mul f.contDiffAt)

/-- **Example.** Two cut-offs differ by a smooth propagator. -/
theorem isPropagatorDifference_lineParametrix (g : ContDiffBump (0 : ℝ)) :
    IsPropagatorDifference (lineParametrix f) (lineParametrix g)
      (fieldKernel fun z => CutoffGreen.green g z - CutoffGreen.green f z) := by
  refine ⟨isSmoothKernel_fieldKernel (contDiff_green_sub f g), fun t ht => ?_⟩
  show propagator (lineParametrix g) t - propagator (lineParametrix f) t =
    kernelIntegral (E := lineFields) volume _ t
  have hgc : HasCompactSupport fun p : ℝ × ℝ => t (pairPoint p) ![0, 0] :=
    HasCompactSupport.intro (ht.2.image continuous_pairCoord) fun p hp =>
      show t (pairPoint p) ![0, 0] = 0 from congrFun (image_eq_zero_of_notMem_tsupport fun h' =>
        hp ⟨pairPoint p, h', by simp [pairPoint, coord_linePoint]⟩) _
  have hint : ∀ h : ContDiffBump (0 : ℝ), Integrable fun p : ℝ × ℝ =>
      CutoffGreen.green h (p.1 - p.2) * t (pairPoint p) ![0, 0] := fun h =>
    (((CutoffGreen.continuous_green h).comp (continuous_fst.sub continuous_snd)).mul
      ((contDiff_component ht.1 _).comp contDiff_pairPoint).continuous)
      |>.integrable_of_hasCompactSupport hgc.mul_left
  rw [propagator_lineParametrix g ht, propagator_lineParametrix f ht,
    kernelIntegral_line (isSmoothKernel_fieldKernel (contDiff_green_sub f g)) ht,
    ← integral_sub (hint g) (hint f)]
  congr 1
  funext p
  simp [fieldKernel, pairPoint, coord_linePoint,
    show (![0, 1] : Fin 2 → Fin 2) ≠ ![0, 0] by decide,
    show (![1, 0] : Fin 2 → Fin 2) ≠ ![0, 0] by decide,
    show (![1, 1] : Fin 2 → Fin 2) ≠ ![0, 0] by decide]
  ring

/-- A parametrix is within every set containing its band and in no smaller one. -/
theorem isWithin_lineParametrix_iff (W : Set (Fin 2 → Line)) :
    (lineParametrix f).IsWithin W ↔ band f ⊆ W := by
  show distSupport (lineGreen f) ⊆ W ↔ _
  rw [distSupport_lineGreen]

/-! ### Parametrices tending to zero -/

/-- The cut-off of radius `1 / (j + 1)`. -/
def shrinkingBump (j : ℕ) : ContDiffBump (0 : ℝ) :=
  ⟨1 / (2 * ((j : ℝ) + 1)), 1 / ((j : ℝ) + 1), by positivity,
    one_div_lt_one_div_of_lt (by positivity) (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])⟩

theorem abs_integral_green_mul_le {g : ℝ → ℝ} {C : ℝ} (hC : ∀ a, |g a| ≤ C) (a : ℝ) :
    |∫ t, CutoffGreen.green f t * g (a - t)| ≤ C * f.rOut ^ 2 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-f.rOut) f.rOut)
    (fun t ht => by
      rw [CutoffGreen.green_eq_zero f, zero_mul]
      by_contra h
      exact ht ⟨(abs_lt.1 (not_le.1 h)).1.le, (abs_lt.1 (not_le.1 h)).2.le⟩), ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top (C := f.rOut / 2 * C)
    fun t ht => ?_).trans (le_of_eq ?_)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (CutoffGreen.green_nonneg f t)]
    refine mul_le_mul ?_ (hC _) (abs_nonneg _) (by linarith [f.rOut_pos])
    calc CutoffGreen.green f t = |t| / 2 * f t := rfl
      _ ≤ f.rOut / 2 * 1 :=
        mul_le_mul (by linarith [abs_le.2 ⟨ht.1, ht.2⟩]) f.le_one f.nonneg
          (by linarith [f.rOut_pos])
      _ = f.rOut / 2 := mul_one _
  · rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [f.rOut_pos])]
    ring

theorem contDiff_nat_iteratedDeriv {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ∀ m : ℕ, ContDiff ℝ 1 (iteratedDeriv m φ) := fun m => by
  have : ContDiff ℝ ∞ (iteratedDeriv m φ) := by
    induction m with
    | zero => simpa using hφ
    | succ m ih => rw [iteratedDeriv_succ]; exact contDiff_deriv' ih
  exact this.of_le (by simp)

open scoped Convolution in
theorem iteratedDeriv_green_convolution {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (m : ℕ) :
    iteratedDeriv m (CutoffGreen.green f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] φ) =
      CutoffGreen.green f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] iteratedDeriv m φ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    funext a
    have hc : ∀ k, HasCompactSupport (iteratedDeriv k φ) := fun k => by
      induction k with
      | zero => simpa using hφc
      | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv
    exact ((hc m).hasDerivAt_convolution_right _ (CutoffGreen.continuous_green f).locallyIntegrable
      (contDiff_nat_iteratedDeriv hφ m) a).deriv

theorem iteratedDeriv_vec {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (m : ℕ) :
    iteratedDeriv m (fun a => (![w a, 0] : Fin 2 → ℝ)) = fun a => ![iteratedDeriv m w a, 0] := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    funext a
    refine (hasDerivAt_pi.2 fun i => ?_).deriv
    fin_cases i
    · simpa using
        (hw.differentiable_iteratedDeriv m (by exact WithTop.coe_lt_coe.2 (ENat.natCast_lt_top m))
          a).hasDerivAt
    · simpa using hasDerivAt_const a (0 : ℝ)

theorem isTestKernel_pairKernel {u v : Line → Fin 2 → ℝ}
    (hu : ContMDiff (𝓡 1) 𝓘(ℝ, Fin 2 → ℝ) ∞ u) (huc : HasCompactSupport u)
    (hv : ContMDiff (𝓡 1) 𝓘(ℝ, Fin 2 → ℝ) ∞ v) (hvc : HasCompactSupport v) :
    IsTestKernel (pairKernel (E := lineFields) u v) := by
  refine ⟨(isSmoothKernel_iff _).2 (contDiff_pi.2 fun α => ?_), ?_⟩
  · exact ((contDiff_pi.1 (contMDiff_iff_contDiff.1 hu) _).comp (contDiff_apply ℝ Line 0)).mul
      ((contDiff_pi.1 (contMDiff_iff_contDiff.1 hv) _).comp (contDiff_apply ℝ Line 1))
  · refine HasCompactSupport.intro
      (isCompact_univ_pi (s := ![tsupport u, tsupport v])
        (by simp [Fin.forall_fin_two, huc.isCompact, hvc.isCompact])) fun x hx => funext fun α => ?_
    simp only [Set.mem_univ_pi, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      not_and_or] at hx
    rcases hx with h | h <;> simp [pairKernel, image_eq_zero_of_notMem_tsupport h]

open scoped Convolution in
/-- **Example.** The cut-off parametrices of shrinking radius tend to zero. -/
theorem tendsToZero_lineParametrix :
    TendsToZero fun j => lineParametrix (shrinkingBump j) := by
  intro W K hW hK
  obtain ⟨δ, hδ, hsub⟩ := (hK.image (continuous_pi fun _ : Fin 2 => continuous_id)
    ).exists_thickening_subset_open hW.1 (by rintro _ ⟨x, -, rfl⟩; exact hW.2 x)
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)] with j hj
  rintro x ⟨hx, hxK⟩
  rw [show (lineParametrix (shrinkingBump j)).1 = lineGreen (shrinkingBump j) from rfl,
    distSupport_lineGreen] at hx
  refine hsub (Metric.mem_thickening_iff.2 ⟨_, ⟨x 0, hxK, rfl⟩, (dist_pi_lt_iff hδ).2 fun i => ?_⟩)
  fin_cases i
  · simpa using hδ
  · rw [EuclideanSpace.dist_eq]
    simp only [Fin.sum_univ_one, Real.dist_eq, sq_abs, Real.sqrt_sq_eq_abs]
    refine lt_of_le_of_lt ?_ hj
    rw [abs_sub_comm]
    exact hx

open scoped Convolution in
/-- **Example.** Their propagators tend to zero. -/
theorem propagatorsTendToZero_lineParametrix :
    PropagatorsTendToZero fun j => lineParametrix (shrinkingBump j) := by
  intro u hu huc
  let φ : ℝ → ℝ := fun a => u (linePoint a) 0
  have hφ : ContDiff ℝ ∞ φ :=
    (contDiff_pi.1 (contMDiff_iff_contDiff.1 hu) 0).comp contDiff_linePoint
  have hφc : HasCompactSupport φ :=
    hasCompactSupport_restrict (huc.comp_left (g := fun w : Fin 2 → ℝ => w 0) rfl)
  let w : ℕ → ℝ → ℝ := fun j =>
    CutoffGreen.green (shrinkingBump j) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] φ
  have hw : ∀ j, ContDiff ℝ ∞ (w j) := fun j =>
    hφc.contDiff_convolution_right _ (CutoffGreen.continuous_green _).locallyIntegrable hφ
  let v : ℕ → Line → Fin 2 → ℝ := fun j x => ![w j (coord x), 0]
  have hv : ∀ j, ContMDiff (𝓡 1) 𝓘(ℝ, Fin 2 → ℝ) ∞ (v j) := fun j =>
    contMDiff_iff_contDiff.2 (contDiff_pi.2 fun i => by
      fin_cases i
      · exact (hw j).comp contDiff_coord
      · simpa [v] using contDiff_const)
  refine ⟨v, hv, fun j u' hu' huc' => ?_, fun r L hL C hC => ?_⟩
  · show propagator _ _ = ∫ x, _
    rw [propagator_lineParametrix _ (isTestKernel_pairKernel hu' huc' hu huc), integral_line]
    let φ' : ℝ → ℝ := fun a => u' (linePoint a) 0
    have hi : Integrable fun p : ℝ × ℝ =>
        CutoffGreen.green (shrinkingBump j) (p.1 - p.2) * (φ' p.1 * φ p.2) := by
      have hφ' : HasCompactSupport φ' :=
        hasCompactSupport_restrict (huc'.comp_left (g := fun w : Fin 2 → ℝ => w 0) rfl)
      refine (((CutoffGreen.continuous_green _).comp (continuous_fst.sub continuous_snd)).mul
        ((((contDiff_pi.1 (contMDiff_iff_contDiff.1 hu') 0).comp contDiff_linePoint).continuous.comp
          continuous_fst).mul (hφ.continuous.comp continuous_snd))).integrable_of_hasCompactSupport
        (HasCompactSupport.intro (hφ'.isCompact.prod hφc.isCompact) fun p hp => ?_)
      simp only [Set.mem_prod, not_and_or] at hp
      rcases hp with h | h
      · simp [show u' (linePoint p.1) 0 = 0 from image_eq_zero_of_notMem_tsupport (f := φ') h]
      · simp [show φ p.2 = 0 from image_eq_zero_of_notMem_tsupport h]
    rw [show (∫ p : ℝ × ℝ, CutoffGreen.green (shrinkingBump j) (p.1 - p.2) *
        pairKernel (E := lineFields) u' u (pairPoint p) ![0, 0]) =
        ∫ p : ℝ × ℝ, CutoffGreen.green (shrinkingBump j) (p.1 - p.2) * (φ' p.1 * φ p.2) from rfl]
    rw [Measure.volume_eq_prod] at hi ⊢
    rw [integral_prod _ hi]
    congr 1
    funext a
    show _ = ∑ i, u' (linePoint a) i * v j (linePoint a) i
    simp only [Fin.sum_univ_two, v, coord_linePoint, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, add_zero, w, convolution_def, ContinuousLinearMap.mul_apply']
    rw [← integral_const_mul, ← integral_sub_left_eq_self _ volume a]
    congr 1
    funext b
    simp [φ']
    ring
  · obtain ⟨B, hB, hb⟩ := exists_bound_isDiffOpOfOrder hL hC
    choose D hD using fun m : ℕ => (hφ.continuous_iteratedDeriv m
      (by exact WithTop.coe_le_coe.2 le_top)).bounded_above_of_compact_support
        (show HasCompactSupport (iteratedDeriv m φ) by
          induction m with
          | zero => simpa using hφc
          | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv)
    have hle : ∀ j, ∀ x ∈ C,
        |L (v j) x| ≤ B * ∑ m ∈ Finset.range (r + 1), D m * (1 / ((j : ℝ) + 1)) ^ 2 := by
      intro j x hx
      refine (hb _ (hv j) x hx).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) hB)
      rw [show (fun a => v j (linePoint a)) = fun a => ![w j a, 0] from
        funext fun a => by simp [v, coord_linePoint], iteratedDeriv_vec (hw j)]
      refine (pi_norm_le_iff_of_nonneg ?_).2 fun i => ?_
      · exact mul_nonneg ((norm_nonneg _).trans (hD m 0)) (sq_nonneg _)
      · fin_cases i
        · simp only [w, iteratedDeriv_green_convolution _ hφ hφc, convolution_def]
          simpa [shrinkingBump] using abs_integral_green_mul_le (shrinkingBump j) (hD m) (coord x)
        · simpa using mul_nonneg ((norm_nonneg _).trans (hD m 0))
            (sq_nonneg (1 / ((j : ℝ) + 1)))
    have hlim : Tendsto (fun j : ℕ => B * ∑ m ∈ Finset.range (r + 1),
        D m * (1 / ((j : ℝ) + 1)) ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_finsetSum _ fun m _ =>
        (tendsto_one_div_add_atTop_nhds_zero_nat.pow 2).const_mul (D m)).const_mul B
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with j hj x hx
    simpa using (hle j x hx).trans_lt hj


/-! ### Uniform convergence is not enough -/

/-- A smooth profile equal to `t⁴` near `0`, supported in `[-2, 2]`. -/
def quartic (t : ℝ) : ℝ := (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : ℝ)) t * t ^ 4

theorem contDiff_quartic : ContDiff ℝ ∞ quartic :=
  (ContDiffBump.contDiff _).mul (contDiff_id.pow 4)

theorem quartic_eq_zero {t : ℝ} (h : 2 ≤ |t|) : quartic t = 0 := by
  simp [quartic, ContDiffBump.zero_of_le_dist (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : ℝ))
    (by simpa [Real.dist_eq] using h)]

theorem hasCompactSupport_quartic : HasCompactSupport quartic :=
  (ContDiffBump.hasCompactSupport _).mul_right

theorem iteratedDeriv_four_quartic : iteratedDeriv 4 quartic 0 = 24 := by
  have e : quartic =ᶠ[𝓝 0] fun t : ℝ => t ^ 4 := by
    filter_upwards [(⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : ℝ)).eventuallyEq_one]
      with t ht
    simp [quartic, ht]
  rw [e.iteratedDeriv_eq]
  simp

theorem integral_quartic_pos : 0 < ∫ t, quartic t := by
  refine contDiff_quartic.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    hasCompactSupport_quartic (fun t => mul_nonneg (ContDiffBump.nonneg _) (by positivity))
    (x := 1) ?_
  simp [quartic, ContDiffBump.one_of_mem_closedBall (⟨1, 2, one_pos, one_lt_two⟩ :
    ContDiffBump (0 : ℝ)) (show (1 : ℝ) ∈ Metric.closedBall 0 1 by simp)]

/-- The profile shrunk by the factor `j + 1`. -/
def squeezed (j : ℕ) (t : ℝ) : ℝ := quartic (((j : ℝ) + 1) * t)

theorem contDiff_squeezed (j : ℕ) : ContDiff ℝ ∞ (squeezed j) :=
  contDiff_quartic.comp (contDiff_const.mul contDiff_id)

theorem squeezed_eq_zero (j : ℕ) {t : ℝ} (h : 2 / ((j : ℝ) + 1) ≤ |t|) : squeezed j t = 0 := by
  refine quartic_eq_zero ?_
  have hp : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  rw [abs_mul, abs_of_pos hp]
  rw [div_le_iff₀ hp] at h
  linarith

theorem squeezed_eq_zero_of_two_le (j : ℕ) {t : ℝ} (h : 2 ≤ |t|) : squeezed j t = 0 :=
  squeezed_eq_zero j ((div_le_self two_pos.le (by simp)).trans h)

theorem hasCompactSupport_squeezed (j : ℕ) : HasCompactSupport (squeezed j) :=
  HasCompactSupport.intro (isCompact_Icc (a := (-2 : ℝ)) (b := 2)) fun t ht =>
    squeezed_eq_zero_of_two_le j (by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with h | h
      · linarith [neg_le_abs t]
      · linarith [le_abs_self t])

theorem iteratedDeriv_squeezed (j m : ℕ) (t : ℝ) :
    iteratedDeriv m (squeezed j) t =
      ((j : ℝ) + 1) ^ m * iteratedDeriv m quartic (((j : ℝ) + 1) * t) := by
  show iteratedDeriv m (fun t => quartic (((j : ℝ) + 1) * t)) t = _
  rw [iteratedDeriv_comp_const_mul (contDiff_quartic.of_le (by exact_mod_cast le_top)) ((j : ℝ) + 1)]

theorem contDiff_iteratedDeriv_infty {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (m : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv m g) := by
  induction m with
  | zero => simpa using hg
  | succ m ih => rw [iteratedDeriv_succ]; exact contDiff_deriv' ih

/-- The weight of the spike. -/
def spikeWeight (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1) ^ 3

/-- A smooth kernel in the mixed components, concentrated at the origin: `c φ(a) φ''(b)` and its
transposition. -/
def spikeKernel (j : ℕ) : Kernel lineFields 2 := fun x α =>
  if α = ![0, 1] then
    spikeWeight j * (squeezed j (coord (x 0)) * iteratedDeriv 2 (squeezed j) (coord (x 1)))
  else if α = ![1, 0] then
    spikeWeight j * (squeezed j (coord (x 1)) * iteratedDeriv 2 (squeezed j) (coord (x 0)))
  else 0

theorem isSmoothKernel_spikeKernel (j : ℕ) : IsSmoothKernel (spikeKernel j) := by
  have h2 := contDiff_iteratedDeriv_infty (contDiff_squeezed j) 2
  have h0 := contDiff_squeezed j
  have hc : ∀ i : Fin 2, ContDiff ℝ ∞ fun x : Fin 2 → Line => coord (x i) := fun i =>
    contDiff_coord.comp (contDiff_apply ℝ Line i)
  refine (isSmoothKernel_iff _).2 (contDiff_pi.2 fun α => ?_)
  simp only [spikeKernel]
  split_ifs
  exacts [contDiff_const.mul ((h0.comp (hc 0)).mul (h2.comp (hc 1))),
    contDiff_const.mul ((h0.comp (hc 1)).mul (h2.comp (hc 0))), contDiff_const]

theorem iteratedDeriv_squeezed_eq_zero (j : ℕ) {t : ℝ} (h : 2 / ((j : ℝ) + 1) < |t|) (m : ℕ) :
    iteratedDeriv m (squeezed j) t = 0 := by
  have e : squeezed j =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds h] with s hs
    exact squeezed_eq_zero j (le_of_lt hs)
  rw [e.iteratedDeriv_eq]
  simp

theorem spikeKernel_eq_zero (j : ℕ) {x : Fin 2 → Line}
    (h : ∃ i, 2 / ((j : ℝ) + 1) < |coord (x i)|) : spikeKernel j x = 0 := by
  funext α
  obtain ⟨i, hi⟩ := h
  obtain rfl | rfl : i = 0 ∨ i = 1 := by revert i; simp [Fin.forall_fin_two]
  all_goals simp [spikeKernel, squeezed_eq_zero j (le_of_lt hi), iteratedDeriv_squeezed_eq_zero j hi]

theorem tsupport_spikeKernel_subset (j : ℕ) :
    tsupport (spikeKernel j) ⊆ {x | ∀ i, |coord (x i)| ≤ 2 / ((j : ℝ) + 1)} := by
  refine closure_minimal (fun x hx => ?_) ?_
  · intro i
    by_contra hi
    exact hx (spikeKernel_eq_zero j ⟨i, not_le.1 hi⟩)
  · rw [Set.ofPred_forall]
    exact isClosed_iInter fun i =>
      isClosed_le (contDiff_coord.continuous.comp (continuous_apply i)).abs continuous_const

theorem hasCompactSupport_spikeKernel (j : ℕ) : HasCompactSupport (spikeKernel j) := by
  refine (isCompact_univ_pi fun _ : Fin 2 => ((isCompact_Icc (a := (-2 : ℝ)) (b := 2)).image
    contDiff_linePoint.continuous)).of_isClosed_subset (isClosed_tsupport _) fun x hx i _ => ?_
  have h := (tsupport_spikeKernel_subset j hx i).trans
    (div_le_self two_pos.le (by simp : (1 : ℝ) ≤ (j : ℝ) + 1))
  exact ⟨coord (x i), abs_le.1 h, linePoint_coord _⟩

theorem slotSecond_spike (c : ℝ) (g₀ g₁ : ℝ → ℝ) (h₀ : ContDiff ℝ ∞ g₀)
    (h₁ : ContDiff ℝ ∞ g₁) (x : Fin 2 → Line) :
    slotSecond 0 (fun y => c * (g₀ (coord (y 0)) * g₁ (coord (y 1)))) x =
        -(c * (iteratedDeriv 2 g₀ (coord (x 0)) * g₁ (coord (x 1)))) ∧
      slotSecond 1 (fun y => c * (g₀ (coord (y 0)) * g₁ (coord (y 1)))) x =
        -(c * (g₀ (coord (x 0)) * iteratedDeriv 2 g₁ (coord (x 1)))) := by
  have hF : ContDiff ℝ ∞ fun y : Fin 2 → Line => c * (g₀ (coord (y 0)) * g₁ (coord (y 1))) :=
    contDiff_const.mul ((h₀.comp (contDiff_coord.comp (contDiff_apply ℝ Line (0 : Fin 2)))).mul
      (h₁.comp (contDiff_coord.comp (contDiff_apply ℝ Line (1 : Fin 2)))))
  have hx : x = pairPoint (coord (x 0), coord (x 1)) :=
    funext fun i => by fin_cases i <;> simp [pairPoint, linePoint_coord]
  have d0 : ∀ t, DifferentiableAt ℝ g₀ t := fun t => h₀.differentiable (by simp) t
  have d1 : ∀ t, DifferentiableAt ℝ g₁ t := fun t => h₁.differentiable (by simp) t
  rw [hx, slotSecond_zero_pairPoint hF, slotSecond_one_pairPoint hF]
  simp [pairPoint, coord_linePoint, iteratedDeriv_succ]

theorem spikeKernel_closed (j : ℕ) :
    ∑ i, applyAt 1 lineTheory.differential i (spikeKernel j) = 0 := by
  funext x α
  have h0 := contDiff_squeezed j
  have h2 := contDiff_iteratedDeriv_infty h0 2
  have e := isSmoothKernel_spikeKernel j
  simp only [Fin.sum_univ_two, Pi.add_apply, Pi.zero_apply]
  show applyAt 1 (componentOp 1 lineDifferentialMatrix negSecond : FieldOp lineFields) 0 _ x α +
    applyAt 1 (componentOp 1 lineDifferentialMatrix negSecond : FieldOp lineFields) 1 _ x α = 0
  rw [applyAt_negSecond 1 _ 0 e, applyAt_negSecond 1 _ 1 e]
  rw [show α = ![α 0, α 1] from funext fun i => by fin_cases i <;> rfl]
  generalize α 0 = a
  generalize α 1 = b
  have k01 : (fun y => spikeKernel j y ![0, 1]) = fun y => spikeWeight j *
      (squeezed j (coord (y 0)) * iteratedDeriv 2 (squeezed j) (coord (y 1))) :=
    funext fun y => by simp [spikeKernel]
  have k10 : (fun y => spikeKernel j y ![1, 0]) = fun y => spikeWeight j *
      (iteratedDeriv 2 (squeezed j) (coord (y 0)) * squeezed j (coord (y 1))) :=
    funext fun y => by
      simp [spikeKernel, show (![1, 0] : Fin 2 → Fin 2) ≠ ![0, 1] by decide]
      exact Or.inl (mul_comm _ _)
  have k00 : slotSecond 0 (fun _ : Fin 2 → Line => (0 : ℝ)) x = 0 ∧
      slotSecond 1 (fun _ : Fin 2 → Line => (0 : ℝ)) x = 0 := by simp [slotSecond]
  have k00' : (fun y => spikeKernel j y ![0, 0]) = fun _ => 0 := funext fun y => by
    simp [spikeKernel, show (![0, 0] : Fin 2 → Fin 2) ≠ ![0, 1] by decide,
      show (![0, 0] : Fin 2 → Fin 2) ≠ ![1, 0] by decide]
  have u0 : Function.update (![1, 1] : Fin 2 → Fin 2) 0 0 = ![0, 1] := by decide
  have u1 : Function.update (![1, 1] : Fin 2 → Fin 2) 1 0 = ![1, 0] := by decide
  fin_cases a <;> fin_cases b <;>
    simp [lineDifferentialMatrix, updates, u0, u1, Finset.filter_eq', k01, k10, k00',
      k00.1, k00.2,
      (slotSecond_spike _ _ _ h0 h2 x).1, (slotSecond_spike _ _ _ h2 h0 x).2]

theorem exists_spikeParametrix (j : ℕ) : ∃ Ψ : Parametrix lineGaugeFixing,
    distSupport Ψ.1 ⊆ band (shrinkingBump j) ∪ tsupport (spikeKernel j) ∧
      ∀ t, IsTestKernel t → propagator Ψ t = propagator (lineParametrix (shrinkingBump j)) t +
        (1 / 2 : ℝ) * kernelIntegral (E := lineFields) volume
          (∑ i, applyAt 1 lineGauge i (spikeKernel j)) t := by
  suffices h : reindex (Equiv.swap (0 : Fin 2) 1) (spikeKernel j) = spikeKernel j ∧
      ∀ x α, lineFields.wordDegree α ≠ 1 → spikeKernel j x α = 0 by
    obtain ⟨Ψ, -, hsub, hP⟩ := FurtherTheory.BV.exists_parametrix_add
      (lineParametrix (shrinkingBump j)) (isSmoothKernel_spikeKernel j)
      (hasCompactSupport_spikeKernel j) (projectKernel_trivialBundle _) h.1 h.2 (spikeKernel_closed j)
    exact ⟨Ψ, (distSupport_lineGreen (f := shrinkingBump j)) ▸ hsub, hP⟩
  refine ⟨?_, ?_⟩
  · funext x α
    rw [reindex_swap_apply]
    rw [show α = ![α 0, α 1] from funext fun i => by fin_cases i <;> rfl]
    generalize α 0 = a
    generalize α 1 = b
    fin_cases a <;> fin_cases b <;>
      simp [spikeKernel, funext_iff, Fin.forall_fin_two]
  · intro x α hα
    simp only [spikeKernel]
    split_ifs with h h' <;> first | rfl | (subst_vars; simp [FieldBundle.wordDegree] at hα)

/-- Cut-off parametrices of shrinking radius with a shrinking spike added. -/
def spikedParametrix (j : ℕ) : Parametrix lineGaugeFixing := (exists_spikeParametrix j).choose

theorem gauge_spikeKernel (j : ℕ) (p : ℝ × ℝ) (α : Fin 2 → Fin 2) :
    (∑ i, applyAt 1 lineGauge i (spikeKernel j)) (pairPoint p) α =
      if α = ![0, 0] then spikeWeight j * (iteratedDeriv 2 (squeezed j) p.1 * squeezed j p.2 +
        squeezed j p.1 * iteratedDeriv 2 (squeezed j) p.2) else 0 := by
  simp only [Fin.sum_univ_two, Pi.add_apply, applyAt, lineGauge, componentOp, id,
    Function.update_eq_self]
  rw [show α = ![α 0, α 1] from funext fun i => by fin_cases i <;> rfl]
  generalize α 0 = a
  generalize α 1 = b
  fin_cases a <;> fin_cases b <;>
    simp [lineGaugeMatrix, spikeKernel, updates, Finset.filter_eq', Function.update, funext_iff,
      Fin.forall_fin_two, pairPoint, coord_linePoint] <;> ring

/-- The field that the spike adds to that of the propagator of a test field. -/
def spikeField (j : ℕ) (u : Line → Fin 2 → ℝ) : Line → Fin 2 → ℝ := fun x =>
  ![spikeWeight j / 2 *
      (iteratedDeriv 2 (squeezed j) (coord x) * (∫ b, squeezed j b * u (linePoint b) 0) +
        squeezed j (coord x) * ∫ b, iteratedDeriv 2 (squeezed j) b * u (linePoint b) 0), 0]

theorem contMDiff_spikeField (j : ℕ) (u : Line → Fin 2 → ℝ) :
    ContMDiff (𝓡 1) 𝓘(ℝ, Fin 2 → ℝ) ∞ (spikeField j u) :=
  contMDiff_iff_contDiff.2 (contDiff_pi.2 fun i => by
    fin_cases i
    · exact contDiff_const.mul ((((contDiff_iteratedDeriv_infty (contDiff_squeezed j) 2).comp
        contDiff_coord).mul contDiff_const).add
          (((contDiff_squeezed j).comp contDiff_coord).mul contDiff_const))
    · simpa [spikeField] using contDiff_const)

theorem continuous_component {u : Line → Fin 2 → ℝ}
    (hu : ContMDiff (𝓡 1) 𝓘(ℝ, Fin 2 → ℝ) ∞ u) (a : Fin 2) :
    Continuous fun b => u (linePoint b) a :=
  ((contDiff_pi.1 (contMDiff_iff_contDiff.1 hu) a).comp contDiff_linePoint).continuous

theorem propagator_pairKernel_of_spikes {Φ : ℕ → Parametrix lineGaugeFixing}
    (hΦ : ∀ j t, IsTestKernel t → propagator (Φ j) t =
      propagator (lineParametrix (shrinkingBump j)) t + (1 / 2 : ℝ) *
        kernelIntegral (E := lineFields) volume (∑ i, applyAt 1 lineGauge i (spikeKernel j)) t)
    (j : ℕ) {u u' : Line → Fin 2 → ℝ}
    (hu : ContMDiff (𝓡 1) 𝓘(ℝ, Fin 2 → ℝ) ∞ u) (huc : HasCompactSupport u)
    (hu' : ContMDiff (𝓡 1) 𝓘(ℝ, Fin 2 → ℝ) ∞ u') (hu'c : HasCompactSupport u') :
    propagator (Φ j) (pairKernel u' u) =
      propagator (lineParametrix (shrinkingBump j)) (pairKernel u' u) +
        ∫ x, ∑ a, u' x a * spikeField j u x a := by
  have ht := isTestKernel_pairKernel hu' hu'c hu huc
  have hK : IsSmoothKernel (∑ i, applyAt 1 lineGauge i (spikeKernel j)) :=
    isSmoothKernel_sum _ fun i _ =>
      isFieldOperator_lineGauge.isSmoothKernel_applyAt 1 i (isSmoothKernel_spikeKernel j)
  rw [hΦ j _ ht, kernelIntegral_line hK ht]
  congr 1
  simp only [gauge_spikeKernel, show (![0, 1] : Fin 2 → Fin 2) ≠ ![0, 0] by decide,
    show (![1, 0] : Fin 2 → Fin 2) ≠ ![0, 0] by decide,
    show (![1, 1] : Fin 2 → Fin 2) ≠ ![0, 0] by decide, if_true, if_false, zero_mul, add_zero]
  simp only [pairKernel, pairPoint, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [integral_line, ← integral_const_mul]
  set A := ∫ b, squeezed j b * u (linePoint b) 0 with hA
  set B := ∫ b, iteratedDeriv 2 (squeezed j) b * u (linePoint b) 0 with hB
  have hg := (contDiff_squeezed j).continuous
  have hg2 := (contDiff_iteratedDeriv_infty (contDiff_squeezed j) 2).continuous
  have hv := continuous_component hu 0
  have hv' := continuous_component hu' 0
  have hvc : HasCompactSupport fun b => u (linePoint b) 0 :=
    hasCompactSupport_restrict (huc.comp_left (g := fun w : Fin 2 → ℝ => w 0) rfl)
  have hv'c : HasCompactSupport fun b => u' (linePoint b) 0 :=
    hasCompactSupport_restrict (hu'c.comp_left (g := fun w : Fin 2 → ℝ => w 0) rfl)
  have hi : Integrable fun p : ℝ × ℝ => (1 / 2 : ℝ) * (spikeWeight j *
      (iteratedDeriv 2 (squeezed j) p.1 * squeezed j p.2 +
        squeezed j p.1 * iteratedDeriv 2 (squeezed j) p.2) *
      (u' (linePoint p.1) 0 * u (linePoint p.2) 0)) := by
    refine (continuous_const.mul ((continuous_const.mul (((hg2.comp continuous_fst).mul
      (hg.comp continuous_snd)).add ((hg.comp continuous_fst).mul (hg2.comp continuous_snd)))).mul
        ((hv'.comp continuous_fst).mul (hv.comp continuous_snd)))).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (hv'c.isCompact.prod hvc.isCompact) fun p hp => ?_)
    simp only [Set.mem_prod, not_and_or] at hp
    rcases hp with h | h
    · simp [show u' (linePoint p.1) 0 = 0 from
        image_eq_zero_of_notMem_tsupport (f := fun b => u' (linePoint b) 0) h]
    · simp [show u (linePoint p.2) 0 = 0 from
        image_eq_zero_of_notMem_tsupport (f := fun b => u (linePoint b) 0) h]
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod _ hi]
  congr 1
  funext a
  simp only [Fin.sum_univ_two, spikeField, coord_linePoint, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_zero, add_zero, ← hA, ← hB]
  have h1 : Integrable fun b => squeezed j b * u (linePoint b) 0 :=
    (hg.mul hv).integrable_of_hasCompactSupport hvc.mul_left
  have h2 : Integrable fun b => iteratedDeriv 2 (squeezed j) b * u (linePoint b) 0 :=
    (hg2.mul hv).integrable_of_hasCompactSupport hvc.mul_left
  rw [show (fun b : ℝ => (1 / 2 : ℝ) * (spikeWeight j *
      (iteratedDeriv 2 (squeezed j) a * squeezed j b +
        squeezed j a * iteratedDeriv 2 (squeezed j) b) *
      (u' (linePoint a) 0 * u (linePoint b) 0))) = fun b =>
      spikeWeight j / 2 * u' (linePoint a) 0 * iteratedDeriv 2 (squeezed j) a *
          (squeezed j b * u (linePoint b) 0) +
        spikeWeight j / 2 * u' (linePoint a) 0 * squeezed j a *
          (iteratedDeriv 2 (squeezed j) b * u (linePoint b) 0) from funext fun b => by ring,
    integral_add (h1.const_mul _) (h2.const_mul _), integral_const_mul, integral_const_mul,
    ← hA, ← hB]
  ring

theorem exists_bound_iteratedDeriv_quartic (m : ℕ) :
    ∃ D, ∀ t, |iteratedDeriv m quartic t| ≤ D := by
  refine (contDiff_iteratedDeriv_infty contDiff_quartic m).continuous
    |>.bounded_above_of_compact_support ?_
  induction m with
  | zero => simpa using hasCompactSupport_quartic
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv

/-- The fields that the spikes add tend to zero uniformly. -/
theorem spikeField_tendsto {u : Line → Fin 2 → ℝ}
    (hu : ContMDiff (𝓡 1) 𝓘(ℝ, Fin 2 → ℝ) ∞ u) (huc : HasCompactSupport u) :
    TendstoUniformly (fun j => spikeField j u) 0 atTop := by
  obtain ⟨D₀, h₀⟩ := exists_bound_iteratedDeriv_quartic 0
  obtain ⟨D₂, h₂⟩ := exists_bound_iteratedDeriv_quartic 2
  simp only [iteratedDeriv_zero] at h₀
  have hvc : HasCompactSupport fun b => u (linePoint b) 0 :=
    hasCompactSupport_restrict (huc.comp_left (g := fun w : Fin 2 → ℝ => w 0) rfl)
  have hvi : Integrable fun b => u (linePoint b) 0 :=
    (continuous_component hu 0).integrable_of_hasCompactSupport hvc
  set S := ∫ b, |u (linePoint b) 0| with hS
  have hbound : ∀ (g : ℝ → ℝ) (D : ℝ), (∀ t, |g t| ≤ D) →
      |∫ b, g b * u (linePoint b) 0| ≤ D * S := fun g D hD => by
    rw [hS, ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hvi.abs.const_mul D) (.of_forall fun b => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hD b) (abs_nonneg _)
  have hlim : Tendsto (fun j : ℕ => D₂ * D₀ * S * (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (D₂ * D₀ * S)
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with j hj x
  have hD₀ : 0 ≤ D₀ := (abs_nonneg _).trans (h₀ 0)
  have hD₂ : 0 ≤ D₂ := (abs_nonneg _).trans (h₂ 0)
  have hS0 : 0 ≤ S := integral_nonneg fun b => abs_nonneg _
  set N := (j : ℝ) + 1
  have hN : 0 < N := by positivity
  have hg2 : ∀ t, |iteratedDeriv 2 (squeezed j) t| ≤ N ^ 2 * D₂ := fun t => by
    rw [iteratedDeriv_squeezed, abs_mul, abs_of_nonneg (sq_nonneg N)]
    exact mul_le_mul_of_nonneg_left (h₂ _) (sq_nonneg N)
  have key : |spikeField j u x 0| ≤ D₂ * D₀ * S * (1 / N) := by
    simp only [spikeField, Matrix.cons_val_zero]
    rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ spikeWeight j / 2 by rw [spikeWeight]; positivity)]
    calc _ ≤ spikeWeight j / 2 * ((N ^ 2 * D₂) * (D₀ * S) + D₀ * (N ^ 2 * D₂ * S)) := by
          refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_))
            (by rw [spikeWeight]; positivity)
          · rw [abs_mul]
            exact mul_le_mul (hg2 _) (hbound _ _ fun t => h₀ _) (abs_nonneg _) (by positivity)
          · rw [abs_mul]
            exact mul_le_mul (h₀ _) (hbound _ _ hg2) (abs_nonneg _) hD₀
      _ = D₂ * D₀ * S * (1 / N) := by rw [spikeWeight]; field_simp; ring
  show dist (0 : Fin 2 → ℝ) (spikeField j u x) < ε
  rw [dist_comm, dist_zero_right]
  refine (pi_norm_lt_iff hε).2 fun a => ?_
  fin_cases a
  · simpa using key.trans_lt hj
  · simpa [spikeField] using hε

/-- **The spiked parametrices tend to zero and their propagators tend to zero uniformly**: for a
test field the fields they make of it do so with their values. -/
theorem spikedParametrix_uniform :
    TendsToZero spikedParametrix ∧ ∀ u : Line → Fin 2 → ℝ,
      ContMDiff (𝓡 1) 𝓘(ℝ, Fin 2 → ℝ) ∞ u → HasCompactSupport u →
      ∃ v : ℕ → Line → Fin 2 → ℝ, (∀ j, ContMDiff (𝓡 1) 𝓘(ℝ, Fin 2 → ℝ) ∞ (v j)) ∧
        (∀ j u', ContMDiff (𝓡 1) 𝓘(ℝ, Fin 2 → ℝ) ∞ u' → HasCompactSupport u' →
          propagator (spikedParametrix j) (pairKernel u' u) = ∫ x, ∑ a, u' x a * v j x a) ∧
        ∀ C : Set Line, IsCompact C → TendstoUniformlyOn v 0 atTop C := by
  refine ⟨fun W K hW hK => ?_, fun u hu huc => ?_⟩
  · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hW.1 (fun _ => linePoint 0) (hW.2 _)
    have ht : Tendsto (fun j : ℕ => 2 * (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
    filter_upwards [tendsToZero_lineParametrix W K hW hK, ht.eventually (gt_mem_nhds hδ)]
      with j hj hjδ x hx
    rcases (exists_spikeParametrix j).choose_spec.1 hx.1 with h | h
    · exact hj ⟨(distSupport_lineGreen (f := shrinkingBump j)).symm ▸ h, hx.2⟩
    · refine hball (Metric.mem_ball.2 ((dist_pi_lt_iff hδ).2 fun i => ?_))
      rw [EuclideanSpace.dist_eq]
      simp only [Fin.sum_univ_one, Real.dist_eq, sq_abs, Real.sqrt_sq_eq_abs]
      refine lt_of_le_of_lt ?_ hjδ
      have := tsupport_spikeKernel_subset j h i
      simpa [coord, linePoint, mul_one_div, div_eq_mul_inv] using this
  · obtain ⟨v, hv, he, hlim⟩ := propagatorsTendToZero_lineParametrix u hu huc
    refine ⟨fun j x => v j x + spikeField j u x, fun j => (hv j).add (contMDiff_spikeField j u),
      fun j u' hu' hu'c => ?_, fun C hC => ?_⟩
    · rw [propagator_pairKernel_of_spikes (fun j => (exists_spikeParametrix j).choose_spec.2)
        (Φ := spikedParametrix) j hu huc hu' hu'c, he j u' hu' hu'c]
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      rw [integral_add (integrable_sum_mul hu'.continuous hu'c (hv j).continuous)
        (integrable_sum_mul hu'.continuous hu'c (contMDiff_spikeField j u).continuous)]
    · have hv0 : ∀ a : Fin 2, TendstoUniformlyOn (fun j x => v j x a) 0 atTop C := fun a =>
        hlim 0 (fun w y => w y a) ⟨fun w hw => contMDiff_pi_space.1 hw a, fun _ _ _ _ => rfl,
          fun _ _ _ => rfl, fun fs hl _ w _ => by
            obtain ⟨g, rfl⟩ := List.length_eq_one_iff.1 hl
            funext y
            simp [iteratedCommutator, commutator]⟩ C hC
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [Metric.tendstoUniformly_iff.1 (spikeField_tendsto hu huc) (ε / 2) (by linarith),
        Metric.tendstoUniformlyOn_iff.1 (hv0 0) (ε / 2) (by linarith),
        Metric.tendstoUniformlyOn_iff.1 (hv0 1) (ε / 2) (by linarith)] with j h1 h2 h3 x hx
      have e1 : dist (0 : Fin 2 → ℝ) (spikeField j u x) < ε / 2 := h1 x
      rw [dist_comm, dist_zero_right, pi_norm_lt_iff (by linarith)] at e1
      show dist (0 : Fin 2 → ℝ) (v j x + spikeField j u x) < ε
      rw [dist_comm, dist_zero_right]
      refine (pi_norm_lt_iff hε).2 fun a => (norm_add_le _ _).trans_lt ?_
      have g2 := h2 x hx
      have g3 := h3 x hx
      simp only [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg] at g2 g3
      have := e1 a
      obtain rfl | rfl : a = 0 ∨ a = 1 := by revert a; simp [Fin.forall_fin_two]
      all_goals simp only [Real.norm_eq_abs] at *
      all_goals linarith

/-- The second derivative of the first component, as an operator. -/
theorem isDiffOpOfOrder_secondOfFirst :
    IsDiffOpOfOrder (𝓡 1) 2 fun (w : Line → Fin 2 → ℝ) => negSecond fun y => w y 0 :=
  isDiffOpOfOrder_negSecond.comp (r' := 0) (B := fun (w : Line → Fin 2 → ℝ) y => w y 0)
    ⟨fun w hw => contMDiff_pi_space.1 hw 0, fun _ _ _ _ => rfl, fun _ _ _ => rfl,
      fun fs hl _ w _ => by
        obtain ⟨g, rfl⟩ := List.length_eq_one_iff.1 hl
        funext y
        simp [iteratedCommutator, commutator]⟩

/-- **Uniform convergence is not enough**: where spikes are added to shrinking cut-offs the
propagators do not tend to zero, as their second derivatives do not. -/
theorem not_propagatorsTendToZero_of_spikes : ∀ Φ : ℕ → Parametrix lineGaugeFixing,
    (∀ j t, IsTestKernel t → propagator (Φ j) t =
      propagator (lineParametrix (shrinkingBump j)) t + (1 / 2 : ℝ) *
        kernelIntegral (E := lineFields) volume (∑ i, applyAt 1 lineGauge i (spikeKernel j)) t) →
    ¬PropagatorsTendToZero Φ := by
  intro Φ hΦ h
  let χ : ContDiffBump (0 : Line) := ⟨3, 4, by norm_num, by norm_num⟩
  let u : Line → Fin 2 → ℝ := fun x => ![χ x, 0]
  have hu : ContMDiff (𝓡 1) 𝓘(ℝ, Fin 2 → ℝ) ∞ u :=
    contMDiff_iff_contDiff.2 (contDiff_pi.2 fun i => by
      fin_cases i
      · exact χ.contDiff
      · simpa [u] using contDiff_const)
  have huc : HasCompactSupport u :=
    χ.hasCompactSupport.comp_left (g := fun t : ℝ => (![t, 0] : Fin 2 → ℝ)) (by simp)
  obtain ⟨v, hv, he, hlim⟩ := propagatorsTendToZero_lineParametrix u hu huc
  obtain ⟨v', hv', he', hlim'⟩ := h u hu huc
  have hμ := lineTheory.isSmoothPositiveDensity
  have heq : ∀ j, v' j = v j + spikeField j u := fun j =>
    eq_of_forall_test_integral_eq hμ (hv' j) ((hv j).add (contMDiff_spikeField j u))
      fun w hw hwc => by
        rw [← he' j w hw hwc, propagator_pairKernel_of_spikes hΦ j hu huc hw hwc, he j w hw hwc]
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        rw [integral_add (integrable_sum_mul hw.continuous hwc (hv j).continuous)
          (integrable_sum_mul hw.continuous hwc (contMDiff_spikeField j u).continuous)]
  set L := fun (w : Line → Fin 2 → ℝ) => negSecond fun y => w y 0
  have t1 := (hlim 2 L isDiffOpOfOrder_secondOfFirst {0} isCompact_singleton).tendsto_at
    (Set.mem_singleton 0)
  have t2 := (hlim' 2 L isDiffOpOfOrder_secondOfFirst {0} isCompact_singleton).tendsto_at
    (Set.mem_singleton 0)
  have hval : ∀ j, L (spikeField j u) 0 = -12 * ∫ t, quartic t := fun j => by
    have hc0 : coord (0 : Line) = 0 := by simp [coord]
    have hone : ∀ b, |b| ≤ 3 → u (linePoint b) 0 = 1 := fun b hb => by
      simp only [u, Matrix.cons_val_zero]
      refine χ.one_of_mem_closedBall ?_
      simpa [χ, linePoint, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs] using hb
    have hprod : ∀ m b, iteratedDeriv m (squeezed j) b * u (linePoint b) 0 =
        iteratedDeriv m (squeezed j) b := fun m b => by
      by_cases hb : |b| ≤ 3
      · rw [hone b hb, mul_one]
      · have h2 : (2 : ℝ) / ((j : ℝ) + 1) < |b| := lt_of_le_of_lt
          ((div_le_self two_pos.le (by simp : (1 : ℝ) ≤ (j : ℝ) + 1)).trans (by norm_num))
          (not_le.1 hb)
        simp [iteratedDeriv_squeezed_eq_zero j h2 m]
    have hA : ∫ b, squeezed j b * u (linePoint b) 0 = ((j : ℝ) + 1)⁻¹ * ∫ t, quartic t := by
      have := hprod 0
      simp only [iteratedDeriv_zero] at this
      rw [funext this]
      show ∫ b, quartic (((j : ℝ) + 1) * b) = _
      rw [Measure.integral_comp_mul_left, abs_of_pos (by positivity), smul_eq_mul]
    have hd : ∀ m b, HasDerivAt (iteratedDeriv m (squeezed j))
        (iteratedDeriv (m + 1) (squeezed j) b) b := fun m b => by
      rw [iteratedDeriv_succ]
      exact (((contDiff_iteratedDeriv_infty (contDiff_squeezed j) m).differentiable (by simp))
        b).hasDerivAt
    have hB : ∫ b, iteratedDeriv 2 (squeezed j) b * u (linePoint b) 0 = 0 := by
      simp only [hprod 2]
      refine integral_eq_zero_of_hasDerivAt_of_integrable (hd 1) ?_ ?_ <;>
        refine (contDiff_iteratedDeriv_infty (contDiff_squeezed j) _).continuous
          |>.integrable_of_hasCompactSupport (HasCompactSupport.intro
            (isCompact_Icc (a := (-2 : ℝ)) (b := 2)) fun b hb => ?_) <;>
        refine iteratedDeriv_squeezed_eq_zero j (lt_of_le_of_lt
          (div_le_self two_pos.le (by simp : (1 : ℝ) ≤ (j : ℝ) + 1)) ?_) _ <;>
        (rw [Set.mem_Icc, not_and_or, not_le, not_le] at hb
         rcases hb with h | h
         · linarith [neg_le_abs b]
         · linarith [le_abs_self b])
    simp only [L, negSecond, hc0, spikeField, coord_linePoint, Matrix.cons_val_zero, hA, hB,
      mul_zero, add_zero]
    simp only [deriv_const_mul_field', deriv_mul_const_field']
    rw [show deriv (deriv (iteratedDeriv 2 (squeezed j))) 0 = iteratedDeriv 4 (squeezed j) 0 by
      simp [iteratedDeriv_succ], iteratedDeriv_squeezed, mul_zero, iteratedDeriv_four_quartic,
      spikeWeight]
    field_simp
    ring
  have t3 : Tendsto (fun j => L (v j) 0 + L (spikeField j u) 0) atTop (𝓝 0) := by
    refine t2.congr fun j => ?_
    rw [heq j]
    exact congrFun (isDiffOpOfOrder_secondOfFirst.map_add _ _ (hv j) (contMDiff_spikeField j u)) 0
  simp only [hval] at t3
  have t4 := t1.add_const (-12 * ∫ t, quartic t)
  have := tendsto_nhds_unique t3 t4
  simp at this
  linarith [integral_quartic_pos]

theorem not_propagatorsTendToZero_spikedParametrix : ¬PropagatorsTendToZero spikedParametrix :=
  not_propagatorsTendToZero_of_spikes _ fun j => (exists_spikeParametrix j).choose_spec.2

/-! ### The uncut Green function -/

/-- The kernel `|a - b| / 2` on test arrays. -/
def uncutForm : Functional lineFields 2 := fun t =>
  ∫ p : ℝ × ℝ, |p.1 - p.2| / 2 * mixed t (pairPoint p)

/-- The functional of the Green function without cut-off. -/
def uncutGreen : Functional lineFields 2 := extendTest uncutForm

theorem uncutForm_eq_lineGreen {t : Kernel lineFields 2} (ht : IsTestKernel t)
    {f : ContDiffBump (0 : ℝ)} (h : ∀ x ∈ tsupport t, |coord (x 0) - coord (x 1)| ≤ f.rIn) :
    uncutForm t = lineGreen f t := by
  rw [lineGreen_apply ht.1 (ht.2.inter_right (isClosed_band f))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  by_cases hp : pairPoint p ∈ tsupport t
  · have hb := h _ hp
    simp only [pairPoint, Matrix.cons_val_zero, Matrix.cons_val_one, coord_linePoint] at hb
    simp [CutoffGreen.green,
      f.one_of_mem_closedBall (x := p.1 - p.2) (by simpa [Real.dist_eq] using hb)]
  · simp [mixed, image_eq_zero_of_notMem_tsupport hp]

theorem exists_wide_bump {C : Set (Fin 2 → Line)} (hC : IsCompact C) :
    ∃ f : ContDiffBump (0 : ℝ), ∀ x ∈ C, |coord (x 0) - coord (x 1)| ≤ f.rIn := by
  obtain ⟨R, hR⟩ := hC.exists_bound_of_continuousOn
    (f := fun x : Fin 2 → Line => coord (x 0) - coord (x 1))
    (((contDiff_coord.continuous).comp (continuous_apply (0 : Fin 2))).sub
      ((contDiff_coord.continuous).comp (continuous_apply (1 : Fin 2)))).continuousOn
  refine ⟨⟨|R| + 1, |R| + 2, by positivity, by linarith⟩, fun x hx => ?_⟩
  have h := hR x hx
  rw [Real.norm_eq_abs] at h
  show _ ≤ |R| + 1
  linarith [le_abs_self R]

theorem isTestFunctional_uncutForm : IsTestFunctional uncutForm where
  map_add s t hs ht := by
    obtain ⟨f, hf⟩ := exists_wide_bump (hs.2.isCompact.union ht.2.isCompact)
    rw [uncutForm_eq_lineGreen (hs.add ht) fun x hx => hf x (tsupport_add s t hx),
      uncutForm_eq_lineGreen hs fun x hx => hf x (Or.inl hx),
      uncutForm_eq_lineGreen ht fun x hx => hf x (Or.inr hx),
      isDistribution_lineGreen.map_add s t (hs.isAdmissible _) (ht.isAdmissible _)]
  map_smul c s _ := by
    simp only [uncutForm, ← integral_const_mul]
    congr 1
    funext p
    simp [mixed_smul]
    ring
  apply_projectKernel s _ := by rw [projectKernel_trivialBundle]
  contDiff_family m σ hσ hloc := by
    refine contDiff_iff_contDiffAt.2 fun t₀ => ?_
    obtain ⟨V, hV, C, hC, hVC⟩ := hloc t₀
    obtain ⟨f, hf⟩ := exists_wide_bump hC
    refine ((isDistribution_lineGreen (f := f)).contDiff_family m σ hσ fun t₁ => ?_).contDiffAt
      |>.congr_of_eventuallyEq ?_
    · obtain ⟨V, hV, C, hC, h⟩ := hloc t₁
      exact ⟨V, hV, C, hC, fun t ht => Set.inter_subset_left.trans (h t ht)⟩
    · filter_upwards [hV] with t ht
      exact uncutForm_eq_lineGreen
        ⟨hσ.comp (contMDiff_const.prodMk contMDiff_id),
          hC.of_isClosed_subset (isClosed_tsupport _) (hVC t ht)⟩
        fun x hx => hf x (hVC t ht hx)

/-- The Green function without cut-off is no parametrix: its support is not proper. -/
theorem not_isParametrix_uncutGreen : ¬IsParametrix lineGaugeFixing uncutGreen := by
  intro h
  have hmem : ∀ a : ℝ, 0 ≤ a → (![linePoint 0, linePoint a] : Fin 2 → Line) ∈
      distSupport uncutGreen := fun a ha => by
    let f : ContDiffBump (0 : ℝ) := ⟨a + 1, a + 2, by linarith, by linarith⟩
    rw [uncutGreen, isTestFunctional_uncutForm.extendTest_spec.2]
    intro W hW hxW
    have hx : (![linePoint 0, linePoint a] : Fin 2 → Line) ∈ distSupport (lineGreen f) := by
      rw [distSupport_lineGreen]
      simp [band, coord_linePoint, f, abs_of_nonneg ha]
    obtain ⟨s, hs, hsW, hne⟩ := hx
      (W ∩ {x | |coord (x 0) - coord (x 1)| < a + 1})
      (hW.inter (isOpen_lt (((contDiff_coord.continuous).comp (continuous_apply (0 : Fin 2))).sub
        ((contDiff_coord.continuous).comp (continuous_apply (1 : Fin 2)))).abs continuous_const))
      ⟨hxW, by simp [coord_linePoint, abs_of_nonneg ha]⟩
    refine ⟨s, hs, hsW.trans Set.inter_subset_left, ?_⟩
    rwa [uncutForm_eq_lineGreen (f := f) hs fun x hx => show _ ≤ a + 1 from le_of_lt (hsW hx).2]
  obtain ⟨B, hB⟩ := (h.hasProperSupport 0 {linePoint 0} isCompact_singleton).exists_bound_of_continuousOn
    (f := fun x : Fin 2 → Line => coord (x 1))
    ((contDiff_coord.continuous).comp (continuous_apply (1 : Fin 2))).continuousOn
  have := hB _ ⟨hmem (|B| + 1) (by positivity), rfl⟩
  simp [coord_linePoint] at this
  linarith [le_abs_self B, le_abs_self (|B| + 1)]

/-- No parametrix of the line has zero propagator: the regularised kernel would then be the kernel
of the identity. -/
theorem propagator_line_ne_zero : ∀ Φ : Parametrix lineGaugeFixing,
    ¬∀ t : Kernel lineFields 2, IsTestKernel t → propagator Φ t = 0 := by
  intro Φ h
  obtain ⟨K, hK, he⟩ := exists_isRegularisedKernel Φ
  refine not_exists_kernel_diagonal (c := 1) one_ne_zero ⟨K, hK, fun t ht => ?_⟩
  have h1 : diagonalIntegral (E := lineFields) volume (fun _ => !![0, -1; -1, 0]) t -
      ∑ j, propagator Φ (applyAt 1 (transpose volume lineDifferential) j t) =
    kernelIntegral (E := lineFields) volume K t := he t ht
  rw [Finset.sum_eq_zero fun j _ =>
    h _ (lineTheory.isFieldOperator_transpose.isTestKernel_applyAt 1 j ht), sub_zero] at h1
  rw [one_mul]
  exact h1

/-- The open strip of half width `r` around the diagonal of the line. -/
def strip (r : ℝ) : Set (Fin 2 → Line) := {x | |coord (x 0) - coord (x 1)| < r}

/-- **Example.** A strip of positive width is a neighbourhood of the diagonal. -/
theorem isDiagonalNhd_strip {r : ℝ} (hr : 0 < r) : IsDiagonalNhd (strip r) :=
  ⟨isOpen_lt (((contDiff_coord.continuous.comp (continuous_apply (0 : Fin 2))).sub
    (contDiff_coord.continuous.comp (continuous_apply (1 : Fin 2)))).abs) continuous_const,
    fun x => by simp [strip, hr]⟩

/-- On a compact metric space an open set of pairs is a neighbourhood of the diagonal just when it
holds all pairs of points whose distance is below some bound. -/
theorem isDiagonalNhd_iff_dist {X : Type*} [MetricSpace X] [CompactSpace X]
    {W : Set (Fin 2 → X)} : IsDiagonalNhd W ↔
      IsOpen W ∧ ∃ ε > 0, ∀ x : Fin 2 → X, dist (x 0) (x 1) < ε → x ∈ W := by
  refine and_congr_right fun hW => ⟨fun h => ?_, fun ⟨ε, hε, h⟩ x => h _ (by simpa using hε)⟩
  have hc : Continuous fun p : X × X => ![p.1, p.2] :=
    continuous_pi fun i => by fin_cases i; exacts [continuous_fst, continuous_snd]
  have hU : (fun p : X × X => ![p.1, p.2]) ⁻¹' W ∈ uniformity X := by
    rw [← nhdsSet_diagonal_eq_uniformity]
    refine (hW.preimage hc).mem_nhdsSet.2 ?_
    rintro ⟨a, b⟩ (rfl : a = b)
    show ![a, a] ∈ W
    convert h a using 1
    funext i
    fin_cases i <;> rfl
  obtain ⟨ε, hε, hs⟩ := Metric.mem_uniformity_dist.1 hU
  refine ⟨ε, hε, fun x hx => ?_⟩
  have := hs hx
  rwa [Set.mem_preimage, show ![x 0, x 1] = x from funext fun i => by fin_cases i <;> rfl] at this

/-- Off compact spaces a neighbourhood of the diagonal may grow thin: one of the line holds no
strip. -/
theorem exists_isDiagonalNhd_thin : ∃ W : Set (Fin 2 → Line), IsDiagonalNhd W ∧
    ∀ r > 0, ¬strip r ⊆ W := by
  have hc (i : Fin 2) : Continuous fun x : Fin 2 → Line => coord (x i) :=
    contDiff_coord.continuous.comp (continuous_apply i)
  refine ⟨{x | |coord (x 0) - coord (x 1)| * (1 + coord (x 0) ^ 2) < 1},
    ⟨isOpen_lt (((hc 0).sub (hc 1)).abs.mul (((hc 0).pow 2).const_add 1)) continuous_const,
      fun x => by simp⟩, fun r hr h => ?_⟩
  have h1 : (![linePoint (2 / r + 1), linePoint (2 / r + 1 + r / 2)] : Fin 2 → Line) ∈ strip r := by
    simp [strip, coord_linePoint, abs_of_pos (half_pos hr), half_lt_self hr]
  have h2 := h h1
  simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, coord_linePoint] at h2
  rw [show 2 / r + 1 - (2 / r + 1 + r / 2) = -(r / 2) by ring, abs_neg, abs_of_pos (by positivity)]
    at h2
  have h3 : r / 2 * (1 + (2 / r + 1) ^ 2) = r / 2 * (2 + (2 / r) ^ 2) + 2 := by
    field_simp
    ring
  rw [h3] at h2
  have : 0 < r / 2 * (2 + (2 / r) ^ 2) := by positivity
  linarith

/-- The zero functional is not among the parametrices of the line. -/
theorem not_exists_parametrix_zero : ¬∃ Φ : Parametrix lineGaugeFixing, Φ.1 = 0 :=
  fun ⟨Φ, h⟩ => not_isParametrix_zero (h ▸ Φ.2)

/-- A constant sequence of parametrices does not tend to zero. -/
theorem not_tendsToZero_const : ¬TendsToZero fun _ : ℕ => lineParametrix f := by
  intro h
  obtain ⟨j, hj⟩ :=
    (h (strip f.rOut) {0} (isDiagonalNhd_strip f.rOut_pos) isCompact_singleton).exists
  rw [show (lineParametrix f).1 = lineGreen f from rfl, distSupport_lineGreen] at hj
  have hp : (![0, linePoint f.rOut] : Fin 2 → Line) ∈ strip f.rOut :=
    hj ⟨by simp [band, coord, linePoint, abs_of_pos f.rOut_pos], by simp⟩
  simp [strip, coord, linePoint, abs_of_pos f.rOut_pos] at hp

/-- A sequence with arbitrarily small members does not tend to zero if a fixed parametrix keeps
recurring in it. -/
theorem not_tendsToZero_alternating :
    ¬TendsToZero fun j =>
      if Even j then lineParametrix (shrinkingBump j) else lineParametrix f := by
  intro h
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (h (strip f.rOut) {0} (isDiagonalNhd_strip f.rOut_pos) isCompact_singleton)
  have hj := hN (2 * N + 1) (by omega)
  simp only at hj
  rw [if_neg (Nat.not_even_two_mul_add_one N),
    show (lineParametrix f).1 = lineGreen f from rfl, distSupport_lineGreen] at hj
  have hp : (![0, linePoint f.rOut] : Fin 2 → Line) ∈ strip f.rOut :=
    hj ⟨by simp [band, coord, linePoint, abs_of_pos f.rOut_pos], by simp⟩
  simp [strip, coord, linePoint, abs_of_pos f.rOut_pos] at hp

/-- A subsequence of parametrices tending to zero tends to zero. -/
theorem tendsToZero_comp {Φ : ℕ → Parametrix lineGaugeFixing} (h : TendsToZero Φ) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) : TendsToZero (Φ ∘ φ) :=
  fun W K hW hK => hφ.eventually (h W K hW hK)

/-- Only the tail of a sequence matters for tending to zero. -/
theorem tendsToZero_congr {Φ Ψ : ℕ → Parametrix lineGaugeFixing} (h : ∀ᶠ j in atTop, Φ j = Ψ j)
    (hΦ : TendsToZero Φ) : TendsToZero Ψ := fun W K hW hK => by
  filter_upwards [h, hΦ W K hW hK] with j hj hj'
  exact hj ▸ hj'

/-- An open set holding part of the diagonal is no neighbourhood of it. -/
theorem not_isDiagonalNhd_ball :
    ¬IsDiagonalNhd (Metric.ball (0 : Fin 2 → EuclideanSpace ℝ (Fin 1)) 1) := fun h => by
  have h2 := h.2 (EuclideanSpace.single 0 2)
  rw [mem_ball_zero_iff] at h2
  have h3 := (norm_le_pi_norm
    (fun _ : Fin 2 => EuclideanSpace.single (0 : Fin 1) (2 : ℝ)) 0).trans h2.le
  simp at h3

/-- The diagonal itself is no neighbourhood of itself: it is not open. -/
theorem not_isDiagonalNhd_diagonal : ¬IsDiagonalNhd {x : Fin 2 → Line | x 0 = x 1} := fun h => by
  have hc : Continuous fun a : ℝ => (![linePoint 0, linePoint a] : Fin 2 → Line) :=
    continuous_pi fun i => by
      fin_cases i
      · exact continuous_const
      · exact contDiff_linePoint.continuous
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (h.1.preimage hc) 0 rfl
  have := congrArg coord (hball (show ε / 2 ∈ Metric.ball (0 : ℝ) ε by
    simp [abs_of_pos hε, hε]))
  simp [coord_linePoint] at this
  linarith

/-- A closed strip around the diagonal is not open, so it is no open neighbourhood of it. -/
theorem not_isDiagonalNhd_closedStrip :
    ¬IsDiagonalNhd {x : Fin 2 → Line | |coord (x 0) - coord (x 1)| ≤ 1} := fun h => by
  have hc : IsClosed {x : Fin 2 → Line | |coord (x 0) - coord (x 1)| ≤ 1} :=
    isClosed_le (((contDiff_coord.continuous.comp (continuous_apply (0 : Fin 2))).sub
      (contDiff_coord.continuous.comp (continuous_apply (1 : Fin 2)))).abs) continuous_const
  have hx : (![linePoint 0, linePoint 2] : Fin 2 → Line) ∈
      {x : Fin 2 → Line | |coord (x 0) - coord (x 1)| ≤ 1} :=
    (IsClopen.eq_univ ⟨hc, h.1⟩ ⟨_, h.2 0⟩).symm ▸ Set.mem_univ _
  simp [coord_linePoint] at hx

/-- A parametrix is within the strips wider than its cut-off, and in no narrower one. -/
theorem isWithin_strip_iff (r : ℝ) :
    (lineParametrix f).IsWithin (strip r) ↔ f.rOut < r := by
  rw [isWithin_lineParametrix_iff]
  refine ⟨fun h => ?_, fun h x (hx : _ ≤ f.rOut) => hx.trans_lt h⟩
  have hx : (![0, linePoint f.rOut] : Fin 2 → Line) ∈ band f := by
    simp [band, coord, linePoint, abs_of_pos f.rOut_pos]
  simpa [strip, coord, linePoint, abs_of_pos f.rOut_pos] using h hx

/-- **Example.** There are parametrices within every strip. -/
theorem exists_isWithin_strip {r : ℝ} (hr : 0 < r) :
    ∃ Φ : Parametrix lineGaugeFixing, Φ.IsWithin (strip r) := by
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hr
  exact ⟨lineParametrix (shrinkingBump j), (isWithin_strip_iff _ r).2 hj⟩

/-! ### At the natural numbers -/

section

open DoubletSequence

attribute [local instance] natChartedSpace natIsManifold

/-- The gauge fixing of the doublets at the natural numbers. -/
def sequenceGaugeFixing : GaugeFixing theory where
  op := matOp lower
  isFieldOperator := isFieldOperator_lower
  op_op u _ := lower_lower u
  pairing_op p u v _ _ _ _ hu := pairing_lower p u v hu
  isGeneralisedLaplacian := isGeneralisedLaplacian_lower

theorem applyAt_formalTranspose {B : FieldOp fields} (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B = matOp A) (h : ∃ B', IsTranspose (E := fields) Measure.count B B') (d : ℤ) (i : Fin 2)
    (t : Kernel fields 2) :
    applyAt d (formalTranspose h).1 i t = applyAt d (matOp A.transpose) i t := by
  subst hB
  have : IsFiniteMeasureOnCompacts (Measure.count : Measure ℕ) :=
    ⟨fun _ hK => Measure.count_apply_lt_top.2 hK.finite_of_discrete⟩
  have : (Measure.count : Measure ℕ).IsOpenPosMeasure := ⟨fun _ _ hU => Measure.count_ne_zero hU⟩
  have hT : IsTranspose (E := fields) Measure.count (matOp A) (matOp A.transpose) :=
    ⟨⟨0, isDiffOpOfOrder_matOp _⟩, fun u v _ _ _ _ => by
      congr 1
      funext x
      simp [matOp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring⟩
  funext x α
  exact congrArg (_ * ·) (congrFun (congrFun (IsTranspose.apply_eq (formalTranspose h).2 hT
    contMDiff_of_discreteTopology) (x i)) (α i))

theorem integral_ite_eq (c : ℝ) (x : ℕ) :
    ∫ y, (if y = x then c else 0) ∂Measure.count = c := by
  have h := integral_indicator_const (μ := Measure.count) c (MeasurableSet.singleton x)
  simpa [Set.indicator_apply, Measure.real] using h

theorem isParametrix_hop (j : ℕ) : IsParametrix sequenceGaugeFixing (hop j) where
  isDistribution := isDistribution_hop j
  isSymmetric := isSymmetric_hop j
  isOfDegree := isOfDegree_hop j
  hasProperSupport := hasProperSupport_hop j
  closed t _ := Finset.sum_eq_zero fun i _ => by
    rw [applyAt_formalTranspose 0 rfl]
    simp [hop, coupling, applyAt, matOp]
  exists_smooth := by
    refine ⟨fun x α => if x 0 = x 1 then (if α = ![0, 1] ∨ α = ![1, 0] then 1 else 0) else 0,
      isSmoothKernel _, fun t _ => ?_⟩
    rw [applyAt_formalTranspose 0 (by
      funext u x
      simp [GaugeFixing.laplacian, sequenceGaugeFixing, matOp])]
    have h (x : ℕ) : (fun y => ∑ α : Fin 2 → Fin 2, (if (![x, y] : Fin 2 → ℕ) 0 = ![x, y] 1 then
        (if α = ![0, 1] ∨ α = ![1, 0] then 1 else 0 : ℝ) else 0) * t ![x, y] α) =
          fun y => if y = x then coupling t ![x, x] else 0 := by
      funext y
      rcases eq_or_ne y x with rfl | hy
      · simp [sum_word_two, coupling]
      · simp [hy, Ne.symm hy]
    simp only [kernelIntegral, diagonalIntegral, h, integral_ite_eq]
    simp [hop, coupling, applyAt, matOp, Fin.sum_univ_two, ← integral_neg, add_comm]

/-- The parametrices of the doublets that couple `0` and `j`. -/
def hopParametrix (j : ℕ) : Parametrix sequenceGaugeFixing := ⟨_, isParametrix_hop j⟩

theorem propagator_hopParametrix (j : ℕ) (t : Kernel fields 2) :
    propagator (hopParametrix j) t = t ![0, j] ![0, 0] + t ![j, 0] ![0, 0] := by
  have h := applyAt_formalTranspose lower rfl sequenceGaugeFixing.exists_isTranspose_op 1
  refine (congrArg (fun f : Fin 2 → Kernel fields 2 => (1 / 2 : ℝ) * ∑ i, hop j (f i))
    (funext fun i => h i t)).trans ?_
  have h1 : Function.update (![1, 0] : Fin 2 → Fin 2) 0 0 = ![0, 0] := by decide
  have h2 : Function.update (![0, 1] : Fin 2 → Fin 2) 1 0 = ![0, 0] := by decide
  simp [Fin.sum_univ_two, hop, coupling, applyAt, matOp, lower, Matrix.mulVec, dotProduct,
    Finset.filter_eq', h1, h2]
  ring

/-- The couplings of `0` and `j` do not tend to zero: over the compact set `{0}` their supports stay
off the diagonal, though they leave every compact set of pairs. -/
theorem not_tendsToZero_hopParametrix : ¬TendsToZero hopParametrix := fun h => by
  obtain ⟨j, hj, h0⟩ := ((h {x | x 0 = x 1} {0} ⟨isOpen_discrete _, fun _ => rfl⟩
    isCompact_singleton).and (eventually_ne_atTop 0)).exists
  exact h0 (hj ⟨mem_distSupport_hop (Or.inl rfl), rfl⟩).symm

theorem integrable_ite_eq (c : ℝ) (x : ℕ) :
    Integrable (fun y => if y = x then c else 0) Measure.count := by
  refine ((integrable_indicator_iff (μ := Measure.count) (MeasurableSet.singleton x)).2
    (integrableOn_const (C := c) (by simp))).congr (.of_forall fun y => ?_)
  simp [Set.indicator_apply]

/-- The propagators of these parametrices tend to zero, as the fields they make of a test field
run off to infinity; they do not tend to zero uniformly on the whole space. -/
theorem propagatorsTendToZero_hopParametrix : PropagatorsTendToZero hopParametrix := by
  intro u _ huc
  refine ⟨fun j x => ![(if x = 0 then u j 0 else 0) + (if x = j then u 0 0 else 0), 0],
    fun _ => contMDiff_of_discreteTopology, fun j u' _ _ => ?_, fun r L hL C hC => ?_⟩
  · have e : (fun x => ∑ a : Fin 2, u' x a *
        (![(if x = 0 then u j 0 else 0) + (if x = j then u 0 0 else 0), 0] : Fin 2 → ℝ) a) =
          fun x => (if x = 0 then u' 0 0 * u j 0 else 0) + if x = j then u' j 0 * u 0 0 else 0 := by
      funext x
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_add, mul_ite,
        mul_zero, add_zero]
      congr 1 <;> split_ifs with h <;> simp [h]
    refine (propagator_hopParametrix j _).trans (Eq.trans ?_ (congrArg (integral _) e).symm)
    rw [integral_add (integrable_ite_eq _ _) (integrable_ite_eq _ _), integral_ite_eq,
      integral_ite_eq]
    rfl
  · have hfin {K : Set ℕ} (hK : IsCompact K) : ∀ᶠ j in atTop, j ∉ K :=
      Nat.cofinite_eq_atTop ▸ hK.finite_of_discrete.eventually_cofinite_notMem
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε =>
      ((hfin hC).and (hfin huc.isCompact)).mono fun j hj x hx => ?_
    rw [hL.apply_eq_zero_of_eventuallyEq contMDiff_of_discreteTopology]
    · simpa using hε
    · rw [nhds_discrete]
      have hxj : x ≠ j := fun h => hj.1 (h ▸ hx)
      exact eventually_pure.2 (by simp [hxj, image_eq_zero_of_notMem_tsupport hj.2])

end

/-! ### On a point -/

open PointModel

/-- An operator of degree `1` fixes no gauge, though it is self adjoint with square zero. -/
theorem not_gaugeFixing_raising :
    ¬∃ G : GaugeFixing twoDoublets, G.op = matOp (deg := ![0, 0, 1, 1]) raisingGauge := by
  rintro ⟨G, hG⟩
  have h := G.isFieldOperator.apply_eq_zero (fun _ => ![0, 1, 0, 0]) (contMDiff_point _) 2 0
    fun y c hc => by fin_cases c <;> simp at hc ⊢
  simp [hG, matOp, raisingGauge, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h

/-- An operator of degree `-1` whose square is not zero fixes no gauge. -/
theorem not_gaugeFixing_chain :
    ¬∃ G : GaugeFixing quartet, G.op = matOp (deg := ![-1, 0, 1, 2]) chainGauge := by
  rintro ⟨G, hG⟩
  have h := congrFun (congrFun (G.op_op (fun _ => ![0, 0, 0, 1]) (contMDiff_point _)) 0) 1
  simp [hG, matOp, chainGauge, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h

/-- The gauge fixing of the doublet. -/
def doubletGaugeFixing : GaugeFixing doublet where
  op := matOp doubletGauge
  isFieldOperator := isFieldOperator_matOp _ _
    fun a c h => by fin_cases a <;> fin_cases c <;> simp [doubletGauge] at h ⊢
  op_op u _ := by
    funext x a
    fin_cases a <;> simp [matOp, doubletGauge, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  pairing_op p u v _ _ _ _ hu := pairing_doubletGauge p u v hu
  isGeneralisedLaplacian := by
    have h : (fun u : Pt → Fin 2 → ℝ =>
        matOp (deg := ![0, 1]) 0 (matOp (deg := ![0, 1]) doubletGauge u) +
          matOp (deg := ![0, 1]) doubletGauge (matOp (deg := ![0, 1]) 0 u)) =
        matOp (deg := ![0, 1]) 0 := by
      funext u x
      simp [matOp]
    have hg := isGeneralisedLaplacian_matOp (deg := ![0, 1]) 0 fun _ _ h => absurd rfl h
    rw [← h] at hg
    exact hg

theorem isTranspose_matOp (A : Matrix (Fin 2) (Fin 2) ℝ) :
    IsTranspose (E := doublet.bundle) volume (matOp (deg := ![0, 1]) A)
      (matOp (deg := ![0, 1]) A.transpose) := by
  refine ⟨⟨0, isDiffOpOfOrder_matOp _ 0⟩, fun u v _ _ _ _ => ?_⟩
  rw [integral_point, integral_point]
  simp [matOp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem applyAt_matOp (A : Matrix (Fin 2) (Fin 2) ℝ) (d : ℤ) (i : Fin 2)
    (t : Kernel doublet.bundle 2) :
    applyAt d (transpose volume (matOp (deg := ![0, 1]) A)) i t =
      applyAt d (matOp (deg := ![0, 1]) A.transpose) i t := by
  funext x α
  show _ * transpose volume _ _ (x i) (α i) = _
  have key : ∀ v : Pt → Fin 2 → ℝ, transpose (E := doublet.bundle) volume (matOp (deg := ![0, 1]) A) v =
      matOp (deg := ![0, 1]) A.transpose v := fun v =>
    IsTranspose.apply_eq (Classical.epsilon_spec ⟨_, isTranspose_matOp A⟩) (isTranspose_matOp A)
      (contMDiff_point v)
  rw [key]
  rfl

/-- On a point the mixed coefficient is a parametrix of the doublet. -/
theorem isParametrix_doublet : IsParametrix doubletGaugeFixing
    (ofCoeff fun α : Fin 2 → Fin 2 => if α = ![0, 1] ∨ α = ![1, 0] then 1 else 0) where
  isDistribution := isDistribution_ofCoeff _
  isSymmetric π t _ := by
    rcases (show π = 1 ∨ π = Equiv.swap 0 1 by revert π; decide) with rfl | rfl <;>
      simp [ofCoeff, reindex, koszulSign, Fin.prod_univ_two, sum_word_two, Equiv.swap_apply_def,
        Subsingleton.elim (origin 2 ∘ _) (origin 2)]; ring
  isOfDegree t _ h := by
    simp [ofCoeff, sum_word_two, h (origin 2) ![0, 1] (by simp [FieldBundle.wordDegree]),
      h (origin 2) ![1, 0] (by simp [FieldBundle.wordDegree])]
  hasProperSupport := hasProperSupport_ofCoeff _
  closed t _ := by
    refine Finset.sum_eq_zero fun i _ => ?_
    show ofCoeff _ (applyAt 1 (transpose volume (matOp (deg := ![0, 1]) 0)) i t) = 0
    rw [applyAt_matOp]
    simp [ofCoeff, applyAt, matOp]
  exists_smooth := by
    refine ⟨fun _ α => if α = ![0, 1] ∨ α = ![1, 0] then 1 else 0,
      (isTestKernel (deg := ![0, 1]) _).1, fun t _ => ?_⟩
    have hD : doubletGaugeFixing.laplacian = matOp (deg := ![0, 1]) 0 := by
      funext u x
      simp [GaugeFixing.laplacian, doubletGaugeFixing, matOp]
    show ofCoeff _ (applyAt 0 (transpose volume doubletGaugeFixing.laplacian) 0 t) -
      diagonalIntegral (E := doublet.bundle) volume (fun _ => !![0, -1; -1, 0]) t =
        kernelIntegral (E := doublet.bundle) volume _ t
    rw [hD, applyAt_matOp]
    simp [ofCoeff, applyAt, matOp, diagonalIntegral, kernelIntegral, integral_point, sum_word_two,
      Fin.sum_univ_two, Subsingleton.elim ![(0 : Pt), 0] (origin 2)]
    ring

/-- The parametrix of the doublet. -/
def doubletParametrix : Parametrix doubletGaugeFixing := ⟨_, isParametrix_doublet⟩

/-- The parametrix of the doublet is within no empty set. -/
theorem not_isWithin_empty_doublet : ¬doubletParametrix.IsWithin ∅ := fun h =>
  h (show origin 2 ∈ distSupport doubletParametrix.1 from fun W _ hW =>
    ⟨fun _ α => if α = ![0, 1] then 1 else 0, (isTestKernel (deg := ![0, 1]) _),
      fun x _ => by rwa [Subsingleton.elim x (origin 2)], by
      simp [doubletParametrix, ofCoeff]⟩)

/-- The zero operator fixes the gauge of the doublet as well. -/
def idleGaugeFixing : GaugeFixing doublet where
  op := matOp 0
  isFieldOperator := isFieldOperator_matOp _ _ fun _ _ h => absurd rfl h
  op_op u _ := by
    funext x a
    simp [matOp]
  pairing_op p u v _ _ _ _ _ := by simp [pairingIntegral, matOp]
  isGeneralisedLaplacian := by
    have h : (fun u : Pt → Fin 2 → ℝ =>
        matOp (deg := ![0, 1]) 0 (matOp (deg := ![0, 1]) 0 u) +
          matOp (deg := ![0, 1]) 0 (matOp (deg := ![0, 1]) 0 u)) =
        matOp (deg := ![0, 1]) 0 := by
      funext u x
      simp [matOp]
    have hg := isGeneralisedLaplacian_matOp (deg := ![0, 1]) 0 fun _ _ h => absurd rfl h
    rw [← h] at hg
    exact hg

/-- The mixed coefficient is a parametrix for it too. -/
theorem isParametrix_idle : IsParametrix idleGaugeFixing doubletParametrix.1 where
  isDistribution := isParametrix_doublet.isDistribution
  isSymmetric := isParametrix_doublet.isSymmetric
  isOfDegree := isParametrix_doublet.isOfDegree
  hasProperSupport := isParametrix_doublet.hasProperSupport
  closed := isParametrix_doublet.closed
  exists_smooth := by
    have hD : idleGaugeFixing.laplacian = doubletGaugeFixing.laplacian := by
      funext u x
      simp [GaugeFixing.laplacian, doubletGaugeFixing, idleGaugeFixing, matOp]
    show ∃ k : Kernel doublet.bundle 2, _ ∧ ∀ t, IsTestKernel t →
      doubletParametrix.1 (applyAt 0 (transpose volume idleGaugeFixing.laplacian) 0 t) - _ = _
    rw [hD]
    exact isParametrix_doublet.exists_smooth

/-- The support of a parametrix is not that of its propagator: here the propagator vanishes, and
the parametrix is within no empty set. -/
theorem exists_propagator_eq_zero_not_isWithin :
    ∃ Φ : Parametrix idleGaugeFixing, propagator Φ = 0 ∧ ¬Φ.IsWithin ∅ := by
  refine ⟨⟨_, isParametrix_idle⟩, ?_, not_isWithin_empty_doublet⟩
  funext t
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => ?_)
  show doubletParametrix.1 (applyAt 1 (transpose volume (matOp (deg := ![0, 1]) 0)) i t) = 0
  rw [applyAt_matOp]
  simp [doubletParametrix, ofCoeff, applyAt, matOp]

/-- Twice the mixed coefficient is one as well. -/
theorem isParametrix_doublet_two : IsParametrix doubletGaugeFixing
    (ofCoeff fun α : Fin 2 → Fin 2 => if α = ![0, 1] ∨ α = ![1, 0] then 2 else 0) where
  isDistribution := isDistribution_ofCoeff _
  isSymmetric π t _ := by
    rcases (show π = 1 ∨ π = Equiv.swap 0 1 by revert π; decide) with rfl | rfl <;>
      simp [ofCoeff, reindex, koszulSign, Fin.prod_univ_two, sum_word_two, Equiv.swap_apply_def,
        Subsingleton.elim (origin 2 ∘ _) (origin 2)]; ring
  isOfDegree t _ h := by
    simp [ofCoeff, sum_word_two, h (origin 2) ![0, 1] (by simp [FieldBundle.wordDegree]),
      h (origin 2) ![1, 0] (by simp [FieldBundle.wordDegree])]
  hasProperSupport := hasProperSupport_ofCoeff _
  closed t _ := by
    refine Finset.sum_eq_zero fun i _ => ?_
    show ofCoeff _ (applyAt 1 (transpose volume (matOp (deg := ![0, 1]) 0)) i t) = 0
    rw [applyAt_matOp]
    simp [ofCoeff, applyAt, matOp]
  exists_smooth := by
    refine ⟨fun _ α => if α = ![0, 1] ∨ α = ![1, 0] then 1 else 0,
      (isTestKernel (deg := ![0, 1]) _).1, fun t _ => ?_⟩
    have hD : doubletGaugeFixing.laplacian = matOp (deg := ![0, 1]) 0 := by
      funext u x
      simp [GaugeFixing.laplacian, doubletGaugeFixing, matOp]
    show ofCoeff _ (applyAt 0 (transpose volume doubletGaugeFixing.laplacian) 0 t) -
      diagonalIntegral (E := doublet.bundle) volume (fun _ => !![0, -1; -1, 0]) t =
        kernelIntegral (E := doublet.bundle) volume _ t
    rw [hD, applyAt_matOp]
    simp [ofCoeff, applyAt, matOp, diagonalIntegral, kernelIntegral, integral_point, sum_word_two,
      Fin.sum_univ_two, Subsingleton.elim ![(0 : Pt), 0] (origin 2)]
    ring

/-- The doubled parametrix of the doublet. -/
def doubledParametrix : Parametrix doubletGaugeFixing := ⟨_, isParametrix_doublet_two⟩

/-- Its propagator is the coefficient of the two fields. -/
theorem propagator_doublet (t : Kernel doublet.bundle 2) :
    propagator doubletParametrix t = t (origin 2) ![0, 0] := by
  show (1 / 2 : ℝ) * ∑ i, doubletParametrix.1
    (applyAt 1 (transpose volume (matOp (deg := ![0, 1]) doubletGauge)) i t) = _
  simp only [applyAt_matOp]
  simp [doubletParametrix, ofCoeff, applyAt, matOp, doubletGauge, sum_word_two, Fin.sum_univ_two, Matrix.mulVec,
    dotProduct, updates, Finset.filter_eq']
  ring

theorem propagator_doubled (t : Kernel doublet.bundle 2) :
    propagator doubledParametrix t = 2 * t (origin 2) ![0, 0] := by
  show (1 / 2 : ℝ) * ∑ i, doubledParametrix.1
    (applyAt 1 (transpose volume (matOp (deg := ![0, 1]) doubletGauge)) i t) = _
  simp only [applyAt_matOp]
  simp [doubledParametrix, ofCoeff, applyAt, matOp, doubletGauge, sum_word_two, Fin.sum_univ_two,
    Matrix.mulVec, dotProduct, updates, Finset.filter_eq']
  ring

/-- The propagator from the parametrix to its double is the coefficient of the two fields. -/
theorem isPropagatorDifference_doublet :
    IsPropagatorDifference doubletParametrix doubledParametrix
      (fun _ α => if α = ![0, 0] then 1 else 0 : Kernel doublet.bundle 2) := by
  refine ⟨contMDiff_pow _, fun t _ => ?_⟩
  rw [propagator_doublet, propagator_doubled]
  show _ = kernelIntegral (E := doublet.bundle) volume _ t
  simp [kernelIntegral, integral_point, Subsingleton.elim ![(0 : Pt), 0] (origin 2)]
  ring

/-- Without differential the regularised kernel is the kernel of the identity. -/
theorem isRegularisedKernel_doublet :
    IsRegularisedKernel doubletParametrix
      (fun _ α => if α = ![0, 1] ∨ α = ![1, 0] then -1 else 0 : Kernel doublet.bundle 2) := by
  refine ⟨contMDiff_pow _, fun t _ => ?_⟩
  show diagonalIntegral (E := doublet.bundle) volume (fun _ => !![0, -1; -1, 0]) t -
      ∑ j, propagator doubletParametrix
        (applyAt 1 (transpose volume (matOp (deg := ![0, 1]) 0)) j t) =
    kernelIntegral (E := doublet.bundle) volume _ t
  simp only [applyAt_matOp, propagator_doublet]
  simp [applyAt, matOp, diagonalIntegral, kernelIntegral, integral_point, sum_word_two,
    Fin.sum_univ_two, Subsingleton.elim ![(0 : Pt), 0] (origin 2)]

/-- On a point every support is on the diagonal, so every sequence tends to zero. -/
theorem tendsToZero_doublet : TendsToZero fun _ : ℕ => doubletParametrix := fun W K hW _ =>
  Filter.Eventually.of_forall fun _ x _ => by
    rw [Subsingleton.elim x fun _ => 0]
    exact hW.2 0

/-- Shrinking supports do not make the propagators tend to zero: on a point they are free. -/
theorem not_propagatorsTendToZero_doublet :
    ¬PropagatorsTendToZero fun _ : ℕ => doubletParametrix := by
  intro h
  obtain ⟨v, -, he, hlim⟩ := h (fun _ => ![1, 0]) (contMDiff_point _)
    ((Set.toFinite _).isCompact.of_isClosed_subset (isClosed_tsupport _) (Set.subset_univ _))
  have hv : ∀ j, v j 0 0 = 1 := fun j => by
    have := he j (fun _ => ![1, 0]) (contMDiff_point _)
      ((Set.toFinite _).isCompact.of_isClosed_subset (isClosed_tsupport _) (Set.subset_univ _))
    rw [propagator_doublet] at this
    simp [integral_point, pairKernel, Fin.sum_univ_two] at this
    exact this.symm
  have hL := (hlim 0 (fun u x => u x 0)
    ⟨fun u _ => contMDiff_point _, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun fs hl _ u _ => by
      obtain ⟨f, rfl⟩ := List.length_eq_one_iff.mp hl
      funext x
      simp [iteratedCommutator, commutator]⟩ {0} isCompact_singleton).tendsto_at rfl
  simp [hv] at hL

/-- A parametrix is linear: a square is none. -/
theorem not_isParametrix_mixedSquare : ¬IsParametrix doubletGaugeFixing mixedSquare := by
  intro h
  have := h.isDistribution.map_smul 2
    (fun _ α => if α = ![0, 1] then 1 else 0 : Kernel doublet.bundle 2) (isAdmissible _ _)
  simp [mixedSquare, show (![1, 0] : Fin 2 → Fin 2) ≠ ![0, 1] by decide] at this

/-- An operator that is not self adjoint for the pairing fixes no gauge. -/
theorem not_gaugeFixing_cross :
    ¬∃ G : GaugeFixing twoDoublets, G.op = matOp (deg := ![0, 0, 1, 1]) crossGauge := by
  rintro ⟨G, hG⟩
  have hc : ∀ f : Pt → Fin 4 → ℝ, HasCompactSupport f := fun f =>
    (Set.toFinite _).isCompact.of_isClosed_subset (isClosed_tsupport f) (Set.subset_univ _)
  have h := G.pairing_op 1 (fun _ => ![0, 0, 0, 1]) (fun _ => ![0, 0, 1, 0]) (contMDiff_point _)
    (hc _) (contMDiff_point _) (hc _) fun x a ha => by fin_cases a <;> simp at ha ⊢
  simp only [pairingIntegral, integral_point, hG] at h
  simp [matOp, crossGauge, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h

/-- Opposite maps from the antifield of each doublet to the field of the other. -/
def antisymmetricGauge : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 1; 0, 0, -1, 0; 0, 0, 0, 0; 0, 0, 0, 0]

/-- A map that is skew for the pairing fixes no gauge. -/
theorem not_gaugeFixing_antisymmetric :
    ¬∃ G : GaugeFixing twoDoublets, G.op = matOp (deg := ![0, 0, 1, 1]) antisymmetricGauge := by
  rintro ⟨G, hG⟩
  have hc : ∀ f : Pt → Fin 4 → ℝ, HasCompactSupport f := fun f =>
    (Set.toFinite _).isCompact.of_isClosed_subset (isClosed_tsupport f) (Set.subset_univ _)
  have h := G.pairing_op 1 (fun _ => ![0, 0, 0, 1]) (fun _ => ![0, 0, 1, 0]) (contMDiff_point _)
    (hc _) (contMDiff_point _) (hc _) fun x a ha => by fin_cases a <;> simp at ha ⊢
  simp only [pairingIntegral, integral_point, hG] at h
  simp [matOp, antisymmetricGauge, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h
  norm_num at h

/-- The coefficient of the field before the antifield alone. -/
def halfCoeff (α : Fin 2 → Fin 2) : ℝ := if α = ![0, 1] then 1 else 0

/-- A parametrix is symmetric. -/
theorem not_isParametrix_half : ¬IsParametrix doubletGaugeFixing (ofCoeff halfCoeff) := by
  intro h
  have := h.isSymmetric (Equiv.swap 0 1)
    (fun _ α => if α = ![1, 0] then 1 else 0 : Kernel doublet.bundle 2) (isTestKernel _)
  simp [ofCoeff, halfCoeff, reindex, koszulSign, Fin.prod_univ_two, Equiv.swap_apply_def,
    funext_iff, Fin.forall_fin_two, sum_word_two] at this

/-- The coefficient of two fields. -/
def fieldsCoeff (α : Fin 2 → Fin 2) : ℝ := if α = ![0, 0] then 1 else 0

/-- A parametrix has degree one. -/
theorem not_isParametrix_fields : ¬IsParametrix doubletGaugeFixing (ofCoeff fieldsCoeff) := by
  intro h
  have := h.isOfDegree (fun _ α => if α = ![0, 0] then 1 else 0 : Kernel doublet.bundle 2)
    (isTestKernel _) fun x α hα => if_neg fun he => by
      subst he
      simp [FieldBundle.wordDegree] at hα
  simp [ofCoeff, fieldsCoeff] at this

/-- The propagator of every parametrix of the doublet kills the mixed array: the gauge fixing
moves it to the arrays of two antifields, which a parametrix of degree one does not see. -/
theorem propagator_doublet_mixed (Φ : Parametrix doubletGaugeFixing) :
    propagator Φ (fun _ α => if α = ![0, 1] then 1 else 0 : Kernel doublet.bundle 2) = 0 := by
  show (1 / 2 : ℝ) * ∑ i, Φ.1
    (applyAt 1 (transpose volume (matOp (deg := ![0, 1]) doubletGauge)) i _) = 0
  rw [Finset.sum_eq_zero fun i _ => Φ.2.isOfDegree _ (isTestKernel _) fun x α hα => ?_, mul_zero]
  rw [applyAt_matOp]
  rw [show α = ![α 0, α 1] from funext fun j => by fin_cases j <;> rfl] at hα ⊢
  generalize α 0 = a at *
  generalize α 1 = b at *
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [FieldBundle.wordDegree, applyAt, matOp, doubletGauge, Matrix.mulVec, dotProduct,
      updates, Fin.sum_univ_two] at hα ⊢

/-- The zero operator fixes the gauge of the massive doublets on a point. -/
def zeroGaugeFixing : GaugeFixing massiveDoublets where
  op := matOp 0
  isFieldOperator := isFieldOperator_matOp _ _ fun _ _ h => absurd rfl h
  op_op u _ := by
    funext x a
    simp [matOp]
  pairing_op p u v _ _ _ _ _ := by simp [pairingIntegral, matOp]
  isGeneralisedLaplacian := by
    have h : (fun u : Pt → Fin 4 → ℝ =>
        matOp (deg := ![0, 0, 1, 1]) firstMass (matOp (deg := ![0, 0, 1, 1]) 0 u) +
          matOp (deg := ![0, 0, 1, 1]) 0 (matOp (deg := ![0, 0, 1, 1]) firstMass u)) =
        matOp (deg := ![0, 0, 1, 1]) 0 := by
      funext u x
      simp [matOp]
    have hg := isGeneralisedLaplacian_matOp (deg := ![0, 0, 1, 1]) 0 fun _ _ h => absurd rfl h
    rw [← h] at hg
    exact hg

/-- The mixed coefficient of the massive field with the massless antifield. -/
def unclosedCoeff (α : Fin 2 → Fin 4) : ℝ := if α = ![0, 3] ∨ α = ![3, 0] then 1 else 0

theorem applyAt_matOp_four {deg : Fin 4 → ℤ} (A : Matrix (Fin 4) (Fin 4) ℝ) (d : ℤ) (i : Fin 2)
    (t : Kernel (PointModel.bundle deg) 2) :
    applyAt d (transpose volume (matOp (deg := deg) A)) i t =
      applyAt d (matOp (deg := deg) A.transpose) i t := by
  have ht : IsTranspose (E := PointModel.bundle deg) volume (matOp (deg := deg) A)
      (matOp (deg := deg) A.transpose) := by
    refine ⟨⟨0, isDiffOpOfOrder_matOp _ 0⟩, fun u v _ _ _ _ => ?_⟩
    rw [integral_point, integral_point]
    simp [matOp, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ring
  funext x α
  show _ * transpose volume _ _ (x i) (α i) = _
  have key : ∀ v : Pt → Fin 4 → ℝ,
      transpose (E := PointModel.bundle deg) volume (matOp (deg := deg) A) v =
        matOp (deg := deg) A.transpose v := fun v =>
    IsTranspose.apply_eq (Classical.epsilon_spec ⟨_, ht⟩) ht (contMDiff_point v)
  rw [key]
  rfl

/-- A parametrix is closed. -/
theorem not_isParametrix_unclosed : ¬IsParametrix zeroGaugeFixing (ofCoeff unclosedCoeff) := by
  intro h
  have := h.closed (fun _ α => if α = ![2, 3] then 1 else 0 : Kernel massiveDoublets.bundle 2)
    (isTestKernel _)
  change ∑ i, ofCoeff unclosedCoeff (applyAt 1
    (transpose volume (matOp (deg := ![0, 0, 1, 1]) firstMass)) i _) = 0 at this
  simp only [applyAt_matOp_four] at this
  rw [Fin.sum_univ_two] at this
  simp only [ofCoeff] at this
  rw [Finset.sum_eq_add_of_mem ![0, 3] ![3, 0] (Finset.mem_univ _) (Finset.mem_univ _) (by decide)
      (fun α _ hα => by simp [unclosedCoeff, hα.1, hα.2]),
    Finset.sum_eq_add_of_mem ![0, 3] ![3, 0] (Finset.mem_univ _) (Finset.mem_univ _) (by decide)
      (fun α _ hα => by simp [unclosedCoeff, hα.1, hα.2])] at this
  simp [unclosedCoeff, applyAt, matOp, firstMass, Matrix.mulVec, dotProduct,
    funext_iff, Fin.forall_fin_two, Function.update, Finset.filter_eq'] at this

/-- The unclosed coefficient is not among the parametrices. -/
theorem not_exists_parametrix_unclosed :
    ¬∃ Φ : Parametrix zeroGaugeFixing, Φ.1 = ofCoeff unclosedCoeff :=
  fun ⟨Φ, h⟩ => not_isParametrix_unclosed (h ▸ Φ.2)

/-- The two maps from the antifield of one doublet to the field of the other. -/
def crossedGauge : Matrix (Fin 4) (Fin 4) ℝ := !![0, 0, 0, 1; 0, 0, 1, 0; 0, 0, 0, 0; 0, 0, 0, 0]

/-- They fix the gauge of the massive doublets on a point. -/
def crossedGaugeFixing : GaugeFixing massiveDoublets where
  op := matOp crossedGauge
  isFieldOperator := isFieldOperator_matOp _ _
    fun a c h => by fin_cases a <;> fin_cases c <;> simp [crossedGauge] at h ⊢
  op_op u _ := by
    funext x a
    fin_cases a <;> simp [matOp, crossedGauge, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  pairing_op p u v _ _ _ _ hu := by
    simp only [pairingIntegral, integral_point]
    by_cases hp : (1 : ℤ) = p
    · subst hp
      simp [matOp, crossedGauge, Fin.sum_univ_four, Matrix.mulVec, dotProduct]
    · have h2 : u 0 2 = 0 := hu 0 2 (by simpa using hp)
      have h3 : u 0 3 = 0 := hu 0 3 (by simpa using hp)
      simp [matOp, crossedGauge, Fin.sum_univ_four, Matrix.mulVec, dotProduct, h2, h3]
  isGeneralisedLaplacian := by
    let A : Matrix (Fin 4) (Fin 4) ℝ := !![0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0]
    have h : (fun u : Pt → Fin 4 → ℝ =>
        matOp (deg := ![0, 0, 1, 1]) firstMass (matOp (deg := ![0, 0, 1, 1]) crossedGauge u) +
          matOp (deg := ![0, 0, 1, 1]) crossedGauge (matOp (deg := ![0, 0, 1, 1]) firstMass u)) =
        matOp (deg := ![0, 0, 1, 1]) A := by
      funext u x a
      fin_cases a <;>
        simp [A, matOp, firstMass, crossedGauge, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have hg := isGeneralisedLaplacian_matOp (deg := ![0, 0, 1, 1]) A
      fun a c h => by fin_cases a <;> fin_cases c <;> simp [A] at h ⊢
    rw [← h] at hg
    exact hg

/-- Closedness makes every propagator of the crossed gauge fixing vanish on two massive fields:
it is the coefficient of the massive field with the massless antifield. -/
theorem propagator_crossed_fields (Φ : Parametrix crossedGaugeFixing) :
    propagator Φ (fun _ α => if α = ![0, 0] then 1 else 0 : Kernel massiveDoublets.bundle 2) =
      0 := by
  let e (β : Fin 2 → Fin 4) : Kernel massiveDoublets.bundle 2 :=
    fun _ α => if α = β then 1 else 0
  show propagator Φ (e ![0, 0]) = 0
  have hup : ∀ a b c : Fin 4, Function.update ![a, b] 0 c = ![c, b] ∧
      Function.update ![a, b] 1 c = ![a, c] := fun a b c =>
    ⟨funext fun j => by fin_cases j <;> simp, funext fun j => by fin_cases j <;> simp⟩
  have hsl : ∀ (A : Matrix (Fin 4) (Fin 4) ℝ) (β : Fin 2 → Fin 4) (x) (a b : Fin 4),
      applyAt 1 (matOp (deg := ![0, 0, 1, 1]) A) 0 (e β) x ![a, b] =
          ∑ c, A a c * (if ![c, b] = β then 1 else 0) ∧
        applyAt 1 (matOp (deg := ![0, 0, 1, 1]) A) 1 (e β) x ![a, b] =
          (-1 : ℝ) ^ (![0, 0, 1, 1] : Fin 4 → ℤ) a *
            ∑ c, A b c * (if ![a, c] = β then 1 else 0) := fun A β x a b => by
    simp [applyAt, matOp, e, Matrix.mulVec, dotProduct, hup, Finset.filter_eq']
  have hext : ∀ {s t : Kernel massiveDoublets.bundle 2},
      (∀ x a b, s x ![a, b] = t x ![a, b]) → s = t := fun h => funext fun x => funext fun α => by
    rw [show α = ![α 0, α 1] from funext fun j => by fin_cases j <;> rfl]
    exact h x _ _
  have h0 : Φ.1 0 = 0 := by
    simpa using Φ.2.isDistribution.map_smul 0 (e ![0, 0]) (isAdmissible _ _)
  have hc := Φ.2.closed (e ![2, 3]) (isTestKernel _)
  change ∑ i, Φ.1 (applyAt 1 (transpose volume (matOp (deg := ![0, 0, 1, 1]) firstMass)) i _) = 0
    at hc
  simp only [applyAt_matOp_four, Fin.sum_univ_two] at hc
  rw [show applyAt 1 (matOp (deg := ![0, 0, 1, 1]) firstMass.transpose) 0 (e ![2, 3]) =
        e ![0, 3] from hext fun x a b => by
      rw [(hsl _ _ x a b).1]
      fin_cases a <;> fin_cases b <;>
        simp [e, firstMass, Fin.sum_univ_four, funext_iff, Fin.forall_fin_two],
    show applyAt 1 (matOp (deg := ![0, 0, 1, 1]) firstMass.transpose) 1 (e ![2, 3]) = 0 from
      hext fun x a b => by
      rw [(hsl _ _ x a b).2]
      fin_cases a <;> fin_cases b <;>
        simp [firstMass, Fin.sum_univ_four, funext_iff, Fin.forall_fin_two], h0, add_zero] at hc
  have hs : Φ.1 (e ![3, 0]) = 0 := by
    rw [← hc, ← Φ.2.isSymmetric (Equiv.swap 0 1) (e ![0, 3]) (isTestKernel _)]
    refine congrArg Φ.1 (hext fun x a b => ?_)
    fin_cases a <;> fin_cases b <;>
      simp [e, reindex, koszulSign, Fin.prod_univ_two, funext_iff, Fin.forall_fin_two,
        Equiv.swap_apply_def]
  show (1 / 2 : ℝ) * ∑ i, Φ.1
    (applyAt 1 (transpose volume (matOp (deg := ![0, 0, 1, 1]) crossedGauge)) i _) = 0
  simp only [applyAt_matOp_four, Fin.sum_univ_two]
  rw [show applyAt 1 (matOp (deg := ![0, 0, 1, 1]) crossedGauge.transpose) 0 (e ![0, 0]) =
        e ![3, 0] from hext fun x a b => by
      rw [(hsl _ _ x a b).1]
      fin_cases a <;> fin_cases b <;>
        simp [e, crossedGauge, Fin.sum_univ_four, funext_iff, Fin.forall_fin_two],
    show applyAt 1 (matOp (deg := ![0, 0, 1, 1]) crossedGauge.transpose) 1 (e ![0, 0]) =
        e ![0, 3] from hext fun x a b => by
      rw [(hsl _ _ x a b).2]
      fin_cases a <;> fin_cases b <;>
        simp [e, crossedGauge, Fin.sum_univ_four, funext_iff, Fin.forall_fin_two],
    hs, hc, add_zero, mul_zero]

/-- The maps from each field of even degree of the quartet to the one below it. -/
def evenGauge : Matrix (Fin 4) (Fin 4) ℝ := !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0]

/-- They fix the gauge of the quartet on a point. -/
def evenGaugeFixing : GaugeFixing quartet where
  op := matOp evenGauge
  isFieldOperator := isFieldOperator_matOp _ _
    fun a c h => by fin_cases a <;> fin_cases c <;> simp [evenGauge] at h ⊢
  op_op u _ := by
    funext x a
    fin_cases a <;> simp [matOp, evenGauge, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  pairing_op p u v _ _ _ _ hu := by
    simp only [pairingIntegral, integral_point]
    rcases eq_or_ne p 0 with rfl | h0
    · have h3 : u 0 3 = 0 := hu 0 3 (by simp)
      simp [matOp, evenGauge, Fin.sum_univ_four, Matrix.mulVec, dotProduct, h3]
    rcases eq_or_ne p 2 with rfl | h2
    · have h1 : u 0 1 = 0 := hu 0 1 (by simp)
      simp [matOp, evenGauge, Fin.sum_univ_four, Matrix.mulVec, dotProduct, h1]
    have h1 : u 0 1 = 0 := hu 0 1 (by simpa using Ne.symm h0)
    have h3 : u 0 3 = 0 := hu 0 3 (by simpa using Ne.symm h2)
    simp [matOp, evenGauge, Fin.sum_univ_four, Matrix.mulVec, dotProduct, h1, h3]
  isGeneralisedLaplacian := by
    have h : (fun u : Pt → Fin 4 → ℝ =>
        matOp (deg := ![-1, 0, 1, 2]) 0 (matOp (deg := ![-1, 0, 1, 2]) evenGauge u) +
          matOp (deg := ![-1, 0, 1, 2]) evenGauge (matOp (deg := ![-1, 0, 1, 2]) 0 u)) =
        matOp (deg := ![-1, 0, 1, 2]) 0 := by
      funext u x
      simp [matOp]
    have hg := isGeneralisedLaplacian_matOp (deg := ![-1, 0, 1, 2]) 0 fun _ _ h => absurd rfl h
    rw [← h] at hg
    exact hg

/-- Every propagator is graded symmetric: it kills the symmetric array of a ghost and an
antifield, both odd, through the sign of passing the first place. -/
theorem propagator_even_ghost (Φ : Parametrix evenGaugeFixing) :
    propagator Φ (fun _ α => if α = ![0, 2] ∨ α = ![2, 0] then 1 else 0 : Kernel quartet.bundle 2) =
      0 := by
  let s₀ : Kernel quartet.bundle 2 := fun _ α => if α = ![1, 2] ∨ α = ![3, 0] then 1 else 0
  show (1 / 2 : ℝ) * ∑ i, Φ.1
    (applyAt 1 (transpose volume (matOp (deg := ![-1, 0, 1, 2]) evenGauge)) i _) = 0
  simp only [applyAt_matOp_four, Fin.sum_univ_two]
  have hext : ∀ {s t : Kernel quartet.bundle 2},
      (∀ x a b, s x ![a, b] = t x ![a, b]) → s = t := fun h => funext fun x => funext fun α => by
    rw [show α = ![α 0, α 1] from funext fun j => by fin_cases j <;> rfl]
    exact h x _ _
  have hup : ∀ a b c : Fin 4, Function.update ![a, b] 0 c = ![c, b] ∧
      Function.update ![a, b] 1 c = ![a, c] := fun a b c =>
    ⟨funext fun j => by fin_cases j <;> simp, funext fun j => by fin_cases j <;> simp⟩
  rw [show applyAt 1 (matOp (deg := ![-1, 0, 1, 2]) evenGauge.transpose) 0
        (fun _ α => if α = ![0, 2] ∨ α = ![2, 0] then 1 else 0) = s₀ from hext fun x a b => by
      fin_cases a <;> fin_cases b <;>
        simp [s₀, applyAt, matOp, evenGauge, Matrix.mulVec, dotProduct, hup, Fin.sum_univ_four,
          funext_iff, Fin.forall_fin_two, Finset.filter_eq'],
    show applyAt 1 (matOp (deg := ![-1, 0, 1, 2]) evenGauge.transpose) 1
        (fun _ α => if α = ![0, 2] ∨ α = ![2, 0] then 1 else 0) =
          (-1 : ℝ) • reindex (Equiv.swap 0 1) s₀ from hext fun x a b => by
      fin_cases a <;> fin_cases b <;>
        simp [s₀, applyAt, matOp, evenGauge, Matrix.mulVec, dotProduct, hup, Fin.sum_univ_four,
          funext_iff, Fin.forall_fin_two, Finset.filter_eq', reindex, koszulSign,
          Fin.prod_univ_two, Equiv.swap_apply_def],
    Φ.2.isDistribution.map_smul _ _ (isAdmissible _ _), Φ.2.isSymmetric _ _ (isTestKernel _)]
  ring

/-! ### The action of operators, in general -/

section General

universe v

variable {n : ℕ} {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M]
  [BorelSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T}

omit [SecondCountableTopology M] in
/-- The differential, the gauge fixing operator and the Laplacian have formal transposes, and the
two laws of a parametrix hold with any choice of these. -/
theorem parametrix_laws_of_isTranspose (Φ : Parametrix G) :
    (∃ B, IsTranspose T.density T.differential B) ∧ (∃ B, IsTranspose T.density G.op B) ∧
      (∃ B, IsTranspose T.density G.laplacian B) ∧
      (∀ B, IsTranspose T.density T.differential B → ∀ t, IsTestKernel t →
        ∑ i, Φ.1 (applyAt 1 B i t) = 0) ∧
      ∀ B, IsTranspose T.density G.laplacian B → ∃ k : Kernel T.bundle 2, IsSmoothKernel k ∧
        ∀ t, IsTestKernel t → Φ.1 (applyAt 0 B 0 t) -
          diagonalIntegral T.density T.coevaluation t = kernelIntegral T.density k t := by
  have hμ := T.isSmoothPositiveDensity
  refine ⟨T.exists_isTranspose_differential, G.exists_isTranspose_op,
    G.exists_isTranspose_laplacian, fun B hB t ht => ?_, fun B hB => ?_⟩
  · rw [← Φ.2.closed t ht]
    exact Finset.sum_congr rfl fun i _ => congrArg Φ.1 (applyAt_congr_op (fun _ hu =>
      hB.eq_apply hμ (formalTranspose T.exists_isTranspose_differential).2 hu) 1 i ht.1)
  · obtain ⟨k, hk, he⟩ := Φ.2.exists_smooth
    refine ⟨k, hk, fun t ht => ?_⟩
    rw [← he t ht]
    exact congrArg (fun x => Φ.1 x - _) (applyAt_congr_op (fun _ hu =>
      hB.eq_apply hμ (formalTranspose G.exists_isTranspose_laplacian).2 hu) 0 0 ht.1)

/-- On a smooth kernel the formal transpose acts as the operator: a parametrix given by a smooth
kernel `K` has `∑ Q_i K = 0`. -/
theorem differential_eq_zero_of_smooth (Φ : Parametrix G) {K : Kernel T.bundle 2}
    (hK : IsSmoothKernel K)
    (hΦ : ∀ t, IsTestKernel t → Φ.1 t = kernelIntegral T.density K t) :
    ∑ i, applyAt 1 T.differential i K = 0 := by
  have hμ := T.isSmoothPositiveDensity
  have hQ := T.isEllipticComplex.isFieldOperator
  have hB := T.isFieldOperator_transpose
  refine eq_of_kernelIntegral_eq hμ
    (isSmoothKernel_sum _ fun i _ => hQ.isSmoothKernel_applyAt 1 i hK) isSmoothKernel_zero
    fun t ht => ?_
  rw [kernelIntegral_zero_left, kernelIntegral_sum_applyAt_differential hK ht,
    ← Φ.2.closed t ht]
  exact Finset.sum_congr rfl fun i _ => (hΦ _ (hB.isTestKernel_applyAt 1 i ht)).symm

/-- The propagator of a parametrix given by a smooth kernel `K` is the kernel
`½ (Q^GF ⊗ 1 + 1 ⊗ Q^GF) K`. -/
theorem propagator_of_smooth (Φ : Parametrix G) {K : Kernel T.bundle 2} (hK : IsSmoothKernel K)
    (hΦ : ∀ t, IsTestKernel t → Φ.1 t = kernelIntegral T.density K t) {t : Kernel T.bundle 2}
    (ht : IsTestKernel t) :
    propagator Φ t =
      kernelIntegral T.density ((1 / 2 : ℝ) • ∑ i, applyAt 1 G.op i K) t := by
  have hμ := T.isSmoothPositiveDensity
  rw [kernelIntegral_smul_left, ← FurtherTheory.BV.sum_kernelIntegral_applyAt hμ G.isFieldOperator
    (G.isFieldOperator.isTranspose_transpose hμ) 1 hK ht]
  show (1 / 2 : ℝ) * ∑ i, Φ.1 (applyAt 1 (transpose T.density G.op) i t) = _
  simp only [hΦ _ (G.isFieldOperator_transpose.isTestKernel_applyAt 1 _ ht)]

/-- Every gauge fixing has parametrices; there are some that tend to zero with their
propagators. -/
theorem exists_parametrices :
    Nonempty (Parametrix G) ∧
      ∃ Φ : ℕ → Parametrix G, TendsToZero Φ ∧ PropagatorsTendToZero Φ :=
  ⟨⟨(exists_tendsToZero_parametrices G).choose 0⟩, exists_tendsToZero_parametrices G⟩

/-- The propagator differences add up along three scales, change sign with the direction, vanish
from a scale to itself and are determined by their two scales. -/
theorem propagatorDifference_cocycle {Φ Ψ Θ : Parametrix G} {P Q : Kernel T.bundle 2}
    (hP : IsPropagatorDifference Φ Ψ P) (hQ : IsPropagatorDifference Ψ Θ Q) :
    IsPropagatorDifference Φ Θ (P + Q) ∧ IsPropagatorDifference Ψ Φ ((-1 : ℝ) • P) ∧
      IsPropagatorDifference Φ Φ 0 ∧ ∀ P', IsPropagatorDifference Φ Ψ P' → P' = P :=
  ⟨hP.trans hQ, hP.symm, ⟨isSmoothKernel_zero, fun t _ => by
    rw [kernelIntegral_zero_left, sub_self]⟩, fun _ h => h.eq hP⟩

/-- The regularised kernels change by `- Q` of the propagator from the one scale to the other,
and are closed. -/
theorem regularisedKernel_change {Φ Ψ : Parametrix G} {K K' P : Kernel T.bundle 2}
    (hK : IsRegularisedKernel Φ K) (hK' : IsRegularisedKernel Ψ K')
    (hP : IsPropagatorDifference Φ Ψ P) :
    K' - K = -∑ j, applyAt 1 T.differential j P ∧ ∑ j, applyAt 1 T.differential j K = 0 :=
  ⟨hK.sub_eq hK' hP, hK.sum_applyAt_differential⟩

omit [SecondCountableTopology M] in
/-- The propagators of a constant sequence tend to zero only if that propagator is zero on pairs
of test fields. -/
theorem propagatorsTendToZero_const_iff (Φ : Parametrix G) :
    PropagatorsTendToZero (fun _ : ℕ => Φ) ↔
      ∀ u u' : M → Fin T.bundle.size → ℝ,
        ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ u → HasCompactSupport u →
        ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ u' → HasCompactSupport u' →
          propagator Φ (pairKernel u' u) = 0 := by
  have hμ := T.isSmoothPositiveDensity
  have := hμ.isLocallyFiniteMeasure
  refine ⟨fun h u u' hu huc hu' hu'c => ?_, fun h u hu huc => ?_⟩
  · obtain ⟨v, hv, he, hlim⟩ := h u hu huc
    have hconst : ∀ j, v j = v 0 := fun j => eq_of_forall_test_integral_eq hμ (hv j) (hv 0)
      fun w hw hwc => (he j w hw hwc).symm.trans (he 0 w hw hwc)
    have hz : ∀ x a, v 0 x a = 0 := fun x a => by
      have hL : IsDiffOpOfOrder (𝓡 n) 0
          fun (w : M → Fin T.bundle.size → ℝ) y => w y a :=
        ⟨fun w hw => contMDiff_pi_space.1 hw a, fun _ _ _ _ => rfl, fun _ _ _ => rfl,
          fun fs hl _ w _ => by
            obtain ⟨f, rfl⟩ := List.length_eq_one_iff.1 hl
            funext y
            simp [iteratedCommutator, commutator]⟩
      have h1 := (hlim 0 _ hL {x} isCompact_singleton).tendsto_at (Set.mem_singleton x)
      simp only [hconst] at h1
      exact tendsto_const_nhds_iff.1 h1
    rw [he 0 u' hu' hu'c]
    simp [hz]
  · refine ⟨fun _ => 0, fun _ => contMDiff_const, fun j u' hu' hu'c => ?_,
      fun r L hL C _ => ?_⟩
    · rw [h u u' hu huc hu' hu'c]
      simp
    · simp only [hL.map_zero]
      exact Metric.tendstoUniformlyOn_iff.2 fun ε hε =>
        Eventually.of_forall fun _ x _ => by simp [hε]

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [BorelSpace M] in
/-- Propagators that tend to zero do so from any index on. -/
theorem propagatorsTendToZero_tail {Φ : ℕ → Parametrix G} (h : PropagatorsTendToZero Φ) (m : ℕ) :
    PropagatorsTendToZero fun j => Φ (j + m) :=
  fun u hu huc =>
    let ⟨v, hv, hp, hl⟩ := h u hu huc
    ⟨fun j => v (j + m), fun _ => hv _, fun _ => hp _, fun r L hL C hC =>
      Metric.tendstoUniformlyOn_iff.2 fun ε hε =>
        (tendsto_add_atTop_nat m).eventually (Metric.tendstoUniformlyOn_iff.1 (hl r L hL C hC) ε hε)⟩

/-- The propagator of a parametrix makes one smooth field of each test field. -/
theorem existsUnique_propagator_field (Φ : Parametrix G) {u : M → Fin T.bundle.size → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ u) (huc : HasCompactSupport u) :
    ∃! v : M → Fin T.bundle.size → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ v ∧
      ∀ u', ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ u' → HasCompactSupport u' →
        propagator Φ (pairKernel u' u) = ∫ x, ∑ a, u' x a * v x a ∂T.density := by
  have hμ := T.isSmoothPositiveDensity
  have := hμ.isLocallyFiniteMeasure
  obtain ⟨Ψ, -, hΨ⟩ := exists_tendsToZero_parametrices G
  obtain ⟨v, hv, hp, -⟩ := hΨ u hu huc
  obtain ⟨P, hP, hPd⟩ := exists_isPropagatorDifference (Ψ 0) Φ
  have hk := contMDiff_kernelOperator hμ hP hu huc
  refine existsUnique_of_exists_of_unique
    ⟨fun x => v 0 x + kernelOperator T.density P u x, (hv 0).add hk, fun u' hu' hu'c => ?_⟩
    fun v v' h h' => eq_of_forall_test_integral_eq hμ h.1 h'.1 fun w hw hwc =>
      (h.2 w hw hwc).symm.trans (h'.2 w hw hwc)
  have e := hPd _ (BVTheory.isTestKernel_pairKernel hu' hu'c hu huc)
  rw [kernelIntegral_pairKernel_kernelOperator hμ hP u' hu huc, hp 0 u' hu' hu'c] at e
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [integral_add (integrable_sum_mul hu'.continuous hu'c (hv 0).continuous)
    (integrable_sum_mul hu'.continuous hu'c hk.continuous)]
  linarith

/-- So the limit does not depend on whether the fields are asked to be smooth: only on smooth ones do
all differential operators tend to zero. -/
theorem propagatorsTendToZero_of_fields {Φ : ℕ → Parametrix G}
    (h : ∀ u : M → Fin T.bundle.size → ℝ,
      ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ u → HasCompactSupport u →
      ∃ v : ℕ → M → Fin T.bundle.size → ℝ,
        (∀ j u', ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ u' → HasCompactSupport u' →
          propagator (Φ j) (pairKernel u' u) = ∫ x, ∑ a, u' x a * v j x a ∂T.density) ∧
        ∀ (r : ℕ) (L : (M → Fin T.bundle.size → ℝ) → M → ℝ), IsDiffOpOfOrder (𝓡 n) r L →
          ∀ C : Set M, IsCompact C → TendstoUniformlyOn (fun j => L (v j)) 0 atTop C) :
    PropagatorsTendToZero Φ := by
  classical
  intro u hu huc
  obtain ⟨v, hv, hlim⟩ := h u hu huc
  choose w hw hwu using fun j => existsUnique_propagator_field (Φ j) hu huc
  refine ⟨w, fun j => (hw j).1, fun j => (hw j).2, fun r L hL C hC => ?_⟩
  let L' : (M → Fin T.bundle.size → ℝ) → M → ℝ := fun f =>
    if ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ f then L f else 1
  have hL' : IsDiffOpOfOrder (𝓡 n) r L' :=
    FurtherNotions.PolyDifferential.isDiffOpOfOrder_congr hL fun f hf => if_pos hf
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hlim r L' hL' C hC) (min ε 1)
    (lt_min hε one_pos)] with j hj x hx
  have hs : ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ (v j) := by
    by_contra hs
    have := (hj x hx).trans_le (min_le_right _ _)
    simp [L', hs] at this
  have e : v j = w j := hwu j _ ⟨hs, hv j⟩
  have := (hj x hx).trans_le (min_le_left _ _)
  simp only [L', if_pos hs] at this
  rwa [← e]

end General

end

end BVTheory.ParametrixTests
