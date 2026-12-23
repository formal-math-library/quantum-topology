import Canon.AlgebraicTopology.TQFT.Riemannian.Hamiltonian.StateSpace
import Mathlib.Analysis.Complex.Circle
import Canon.Models.UnitIntervalIntegrals

open MeasureTheory ComplexConjugate
open scoped InnerProductSpace

noncomputable section

namespace HamiltonianQFT.HilbertSpaceSanity

/-- The clause of the source after (85): `H_S` is complete, for every circle and every measure.
See more: Witten, Physics and geometry, Proc. ICM 1986, p. 290, prose after (85).
Catalogue: qt-def-hilbert-space-of-a-quantum-field-theory. -/
theorem completeSpace (S : Type*) [TopologicalSpace S] (μ : Measure (FieldSpace S)) :
    CompleteSpace (HilbertSpace S μ) :=
  inferInstance

/-- (85), converse: a measurable `ψ : Ω(S) → ℂ` with `∫ |ψ|² < ∞` is a state of `H_S`.
See more: Witten, Physics and geometry, Proc. ICM 1986, p. 290, prose, (85), pdf p. 386.
Catalogue: qt-def-hilbert-space-of-a-quantum-field-theory. -/
theorem memLp_of_integrable_norm_sq {S : Type*} [TopologicalSpace S] {μ : Measure (FieldSpace S)}
    {ψ : FieldSpace S → ℂ} (hψ : AEStronglyMeasurable ψ μ)
    (h : Integrable (fun ω => ‖ψ ω‖ ^ 2) μ) : MemLp ψ 2 μ :=
  (memLp_two_iff_integrable_sq_norm hψ).2 h

/-- With the zero measure on `Ω(S)` every state is `0`: `H_S` depends on the measure.
See more: Witten, Physics and geometry, Proc. ICM 1986, p. 290, prose, (85), pdf p. 386.
Catalogue: qt-def-hilbert-space-of-a-quantum-field-theory. -/
theorem eq_zero_of_measure_zero {S : Type*} [TopologicalSpace S]
    (ψ : HilbertSpace S (0 : Measure (FieldSpace S))) : ψ = 0 := by
  rw [Lp.eq_zero_iff_ae_eq_zero]
  simp [Filter.EventuallyEq]

/-- The field `ω₀ = 2 Re z` on the unit circle, a point of `Ω(S¹)`.
See more: Witten, Physics and geometry, Proc. ICM 1986, p. 289, prose before (85), pdf p. 385.
Catalogue: qt-def-hilbert-space-of-a-quantum-field-theory. -/
def ω₀ : FieldSpace Circle :=
  (⟨fun z : Circle => 2 * (z : ℂ).re, by fun_prop⟩ : C(Circle, ℝ))

/-- `ω₀(z) = 2 Re z`.
See more: Witten, Physics and geometry, Proc. ICM 1986, p. 289, prose before (85), pdf p. 385.
Catalogue: qt-def-hilbert-space-of-a-quantum-field-theory. -/
theorem ω₀_apply (z : Circle) : ω₀ z = 2 * (z : ℂ).re :=
  rfl

/-- The fields are measured by the Borel σ-algebra: the half-space `{ω | ω(1) ≤ 0}` of `Ω(S¹)` is
measurable, holds the zero field and misses `ω₀`, so the σ-algebra is not the trivial one.
See more: Witten, Physics and geometry, Proc. ICM 1986, p. 289, prose before (85), pdf p. 385.
Catalogue: qt-def-hilbert-space-of-a-quantum-field-theory. -/
theorem halfSpace_measurable :
    MeasurableSet {ω : FieldSpace Circle | ω 1 ≤ 0} ∧
      (⟨fun _ => 0, continuous_const⟩ : C(Circle, ℝ)) ∈ {ω : FieldSpace Circle | ω 1 ≤ 0} ∧
      ω₀ ∉ {ω : FieldSpace Circle | ω 1 ≤ 0} := by
  refine ⟨measurableSet_le (FieldSpace.measurable_eval Circle 1) measurable_const, ?_, ?_⟩
  · change (0 : ℝ) ≤ 0
    exact le_rfl
  · simp only [Set.mem_ofPred_eq, ω₀_apply, Circle.coe_one, Complex.one_re, not_le]
    norm_num

/-- The Dirac measure at the field `ω₀` on `Ω(S¹)`.
See more: Witten, Physics and geometry, Proc. ICM 1986, p. 289, prose before (85), pdf p. 385.
Catalogue: qt-def-hilbert-space-of-a-quantum-field-theory. -/
def μ₀ : Measure (FieldSpace Circle) :=
  Measure.dirac ω₀

/-- `c · ω(1)` is a measurable function on `Ω(S¹)`.
See more: Witten, Physics and geometry, Proc. ICM 1986, p. 290, prose, (85), pdf p. 386.
Catalogue: qt-def-hilbert-space-of-a-quantum-field-theory. -/
theorem measurable_evalOne (c : ℂ) : Measurable fun ω : FieldSpace Circle => c * (ω 1 : ℂ) :=
  measurable_const.mul (Complex.measurable_ofReal.comp (FieldSpace.measurable_eval Circle 1))

/-- `c · ω(1)` is square-integrable for `μ₀`: (85) holds.
See more: Witten, Physics and geometry, Proc. ICM 1986, p. 290, prose, (85), pdf p. 386.
Catalogue: qt-def-hilbert-space-of-a-quantum-field-theory. -/
theorem memLp_evalOne (c : ℂ) : MemLp (fun ω : FieldSpace Circle => c * (ω 1 : ℂ)) 2 μ₀ := by
  have : IsFiniteMeasure μ₀ := by unfold μ₀; infer_instance
  refine MemLp.of_bound (measurable_evalOne c).aestronglyMeasurable (‖c‖ * 2) ?_
  rw [μ₀, ae_dirac_iff (measurableSet_le (measurable_evalOne c).norm measurable_const)]
  simp [ω₀_apply]

/-- The state `ψ₁ = [ω ↦ ω(1)]` of `H_{S¹}` for `μ₀`.
See more: Witten, Physics and geometry, Proc. ICM 1986, p. 290, prose, (85), pdf p. 386.
Catalogue: qt-def-hilbert-space-of-a-quantum-field-theory. -/
def ψ₁ : HilbertSpace Circle μ₀ :=
  (memLp_evalOne 1).toLp _

/-- The state `ψ₂ = [ω ↦ i ω(1)]` of `H_{S¹}` for `μ₀`.
See more: Witten, Physics and geometry, Proc. ICM 1986, p. 290, prose, (85), pdf p. 386.
Catalogue: qt-def-hilbert-space-of-a-quantum-field-theory. -/
def ψ₂ : HilbertSpace Circle μ₀ :=
  (memLp_evalOne Complex.I).toLp _

/-- For states given by `a · ω(1)` and `b · ω(1)`, the inner product (86) at `μ₀` is
`conj(a ω₀(1)) · b ω₀(1) = 4 conj(a) b`.
See more: Witten, Physics and geometry, Proc. ICM 1986, p. 290, prose, (86), pdf p. 386.
Catalogue: qt-def-hilbert-space-of-a-quantum-field-theory. -/
theorem inner_toLp (a b : ℂ) :
    ⟪(memLp_evalOne a).toLp _, (memLp_evalOne b).toLp _⟫_ℂ = 4 * (conj a * b) := by
  rw [HilbertSpace.inner_eq_integral]
  have h : (fun ω => conj ((memLp_evalOne a).toLp _ ω) * (memLp_evalOne b).toLp _ ω)
      =ᵐ[μ₀] fun ω : FieldSpace Circle => conj (a * (ω 1 : ℂ)) * (b * (ω 1 : ℂ)) := by
    filter_upwards [MemLp.coeFn_toLp (memLp_evalOne a), MemLp.coeFn_toLp (memLp_evalOne b)]
      with ω ea eb
    rw [ea, eb]
  have hm : StronglyMeasurable fun ω : FieldSpace Circle =>
      conj (a * (ω 1 : ℂ)) * (b * (ω 1 : ℂ)) :=
    ((Complex.continuous_conj.measurable.comp (measurable_evalOne a)).mul
      (measurable_evalOne b)).stronglyMeasurable
  rw [integral_congr_ae h, μ₀, integral_dirac' _ _ hm]
  simp only [ω₀_apply, Circle.coe_one, Complex.one_re, map_mul, Complex.conj_ofReal]
  push_cast
  ring

/-- (86) at a concrete input: `⟨ψ₂|ψ₁⟩ = -4i`. The inner product is antilinear in the bra: the
reading `∫ ψ₂ ψ̄₁` would give `4i`, and the bilinear reading `∫ ψ₂ ψ₁` would give `4i` too.
See more: Witten, Physics and geometry, Proc. ICM 1986, p. 290, prose, (86), pdf p. 386.
Catalogue: qt-def-hilbert-space-of-a-quantum-field-theory. -/
theorem inner_ψ₂_ψ₁ : ⟪ψ₂, ψ₁⟫_ℂ = -4 * Complex.I ∧ ⟪ψ₂, ψ₁⟫_ℂ ≠ 4 * Complex.I := by
  have h : ⟪ψ₂, ψ₁⟫_ℂ = -4 * Complex.I := by
    rw [ψ₁, ψ₂, inner_toLp]
    simp only [Complex.conj_I, mul_one]
    ring
  refine ⟨h, ?_⟩
  rw [h]
  intro h'
  have := congrArg Complex.im h'
  simp at this
  norm_num at this

/-- `⟨ψ₁|ψ₁⟩ = ∫ |ψ₁|² dμ₀ = 4`: `ψ₁ ≠ 0`, so `H_{S¹}` is not the zero space at `μ₀`.
See more: Witten, Physics and geometry, Proc. ICM 1986, p. 290, prose, (85)–(86), pdf p. 386.
Catalogue: qt-def-hilbert-space-of-a-quantum-field-theory. -/
theorem inner_ψ₁_ψ₁ : ⟪ψ₁, ψ₁⟫_ℂ = 4 ∧ ψ₁ ≠ 0 := by
  have h : ⟪ψ₁, ψ₁⟫_ℂ = 4 := by
    rw [ψ₁, inner_toLp]
    simp
  refine ⟨h, fun h0 => ?_⟩
  rw [h0, inner_zero_left] at h
  norm_num at h

/-- The line of constant fields: `t ↦` the constant field `t` on the unit circle, in `Ω(S¹)`.
See more: Witten, Physics and geometry, Proc. ICM 1986, p. 289, prose before (85), pdf p. 385.
Catalogue: qt-def-hilbert-space-of-a-quantum-field-theory. -/
def constField (t : ℝ) : FieldSpace Circle :=
  (ContinuousMap.const Circle t : C(Circle, ℝ))

/-- The constant field `t` takes the value `t` at every point of the circle.
See more: Witten, Physics and geometry, Proc. ICM 1986, p. 289, prose before (85), pdf p. 385.
Catalogue: qt-def-hilbert-space-of-a-quantum-field-theory. -/
theorem constField_apply (t : ℝ) (z : Circle) : constField t z = t :=
  rfl

/-- The line of constant fields is measurable into `Ω(S¹)` (it is continuous for the compact-open
topology).
See more: Witten, Physics and geometry, Proc. ICM 1986, p. 289, prose before (85), pdf p. 385.
Catalogue: qt-def-hilbert-space-of-a-quantum-field-theory. -/
theorem measurable_constField : Measurable constField := by
  have h : Continuous constField := ContinuousMap.continuous_const'
  exact h.measurable

/-- `μLine`, the push-forward to `Ω(S¹)` of Lebesgue measure on `(0, 1]` along the line of
constant fields: a measure on the fields that is no Dirac measure.
See more: Witten, Physics and geometry, Proc. ICM 1986, p. 289, prose before (85), pdf p. 385.
Catalogue: qt-def-hilbert-space-of-a-quantum-field-theory. -/
def μLine : Measure (FieldSpace Circle) :=
  (volume.restrict (Set.Ioc (0 : ℝ) 1)).map constField

/-- The function `ω ↦ ω(1)ᵏ` on `Ω(S¹)`, with complex values.
See more: Witten, Physics and geometry, Proc. ICM 1986, p. 290, prose, (85), pdf p. 386.
Catalogue: qt-def-hilbert-space-of-a-quantum-field-theory. -/
def lineFun (k : ℕ) (ω : FieldSpace Circle) : ℂ :=
  ((ω 1 ^ k : ℝ) : ℂ)

/-- `ω ↦ ω(1)ᵏ` is measurable on `Ω(S¹)`.
See more: Witten, Physics and geometry, Proc. ICM 1986, p. 290, prose, (85), pdf p. 386.
Catalogue: qt-def-hilbert-space-of-a-quantum-field-theory. -/
theorem measurable_lineFun (k : ℕ) : Measurable (lineFun k) :=
  Complex.measurable_ofReal.comp ((FieldSpace.measurable_eval Circle 1).pow_const k)

/-- (85) at `μLine`: `ω ↦ ω(1)ᵏ` is square-integrable for `μLine` (it is bounded by `1` on the
fields that carry the measure).
See more: Witten, Physics and geometry, Proc. ICM 1986, p. 290, prose, (85), pdf p. 386.
Catalogue: qt-def-hilbert-space-of-a-quantum-field-theory. -/
theorem memLp_lineFun (k : ℕ) : MemLp (lineFun k) 2 μLine := by
  rw [μLine, memLp_map_measure_iff (measurable_lineFun k).aestronglyMeasurable
    measurable_constField.aemeasurable]
  refine MemLp.of_bound
    ((measurable_lineFun k).comp measurable_constField).aestronglyMeasurable 1 ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  refine Filter.Eventually.of_forall fun t ht => ?_
  simp only [Function.comp_apply, lineFun, constField_apply, Complex.norm_real,
    Real.norm_eq_abs, abs_pow]
  exact pow_le_one₀ (abs_nonneg t) (abs_le.2 ⟨by linarith [ht.1], ht.2⟩)

/-- The state `[ω ↦ ω(1)ᵏ]` of `H_{S¹}` for `μLine`.
See more: Witten, Physics and geometry, Proc. ICM 1986, p. 290, prose, (85), pdf p. 386.
Catalogue: qt-def-hilbert-space-of-a-quantum-field-theory. -/
def lineState (k : ℕ) : HilbertSpace Circle μLine :=
  (memLp_lineFun k).toLp _

/-- (86) at `μLine`: `⟨[ω(1)ʲ]|[ω(1)ᵏ]⟩ = ∫₀¹ tʲ⁺ᵏ dt = 1 / (j + k + 1)`.
See more: Witten, Physics and geometry, Proc. ICM 1986, p. 290, prose, (86), pdf p. 386.
Catalogue: qt-def-hilbert-space-of-a-quantum-field-theory. -/
theorem inner_lineState (j k : ℕ) :
    ⟪lineState j, lineState k⟫_ℂ = 1 / ((j : ℂ) + k + 1) := by
  rw [HilbertSpace.inner_eq_integral]
  have h : (fun ω => conj (lineState j ω) * lineState k ω) =ᵐ[μLine] lineFun (j + k) := by
    filter_upwards [MemLp.coeFn_toLp (memLp_lineFun j), MemLp.coeFn_toLp (memLp_lineFun k)]
      with ω ej ek
    simp only [lineState, ej, ek, lineFun, Complex.conj_ofReal, pow_add]
    push_cast
    ring
  rw [integral_congr_ae h, μLine, integral_map measurable_constField.aemeasurable
    (measurable_lineFun _).aestronglyMeasurable]
  simp only [lineFun, constField_apply]
  rw [integral_complex_ofReal, UnitIntervalIntegrals.integral_Ioc_pow]
  push_cast
  ring

/-- (86) at `μLine`, the three values of the Gram matrix of `[1]` and `[ω(1)]`:
`⟨[1]|[1]⟩ = 1`, `⟨[1]|[ω(1)]⟩ = 1/2`, `⟨[ω(1)]|[ω(1)]⟩ = 1/3`.
See more: Witten, Physics and geometry, Proc. ICM 1986, p. 290, prose, (86), pdf p. 386.
Catalogue: qt-def-hilbert-space-of-a-quantum-field-theory. -/
theorem inner_lineState_gram :
    ⟪lineState 0, lineState 0⟫_ℂ = 1 ∧ ⟪lineState 0, lineState 1⟫_ℂ = 1 / 2 ∧
      ⟪lineState 1, lineState 1⟫_ℂ = 1 / 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [inner_lineState] <;> norm_num

/-- The state `[1]` of `H_{S¹}` at `μLine` is not zero.
See more: Witten, Physics and geometry, Proc. ICM 1986, p. 290, prose, (85), pdf p. 386.
Catalogue: qt-def-hilbert-space-of-a-quantum-field-theory. -/
theorem lineState_zero_ne_zero : lineState 0 ≠ 0 := by
  intro h
  have h1 := inner_lineState_gram.1
  rw [h, inner_zero_left] at h1
  norm_num at h1

/-- At `μLine`, `[ω(1)]` is no multiple of `[1]`: the two functions are not proportional
`μLine`-almost everywhere (at the Dirac measure `μ₀` they are).
See more: Witten, Physics and geometry, Proc. ICM 1986, p. 290, prose, (85)–(86), pdf p. 386.
Catalogue: qt-def-hilbert-space-of-a-quantum-field-theory. -/
theorem smul_lineState_zero_ne (a : ℂ) : a • lineState 0 ≠ lineState 1 := by
  intro h
  obtain ⟨h00, h01, h11⟩ := inner_lineState_gram
  rw [← h, inner_smul_right, h00] at h01
  rw [← h, inner_smul_left, inner_smul_right, h00, h01] at h11
  have ha : a = 1 / 2 := by simpa using h01
  rw [ha] at h11
  simp only [map_div₀, map_one, map_ofNat] at h11
  norm_num at h11

/-- At `μLine`, `[1]` and `[ω(1)]` are linearly independent in `H_{S¹}`.
See more: Witten, Physics and geometry, Proc. ICM 1986, p. 290, prose, (85)–(86), pdf p. 386.
Catalogue: qt-def-hilbert-space-of-a-quantum-field-theory. -/
theorem linearIndependent_lineState :
    LinearIndependent ℂ ![lineState 0, lineState 1] :=
  (LinearIndependent.pair_iff' lineState_zero_ne_zero).2 smul_lineState_zero_ne

/-- At `μLine`, `H_{S¹}` has dimension at least `2` (at the Dirac measure `μ₀` it is `ℂ`).
See more: Witten, Physics and geometry, Proc. ICM 1986, p. 290, prose, (85)–(86), pdf p. 386.
Catalogue: qt-def-hilbert-space-of-a-quantum-field-theory. -/
theorem two_le_rank : 2 ≤ Module.rank ℂ (HilbertSpace Circle μLine) := by
  have h := linearIndependent_lineState.cardinal_le_rank
  simpa using h

/-- The function `ω ↦ ω(1)⁻¹` on `Ω(S¹)`, with complex values (`0` where `ω(1) = 0`, by the
convention `0⁻¹ = 0`; that set is `μLine`-null).
See more: Witten, Physics and geometry, Proc. ICM 1986, p. 290, prose, (85), pdf p. 386.
Catalogue: qt-def-hilbert-space-of-a-quantum-field-theory. -/
def invFun (ω : FieldSpace Circle) : ℂ :=
  (((ω 1)⁻¹ : ℝ) : ℂ)

/-- `ω ↦ ω(1)⁻¹` is measurable on `Ω(S¹)`.
See more: Witten, Physics and geometry, Proc. ICM 1986, p. 290, prose, (85), pdf p. 386.
Catalogue: qt-def-hilbert-space-of-a-quantum-field-theory. -/
theorem measurable_invFun : Measurable invFun :=
  Complex.measurable_ofReal.comp (FieldSpace.measurable_eval Circle 1).inv

/-- (85) fails at `μLine` for the measurable function `ψ = ω ↦ ω(1)⁻¹`:
`∫ |ψ|² dμLine = ∫₀¹ t⁻² dt` is not finite.
See more: Witten, Physics and geometry, Proc. ICM 1986, p. 290, prose, (85), pdf p. 386.
Catalogue: qt-def-hilbert-space-of-a-quantum-field-theory. -/
theorem not_integrable_norm_sq_invFun :
    ¬ Integrable (fun ω => ‖invFun ω‖ ^ 2) μLine := by
  intro h
  rw [μLine, integrable_map_measure (measurable_invFun.norm.pow_const 2).aestronglyMeasurable
    measurable_constField.aemeasurable] at h
  refine UnitIntervalIntegrals.not_integrableOn_Ioc_inv ?_
  · refine h.mono' measurable_inv.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun t ht => ?_
    simp only [Function.comp_apply, invFun, constField_apply, Complex.norm_real,
      Real.norm_eq_abs]
    have h1 : 1 ≤ |t⁻¹| := by
      rw [abs_inv, abs_of_pos ht.1]
      exact (one_le_inv₀ ht.1).2 ht.2
    nlinarith

/-- (85) bites at `μLine`: the measurable function `ω ↦ ω(1)⁻¹` is no state of `H_{S¹}`.
See more: Witten, Physics and geometry, Proc. ICM 1986, p. 290, prose, (85), pdf p. 386.
Catalogue: qt-def-hilbert-space-of-a-quantum-field-theory. -/
theorem not_memLp_invFun : ¬ MemLp invFun 2 μLine := fun h =>
  not_integrable_norm_sq_invFun
    ((memLp_two_iff_integrable_sq_norm measurable_invFun.aestronglyMeasurable).1 h)

/-- At the Dirac measure `μ₀` the same function `ω ↦ ω(1)⁻¹` satisfies (85): there (85) holds
for every measurable function, and only a measure such as `μLine` lets it fail.
See more: Witten, Physics and geometry, Proc. ICM 1986, p. 290, prose, (85), pdf p. 386.
Catalogue: qt-def-hilbert-space-of-a-quantum-field-theory. -/
theorem memLp_invFun_μ₀ : MemLp invFun 2 μ₀ := by
  have : IsFiniteMeasure μ₀ := by unfold μ₀; infer_instance
  refine MemLp.of_bound measurable_invFun.aestronglyMeasurable 1 ?_
  rw [μ₀, ae_dirac_iff (measurableSet_le measurable_invFun.norm measurable_const)]
  simp only [invFun, ω₀_apply, Circle.coe_one, Complex.one_re, Complex.norm_real,
    Real.norm_eq_abs]
  norm_num

end HamiltonianQFT.HilbertSpaceSanity
