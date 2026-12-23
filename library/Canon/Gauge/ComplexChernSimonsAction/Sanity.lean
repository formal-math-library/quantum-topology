/-
Tests for the Chern–Simons action for a complex gauge group.
-/
import Canon.Gauge.ComplexChernSimonsAction
import Canon.Gauge.ChernSimonsActionAtLevel
import Canon.Gauge.ChernSimons.Sanity
import Canon.Lemmas.Gauge.ChernSimons.Components
import Canon.Lemmas.Gauge.ChernSimons.RealForm
import Canon.Lemmas.Manifold.DifferentialForm.Leibniz
import Canon.Lemmas.Manifold.Integral.SeriesForm
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Tests for `Gauge.complexChernSimonsAction`

The tests of the formula are stated for `Gauge.complexChernSimonsAction.ofFamily`, the value of
the formula for any family of matrices; the action of a gauge connection is its value at
generators of the Lie algebra of a real form (`complexChernSimonsAction_eq_ofFamily`).

* The gauge connection in components: the value of `∑ A^a T_a` on a tangent vector; the
  components are determined by the connection when the generators are linearly independent over
  the complex numbers; for smooth components it is a connection in the sense of
  `Gauge.Connection`.
* The integrand: for a connection `B` with the components `A^a` it is the Chern–Simons
  three-form of `B`, with its value on three tangent vectors.
* The complex group `SL(2, ℂ)` with the real form `SU(2)`: a connection with values in the
  matrices of trace zero has unique components `A^a = -trace (T_a B)` with respect to the
  generators of the Lie algebra of `SU(2)`, and they are smooth.
* The link with the Chern–Simons functional: the action is `π t CS(A) + π t̄ CS(Ā)`; for a
  connection of a compact real form, written in skew-Hermitian generators, it is `2 π k CS(A)`,
  the Chern–Simons action at level `k`, whatever `s` is.
* The two terms: conjugating the connection and changing the sign of `s` leaves the action
  unchanged; for real components the action does not depend on `s`.
* The action is additive in the coupling constants, changes sign with the orientation, and
  vanishes for the zero connection and in dimensions other than three.
* The complex group `SL(2, ℂ)` with the real form `SU(2)` on the flat torus, a closed
  three-manifold: for the components `A^a = c_a dx_a` the action is `-√2 (t c + t̄ c̄) / (4 π)`
  with `c = c₀ c₁ c₂`; it is `-√2 k / (2 π)` for `c = 1` and `√2 s / (2 π)` for `c = i`; the
  constant `t̄` is not the conjugate of `t`; for real `k` and `s` the action is real.
* The integral: for a form with compact support it is `Manifold.integral`; for an integrable
  form it does not depend on the partition of unity; on a vector space it is the Lebesgue
  integral of the coefficient, with compact support or not.
* The quadratic term: over `ℝ³` the abelian connection `χ (dx₀ + x₂ dx₁) I` with `χ²` integrable
  has the action `k / (2 π) ∫ χ²`; for `χ = exp (-‖x‖²)`, whose support is all of `ℝ³`, it is
  `k / (2 π) (π / 2) ^ (3 / 2)`.
* Both terms on a closed manifold: on the three-sphere the connection `x⁻¹ dx` has the action
  `2 π k`.
* The groups: the generators `T₀`, `T₁`, `T₂` are generators for the complex group `SL(2, ℂ)`
  with the real form `SU(2)`, and the values above are values of the action for them; for
  generators of a real form the Lie algebra of the complex group is `𝔤 + i 𝔤`; for the compact
  real form `SU(2)` every sign is `-1`; a group with a Lie algebra other than zero is not a real
  form of itself.
-/

namespace Gauge.ComplexChernSimonsActionSanity

open scoped Manifold ContDiff Matrix.Norms.L2Operator
open MeasureTheory Manifold Matrix

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {n : ℕ} {ι : Type*} [Fintype ι] {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] in
/-- **The gauge connection in components.**  The value of `∑ A^a T_a` on a tangent vector is
the matrix `∑ A^a (v) • T_a`. -/
theorem componentForm_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (T : ι → V)
    (A : ι → (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℂ) (x : M)
    (v : Fin 1 → TangentSpace I x) :
    componentForm T A x v = ∑ a, A a x v • T a := by
  unfold componentForm
  rw [ContinuousAlternatingMap.sum_apply]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] in
/-- **The components are determined by the connection.**  When the generators are linearly
independent over the complex numbers, as a real basis of a real form is, two families of
components with the same one-form `∑ A^a T_a` are equal: the action is a function of the
connection. -/
theorem componentForm_injective {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {T : ι → V} (hT : LinearIndependent ℂ T) :
    Function.Injective (componentForm (I := I) (M := M) T) := by
  intro A A' h
  funext a x
  refine ContinuousAlternatingMap.ext fun v => ?_
  have h1 := congrFun h x
  have h2 : ∑ b, (A b x v - A' b x v) • T b = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [← componentForm_apply, ← componentForm_apply, h1, sub_self]
  exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hT _ h2 a)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M]
  [SigmaCompactSpace M] in
/-- **Smooth components.**  When the components `A^a` are smooth one-forms, `∑ A^a T_a` is a
smooth one-form. -/
theorem isSmoothForm_componentForm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (T : ι → V) {A : ι → (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℂ}
    (hA : ∀ a, Manifold.IsSmoothForm I (A a)) : Manifold.IsSmoothForm I (componentForm T A) := by
  classical
  have key : ∀ s : Finset ι, Manifold.IsSmoothForm I (fun x => ∑ a ∈ s,
      ((ContinuousLinearMap.id ℝ ℂ).smulRight (T a)).compContinuousAlternatingMap (A a x)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Manifold.isSmoothForm_zero
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact Manifold.IsSmoothForm.add (Manifold.IsSmoothForm.clm_comp contMDiff_const (hA a)) ih
  exact key Finset.univ

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M]
  [SigmaCompactSpace M] in
/-- **A connection of the complex group.**  For smooth components the one-form `∑ A^a T_a` is
a connection in the sense of `Gauge.Connection`, for the group of all matrices. -/
theorem exists_connection_toFun_eq_componentForm (T : ι → Matrix (Fin n) (Fin n) ℂ)
    {A : ι → (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℂ}
    (hA : ∀ a, Manifold.IsSmoothForm I (A a)) :
    ∃ B : Connection I M (⊤ : Submonoid (Matrix (Fin n) (Fin n) ℂ)),
      B.toFun = componentForm T A :=
  ⟨⟨componentForm T A, isSmoothForm_componentForm T hA, fun _ _ => mem_lieAlgebra_top _⟩, rfl⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M]
  [SigmaCompactSpace M] in
/-- **The three-form.**  When `B` is a connection with the components `A^a` with respect to the
generators `T_a`, the integrand is the Chern–Simons three-form of `B`, the integrand of
`Gauge.chernSimons`. -/
theorem complexChernSimonsAction_form_eq (T : ι → Matrix (Fin n) (Fin n) ℂ)
    {A : ι → (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℂ} (B : Connection I M G)
    (hB : ∀ (x : M) (v : Fin 1 → TangentSpace I x), B x v = ∑ a, A a x v • T a) :
    complexChernSimonsAction.form T A = chernSimons.form B := by
  have h1 : componentForm T A = B.toFun :=
    funext fun x => ContinuousAlternatingMap.ext fun v =>
      (componentForm_apply T A x v).trans (hB x v).symm
  unfold complexChernSimonsAction.form chernSimons.form
  rw [h1]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M]
  [SigmaCompactSpace M] in
/-- **The three-form on tangent vectors.**  For a connection `B` with the components `A^a`, on
`u`, `v`, `w` the integrand has the value
`trace (B u dB (v, w) - B v dB (u, w) + B w dB (u, v)) + 2 trace (B u (B v B w - B w B v))`:
the first summand is `B ∧ dB`, and the second is `(2 / 3) B ∧ B ∧ B`, a sum over the six
orders of the three vectors. -/
theorem complexChernSimonsAction_form_apply (T : ι → Matrix (Fin n) (Fin n) ℂ)
    {A : ι → (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℂ} (B : Connection I M G)
    (hB : ∀ (x : M) (v : Fin 1 → TangentSpace I x), B x v = ∑ a, A a x v • T a) (x : M)
    (u v w : TangentSpace I x) :
    complexChernSimonsAction.form T A x ![u, v, w] =
      (B x ![u] * Manifold.extDeriv I B.toFun x ![v, w] -
          B x ![v] * Manifold.extDeriv I B.toFun x ![u, w] +
          B x ![w] * Manifold.extDeriv I B.toFun x ![u, v]).trace +
        2 * (B x ![u] * (B x ![v] * B x ![w] - B x ![w] * B x ![v])).trace := by
  rw [complexChernSimonsAction_form_eq T B hB]
  exact chernSimons_form_apply B x u v w

/-- Reversing the orientation changes the sign of the integral. -/
theorem integral_neg_orientation {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (o : Manifold.Orientation I M) {k : ℕ} (α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F) :
    complexChernSimonsAction.integral (-o) α = -complexChernSimonsAction.integral o α := by
  unfold complexChernSimonsAction.integral
  split_ifs with h
  · rw [← tsum_neg]
    refine tsum_congr fun c => ?_
    rw [← MeasureTheory.integral_neg]
    refine setIntegral_congr_fun (measurableSet_extChartAt_target I c) fun y hy => ?_
    show (_ * frameSign ((-o).toFun _) _) • _ = -((_ * frameSign (o.toFun _) _) • _)
    rw [show frameSign ((-o).toFun ((extChartAt I c).symm y))
        (chartFrame I c ((extChartAt I c).symm y)) = _ from
      frameSign_neg_tangentCoordChange I o (Module.finBasis ℝ E) ((extChartAt I c).map_target hy),
      mul_neg, neg_smul]
    rfl
  · rw [neg_zero]

/-- **The link with the integral of compactly supported forms.**  For a form which vanishes
outside a compact set the integral is `Manifold.integral`. -/
theorem integral_eq_manifoldIntegral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (o : Manifold.Orientation I M) {k : ℕ} (α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F)
    (hc : IsCompact (closure {x | α x ≠ 0})) :
    complexChernSimonsAction.integral o α = Manifold.integral I o α := by
  by_cases h : k = Module.finrank ℝ E
  · exact (dif_pos h).trans (tsum_chart_eq_integral I o α hc h)
  · exact (dif_neg h).trans (Manifold.integral_of_degree_ne I o α h).symm

/-- **The choices are harmless.**  Let the form be integrable: in the charts of two subordinate
partitions of unity its weighted densities are integrable, and the integrals of their norms along
the first form a convergent series.  If the first is the partition of the definition, the
integral is the series of chart integrals along the second. -/
theorem integral_eq_tsum_of_partition {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (o : Manifold.Orientation I M) {k : ℕ}
    (α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F) (h : k = Module.finrank ℝ E)
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) {κ : Type*} (ρ : PartitionOfUnity κ M)
    (c : κ → M) (hρ : ρ.IsSubordinate fun i => (extChartAt I (c i)).source)
    (hint : ∀ p, IntegrableWeighted I b.addHaar (formDensity I o α h b) p
      ⇑((chartPartition I M).1 p))
    (hint' : ∀ i, IntegrableWeighted I b.addHaar (formDensity I o α h b) (c i) ⇑(ρ i))
    (hsum : Summable fun p => chartIntegral I b.addHaar (fun x => ‖formDensity I o α h b x‖) p
      ⇑((chartPartition I M).1 p)) :
    complexChernSimonsAction.integral o α =
      ∑' i, chartIntegral I b.addHaar (formDensity I o α h b) (c i) ⇑(ρ i) :=
  (dif_pos h).trans ((tsum_chart_eq_tsum_chartIntegral I o α h b).trans
    (tsum_chartIntegral_eq I b.addHaar (chartPartition I M).1.toPartitionOfUnity id
      (chartPartition_isSubordinate I) ρ c hρ hint hint' hsum))

/-- **The link with the Chern–Simons functional.**  Let `B` be a connection with the components
`A^a` with respect to the generators `T_a`, and `B'` one with the conjugate components.  On a compact manifold
the action is `π t CS(B) + π t̄ CS(B')`, where `CS` is the Chern–Simons functional
`Gauge.chernSimons`, which has the factor `1 / (8 π²)`. -/
theorem complexChernSimonsAction_eq_chernSimons [CompactSpace M] (o : Manifold.Orientation I M)
    (T : ι → Matrix (Fin n) (Fin n) ℂ) (k s : ℂ)
    {A : ι → (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℂ} (B B' : Connection I M G)
    (hB : ∀ (x : M) (v : Fin 1 → TangentSpace I x), B x v = ∑ a, A a x v • T a)
    (hB' : ∀ (x : M) (v : Fin 1 → TangentSpace I x),
      B' x v = ∑ a, (starRingEnd ℂ) (A a x v) • T a) :
    complexChernSimonsAction.ofFamily o T k s A =
      Real.pi * (k + Complex.I * s) * chernSimons o B +
        Real.pi * (k - Complex.I * s) * chernSimons o B' := by
  unfold complexChernSimonsAction.ofFamily chernSimons
  rw [integral_eq_manifoldIntegral o _ isClosed_closure.isCompact,
    integral_eq_manifoldIntegral o _ isClosed_closure.isCompact,
    complexChernSimonsAction_form_eq T B hB, complexChernSimonsAction_form_eq T B' hB']
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

/-- **Connections of a compact real form.**  Let the generators be skew-Hermitian, as for a real
form made of unitary matrices, and let `B` be a connection of such a group with the components
`A^a`.  Then `Ā = A`, and the action is `2 π k CS(B)` for the Chern–Simons functional
`Gauge.chernSimons`, whatever `s` is. -/
theorem complexChernSimonsAction_of_le_unitaryGroup [CompactSpace M] (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ)
    {T : ι → Matrix (Fin n) (Fin n) ℂ} (hT : ∀ a, (T a)ᴴ = -T a)
    (o : Manifold.Orientation I M) (k s : ℂ)
    {A : ι → (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℂ} (B : Connection I M G)
    (hB : ∀ (x : M) (v : Fin 1 → TangentSpace I x), B x v = ∑ a, A a x v • T a) :
    complexChernSimonsAction.ofFamily o T k s A = 2 * Real.pi * k * chernSimons o B := by
  have hB' : ∀ (x : M) (v : Fin 1 → TangentSpace I x),
      B x v = ∑ a, (starRingEnd ℂ) (A a x v) • T a := by
    intro x v
    have h1 := B.conjTranspose_apply_of_le_unitaryGroup hG x v
    rw [hB x v, Matrix.conjTranspose_sum] at h1
    simp only [Matrix.conjTranspose_smul, hT, smul_neg, Finset.sum_neg_distrib, neg_inj] at h1
    rw [hB x v, ← h1]
    rfl
  rw [complexChernSimonsAction_eq_chernSimons o T k s B B hB hB']
  ring

/-- **The action at level `k`.**  For a natural number `k` and a connection `B` of a group of
unitary matrices, written in skew-Hermitian generators, the action is the Chern–Simons action
at level `k` of `B` (`Gauge.chernSimonsActionAtLevel`), `k / (4 π) ∫ trace (B dB + (2 / 3) B³)`,
whatever `s` is. -/
theorem complexChernSimonsAction_eq_chernSimonsActionAtLevel [CompactSpace M]
    (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ) {T : ι → Matrix (Fin n) (Fin n) ℂ}
    (hT : ∀ a, (T a)ᴴ = -T a) (o : Manifold.Orientation I M) (k : ℕ) (s : ℂ)
    {A : ι → (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℂ} (B : Connection I M G)
    (hB : ∀ (x : M) (v : Fin 1 → TangentSpace I x), B x v = ∑ a, A a x v • T a) :
    complexChernSimonsAction.ofFamily o T k s A = chernSimonsActionAtLevel o k B := by
  rw [complexChernSimonsAction_of_le_unitaryGroup hG hT o k s B hB]
  unfold chernSimonsActionAtLevel chernSimons
  have h : chernSimonsActionAtLevel.form B = chernSimons.form B := rfl
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [h]
  field_simp
  ring

/-- **The two terms.**  The action of the conjugate connection `Ā` with the couplings `k`, `-s`
is the action of `A` with the couplings `k`, `s`: conjugating the connection exchanges the
holomorphic and the antiholomorphic term, and changing the sign of `s` exchanges `t` and `t̄`. -/
theorem complexChernSimonsAction_conj (o : Manifold.Orientation I M)
    (T : ι → Matrix (Fin n) (Fin n) ℂ) (k s : ℂ)
    (A : ι → (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℂ) :
    complexChernSimonsAction.ofFamily o T k (-s) (fun a x =>
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).compContinuousAlternatingMap (A a x)) =
      complexChernSimonsAction.ofFamily o T k s A := by
  have h : (fun a x => (Complex.conjCLE : ℂ →L[ℝ] ℂ).compContinuousAlternatingMap
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compContinuousAlternatingMap (A a x))) = A := by
    funext a x
    exact ContinuousAlternatingMap.ext fun v => Complex.conj_conj _
  unfold complexChernSimonsAction.ofFamily
  rw [h]
  ring

/-- **Real components.**  When the components `A^a` are real, so that the connection has its
values in the real span of the generators, the action does not depend on `s`: it is
`k / (4 π) ∫ trace (A ∧ dA + (2 / 3) A ∧ A ∧ A)`. -/
theorem complexChernSimonsAction_of_real (o : Manifold.Orientation I M)
    (T : ι → Matrix (Fin n) (Fin n) ℂ) (k s : ℂ)
    {A : ι → (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℂ}
    (hA : ∀ (a : ι) (x : M) (v : Fin 1 → TangentSpace I x),
      (starRingEnd ℂ) (A a x v) = A a x v) :
    complexChernSimonsAction.ofFamily o T k s A =
      k / (4 * Real.pi) *
        complexChernSimonsAction.integral o (complexChernSimonsAction.form T A) := by
  have h : (fun a x => (Complex.conjCLE : ℂ →L[ℝ] ℂ).compContinuousAlternatingMap (A a x)) =
      A := by
    funext a x
    exact ContinuousAlternatingMap.ext fun v => hA a x v
  unfold complexChernSimonsAction.ofFamily
  rw [h]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring

/-- **The coupling constants.**  The action is additive in the pair `(k, s)`. -/
theorem complexChernSimonsAction_add (o : Manifold.Orientation I M)
    (T : ι → Matrix (Fin n) (Fin n) ℂ) (k s k' s' : ℂ)
    (A : ι → (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℂ) :
    complexChernSimonsAction.ofFamily o T (k + k') (s + s') A =
      complexChernSimonsAction.ofFamily o T k s A +
        complexChernSimonsAction.ofFamily o T k' s' A := by
  unfold complexChernSimonsAction.ofFamily
  ring

/-- With both coupling constants zero the action is zero. -/
theorem complexChernSimonsAction_zero_zero (o : Manifold.Orientation I M)
    (T : ι → Matrix (Fin n) (Fin n) ℂ) (A : ι → (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℂ) :
    complexChernSimonsAction.ofFamily o T 0 0 A = 0 := by
  unfold complexChernSimonsAction.ofFamily
  simp

/-- The action depends on the orientation: reversing the orientation changes its sign. -/
theorem complexChernSimonsAction_neg_orientation (o : Manifold.Orientation I M)
    (T : ι → Matrix (Fin n) (Fin n) ℂ) (k s : ℂ)
    (A : ι → (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℂ) :
    complexChernSimonsAction.ofFamily (-o) T k s A =
      -complexChernSimonsAction.ofFamily o T k s A := by
  unfold complexChernSimonsAction.ofFamily
  rw [integral_neg_orientation, integral_neg_orientation]
  ring

/-- Convention: on a manifold whose dimension is not three the action is zero. -/
theorem complexChernSimonsAction_of_finrank_ne (o : Manifold.Orientation I M)
    (T : ι → Matrix (Fin n) (Fin n) ℂ) (k s : ℂ)
    (A : ι → (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℂ) (h : Module.finrank ℝ E ≠ 3) :
    complexChernSimonsAction.ofFamily o T k s A = 0 := by
  unfold complexChernSimonsAction.ofFamily
  unfold complexChernSimonsAction.integral
  rw [dif_neg (Ne.symm h), dif_neg (Ne.symm h), mul_zero, mul_zero, add_zero]

/-- The action of the connection with all components zero is zero. -/
theorem complexChernSimonsAction_zero (o : Manifold.Orientation I M)
    (T : ι → Matrix (Fin n) (Fin n) ℂ) (k s : ℂ) :
    complexChernSimonsAction.ofFamily o T k s (fun _ _ => 0) = 0 := by
  have hz : ∀ (A : ι → (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℂ),
      (∀ a x v, A a x v = 0) →
        complexChernSimonsAction.integral o (complexChernSimonsAction.form T A) = 0 := by
    intro A hA
    have hB : ∀ (x : M) (v : Fin 1 → TangentSpace I x),
        Connection.trivial I M (⊤ : Submonoid (Matrix (Fin n) (Fin n) ℂ)) x v =
          ∑ a, A a x v • T a := by
      intro x v
      simp only [hA, zero_smul, Finset.sum_const_zero]
      rfl
    have hc : IsCompact (closure {x | chernSimons.form
        (Connection.trivial I M (⊤ : Submonoid (Matrix (Fin n) (Fin n) ℂ))) x ≠ 0}) := by
      have h0 : ∀ x, chernSimons.form
          (Connection.trivial I M (⊤ : Submonoid (Matrix (Fin n) (Fin n) ℂ))) x = 0 := fun x =>
        Connection.csFormOf_trivial (traceCLM n) (2 / 3) x
      simp only [h0, ne_eq, not_true_eq_false, Set.ofPred_false, closure_empty, isCompact_empty]
    have h := chernSimons_trivial (G := (⊤ : Submonoid (Matrix (Fin n) (Fin n) ℂ))) o
    unfold chernSimons at h
    rw [complexChernSimonsAction_form_eq T _ hB, integral_eq_manifoldIntegral o _ hc]
    simpa [Real.pi_ne_zero] using h
  unfold complexChernSimonsAction.ofFamily
  rw [hz _ fun _ _ _ => rfl, hz _ fun _ _ _ => map_zero (starRingEnd ℂ), mul_zero, mul_zero, add_zero]

end General

section SpecialLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {G : Submonoid (Matrix (Fin 2) (Fin 2) ℂ)}

/-- **The complex group `SL(2, ℂ)` with the real form `SU(2)`: the components exist.**  A
connection `B` whose values are complex `2 × 2` matrices of trace zero, the Lie algebra of
`SL(2, ℂ)`, has components with respect to the generators `T_a` of the Lie algebra of `SU(2)`:
they are the smooth complex one-forms `A^a = -trace (T_a B)`, and no other family of one-forms
has `∑ A^a T_a = B`. -/
theorem exists_componentForm_su2Generator_eq (B : Connection I M G)
    (hB : ∀ (x : M) (v : Fin 1 → TangentSpace I x), (B x v).trace = 0) :
    ∃ A : Fin 3 → (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℂ,
      (∀ (a : Fin 3) (x : M) (v : Fin 1 → TangentSpace I x),
        A a x v = -(su2Generator a * B x v).trace) ∧
      (∀ a, Manifold.IsSmoothForm I (A a)) ∧ componentForm su2Generator A = B.toFun ∧
      ∀ A' : Fin 3 → (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℂ,
        componentForm su2Generator A' = B.toFun → A' = A := by
  have h1 : componentForm su2Generator (fun a x =>
      (-((traceCLM 2).comp (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ)
        (su2Generator a)))).compContinuousAlternatingMap (B.toFun x)) = B.toFun :=
    funext fun x => ContinuousAlternatingMap.ext fun v =>
      (componentForm_apply su2Generator _ x v).trans (eq_sum_su2Generator (hB x v)).symm
  exact ⟨_, fun a x v => rfl, fun a => Manifold.IsSmoothForm.clm_comp contMDiff_const B.smooth',
    h1, fun A' h' => componentForm_injective linearIndependent_su2Generator (h'.trans h1.symm)⟩

end SpecialLinear

section Torus

variable {n : ℕ}

/-- **A closed three-manifold.**  On the flat torus `ℝ³ / ℤ³` with its standard orientation, for
three generators `T₀`, `T₁`, `T₂` and the components `A^a = c_a dx_a` with complex constants
`c_a`, the action is
`(t c + t̄ c̄) / (4 π) trace (T₀ (T₁ T₂ - T₂ T₁))`, where `c = c₀ c₁ c₂`, `t = k + i s` and
`t̄ = k - i s`. -/
theorem complexChernSimonsAction_flatTorus (T : Fin 3 → Matrix (Fin n) (Fin n) ℂ) (k s : ℂ)
    (c : Fin 3 → ℂ)
    (A : Fin 3 → (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 1]→L[ℝ] ℂ)
    (hA : ∀ (a : Fin 3) (q : FlatTorus 3) (v : EuclideanSpace ℝ (Fin 3)),
      A a q ![v] = c a * (v a : ℂ)) :
    complexChernSimonsAction.ofFamily (FlatTorus.orientation 3) T k s A =
      ((k + Complex.I * s) * (c 0 * c 1 * c 2) +
          (k - Complex.I * s) * (starRingEnd ℂ) (c 0 * c 1 * c 2)) / (4 * Real.pi) *
        (T 0 * (T 1 * T 2 - T 2 * T 1)).trace := by
  have h1 : ∀ (q : FlatTorus 3) (v : Fin 1 → TangentSpace (𝓡 3) q),
      Connection.torusDiagonal T c q v = ∑ a, A a q v • T a := by
    intro q v
    have hv : v = ![v 0] := by
      funext i
      fin_cases i
      rfl
    rw [hv]
    refine (Connection.torusDiagonal_apply T c q (v 0)).trans ?_
    exact Finset.sum_congr rfl fun a _ => by rw [hA a q (v 0)]
  have h2 : ∀ (q : FlatTorus 3) (v : Fin 1 → TangentSpace (𝓡 3) q),
      Connection.torusDiagonal T (fun a => (starRingEnd ℂ) (c a)) q v =
        ∑ a, (Complex.conjCLE : ℂ →L[ℝ] ℂ).compContinuousAlternatingMap (A a q) v • T a := by
    intro q v
    have hv : v = ![v 0] := by
      funext i
      fin_cases i
      rfl
    rw [hv]
    refine (Connection.torusDiagonal_apply T _ q (v 0)).trans ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    have h3 : (Complex.conjCLE : ℂ →L[ℝ] ℂ).compContinuousAlternatingMap (A a q) ![v 0] =
        (starRingEnd ℂ) (A a q ![v 0]) := rfl
    rw [h3, hA a q (v 0), map_mul, Complex.conj_ofReal]
  have h4 : ∀ C : Connection (𝓡 3) (FlatTorus 3) (⊤ : Submonoid (Matrix (Fin n) (Fin n) ℂ)),
      chernSimons.form C = C.csFormOf (traceCLM n) (2 / 3) := fun _ => rfl
  unfold complexChernSimonsAction.ofFamily
  rw [integral_eq_manifoldIntegral _ _ isClosed_closure.isCompact,
    integral_eq_manifoldIntegral _ _ isClosed_closure.isCompact,
    complexChernSimonsAction_form_eq T _ h1, complexChernSimonsAction_form_eq T _ h2, h4, h4,
    integral_csFormOf_torusDiagonal traceCLM_mul_comm,
    integral_csFormOf_torusDiagonal traceCLM_mul_comm, traceCLM_apply, traceCLM_apply]
  simp only [Matrix.trace_smul, smul_eq_mul, Complex.real_smul, map_mul]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp
  ring

/-- **The complex group `SL(2, ℂ)` with the real form `SU(2)`.**  Let `T₀ = I / √2`,
`T₁ = J / √2`, `T₂ = K / √2` be the generators of the Lie algebra of `SU(2)`, orthonormal up to
sign (`Gauge.su2Generator`, with `trace (T_a T_b) = -δ_ab`), where `I`, `J`, `K` are the matrices
with rows `(i, 0), (0, -i)`, `(0, 1), (-1, 0)` and `(0, i), (i, 0)`.  For the components
`A^a = c_a dx_a` on the flat torus, with complex constants `c_a`, the action is
`-√2 (t c + t̄ c̄) / (4 π)`, where `c = c₀ c₁ c₂`. -/
theorem complexChernSimonsAction_flatTorus_su2 (k s : ℂ) (c : Fin 3 → ℂ)
    (A : Fin 3 → (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 1]→L[ℝ] ℂ)
    (hA : ∀ (a : Fin 3) (q : FlatTorus 3) (v : EuclideanSpace ℝ (Fin 3)),
      A a q ![v] = c a * (v a : ℂ)) :
    complexChernSimonsAction.ofFamily (FlatTorus.orientation 3) su2Generator k s A =
      -(Real.sqrt 2 * ((k + Complex.I * s) * (c 0 * c 1 * c 2) +
        (k - Complex.I * s) * (starRingEnd ℂ) (c 0 * c 1 * c 2)) / (4 * Real.pi)) := by
  rw [complexChernSimonsAction_flatTorus su2Generator k s c A hA, trace_su2Generator_cubic]
  ring

/-- **The example exists.**  On the flat torus there are components `A^a = c_a dx_a` for all
complex constants `c_a`, and the action for the generators of the Lie algebra of `SU(2)` has
the value of `complexChernSimonsAction_flatTorus_su2`. -/
theorem exists_complexChernSimonsAction_flatTorus_su2 (k s : ℂ) (c : Fin 3 → ℂ) :
    ∃ A : Fin 3 → (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 1]→L[ℝ] ℂ,
      (∀ (a : Fin 3) (q : FlatTorus 3) (v : EuclideanSpace ℝ (Fin 3)),
        A a q ![v] = c a * (v a : ℂ)) ∧
      complexChernSimonsAction.ofFamily (FlatTorus.orientation 3) su2Generator k s A =
        -(Real.sqrt 2 * ((k + Complex.I * s) * (c 0 * c 1 * c 2) +
          (k - Complex.I * s) * (starRingEnd ℂ) (c 0 * c 1 * c 2)) / (4 * Real.pi)) :=
  ⟨fun a => torusCoordForm (c a) a, fun a q v => torusCoordForm_apply (c a) a q v,
    complexChernSimonsAction_flatTorus_su2 k s c _ fun a q v => torusCoordForm_apply (c a) a q v⟩

/-- **Real components.**  For the `SU(2)` connection `T₀ dx₀ + T₁ dx₁ + T₂ dx₂` on the flat
torus the action is `-√2 k / (2 π)`: it does not depend on `s`. -/
theorem complexChernSimonsAction_flatTorus_su2_one (k s : ℂ)
    (A : Fin 3 → (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 1]→L[ℝ] ℂ)
    (hA : ∀ (a : Fin 3) (q : FlatTorus 3) (v : EuclideanSpace ℝ (Fin 3)),
      A a q ![v] = (v a : ℂ)) :
    complexChernSimonsAction.ofFamily (FlatTorus.orientation 3) su2Generator k s A =
      -(Real.sqrt 2 * k / (2 * Real.pi)) := by
  rw [complexChernSimonsAction_flatTorus_su2 k s (fun _ => 1) A
    (fun a q v => (hA a q v).trans (one_mul _).symm)]
  simp only [mul_one, map_one]
  ring

/-- **Imaginary components.**  For the `SL(2, ℂ)` connection `i T₀ dx₀ + T₁ dx₁ + T₂ dx₂` on the
flat torus the action is `√2 s / (2 π)`: it does not depend on `k`, and the conjugate
connection enters with the coupling `t̄ = k - i s`. -/
theorem complexChernSimonsAction_flatTorus_su2_I (k s : ℂ)
    (A : Fin 3 → (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 1]→L[ℝ] ℂ)
    (hA : ∀ (a : Fin 3) (q : FlatTorus 3) (v : EuclideanSpace ℝ (Fin 3)),
      A a q ![v] = (![Complex.I, 1, 1] : Fin 3 → ℂ) a * (v a : ℂ)) :
    complexChernSimonsAction.ofFamily (FlatTorus.orientation 3) su2Generator k s A =
      Real.sqrt 2 * s / (2 * Real.pi) := by
  rw [complexChernSimonsAction_flatTorus_su2 k s ![Complex.I, 1, 1] A hA]
  have h : (![Complex.I, 1, 1] : Fin 3 → ℂ) 0 * (![Complex.I, 1, 1] : Fin 3 → ℂ) 1 *
      (![Complex.I, 1, 1] : Fin 3 → ℂ) 2 = Complex.I := by
    simp
  rw [h, Complex.conj_I]
  linear_combination (-(Real.sqrt 2 * s / (2 * Real.pi))) * Complex.I_mul_I

/-- **The constant `t̄` is not the conjugate of `t`.**  For `k = 0` and `s = -i` the coupling
constants are `t = 1` and `t̄ = -1`, and the action of `i T₀ dx₀ + T₁ dx₁ + T₂ dx₂` on the flat
torus is `-√2 i / (2 π)`; with `t̄` the complex conjugate of `t` it would be zero. -/
theorem complexChernSimonsAction_flatTorus_su2_zero_neg_I
    (A : Fin 3 → (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 1]→L[ℝ] ℂ)
    (hA : ∀ (a : Fin 3) (q : FlatTorus 3) (v : EuclideanSpace ℝ (Fin 3)),
      A a q ![v] = (![Complex.I, 1, 1] : Fin 3 → ℂ) a * (v a : ℂ)) :
    complexChernSimonsAction.ofFamily (FlatTorus.orientation 3) su2Generator 0 (-Complex.I) A =
      -(Real.sqrt 2 * Complex.I / (2 * Real.pi)) := by
  rw [complexChernSimonsAction_flatTorus_su2_I 0 (-Complex.I) A hA]
  ring

/-- **Real coupling constants.**  For real `k` and `s` the constant `t̄` is the complex
conjugate of `t`, and the action of the connection `∑ c_a T_a dx_a` on the flat torus, for the
generators of the Lie algebra of `SU(2)`, is the real number `-√2 Re (t c) / (2 π)`. -/
theorem complexChernSimonsAction_flatTorus_su2_ofReal (k s : ℝ) (c : Fin 3 → ℂ)
    (A : Fin 3 → (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 1]→L[ℝ] ℂ)
    (hA : ∀ (a : Fin 3) (q : FlatTorus 3) (v : EuclideanSpace ℝ (Fin 3)),
      A a q ![v] = c a * (v a : ℂ)) :
    complexChernSimonsAction.ofFamily (FlatTorus.orientation 3) su2Generator k s A =
      ((-(Real.sqrt 2 * (((k : ℂ) + Complex.I * s) * (c 0 * c 1 * c 2)).re /
        (2 * Real.pi)) : ℝ) : ℂ) := by
  rw [complexChernSimonsAction_flatTorus_su2 k s c A hA]
  have h1 : ((k : ℂ) - Complex.I * s) * (starRingEnd ℂ) (c 0 * c 1 * c 2) =
      (starRingEnd ℂ) (((k : ℂ) + Complex.I * s) * (c 0 * c 1 * c 2)) := by
    simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [h1, Complex.add_conj]
  push_cast
  ring

end Torus

section Euclidean

/-- **The integral over `ℝᵐ`.**  For a form of degree `m` on `ℝᵐ` whose coefficient on the standard
basis is integrable, the integral is the Lebesgue integral of this coefficient. -/
theorem integral_euclidean_of_integrable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m : ℕ) (α : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) [⋀^Fin m]→L[ℝ] F)
    (hint : Integrable fun x => α x (fun i => EuclideanSpace.single i (1 : ℝ))) :
    complexChernSimonsAction.integral (Manifold.Orientation.euclidean m) α =
      ∫ x, α x (fun i => EuclideanSpace.single i (1 : ℝ)) := by
  have hm : m = Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := finrank_euclideanSpace_fin.symm
  set b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))) ℝ
      (EuclideanSpace ℝ (Fin m)) :=
    (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.reindex (finCongr hm) with hb
  have hvol : b.addHaar = volume := by
    rw [hb, Module.Basis.addHaar_reindex]
    exact (EuclideanSpace.basisFun (Fin m) ℝ).addHaar_eq_volume
  have hpt : ∀ z, frameSign ((Manifold.Orientation.euclidean m).toFun z) ⇑b •
      α z (fun i => b (Fin.cast hm i)) = α z (fun i => EuclideanSpace.single i (1 : ℝ)) := by
    intro z
    have hor : (Manifold.Orientation.euclidean m).toFun z = b.orientation := by
      rw [hb, Module.Basis.orientation_reindex]
      rfl
    have hv : (fun i => b (Fin.cast hm i)) = fun i : Fin m => EuclideanSpace.single i (1 : ℝ) := by
      funext i
      rw [hb, Module.Basis.reindex_apply, OrthonormalBasis.coe_toBasis,
        EuclideanSpace.basisFun_apply]
      rfl
    have hs : frameSign ((Manifold.Orientation.euclidean m).toFun z) ⇑b = 1 :=
      frameSign_basis_of_eq hor.symm
    exact ((congrArg (fun t : ℝ => t • α z (fun i => b (Fin.cast hm i))) hs).trans
      (one_smul ℝ _)).trans (congrArg (α z) hv)
  refine (dif_pos hm).trans ((tsum_chart_modelSpace (Manifold.Orientation.euclidean m) hm b ?_).trans
    ?_)
  · rw [hvol]
    exact hint.congr (Filter.Eventually.of_forall fun z => (hpt z).symm)
  · rw [hvol]
    exact integral_congr_ae (Filter.Eventually.of_forall hpt)

/-- For the connection `A = χ (dx₀ + x₂ dx₁) I` over `ℝ³` the coefficient of
`trace (A ∧ dA + (2 / 3) A ∧ A ∧ A)` on the standard basis is `2 χ²`. -/
theorem chernSimons_form_abelianSL2_apply (χ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (x : EuclideanSpace ℝ (Fin 3)) :
    chernSimons.form (Connection.abelianSL2 χ hχ) x
      (fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)) = ((2 * χ x ^ 2 : ℝ) : ℂ) := by
  let X : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]
  have hG : ∀ y v, abelianCoeff X y v ∈ lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ) := by
    intro y v
    rw [abelianCoeff_apply]
    exact smul_mem_lieAlgebra diagonal_I_mem_lieAlgebra_specialUnitaryGroup _
  let B := Connection.smulOfContDiff (abelianCoeff X) (contDiff_abelianCoeff X) hG χ hχ
  let f : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
    ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1]
  have hq : (Connection.ofContDiff (abelianCoeff X) (contDiff_abelianCoeff X) hG).quadForm x f =
      -reTrace 2 (X * X) := by
    refine (Connection.quadForm_ofContDiff_apply _ _ _ x _ _ _).trans ?_
    simp [abelianCoeff_apply, fderiv_abelianCoeff_apply]
  have hcub : (Connection.ofContDiff (abelianCoeff X) (contDiff_abelianCoeff X) hG).cubicForm x f =
      0 := by
    refine (Connection.cubicForm_ofContDiff_apply _ _ _ x _ _ _).trans ?_
    simp [abelianCoeff_apply]
  have htr : reTrace 2 (X * X) = -2 := by
    rw [reTrace_apply]
    simp [X, Matrix.trace_fin_two]
    norm_num
  rw [single_eq_vecCons]
  refine (congrArg (fun ζ : EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] ℂ => ζ f)
    (B.csFormOf_traceCLM_of_le_unitaryGroup Matrix.specialUnitaryGroup_le_unitaryGroup (2 / 3)
      x)).trans ?_
  show ((B.csForm (2 / 3) x f : ℝ) : ℂ) = _
  congr 1
  refine (congrArg (fun ζ : EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] ℝ => ζ f)
    (Connection.csForm_smulOfContDiff _ (contDiff_abelianCoeff X) hG χ hχ (2 / 3) x)).trans ?_
  show χ x ^ 2 * (Connection.ofContDiff (abelianCoeff X) (contDiff_abelianCoeff X) hG).quadForm x f +
    (2 / 3 * χ x ^ 3) * (Connection.ofContDiff (abelianCoeff X) (contDiff_abelianCoeff X) hG).cubicForm
      x f = _
  rw [hq, hcub, htr]
  ring

/-- **The quadratic term.**  Over `ℝ³`, for the single generator `I` with rows `(i, 0)`,
`(0, -i)` and the real component `χ (dx₀ + x₂ dx₁)`, with `χ` smooth and `χ²` integrable, of
compact support or not, the action is `k / (2 π) ∫ χ²`.  The values of the connection commute, so that the term
`A ∧ A ∧ A` does not contribute. -/
theorem complexChernSimonsAction_abelian (k s : ℂ) (χ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hint : Integrable fun x => χ x ^ 2)
    (A : Fin 1 → (x : EuclideanSpace ℝ (Fin 3)) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℂ)
    (hA : ∀ x v : EuclideanSpace ℝ (Fin 3),
      A 0 x ![v] = ((χ x * (v 0 + x 2 * v 1) : ℝ) : ℂ)) :
    complexChernSimonsAction.ofFamily (Manifold.Orientation.euclidean 3)
        (fun _ : Fin 1 => (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)) k s A =
      k / (2 * Real.pi) * ((∫ x, χ x ^ 2 : ℝ) : ℂ) := by
  have hB : ∀ (x : EuclideanSpace ℝ (Fin 3))
      (v : Fin 1 → TangentSpace (𝓡 3) x),
      Connection.abelianSL2 χ hχ x v = ∑ a : Fin 1, A a x v •
        (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro x v
    have hv : v = ![v 0] := by
      funext i
      fin_cases i
      rfl
    rw [hv, Fin.sum_univ_one]
    refine (Connection.abelianSL2_apply χ hχ x (v 0)).trans ?_
    rw [hA x (v 0), smul_smul, Complex.coe_smul]
  have hreal : ∀ (a : Fin 1) (x : EuclideanSpace ℝ (Fin 3))
      (v : Fin 1 → TangentSpace (𝓡 3) x), (starRingEnd ℂ) (A a x v) = A a x v := by
    intro a x v
    have hv : v = ![v 0] := by
      funext i
      fin_cases i
      rfl
    have ha : a = 0 := Subsingleton.elim _ _
    rw [hv, ha, hA x (v 0), Complex.conj_ofReal]
  rw [complexChernSimonsAction_of_real _ _ k s hreal, complexChernSimonsAction_form_eq _ _ hB]
  have hval : ∀ x : EuclideanSpace ℝ (Fin 3), chernSimons.form (Connection.abelianSL2 χ hχ) x
      (fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)) = ((2 * χ x ^ 2 : ℝ) : ℂ) :=
    chernSimons_form_abelianSL2_apply χ hχ
  rw [integral_euclidean_of_integrable 3 _ ((hint.const_mul 2).ofReal.congr
    (Filter.Eventually.of_forall fun x => (hval x).symm))]
  refine (congrArg (fun z => k / (4 * (Real.pi : ℂ)) * z)
    ((integral_congr_ae (Filter.Eventually.of_forall hval)).trans integral_ofReal)).trans ?_
  have h2 : (∫ x : EuclideanSpace ℝ (Fin 3), 2 * χ x ^ 2) = 2 * ∫ x, χ x ^ 2 :=
    integral_const_mul 2 _
  refine (congrArg (fun r : ℝ => k / (4 * (Real.pi : ℂ)) * (r : ℂ)) h2).trans ?_
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp
  ring

/-- **The example exists.**  There are a smooth function `χ` of compact support with
`∫ χ² = 1` and a component `χ (dx₀ + x₂ dx₁)` over `ℝ³`; for the generator `I` its action is
`k / (2 π)`, which comes from the term `A ∧ dA` alone. -/
theorem exists_complexChernSimonsAction_abelian (k s : ℂ) :
    ∃ (χ : EuclideanSpace ℝ (Fin 3) → ℝ)
      (A : Fin 1 → (x : EuclideanSpace ℝ (Fin 3)) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℂ),
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ x v : EuclideanSpace ℝ (Fin 3),
        A 0 x ![v] = ((χ x * (v 0 + x 2 * v 1) : ℝ) : ℂ)) ∧
      complexChernSimonsAction.ofFamily (Manifold.Orientation.euclidean 3)
          (fun _ : Fin 1 => (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)) k s A =
        k / (2 * Real.pi) := by
  obtain ⟨χ, hχ, hc, hint⟩ := exists_contDiff_integral_sq_eq (c := 1) zero_le_one
  refine ⟨χ, fun _ => abelianComponent χ, hχ, hc, abelianComponent_apply χ, ?_⟩
  rw [complexChernSimonsAction_abelian k s χ hχ
    ((hχ.continuous.pow 2).integrable_of_hasCompactSupport
      (hc.mono fun x hx h0 => hx (by simp [h0]))) _ (abelianComponent_apply χ), hint,
    Complex.ofReal_one, mul_one]

/-- **A noncompact support.**  For `χ = exp (-‖x‖²)`, which vanishes nowhere, the component
`χ (dx₀ + x₂ dx₁)` over `ℝ³` has the action `k / (2 π) (π / 2) ^ (3 / 2)`: forms with integrable
coefficients are integrated, whether their support is compact or not. -/
theorem complexChernSimonsAction_gaussian (k s : ℂ) :
    complexChernSimonsAction.ofFamily (Manifold.Orientation.euclidean 3)
        (fun _ : Fin 1 => (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)) k s
        (fun _ => abelianComponent fun x => Real.exp (-‖x‖ ^ 2)) =
      k / (2 * Real.pi) * (((Real.pi / 2) ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
  have hsq : (fun x : EuclideanSpace ℝ (Fin 3) => Real.exp (-‖x‖ ^ 2) ^ 2) =
      fun x => Real.exp (-2 * ‖x‖ ^ 2) := by
    funext x
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hval : ∫ x : EuclideanSpace ℝ (Fin 3), Real.exp (-‖x‖ ^ 2) ^ 2 =
      (Real.pi / 2) ^ (3 / 2 : ℝ) := by
    rw [hsq, GaussianFourier.integral_rexp_neg_mul_sq_norm two_pos, finrank_euclideanSpace_fin]
    norm_num
  have hint : Integrable fun x : EuclideanSpace ℝ (Fin 3) => Real.exp (-‖x‖ ^ 2) ^ 2 :=
    Integrable.of_integral_ne_zero (by rw [hval]; positivity)
  rw [complexChernSimonsAction_abelian k s _ (contDiff_norm_sq ℝ).neg.exp hint _
    (abelianComponent_apply _), hval]

end Euclidean

section ThreeSphere

open Metric
open scoped Quaternion

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one

/-- **A closed three-manifold with both terms of the integrand.**  On the three-sphere of unit
quaternions with the standard orientation (`Gauge.IsStandardSphereOrientation`), let `B` be the
`SU(2)` connection `x⁻¹ dx`, a quaternion `q` being read as the matrix with rows
`(q₀ + q₁ i, q₂ + q₃ i)`, `(-q₂ + q₃ i, q₀ - q₁ i)`, and let `A^a` be its components with respect
to the generators of the Lie algebra of `SU(2)`.  Then the action is `2 π k`, whatever `s` is. -/
theorem complexChernSimonsAction_sphere (o : Manifold.Orientation (𝓡 3) (sphere (0 : ℍ[ℝ]) 1))
    (ho : IsStandardSphereOrientation o) (k s : ℂ)
    (B : Connection (𝓡 3) (sphere (0 : ℍ[ℝ]) 1) (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (hB : ∀ (x : sphere (0 : ℍ[ℝ]) 1) (v : TangentSpace (𝓡 3) x),
      B x ![v] = (fun q : ℍ[ℝ] =>
          !![(q.re : ℂ) + q.imI * Complex.I, (q.imJ : ℂ) + q.imK * Complex.I;
            -(q.imJ : ℂ) + q.imK * Complex.I, (q.re : ℂ) - q.imI * Complex.I])
        (star (x : ℍ[ℝ]) * mvfderiv (𝓡 3) (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) x v))
    (A : Fin 3 → (x : sphere (0 : ℍ[ℝ]) 1) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℂ)
    (hA : ∀ (x : sphere (0 : ℍ[ℝ]) 1) (v : Fin 1 → TangentSpace (𝓡 3) x),
      B x v = ∑ a, A a x v • su2Generator a) :
    complexChernSimonsAction.ofFamily o su2Generator k s A = 2 * Real.pi * k := by
  rw [complexChernSimonsAction_of_le_unitaryGroup Matrix.specialUnitaryGroup_le_unitaryGroup
    conjTranspose_su2Generator o k s B hA, chernSimons_sphere_eq_one o ho B hB, mul_one]

/-- **The example exists.**  The three-sphere of unit quaternions has the standard orientation,
the `SU(2)` connection `x⁻¹ dx`, and components of this connection with respect to the
generators of the Lie algebra of `SU(2)`; their action is `2 π k` for all `k` and `s`. -/
theorem exists_complexChernSimonsAction_sphere (k s : ℂ) :
    ∃ (o : Manifold.Orientation (𝓡 3) (sphere (0 : ℍ[ℝ]) 1))
      (B : Connection (𝓡 3) (sphere (0 : ℍ[ℝ]) 1) (Matrix.specialUnitaryGroup (Fin 2) ℂ))
      (A : Fin 3 → (x : sphere (0 : ℍ[ℝ]) 1) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℂ),
      IsStandardSphereOrientation o ∧
      (∀ (x : sphere (0 : ℍ[ℝ]) 1) (v : TangentSpace (𝓡 3) x),
        B x ![v] = (fun q : ℍ[ℝ] =>
          !![(q.re : ℂ) + q.imI * Complex.I, (q.imJ : ℂ) + q.imK * Complex.I;
            -(q.imJ : ℂ) + q.imK * Complex.I, (q.re : ℂ) - q.imI * Complex.I])
          (star (x : ℍ[ℝ]) * mvfderiv (𝓡 3) (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) x v)) ∧
      (∀ (x : sphere (0 : ℍ[ℝ]) 1) (v : Fin 1 → TangentSpace (𝓡 3) x),
        B x v = ∑ a, A a x v • su2Generator a) ∧
      complexChernSimonsAction.ofFamily o su2Generator k s A = 2 * Real.pi * k := by
  obtain ⟨A, -, -, hA, -⟩ := exists_componentForm_su2Generator_eq MaurerCartan.form
    (fun x v => ((mem_lieAlgebra_specialUnitaryGroup_iff _).1
      (MaurerCartan.form.mem_lieAlgebra' x v)).2)
  have hA' : ∀ (x : sphere (0 : ℍ[ℝ]) 1) (v : Fin 1 → TangentSpace (𝓡 3) x),
      MaurerCartan.form x v = ∑ a, A a x v • su2Generator a := fun x v =>
    (congrArg (fun f => f v) (congrFun hA x)).symm.trans (componentForm_apply su2Generator A x v)
  exact ⟨Quaternion.sphereOrientation, MaurerCartan.form, A,
    MaurerCartan.det_pos_of_orientation_eq, MaurerCartan.form_apply, hA',
    complexChernSimonsAction_sphere _ MaurerCartan.det_pos_of_orientation_eq k s
      MaurerCartan.form MaurerCartan.form_apply A hA'⟩

end ThreeSphere

section RealForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {n : ℕ} {ι : Type*} [Fintype ι] {G_C G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}

/-- The generators `T₀ = I / √2`, `T₁ = J / √2`, `T₂ = K / √2` of the Lie algebra of `SU(2)`
(`Gauge.su2Generator`) as generators for the complex group `SL(2, ℂ)`, the matrices of
determinant one, with the real form `SU(2)`. -/
noncomputable def su2Generators : complexChernSimonsAction.Generators
    (MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) ℂ →* ℂ))
    (Matrix.specialUnitaryGroup (Fin 2) ℂ) (Fin 3) :=
  ⟨su2Generator, specialUnitaryGroup_le_mker_det,
    ⟨linearIndependent_real_su2Generator, span_real_su2Generator⟩,
    ⟨linearIndependent_su2Generator, span_complex_su2Generator⟩,
    fun a => Or.inr (by rw [trace_su2Generator_mul, if_pos rfl]),
    fun a b hab => by rw [trace_su2Generator_mul, if_neg hab]⟩

/-- **The complex group `SL(2, ℂ)` with the real form `SU(2)` has generators.**  There is a
family of three generators for the group `SL(2, ℂ)` of the complex `2 × 2` matrices of
determinant one with the real form `SU(2)`: a real basis of the Lie algebra of `SU(2)` that is a
complex basis of the Lie algebra of `SL(2, ℂ)` and is orthonormal up to sign for the trace. -/
theorem nonempty_generators_su2 :
    Nonempty (complexChernSimonsAction.Generators
      (MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) ℂ →* ℂ))
      (Matrix.specialUnitaryGroup (Fin 2) ℂ) (Fin 3)) :=
  ⟨su2Generators⟩

/-- **The action and the formula.**  The action of the gauge connection with the components
`A^a` with respect to generators `T` is the value of the formula at the matrices `T_a`. -/
theorem complexChernSimonsAction_eq_ofFamily (o : Manifold.Orientation I M)
    (T : complexChernSimonsAction.Generators G_C G ι) (k s : ℂ)
    (A : ι → (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℂ) :
    complexChernSimonsAction o T k s A = complexChernSimonsAction.ofFamily o T.val k s A :=
  rfl

/-- **The real form.**  For generators `T` of the Lie algebra `𝔤` of a real form `G` of `G_ℂ`,
the Lie algebra of `G_ℂ` is `𝔤 + i 𝔤`: it contains `𝔤`, and each of its elements is `X + i Y`
with `X` and `Y` in `𝔤`. -/
theorem exists_add_I_smul_of_generators (T : complexChernSimonsAction.Generators G_C G ι) :
    lieAlgebra G ⊆ lieAlgebra G_C ∧
      ∀ Z ∈ lieAlgebra G_C, ∃ X ∈ lieAlgebra G, ∃ Y ∈ lieAlgebra G, Z = X + Complex.I • Y := by
  obtain ⟨T, -, ⟨-, hR⟩, ⟨-, hC⟩, -, -⟩ := T
  refine ⟨fun X hX => ?_, fun Z hZ => ?_⟩
  · rw [← hR] at hX
    rw [← hC]
    exact Submodule.span_le_restrictScalars ℝ ℂ _ hX
  · rw [← hC, SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun] at hZ
    obtain ⟨c, rfl⟩ := hZ
    refine ⟨∑ a, ((c a).re : ℝ) • T a, ?_, ∑ a, ((c a).im : ℝ) • T a, ?_, ?_⟩
    · rw [← hR]
      exact Submodule.sum_mem _ fun a _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self a))
    · rw [← hR]
      exact Submodule.sum_mem _ fun a _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self a))
    · rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, mul_comm,
        Complex.re_add_im]

omit [Fintype ι] in
/-- **A compact real form.**  For generators of the Lie algebra of `SU(2)`, the real form of
`SL(2, ℂ)`, every sign is `-1`: `trace (T_a T_a) = -1`. -/
theorem trace_mul_self_of_generators_su2
    (T : complexChernSimonsAction.Generators
      (MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) ℂ →* ℂ))
      (Matrix.specialUnitaryGroup (Fin 2) ℂ) ι) (a : ι) :
    (T.val a * T.val a).trace = -1 := by
  obtain ⟨T, -, ⟨-, hR⟩, -, hsign, -⟩ := T
  have hmem : T a ∈ lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ) := by
    rw [← hR]
    exact Submodule.subset_span (Set.mem_range_self a)
  obtain ⟨r, hr, hrT⟩ := trace_mul_self_of_mem_lieAlgebra_specialUnitaryGroup_two hmem
  rcases hsign a with h | h
  · exfalso
    rw [hrT] at h
    have h1 : r = 1 := by exact_mod_cast h
    linarith
  · exact h

/-- **Not a real form.**  A group of matrices is not a real form of itself: no family of
matrices is both a real basis and a complex basis of one Lie algebra, unless it is empty. -/
theorem isEmpty_generators_self [Nonempty ι] (G : Submonoid (Matrix (Fin n) (Fin n) ℂ)) :
    IsEmpty (complexChernSimonsAction.Generators G G ι) := by
  refine ⟨fun T => ?_⟩
  obtain ⟨T, -, ⟨-, hR⟩, ⟨hli, hC⟩, -, -⟩ := T
  obtain ⟨a⟩ := (inferInstance : Nonempty ι)
  have h1 : Complex.I • T a ∈
      (Submodule.span ℝ (Set.range T) : Set (Matrix (Fin n) (Fin n) ℂ)) := by
    rw [hR, ← hC]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self a))
  rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun] at h1
  obtain ⟨c, hc⟩ := h1
  classical
  have h2 : ∑ b, (((c b : ℝ) : ℂ) - if b = a then Complex.I else 0) • T b = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Complex.coe_smul]
    rw [hc, sub_self]
  have h3 := Fintype.linearIndependent_iff.mp hli _ h2 a
  rw [if_pos rfl, sub_eq_zero] at h3
  have h4 := congrArg Complex.im h3
  simp at h4

/-- **The complex group `SL(2, ℂ)` with the real form `SU(2)` on the flat torus.**  For the
generators `T₀`, `T₁`, `T₂` of the Lie algebra of `SU(2)` and the components `A^a = c_a dx_a`
on the flat torus, with complex constants `c_a`, the action is `-√2 (t c + t̄ c̄) / (4 π)`, where
`c = c₀ c₁ c₂`; for `c = 1` it is `-√2 k / (2 π)`, and for `c₀ = i`, `c₁ = c₂ = 1` it is
`√2 s / (2 π)`. -/
theorem complexChernSimonsAction_su2Generators_flatTorus (k s : ℂ) :
    (∀ (c : Fin 3 → ℂ)
      (A : Fin 3 → (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 1]→L[ℝ] ℂ),
      (∀ (a : Fin 3) (q : FlatTorus 3) (v : EuclideanSpace ℝ (Fin 3)),
        A a q ![v] = c a * (v a : ℂ)) →
      complexChernSimonsAction (FlatTorus.orientation 3) su2Generators k s A =
        -(Real.sqrt 2 * ((k + Complex.I * s) * (c 0 * c 1 * c 2) +
          (k - Complex.I * s) * (starRingEnd ℂ) (c 0 * c 1 * c 2)) / (4 * Real.pi))) ∧
      complexChernSimonsAction (FlatTorus.orientation 3) su2Generators k s
          (fun a => torusCoordForm 1 a) = -(Real.sqrt 2 * k / (2 * Real.pi)) ∧
      complexChernSimonsAction (FlatTorus.orientation 3) su2Generators k s
          (fun a => torusCoordForm ((![Complex.I, 1, 1] : Fin 3 → ℂ) a) a) =
        Real.sqrt 2 * s / (2 * Real.pi) :=
  ⟨fun c A hA => complexChernSimonsAction_flatTorus_su2 k s c A hA,
    complexChernSimonsAction_flatTorus_su2_one k s _
      fun a q v => (torusCoordForm_apply 1 a q v).trans (one_mul _),
    complexChernSimonsAction_flatTorus_su2_I k s _ fun a q v => torusCoordForm_apply _ a q v⟩

open Metric
open scoped Quaternion

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one

/-- **The complex group `SL(2, ℂ)` with the real form `SU(2)` on the three-sphere.**  The
three-sphere of unit quaternions has the standard orientation and components `A^a`, with
respect to the generators of the Lie algebra of `SU(2)`, of the `SU(2)` connection `x⁻¹ dx`
(`MaurerCartan.form`); the action of this gauge connection is `2 π k` for all `k` and `s`. -/
theorem exists_complexChernSimonsAction_su2Generators_sphere (k s : ℂ) :
    ∃ (o : Manifold.Orientation (𝓡 3) (sphere (0 : ℍ[ℝ]) 1))
      (A : Fin 3 → (x : sphere (0 : ℍ[ℝ]) 1) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℂ),
      IsStandardSphereOrientation o ∧
      componentForm su2Generators.val A = MaurerCartan.form.toFun ∧
      complexChernSimonsAction o su2Generators k s A = 2 * Real.pi * k := by
  obtain ⟨A, -, -, hA, -⟩ := exists_componentForm_su2Generator_eq MaurerCartan.form
    (fun x v => ((mem_lieAlgebra_specialUnitaryGroup_iff _).1
      (MaurerCartan.form.mem_lieAlgebra' x v)).2)
  have hA' : ∀ (x : sphere (0 : ℍ[ℝ]) 1) (v : Fin 1 → TangentSpace (𝓡 3) x),
      MaurerCartan.form x v = ∑ a, A a x v • su2Generator a := fun x v =>
    (congrArg (fun f => f v) (congrFun hA x)).symm.trans (componentForm_apply su2Generator A x v)
  exact ⟨Quaternion.sphereOrientation, A, MaurerCartan.det_pos_of_orientation_eq, hA,
    complexChernSimonsAction_sphere _ MaurerCartan.det_pos_of_orientation_eq k s
      MaurerCartan.form MaurerCartan.form_apply A hA'⟩

end RealForm

end Gauge.ComplexChernSimonsActionSanity
