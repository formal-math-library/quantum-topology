import Canon.Analysis.Complex.TopologicalRecursion.BergmanKernel
import Canon.Lemmas.ComplementaryLemmas.BranchedCover.PeriodMatrix
import Canon.Lemmas.FurtherTheory.LogCurve.GenusTwo
import Canon.Lemmas.FurtherTheory.LogCurve.Marking
import Canon.Lemmas.StatementNotions.EynardOrantin.Chart
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.NumberTheory.MahlerMeasure

open Complex Filter Set Topology Manifold MeasureTheory
open scoped ContDiff Real

noncomputable section

namespace TopologicalRecursion.BergmanKernelSanity

/-- On `ℂ` the identity chart is used. -/
theorem extChart_eq (p : ℂ) : extChartAt 𝓘(ℂ) p = PartialEquiv.refl ℂ :=
  extChartAt_model_space_eq_id (𝕜 := ℂ) (E := ℂ) p

/-- On `ℂ`, reading `f` in the chart at `p` gives `f`. -/
theorem comp_extChart_symm (f : ℂ → ℂ) (p : ℂ) : f ∘ (extChartAt 𝓘(ℂ) p).symm = f := by
  rw [extChart_eq, PartialEquiv.refl_symm, PartialEquiv.refl_coe, Function.comp_id]

/-- On `ℂ` the chart at `p` is the identity. -/
theorem extChart_apply (p z : ℂ) : extChartAt 𝓘(ℂ) p z = z := by
  rw [extChart_eq, PartialEquiv.refl_coe, id_eq]

/-- On `ℂ` the chart coefficient of `η` is `η`. -/
theorem chartCoeff_eq (η : ℂ → ℂ) (p : ℂ) : chartCoeff η p = η := by
  funext z
  simp only [chartCoeff, extChart_eq, PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq,
    Function.comp_id, deriv_id, mul_one]

/-- The segment `t ↦ t` from `0` to `1`. -/
def seg : ℝ → ℂ := fun t => t

/-- The genus-zero Bergman kernel `dp dq/(p - q)²` of the plane. -/
def planeKernel : ℂ → ℂ → ℂ := fun p q => ((p - q) ^ 2)⁻¹

theorem deriv_seg (t : ℝ) : deriv (extChartAt 𝓘(ℂ) (seg t) ∘ seg) t = 1 := by
  rw [extChart_eq, PartialEquiv.refl_coe, Function.id_comp]
  exact ((hasDerivAt_id t).ofReal_comp).deriv.trans ofReal_one

/-- Along the segment, `∫ η = ∫_0^1 η(t) dt`. -/
theorem integralAlong_seg (η : ℂ → ℂ) : integralAlong η seg = ∫ t in (0 : ℝ)..1, η t := by
  simp only [integralAlong, deriv_seg, mul_one]
  rfl

/-- `∫_0^1 dt/(t - i)² = 1/(i - 1) - 1/i`. -/
theorem integral_inv_sq_sub_I : ∫ t in (0 : ℝ)..1, (((t : ℂ) - I) ^ 2)⁻¹ = (I - 1)⁻¹ - I⁻¹ := by
  have hne : ∀ t : ℝ, (t : ℂ) - I ≠ 0 := fun t h => by
    have := congrArg Complex.im h
    simp at this
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => -((s : ℂ) - I)⁻¹) (((t : ℂ) - I) ^ 2)⁻¹ t := by
    intro t _
    have h1 : HasDerivAt (fun z : ℂ => -(z - I)⁻¹) (((t : ℂ) - I) ^ 2)⁻¹ (t : ℂ) := by
      exact (((hasDerivAt_id' (t : ℂ)).sub_const I).inv (hne t)).neg.congr_deriv
        (by rw [neg_div, neg_neg, one_div])
    exact h1.comp_ofReal
  have hint : IntervalIntegrable (fun t : ℝ => (((t : ℂ) - I) ^ 2)⁻¹) volume 0 1 :=
    (((continuous_ofReal.sub continuous_const).pow 2).inv₀
      fun t => pow_ne_zero 2 (hne t)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [ofReal_one, ofReal_zero, zero_sub, inv_neg]
  rw [show (1 : ℂ) - I = -(I - 1) by ring, inv_neg]
  ring

/-- `0` is a branch point of `x = z² - 1`: `dx = 2z dz` vanishes there (though `x(0) ≠ 0`). -/
theorem isBranchPoint_sq_sub_one : IsBranchPoint (fun z : ℂ => z ^ 2 - 1) 0 := by
  unfold IsBranchPoint
  rw [comp_extChart_symm, extChart_apply]
  exact ⟨by fun_prop, by simp⟩

/-- `1` is not a branch point of `x = z² - 1` (though `x(1) = 0`). -/
theorem not_isBranchPoint_sq_sub_one : ¬ IsBranchPoint (fun z : ℂ => z ^ 2 - 1) 1 := by
  unfold IsBranchPoint
  rw [comp_extChart_symm, extChart_apply]
  rintro ⟨-, h⟩
  simp at h

/-- The pole of `x = 1/z` is not a branch point (Lean's junk `deriv` there is `0`). -/
theorem not_isBranchPoint_inv : ¬ IsBranchPoint ((· - (0 : ℂ)) ^ (-1 : ℤ)) 0 := by
  unfold IsBranchPoint
  rw [comp_extChart_symm, extChart_apply]
  rintro ⟨h, -⟩
  have h0 := h.meromorphicOrderAt_nonneg
  rw [meromorphicOrderAt_zpow_id_sub_const] at h0
  have h1 : ((0 : ℤ) : WithTop ℤ) ≤ ((-1 : ℤ) : WithTop ℤ) := h0
  have := WithTop.coe_le_coe.1 h1
  omega

section SpectralCurve

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]

/-- The empty space carries no spectral curve: a Riemann surface is nonempty (`ConnectedSpace`). -/
theorem isEmpty_classicalSpectralCurve [IsEmpty X] : IsEmpty (ClassicalSpectralCurve X) :=
  ⟨fun _ => IsEmpty.false (Classical.arbitrary X)⟩

/-- The defining polynomial is never `0` (which would impose no equation). -/
theorem classicalSpectralCurve_E_ne_zero (S : ClassicalSpectralCurve X) : S.E ≠ 0 :=
  fun h => not_irreducible_zero (h ▸ S.irreducible_E)

/-- `x` is not constant: a constant `x` has `dx ≡ 0`, so every point is a non-simple branch
point. -/
theorem classicalSpectralCurve_x_ne_const (S : ClassicalSpectralCurve X) (c : ℂ) :
    S.x ≠ fun _ => c := by
  intro h
  obtain ⟨p⟩ := (inferInstance : Nonempty X)
  have hb : IsBranchPoint S.x p := by
    unfold IsBranchPoint
    rw [h]
    exact ⟨analyticAt_const, by simp [Function.comp_def]⟩
  have := S.simple_branchPoint p hb
  rw [h] at this
  simp [Function.comp_def] at this

/-- `y` is not constant once `x` has a branch point: there `y` behaves like `√(x - x(a))`, so
`dy(a) ≠ 0`. (With no branch point, as for `x` of degree one, constant `y` is allowed.) -/
theorem classicalSpectralCurve_y_ne_const (S : ClassicalSpectralCurve X) {a : X}
    (ha : IsBranchPoint S.x a) (c : ℂ) : S.y ≠ fun _ => c := by
  intro h
  have := S.deriv_y_ne_zero_of_isBranchPoint a ha
  rw [h] at this
  simp [Function.comp_def] at this

/-- Birationality: if `y` is constant, then `x` alone is injective off a finite set (degree one),
so a curve covering `E = 0` several times over is excluded. -/
theorem classicalSpectralCurve_injOn_x_of_y_const (S : ClassicalSpectralCurve X) (c : ℂ)
    (h : S.y = fun _ => c) : ∃ s : Set X, s.Finite ∧ Set.InjOn S.x sᶜ := by
  obtain ⟨s, hs, hinj⟩ := S.exists_finite_injOn
  refine ⟨s, hs, fun p hp q hq hpq => hinj hp hq ?_⟩
  simp only [h, hpq]

end SpectralCurve

/-- A sheet labelling has as many sheets as the generic fibre has points. -/
theorem natCard_xFibre {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {f : X → ℂ} {n : ℕ}
    (L : SheetLabelling f n) {x₀ : ℂ} (hx : x₀ ∈ L.domain) : Nat.card (xFibre f x₀) = n := by
  have hmem : ∀ i, L.sheet i x₀ ∈ xFibre f x₀ := fun i => (L.mem_xFibre_iff x₀ hx _).2 ⟨i, rfl⟩
  have hbij : Function.Bijective fun i : Fin n => (⟨L.sheet i x₀, hmem i⟩ : xFibre f x₀) := by
    refine ⟨fun i j hij => L.injective_sheet x₀ hx (congrArg Subtype.val hij), ?_⟩
    rintro ⟨p, hp⟩
    obtain ⟨i, hi⟩ := (L.mem_xFibre_iff x₀ hx p).1 hp
    exact ⟨i, Subtype.ext hi⟩
  calc Nat.card (xFibre f x₀) = Nat.card (Fin n) := (Nat.card_eq_of_bijective _ hbij).symm
    _ = n := by simp

/-- The pole of `x = 1/z` lies in no finite fibre (Lean's junk value there is `0`). -/
theorem zero_not_mem_xFibre_inv : (0 : ℂ) ∉ xFibre ((· - (0 : ℂ)) ^ (-1 : ℤ)) 0 := by
  rintro ⟨h, -⟩
  rw [comp_extChart_symm, extChart_apply] at h
  have h0 := h.meromorphicOrderAt_nonneg
  rw [meromorphicOrderAt_zpow_id_sub_const] at h0
  have h1 : ((0 : ℤ) : WithTop ℤ) ≤ ((-1 : ℤ) : WithTop ℤ) := h0
  have := WithTop.coe_le_coe.1 h1
  omega

/-- `x = z²` on `ℂ` has no one-sheeted structure: its generic fibre `{±√x₀}` has two points. -/
theorem sheetLabelling_sq_one_false (L : SheetLabelling (fun z : ℂ => z ^ 2) 1) : False := by
  obtain ⟨x₀, hx0, hx⟩ := L.dense_domain.inter_open_nonempty {0}ᶜ isOpen_compl_singleton
    ⟨1, one_ne_zero⟩
  have hx0' : x₀ ≠ 0 := hx0
  have hs : (x₀ ^ (((2 : ℕ) : ℂ)⁻¹)) ^ 2 = x₀ := cpow_nat_inv_pow x₀ two_ne_zero
  set s := x₀ ^ (((2 : ℕ) : ℂ)⁻¹)
  have hmem : ∀ w : ℂ, w ^ 2 = x₀ → w ∈ xFibre (fun z : ℂ => z ^ 2) x₀ := fun w hw =>
    ⟨by rw [comp_extChart_symm]; fun_prop, hw⟩
  obtain ⟨i, hi⟩ := (L.mem_xFibre_iff x₀ hx s).1 (hmem s hs)
  obtain ⟨j, hj⟩ := (L.mem_xFibre_iff x₀ hx (-s)).1 (hmem (-s) (by rw [neg_sq, hs]))
  rw [Subsingleton.elim i j, hj] at hi
  have hs0 : s = 0 := by linear_combination (-1 / 2 : ℂ) * hi
  apply hx0'
  rw [← hs, hs0]
  ring

/-- In genus zero `B(p, q) = dp dq/(p - q)²`. -/
theorem isBergmanKernel_plane : IsBergmanKernel (Fin.elim0 : Fin 0 → ℝ → ℂ) planeKernel := by
  intro q
  refine ⟨fun p hp => ?_, ⟨fun _ => 0, analyticAt_const, Eventually.of_forall fun z => ?_⟩,
    fun i => i.elim0⟩
  · rw [chartCoeff_eq, extChart_apply]
    show AnalyticAt ℂ (fun z => ((z - q) ^ 2)⁻¹) p
    exact ((analyticAt_id.sub analyticAt_const).pow 2).inv (pow_ne_zero 2 (sub_ne_zero.2 hp))
  · rw [chartCoeff_eq, extChart_apply]
    simp [planeKernel]

/-- A kernel with a residue at the diagonal, `dp dq ((p - q)⁻² + (p - q)⁻¹)`, is not Bergman. -/
theorem not_isBergmanKernel_residue :
    ¬ IsBergmanKernel (Fin.elim0 : Fin 0 → ℝ → ℂ) fun p q => ((p - q) ^ 2)⁻¹ + (p - q)⁻¹ := by
  intro h
  obtain ⟨-, ⟨f, hf, hev⟩, -⟩ := h 0
  rw [chartCoeff_eq, extChart_apply] at hev
  rw [extChart_apply] at hf
  have h1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z * z = 1 := by
    filter_upwards [hev, self_mem_nhdsWithin] with z hz hz0
    have hz0' : z ≠ 0 := hz0
    have hfz : f z = z⁻¹ := by simpa using hz.symm
    rw [hfz, inv_mul_cancel₀ hz0']
  have h2 : Tendsto (fun z => f z * z) (𝓝[≠] (0 : ℂ)) (𝓝 (f 0 * 0)) :=
    (hf.continuousAt.tendsto.mul tendsto_id).mono_left nhdsWithin_le_nhds
  rw [mul_zero] at h2
  have h3 : Tendsto (fun z => f z * z) (𝓝[≠] (0 : ℂ)) (𝓝 1) :=
    tendsto_const_nhds.congr' (h1.mono fun z hz => hz.symm)
  exact one_ne_zero (tendsto_nhds_unique h3 h2)

/-- Relative to the segment `[0, 1]` as `A`-cycle the plane kernel is not normalised: its period
at `q = i` is `1/(i - 1) - 1/i ≠ 0`. -/
theorem not_isBergmanKernel_seg : ¬ IsBergmanKernel (fun _ : Fin 1 => seg) planeKernel := by
  intro h
  have h0 := (h I).2.2 0 (by
    rintro ⟨t, -, ht⟩
    have := congrArg Complex.im ht
    simp [seg] at this)
  rw [integralAlong_seg] at h0
  simp only [planeKernel] at h0
  rw [integral_inv_sq_sub_I, sub_eq_zero, inv_inj] at h0
  have := congrArg Complex.re h0
  simp at this

section Modified

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {g : ℕ}

/-- The integral over a single weighted path. -/
theorem integralAlongChain_single (η : X → ℂ) (γ : ℝ → X) (c : ℂ) :
    integralAlongChain η (Finsupp.single γ c) = c * integralAlong η γ := by
  simp [integralAlongChain]

omit [TopologicalSpace X] [ChartedSpace ℂ X] in
/-- At `κ = 0`, `Ā_i = A_i`. -/
theorem modifiedCycleA_zero (A B : Fin g → ℝ → X) (τ : Matrix (Fin g) (Fin g) ℂ) (i : Fin g) :
    modifiedCycleA A B τ 0 i = Finsupp.single (A i) 1 := by
  simp [modifiedCycleA]

/-- `∮_{Ā_i} du_j = δ_ij` when `∮_{A_i} du_j = δ_ij` and `∮_{B_i} du_j = τ_ij`. -/
theorem integralAlongChain_modifiedCycleA (A B : Fin g → ℝ → X) (τ κ : Matrix (Fin g) (Fin g) ℂ)
    (du : Fin g → X → ℂ) (hA : ∀ i j, integralAlong (du i) (A j) = if i = j then 1 else 0)
    (hB : ∀ i j, integralAlong (du j) (B i) = τ i j) (i j : Fin g) :
    integralAlongChain (du j) (modifiedCycleA A B τ κ i) = if j = i then 1 else 0 := by
  simp [integralAlongChain, modifiedCycleA, hA, hB, mul_ite]

/-- `∮_{B̄_i} du_j = 0` when `∮_{A_i} du_j = δ_ij` and `∮_{B_i} du_j = τ_ij`. -/
theorem integralAlongChain_modifiedCycleB (A B : Fin g → ℝ → X) (τ : Matrix (Fin g) (Fin g) ℂ)
    (du : Fin g → X → ℂ) (hA : ∀ i j, integralAlong (du i) (A j) = if i = j then 1 else 0)
    (hB : ∀ i j, integralAlong (du j) (B i) = τ i j) (i j : Fin g) :
    integralAlongChain (du j) (modifiedCycleB A B τ i) = 0 := by
  simp [integralAlongChain, modifiedCycleB, hA, hB, mul_ite]

omit [TopologicalSpace X] [ChartedSpace ℂ X] in
/-- At `κ = 0`, `B̄ = B`. -/
theorem modifiedBergmanKernel_zero (B : X → X → ℂ) (du : Fin g → X → ℂ) :
    modifiedBergmanKernel B du 0 = B := by
  funext p q
  simp [modifiedBergmanKernel]

/-- The period of `B̄(·, q)` along a path is that of `B(·, q)` plus
`2πi Σ (∮ du_i) κ_ij du_j(q)`. -/
theorem integralAlong_modifiedBergmanKernel (B : X → X → ℂ) (du : Fin g → X → ℂ)
    (κ : Matrix (Fin g) (Fin g) ℂ) (q : X) (γ : ℝ → X)
    (hB : IntervalIntegrable (fun t => B (γ t) q * deriv (extChartAt 𝓘(ℂ) (γ t) ∘ γ) t) volume 0 1)
    (hdu : ∀ i, IntervalIntegrable
      (fun t => du i (γ t) * deriv (extChartAt 𝓘(ℂ) (γ t) ∘ γ) t) volume 0 1) :
    integralAlong (modifiedBergmanKernel B du κ · q) γ = integralAlong (B · q) γ +
      2 * π * I * ∑ i, ∑ j, integralAlong (du i) γ * κ i j * du j q := by
  have key : ∀ t, modifiedBergmanKernel B du κ (γ t) q * deriv (extChartAt 𝓘(ℂ) (γ t) ∘ γ) t =
      B (γ t) q * deriv (extChartAt 𝓘(ℂ) (γ t) ∘ γ) t + ∑ i, ∑ j, 2 * π * I * (κ i j * du j q) *
        (du i (γ t) * deriv (extChartAt 𝓘(ℂ) (γ t) ∘ γ) t) := by
    intro t
    simp only [modifiedBergmanKernel, add_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hrow : ∀ i, IntervalIntegrable (fun t => ∑ j, 2 * π * I * (κ i j * du j q) *
      (du i (γ t) * deriv (extChartAt 𝓘(ℂ) (γ t) ∘ γ) t)) volume 0 1 := by
    intro i
    have h' := IntervalIntegrable.sum (μ := volume) (a := 0) (b := 1) Finset.univ
      (f := fun j t => 2 * π * I * (κ i j * du j q) *
        (du i (γ t) * deriv (extChartAt 𝓘(ℂ) (γ t) ∘ γ) t)) fun j _ => (hdu i).const_mul _
    rw [Finset.sum_fn] at h'
    exact h'
  have hsum : IntervalIntegrable (fun t => ∑ i, ∑ j, 2 * π * I * (κ i j * du j q) *
      (du i (γ t) * deriv (extChartAt 𝓘(ℂ) (γ t) ∘ γ) t)) volume 0 1 := by
    have h' := IntervalIntegrable.sum (μ := volume) (a := 0) (b := 1) Finset.univ
      (f := fun i t => ∑ j, 2 * π * I * (κ i j * du j q) *
        (du i (γ t) * deriv (extChartAt 𝓘(ℂ) (γ t) ∘ γ) t)) fun i _ => hrow i
    rw [Finset.sum_fn] at h'
    exact h'
  simp only [integralAlong]
  rw [intervalIntegral.integral_congr fun t _ => key t, intervalIntegral.integral_add hB hsum,
    intervalIntegral.integral_finsetSum fun i _ => hrow i, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum fun j _ => (hdu i).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_const_mul]
  ring

/-- `B̄` is normalised on the modified cycles: `∮_{Ā_i} B̄(·, q) = 0`, given `∮_{A_l} B(·, q) = 0`,
`∮_{B_l} B(·, q) = 2πi du_l(q)`, `∮_{A_l} du_j = δ_jl`, `∮_{B_l} du_j = τ_lj` (any `κ`). -/
theorem integralAlongChain_modifiedBergmanKernel (B : X → X → ℂ) (du : Fin g → X → ℂ)
    (A C : Fin g → ℝ → X) (τ κ : Matrix (Fin g) (Fin g) ℂ) (q : X)
    (hBA : ∀ l, integralAlong (B · q) (A l) = 0)
    (hBC : ∀ l, integralAlong (B · q) (C l) = 2 * π * I * du l q)
    (hA : ∀ i j, integralAlong (du i) (A j) = if i = j then 1 else 0)
    (hC : ∀ i j, integralAlong (du j) (C i) = τ i j)
    (hiBA : ∀ l, IntervalIntegrable
      (fun t => B (A l t) q * deriv (extChartAt 𝓘(ℂ) (A l t) ∘ A l) t) volume 0 1)
    (hiBC : ∀ l, IntervalIntegrable
      (fun t => B (C l t) q * deriv (extChartAt 𝓘(ℂ) (C l t) ∘ C l) t) volume 0 1)
    (hiA : ∀ i l, IntervalIntegrable
      (fun t => du i (A l t) * deriv (extChartAt 𝓘(ℂ) (A l t) ∘ A l) t) volume 0 1)
    (hiC : ∀ i l, IntervalIntegrable
      (fun t => du i (C l t) * deriv (extChartAt 𝓘(ℂ) (C l t) ∘ C l) t) volume 0 1)
    (i : Fin g) :
    integralAlongChain (modifiedBergmanKernel B du κ · q) (modifiedCycleA A C τ κ i) = 0 := by
  have hA' : ∀ l, integralAlong (modifiedBergmanKernel B du κ · q) (A l) =
      2 * π * I * ∑ m, κ l m * du m q := by
    intro l
    rw [integralAlong_modifiedBergmanKernel B du κ q (A l) (hiBA l) fun i => hiA i l, hBA l,
      Finset.sum_eq_single l (fun b _ hb => by simp [hA, hb])
        (fun h => absurd (Finset.mem_univ l) h)]
    simp [hA]
  have hC' : ∀ j, integralAlong (modifiedBergmanKernel B du κ · q) (C j) =
      2 * π * I * du j q + 2 * π * I * ∑ k, ∑ m, τ j k * κ k m * du m q := by
    intro j
    rw [integralAlong_modifiedBergmanKernel B du κ q (C j) (hiBC j) fun i => hiC i j, hBC j]
    simp only [hC]
  have inner : ∀ j, 2 * π * I * du j q + 2 * π * I * ∑ k, ∑ m, τ j k * κ k m * du m q -
      ∑ l, τ j l * (2 * π * I * ∑ m, κ l m * du m q) = 2 * π * I * du j q := by
    intro j
    have : ∑ l, τ j l * (2 * π * I * ∑ m, κ l m * du m q) =
        2 * π * I * ∑ k, ∑ m, τ j k * κ k m * du m q := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [this]
    ring
  simp only [modifiedCycleA, map_sub, map_sum, map_smul, integralAlongChain_single, one_mul,
    smul_eq_mul]
  simp only [hA', hC', inner]
  rw [Finset.mul_sum, sub_eq_zero]
  exact Finset.sum_congr rfl fun m _ => by ring

/-- In genus zero `dS_{q₁,q₂}(p) = dp/(p - q₁) - dp/(p - q₂)`; here `q₂ = 0`, `q₁ = 1`,
`p = i`. -/
theorem modifiedThirdKindDifferential_plane (κ : Matrix (Fin 0) (Fin 0) ℂ) :
    modifiedThirdKindDifferential planeKernel Fin.elim0 κ seg I = (I - 1)⁻¹ - I⁻¹ := by
  rw [modifiedThirdKindDifferential, integralAlong_seg, ← integral_inv_sq_sub_I]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [modifiedBergmanKernel, planeKernel, Finset.univ_eq_empty, Finset.sum_empty,
    mul_zero, add_zero]
  rw [← neg_sub, neg_sq]

/-- The `κ`-correction of `dS̄` integrates `2πi du(p) κ du(q)`: with `B = 0`, `du = dz` in genus
one, `dS̄` along `[0, 1]` is `2πi κ`. -/
theorem modifiedThirdKindDifferential_const (κ : Matrix (Fin 1) (Fin 1) ℂ) (p : ℂ) :
    modifiedThirdKindDifferential (fun _ _ => 0) (fun _ _ => 1) κ seg p = 2 * π * I * κ 0 0 := by
  rw [modifiedThirdKindDifferential, integralAlong_seg]
  simp only [modifiedBergmanKernel, Fin.sum_univ_one, zero_add, one_mul, mul_one,
    intervalIntegral.integral_const, sub_zero, one_smul]

end Modified

section SpectralCurve

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  {ι : Type*}

/-- `SpectralCurve.modifiedBergman` of `Basic` is `modifiedBergmanKernel` applied to the curve's
`B` and `du`. `Basic` stores `B` and `du` against `dx`, this module against `dζ`; the formula is
linear in the stored coefficients (`B(p, q)` and `du_i(p) du_j(q)` scale by the same factor
`dζ/dx` at `p` and at `q`), so it is indifferent to the storage convention. -/
theorem modifiedBergman_eq_modifiedBergmanKernel (S : SpectralCurve X ι)
    (κ : Matrix (Fin S.genus) (Fin S.genus) ℂ) :
    S.modifiedBergman κ = modifiedBergmanKernel S.bergman S.holomorphicForm κ :=
  rfl

end SpectralCurve

section PrimeForm

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {g : ℕ}
  (D : PrimeFormData X g)

/-- At `κ = 0`, `Ē = E`. -/
theorem modifiedPrimeForm_zero (p q : X) : D.modifiedPrimeForm 0 p q = D.primeForm p q := by
  simp [PrimeFormData.modifiedPrimeForm]

/-- For symmetric `κ`, `Ē` is antisymmetric whenever `E` is. -/
theorem modifiedPrimeForm_swap (κ : Matrix (Fin g) (Fin g) ℂ) (hκ : κ.IsSymm)
    (hE : ∀ p q, D.primeForm q p = -D.primeForm p q) (p q : X) :
    D.modifiedPrimeForm κ q p = -D.modifiedPrimeForm κ p q := by
  have hs : ∑ i, ∑ j, D.abel q i * κ i j * D.abel p j =
      ∑ i, ∑ j, D.abel p i * κ i j * D.abel q j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hκ.apply i j]
    ring
  simp only [PrimeFormData.modifiedPrimeForm, hE p q, hs, neg_mul]

/-- The normalisation of the exponent: when `u(p)ᵀ κ u(q) = 1/4`, `Ē(p, q) = i E(p, q)`. -/
theorem modifiedPrimeForm_quarter (κ : Matrix (Fin g) (Fin g) ℂ) (p q : X)
    (h : ∑ i, ∑ j, D.abel p i * κ i j * D.abel q j = 1 / 4) :
    D.modifiedPrimeForm κ p q = I * D.primeForm p q := by
  rw [PrimeFormData.modifiedPrimeForm, h, show 2 * π * I * (1 / 4 : ℂ) = π / 2 * I by ring,
    exp_pi_div_two_mul_I, mul_comm]

end PrimeForm

section Tau

variable {n g : ℕ} {Y : (Fin n → ℂ) → Type*} [∀ v, TopologicalSpace (Y v)]
  [∀ v, ChartedSpace ℂ (Y v)] [∀ v, IsManifold 𝓘(ℂ) ω (Y v)] [∀ v, T2Space (Y v)]
  [∀ v, CompactSpace (Y v)] [∀ v, ConnectedSpace (Y v)] (F : BranchValueFamily n g Y)

/-- `0` is no tau function (its logarithm is undefined) over a nonempty base. -/
theorem not_isBergmanTau_zero (h : F.base.Nonempty) : ¬ F.IsBergmanTau 0 := by
  obtain ⟨v, hv⟩ := h
  exact fun hτ => (hτ v hv).1 rfl

/-- A tau function is defined up to a nonzero multiplicative constant. -/
theorem isBergmanTau_const_mul {τ : (Fin n → ℂ) → ℂ} (hτ : F.IsBergmanTau τ) {c : ℂ}
    (hc : c ≠ 0) : F.IsBergmanTau fun v => c * τ v := by
  intro v hv
  obtain ⟨h0, hd⟩ := hτ v hv
  exact ⟨mul_ne_zero hc h0, fun i => ((hd i).const_mul c).congr_deriv (by ring)⟩

/-- Test for the residue: if along `q = p̄` the kernel in the chart `ζ` at `a_i` is
`dζ(p) dζ(q)/(ζ(p) - ζ(q))² + c dζ(p) dζ(q)`, then `Res_{a_i} B(p, p̄)/dx(p) = -c/2`
(`B(p, p̄) = -(1/(4z²) + c) dz²`, `dx = 2z dz`). -/
theorem bergmanResidue_model (v : Fin n → ℂ) (i : Fin n) (c : ℂ)
    (hb : ∀ z : ℂ, z ≠ 0 →
      F.bergman v ((F.branchChart v i).chart.symm z) ((F.branchChart v i).chart.symm (-z)) *
        deriv (fun w => extChartAt 𝓘(ℂ) ((F.branchChart v i).chart.symm z)
          ((F.branchChart v i).chart.symm w)) z *
        deriv (fun w => extChartAt 𝓘(ℂ) ((F.branchChart v i).chart.symm (-z))
          ((F.branchChart v i).chart.symm w)) (-z) = ((z - -z) ^ 2)⁻¹ + c) :
    F.bergmanResidue v i = -c / 2 := by
  have hg : ∀ z : ℂ, z ≠ 0 → -(((z - -z) ^ 2)⁻¹ + c) / (2 * z) =
      (-1 / 8 : ℂ) * (z - 0) ^ (-3 : ℤ) + (-c / 2) * (z - 0) ^ (-1 : ℤ) := by
    intro z hz
    rw [sub_zero, zpow_neg_one, zpow_neg, zpow_ofNat, sub_neg_eq_add, ← two_mul]
    field_simp
    ring
  have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  unfold BranchValueFamily.bergmanResidue residue
  dsimp only
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 < r := hr
  have hnot : (0 : ℂ) ∉ Metric.sphere (0 : ℂ) |r| := by
    rw [Metric.mem_sphere, dist_self, abs_of_pos hr']
    exact hr'.ne
  have hI3 : CircleIntegrable (fun z => (-1 / 8 : ℂ) * (z - 0) ^ (-3 : ℤ)) 0 r :=
    (circleIntegrable_sub_zpow_iff.2 (Or.inr (Or.inr hnot))).const_fun_smul
  have hI1 : CircleIntegrable (fun z => (-c / 2) * (z - 0) ^ (-1 : ℤ)) 0 r :=
    (circleIntegrable_sub_zpow_iff.2 (Or.inr (Or.inr hnot))).const_fun_smul
  rw [circleIntegral.integral_congr (g := fun z => (-1 / 8 : ℂ) * (z - 0) ^ (-3 : ℤ) +
      (-c / 2) * (z - 0) ^ (-1 : ℤ)) hr'.le ?_]
  · rw [circleIntegral.integral_add hI3 hI1, circleIntegral.integral_const_mul,
      circleIntegral.integral_const_mul, circleIntegral.integral_sub_zpow_of_ne (by norm_num)]
    simp only [zpow_neg_one]
    rw [circleIntegral.integral_sub_inv_of_mem_ball (Metric.mem_ball_self hr'), mul_zero, zero_add,
      mul_comm (-c / 2), ← mul_assoc, inv_mul_cancel₀ h2pi, one_mul]
  · intro z hz
    have hz0 : z ≠ 0 := Metric.ne_of_mem_sphere hz hr'.ne'
    dsimp only
    rw [hb z hz0, hg z hz0]

end Tau

end TopologicalRecursion.BergmanKernelSanity

namespace TopologicalRecursion.BergmanKernelSanity

/-- Agreement with the source (Eynard–Orantin §3.1.6, eq. (3-22)): in genus zero, with
`B(p, q) = dp dq/(p - q)²`, the coefficient in the chart at `p = i` of
`dS_{1,0}(p) = ∫_0^1 B(p, q)` (`q` along the segment from `q₂ = 0` to `q₁ = 1`) is the source's
`1/(p - q₁) - 1/(p - q₂) = 1/(i - 1) - 1/i`.
Catalogue: qt-def-differential-of-the-third-kind. -/
theorem chartCoeff_thirdKind_plane :
    chartCoeff (fun p : ℂ => integralAlong (planeKernel p) seg) I I = (I - 1)⁻¹ - I⁻¹ := by
  rw [chartCoeff_eq, integralAlong_seg, ← integral_inv_sq_sub_I]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [planeKernel]
  rw [← neg_sub, neg_sq]

namespace Gaussian

open OnePoint

/-- In this block `∞` is the point at infinity of `ℂP¹` (not the `C^∞` smoothness exponent). -/
local notation (priority := high) "∞" => OnePoint.infty

/-- The affine coordinate `z` of a point of `ℂP¹` (`∞ ↦ 0`, junk). -/
def affine (p : OnePoint ℂ) : ℂ := p.elim 0 id

@[simp] theorem affine_coe (z : ℂ) : affine (z : OnePoint ℂ) = z := rfl

@[simp] theorem affine_infty : affine ∞ = 0 := rfl

/-- The chart of `ℂP¹` at its finite points: the affine coordinate on `ℂ = ℂP¹ ∖ {∞}`. -/
def affineChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ where
  toFun := affine
  invFun := (↑)
  source := {∞}ᶜ
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' z _ := Set.mem_compl_singleton_iff.2 (coe_ne_infty z)
  left_inv' p hp := by
    obtain ⟨z, rfl⟩ := ne_infty_iff_exists.1 (Set.mem_compl_singleton_iff.1 hp)
    rfl
  right_inv' _ _ := rfl
  open_source := isOpen_compl_singleton
  open_target := isOpen_univ
  continuousOn_toFun := by
    refine continuousOn_of_forall_continuousAt fun p hp => ?_
    obtain ⟨z, rfl⟩ := ne_infty_iff_exists.1 (Set.mem_compl_singleton_iff.1 hp)
    exact continuousAt_coe.2 continuousAt_id
  continuousOn_invFun := continuous_coe.continuousOn

@[simp] theorem affineChart_apply (p : OnePoint ℂ) : affineChart p = affine p := rfl

@[simp] theorem affineChart_symm_apply (z : ℂ) : affineChart.symm z = (z : OnePoint ℂ) := rfl

theorem affineChart_source : affineChart.source = {∞}ᶜ := rfl

/-- The coordinate `w = 1/z` at `∞`: `∞ ↦ 0`, `z ↦ z⁻¹` (so `0 ↦ 0`, junk: `0` is not in the
source of the chart). -/
def invCoord (p : OnePoint ℂ) : ℂ := p.elim 0 fun z => z⁻¹

/-- The inverse of `invCoord`: `0 ↦ ∞`, `w ↦ w⁻¹`. -/
def invCoordSymm (w : ℂ) : OnePoint ℂ := if w = 0 then ∞ else ((w⁻¹ : ℂ) : OnePoint ℂ)

@[simp] theorem invCoord_coe (z : ℂ) : invCoord (z : OnePoint ℂ) = z⁻¹ := rfl

@[simp] theorem invCoord_infty : invCoord ∞ = 0 := rfl

theorem invCoordSymm_zero : invCoordSymm 0 = ∞ := by simp [invCoordSymm]

theorem invCoordSymm_of_ne {w : ℂ} (hw : w ≠ 0) :
    invCoordSymm w = ((w⁻¹ : ℂ) : OnePoint ℂ) := by simp [invCoordSymm, hw]

/-- `z⁻¹ → 0` as `z → ∞` in `ℂ`. -/
theorem tendsto_invCoord_coe :
    Tendsto (invCoord ∘ ((↑) : ℂ → OnePoint ℂ)) (coclosedCompact ℂ) (𝓝 (invCoord ∞)) := by
  rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, invCoord_infty]
  exact Filter.tendsto_inv₀_cobounded

/-- `w⁻¹ → ∞` as `w → 0`, `w ≠ 0`. -/
theorem tendsto_inv_coclosedCompact :
    Tendsto (Inv.inv : ℂ → ℂ) (𝓝[≠] 0) (coclosedCompact ℂ) := by
  rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
  exact Filter.tendsto_inv₀_nhdsNE_zero

theorem continuousAt_invCoord {p : OnePoint ℂ} (hp : p ≠ ((0 : ℂ) : OnePoint ℂ)) :
    ContinuousAt invCoord p := by
  by_cases h : p = ∞
  · subst h
    exact continuousAt_infty'.2 tendsto_invCoord_coe
  · obtain ⟨z, rfl⟩ := ne_infty_iff_exists.1 h
    have hz : z ≠ 0 := fun hz => hp (by rw [hz])
    exact continuousAt_coe.2 (continuousAt_inv₀ hz)

theorem continuousAt_invCoordSymm_zero : ContinuousAt invCoordSymm 0 := by
  have h1 : Tendsto invCoordSymm (𝓝[≠] (0 : ℂ)) (𝓝 ∞) := by
    refine (tendsto_coe_infty.comp tendsto_inv_coclosedCompact).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (invCoordSymm_of_ne hw).symm
  rw [ContinuousAt, invCoordSymm_zero, ← nhdsNE_sup_pure (0 : ℂ), Filter.tendsto_sup]
  exact ⟨h1, by simpa only [invCoordSymm_zero] using tendsto_pure_nhds invCoordSymm 0⟩

theorem continuousAt_invCoordSymm_of_ne {w : ℂ} (hw : w ≠ 0) : ContinuousAt invCoordSymm w := by
  have h : ContinuousAt (fun v : ℂ => ((v⁻¹ : ℂ) : OnePoint ℂ)) w :=
    continuous_coe.continuousAt.comp (continuousAt_inv₀ hw)
  refine h.congr ?_
  filter_upwards [eventually_ne_nhds hw] with v hv
  exact (invCoordSymm_of_ne hv).symm

theorem continuous_invCoordSymm : Continuous invCoordSymm :=
  continuous_iff_continuousAt.2 fun w => by
    by_cases hw : w = 0
    · subst hw
      exact continuousAt_invCoordSymm_zero
    · exact continuousAt_invCoordSymm_of_ne hw

/-- The chart of `ℂP¹` at `∞`: the coordinate `w = 1/z` on `ℂP¹ ∖ {0}`. -/
def invChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ where
  toFun := invCoord
  invFun := invCoordSymm
  source := {((0 : ℂ) : OnePoint ℂ)}ᶜ
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' w _ := by
    refine Set.mem_compl_singleton_iff.2 ?_
    by_cases hw : w = 0
    · rw [hw, invCoordSymm_zero]
      exact infty_ne_coe 0
    · rw [invCoordSymm_of_ne hw]
      exact fun h => hw (inv_eq_zero.1 (coe_eq_coe.1 h))
  left_inv' p hp := by
    have hp' := Set.mem_compl_singleton_iff.1 hp
    by_cases h : p = ∞
    · subst h
      simp only [invCoord_infty, invCoordSymm_zero]
    · obtain ⟨z, rfl⟩ := ne_infty_iff_exists.1 h
      have hz : z ≠ 0 := fun hz => hp' (by rw [hz])
      rw [invCoord_coe, invCoordSymm_of_ne (inv_ne_zero hz), inv_inv]
  right_inv' w _ := by
    by_cases hw : w = 0
    · simp only [hw, invCoordSymm_zero, invCoord_infty]
    · rw [invCoordSymm_of_ne hw, invCoord_coe, inv_inv]
  open_source := isOpen_compl_singleton
  open_target := isOpen_univ
  continuousOn_toFun := continuousOn_of_forall_continuousAt fun _ hp =>
    continuousAt_invCoord (Set.mem_compl_singleton_iff.1 hp)
  continuousOn_invFun := continuous_invCoordSymm.continuousOn

@[simp] theorem invChart_apply (p : OnePoint ℂ) : invChart p = invCoord p := rfl

@[simp] theorem invChart_symm_apply (w : ℂ) : invChart.symm w = invCoordSymm w := rfl

theorem invChart_source : invChart.source = {((0 : ℂ) : OnePoint ℂ)}ᶜ := rfl

/-- The atlas `{affineChart, invChart}` of `ℂP¹`; the chart at a finite point is the affine
chart, the chart at `∞` is `w = 1/z`. -/
instance (priority := low) chartedSpace_prepWitness : ChartedSpace ℂ (OnePoint ℂ) where
  atlas := {affineChart, invChart}
  chartAt p := p.elim invChart fun _ => affineChart
  mem_chart_source p := by
    by_cases h : p = ∞
    · subst h
      exact Set.mem_compl_singleton_iff.2 (infty_ne_coe 0)
    · obtain ⟨z, rfl⟩ := ne_infty_iff_exists.1 h
      exact Set.mem_compl_singleton_iff.2 (coe_ne_infty z)
  chart_mem_atlas p := by
    by_cases h : p = ∞
    · subst h
      exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    · obtain ⟨z, rfl⟩ := ne_infty_iff_exists.1 h
      exact Set.mem_insert _ _

theorem chartAt_infty : chartAt ℂ (∞ : OnePoint ℂ) = invChart := rfl

theorem chartAt_coe (z : ℂ) : chartAt ℂ (z : OnePoint ℂ) = affineChart := rfl

/-- A chart composed with its own inverse is the identity on its domain. -/
theorem contDiffOn_symm_trans_self (e : OpenPartialHomeomorph (OnePoint ℂ) ℂ) :
    ContDiffOn ℂ ⊤ (e.symm.trans e) (e.symm.trans e).source :=
  contDiffOn_id.congr fun z hz => by
    rw [OpenPartialHomeomorph.trans_source] at hz
    exact e.right_inv hz.1

theorem ne_zero_of_mem_source_affine_inv {z : ℂ}
    (hz : z ∈ (affineChart.symm.trans invChart).source) : z ≠ 0 := by
  rintro rfl
  rw [OpenPartialHomeomorph.trans_source] at hz
  have h2 := hz.2
  rw [Set.mem_preimage, affineChart_symm_apply, invChart_source] at h2
  exact h2 (Set.mem_singleton _)

theorem ne_zero_of_mem_source_inv_affine {w : ℂ}
    (hw : w ∈ (invChart.symm.trans affineChart).source) : w ≠ 0 := by
  rintro rfl
  rw [OpenPartialHomeomorph.trans_source] at hw
  have h2 := hw.2
  rw [Set.mem_preimage, invChart_symm_apply, invCoordSymm_zero, affineChart_source] at h2
  exact h2 (Set.mem_singleton _)

/-- The transition `z ↦ w = 1/z` from the affine chart to the chart at `∞` is analytic. -/
theorem contDiffOn_affine_inv :
    ContDiffOn ℂ ⊤ (affineChart.symm.trans invChart) (affineChart.symm.trans invChart).source :=
  ((contDiffOn_inv ℂ : ContDiffOn ℂ ⊤ (Inv.inv : ℂ → ℂ) {0}ᶜ).mono fun _ hz =>
    ne_zero_of_mem_source_affine_inv hz).congr fun _ _ => rfl

/-- The transition `w ↦ z = 1/w` from the chart at `∞` to the affine chart is analytic. -/
theorem contDiffOn_inv_affine :
    ContDiffOn ℂ ⊤ (invChart.symm.trans affineChart) (invChart.symm.trans affineChart).source :=
  ((contDiffOn_inv ℂ : ContDiffOn ℂ ⊤ (Inv.inv : ℂ → ℂ) {0}ᶜ).mono fun _ hw =>
    ne_zero_of_mem_source_inv_affine hw).congr fun w hw => by
      rw [OpenPartialHomeomorph.trans_apply, invChart_symm_apply,
        invCoordSymm_of_ne (ne_zero_of_mem_source_inv_affine hw), affineChart_apply, affine_coe]

/-- `ℂP¹` is a complex-analytic manifold: the transitions are `z ↦ z⁻¹` on `ℂ ∖ {0}`. -/
instance (priority := low) isManifold_prepWitness : IsManifold 𝓘(ℂ) ⊤ (OnePoint ℂ) := by
  refine isManifold_of_contDiffOn 𝓘(ℂ) ⊤ (OnePoint ℂ) fun e e' he he' => ?_
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, Set.preimage_id, Set.range_id, Set.inter_univ]
  change e ∈ ({affineChart, invChart} : Set (OpenPartialHomeomorph (OnePoint ℂ) ℂ)) at he
  change e' ∈ ({affineChart, invChart} : Set (OpenPartialHomeomorph (OnePoint ℂ) ℂ)) at he'
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he he'
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl
  · exact contDiffOn_symm_trans_self _
  · exact contDiffOn_affine_inv
  · exact contDiffOn_inv_affine
  · exact contDiffOn_symm_trans_self _

/-- The function `F(z)` on `ℂP¹` (junk `0` at `∞`). -/
def ext (F : ℂ → ℂ) (p : OnePoint ℂ) : ℂ := p.elim 0 F

@[simp] theorem ext_coe (F : ℂ → ℂ) (z : ℂ) : ext F (z : OnePoint ℂ) = F z := rfl

@[simp] theorem ext_infty (F : ℂ → ℂ) : ext F ∞ = 0 := rfl

theorem extChartAt_coe_apply (a : ℂ) : extChartAt 𝓘(ℂ) (a : OnePoint ℂ) a = a := rfl

theorem extChartAt_infty_apply : extChartAt 𝓘(ℂ) (∞ : OnePoint ℂ) ∞ = 0 := rfl

/-- In the affine chart at a finite point, `ext F` reads as `F`. -/
theorem ext_comp_extChartAt_symm_coe (F : ℂ → ℂ) (a : ℂ) :
    ext F ∘ (extChartAt 𝓘(ℂ) (a : OnePoint ℂ)).symm = F :=
  funext fun _ => rfl

/-- In the chart `w = 1/z` at `∞`, `ext F` reads as `w ↦ F w⁻¹` when `F 0 = 0`. -/
theorem ext_comp_extChartAt_symm_infty (F : ℂ → ℂ) (hF : F 0 = 0) :
    ext F ∘ (extChartAt 𝓘(ℂ) (∞ : OnePoint ℂ)).symm = fun w : ℂ => F w⁻¹ := by
  funext w
  show ext F (invCoordSymm w) = F w⁻¹
  by_cases hw : w = 0
  · rw [hw, invCoordSymm_zero, ext_infty, inv_zero, hF]
  · rw [invCoordSymm_of_ne hw, ext_coe]

/-- `w⁻¹` is not holomorphic at `0`: otherwise `w · w⁻¹` would be continuous at `0`, but it is
`1` off `0` and `0` at `0`. -/
theorem not_analyticAt_inv_zero : ¬ AnalyticAt ℂ (fun w : ℂ => w⁻¹) 0 := by
  intro h
  have : (𝓝[≠] (0 : ℂ)).NeBot := Module.punctured_nhds_neBot ℝ ℂ 0
  have h1 : Tendsto (fun w : ℂ => w * w⁻¹) (𝓝[≠] 0) (𝓝 (0 * (0 : ℂ)⁻¹)) :=
    (continuousAt_id.mul h.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun w : ℂ => w * w⁻¹) (𝓝[≠] 0) (𝓝 1) :=
    tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall fun w hw =>
        (mul_inv_cancel₀ (Set.mem_compl_singleton_iff.1 hw)).symm)
  have := tendsto_nhds_unique h1 h2
  simp at this

/-- A function `f` with `w⁻¹ = α f(w) + β w` has a pole at `0`. -/
theorem not_analyticAt_of_inv_eq {f : ℂ → ℂ} (α β : ℂ) (hw : ∀ w, w⁻¹ = α * f w + β * w) :
    ¬ AnalyticAt ℂ f 0 := fun hf =>
  not_analyticAt_inv_zero
    (((analyticAt_const.mul hf).add (analyticAt_const.mul analyticAt_id)).congr
      (Filter.Eventually.of_forall fun w => (hw w).symm))

theorem not_analyticAt_add_inv : ¬ AnalyticAt ℂ (fun w : ℂ => w + w⁻¹) 0 :=
  not_analyticAt_of_inv_eq 1 (-1) fun w => by ring

theorem not_analyticAt_inv_add : ¬ AnalyticAt ℂ (fun w : ℂ => w⁻¹ + w) 0 :=
  not_analyticAt_of_inv_eq 1 (-1) fun w => by ring

theorem analyticAt_add_inv {z : ℂ} (hz : z ≠ 0) : AnalyticAt ℂ (fun w : ℂ => w + w⁻¹) z :=
  analyticAt_id.add (analyticAt_id.inv hz)

theorem analyticAt_sub_inv_div {z : ℂ} (hz : z ≠ 0) :
    AnalyticAt ℂ (fun w : ℂ => (w - w⁻¹) / 2) z :=
  (analyticAt_id.sub (analyticAt_id.inv hz)).div analyticAt_const two_ne_zero

/-- `d(z + 1/z) = (1 - z⁻²) dz`. -/
theorem hasDerivAt_add_inv {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (fun w : ℂ => w + w⁻¹) (1 - (z ^ 2)⁻¹) z :=
  ((hasDerivAt_id z).add (hasDerivAt_inv hz)).congr_deriv (by ring)

/-- `d((z - 1/z)/2) = (1 + z⁻²)/2 dz`. -/
theorem hasDerivAt_sub_inv_div {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (fun w : ℂ => (w - w⁻¹) / 2) ((1 + (z ^ 2)⁻¹) / 2) z :=
  (((hasDerivAt_id z).sub (hasDerivAt_inv hz)).div_const 2).congr_deriv (by ring)

/-- `d²(z + 1/z)/dz² = 2/z³ ≠ 0` off `0`: the zeros `±1` of `dx` are simple. -/
theorem deriv_deriv_add_inv_ne_zero {z : ℂ} (hz : z ≠ 0) :
    deriv (deriv fun w : ℂ => w + w⁻¹) z ≠ 0 := by
  have h1 : (deriv fun w : ℂ => w + w⁻¹) =ᶠ[𝓝 z] fun w => 1 - (w ^ 2)⁻¹ := by
    filter_upwards [eventually_ne_nhds hz] with w hw
    exact (hasDerivAt_add_inv hw).deriv
  have h2 : HasDerivAt (fun w : ℂ => 1 - (w ^ 2)⁻¹) _ z :=
    ((hasDerivAt_inv (pow_ne_zero 2 hz)).comp z (hasDerivAt_pow 2 z)).const_sub 1
  rw [h1.deriv_eq, h2.deriv]
  simp [hz]

/-- `x = z + 1/z`: poles of order one at `0` and `∞`, the two sheets over `x = ∞`. -/
def gX : OnePoint ℂ → ℂ := ext fun z => z + z⁻¹

/-- `y = (z - 1/z)/2`, so that `y² = x²/4 - 1`. -/
def gY : OnePoint ℂ → ℂ := ext fun z => (z - z⁻¹) / 2

@[simp] theorem gX_coe (z : ℂ) : gX (z : OnePoint ℂ) = z + z⁻¹ := rfl

@[simp] theorem gY_coe (z : ℂ) : gY (z : OnePoint ℂ) = (z - z⁻¹) / 2 := rfl

theorem gX_comp_coe (a : ℂ) :
    gX ∘ (extChartAt 𝓘(ℂ) (a : OnePoint ℂ)).symm = fun z : ℂ => z + z⁻¹ :=
  ext_comp_extChartAt_symm_coe _ a

theorem gY_comp_coe (a : ℂ) :
    gY ∘ (extChartAt 𝓘(ℂ) (a : OnePoint ℂ)).symm = fun z : ℂ => (z - z⁻¹) / 2 :=
  ext_comp_extChartAt_symm_coe _ a

theorem gX_comp_infty :
    gX ∘ (extChartAt 𝓘(ℂ) (∞ : OnePoint ℂ)).symm = fun w : ℂ => w⁻¹ + w := by
  rw [gX, ext_comp_extChartAt_symm_infty (fun z : ℂ => z + z⁻¹) (by simp)]
  simp

theorem gY_comp_infty :
    gY ∘ (extChartAt 𝓘(ℂ) (∞ : OnePoint ℂ)).symm = fun w : ℂ => (w⁻¹ - w) / 2 := by
  rw [gY, ext_comp_extChartAt_symm_infty (fun z : ℂ => (z - z⁻¹) / 2) (by simp)]
  simp

theorem meromorphicAt_gX (p : OnePoint ℂ) :
    MeromorphicAt (gX ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) := by
  by_cases h : p = ∞
  · subst h
    rw [gX_comp_infty]
    exact (MeromorphicAt.id _).inv.add (MeromorphicAt.id _)
  · obtain ⟨a, rfl⟩ := ne_infty_iff_exists.1 h
    rw [gX_comp_coe]
    exact (MeromorphicAt.id _).add (MeromorphicAt.id _).inv

theorem meromorphicAt_gY (p : OnePoint ℂ) :
    MeromorphicAt (gY ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) := by
  by_cases h : p = ∞
  · subst h
    rw [gY_comp_infty]
    exact ((MeromorphicAt.id _).inv.sub (MeromorphicAt.id _)).div (MeromorphicAt.const 2 _)
  · obtain ⟨a, rfl⟩ := ne_infty_iff_exists.1 h
    rw [gY_comp_coe]
    exact ((MeromorphicAt.id _).sub (MeromorphicAt.id _).inv).div (MeromorphicAt.const 2 _)

/-- `x` is holomorphic (in its chart) exactly at the finite points `z ≠ 0`. -/
theorem analyticAt_gX_chart_iff (p : OnePoint ℂ) :
    AnalyticAt ℂ (gX ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) ↔
      ∃ a : ℂ, a ≠ 0 ∧ (a : OnePoint ℂ) = p := by
  by_cases h : p = ∞
  · subst h
    rw [gX_comp_infty, extChartAt_infty_apply]
    exact ⟨fun hx => (not_analyticAt_inv_add hx).elim,
      fun ⟨a, _, ha⟩ => (coe_ne_infty a ha).elim⟩
  · obtain ⟨a, rfl⟩ := ne_infty_iff_exists.1 h
    rw [gX_comp_coe, extChartAt_coe_apply]
    constructor
    · intro hx
      refine ⟨a, fun ha => ?_, rfl⟩
      subst ha
      exact not_analyticAt_add_inv hx
    · rintro ⟨b, hb, hba⟩
      rw [coe_eq_coe] at hba
      subst hba
      exact analyticAt_add_inv hb

/-- `z = x/2 + y` on finite points: `(x, y)` is injective off `{0, ∞}`. -/
theorem injOn_gXY :
    ∃ s : Set (OnePoint ℂ), s.Finite ∧ Set.InjOn (fun p => (gX p, gY p)) sᶜ := by
  refine ⟨{∞, ((0 : ℂ) : OnePoint ℂ)}, (Set.finite_singleton _).insert _, fun p hp q hq hpq => ?_⟩
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hp hq
  obtain ⟨a, rfl⟩ := ne_infty_iff_exists.1 hp.1
  obtain ⟨b, rfl⟩ := ne_infty_iff_exists.1 hq.1
  simp only [Prod.mk.injEq, gX_coe, gY_coe] at hpq
  rw [coe_eq_coe]
  linear_combination hpq.1 / 2 + hpq.2

/-- The constant term `-4y² - 4 ∈ ℂ[y]` of `E` as a polynomial in `x`. -/
def gaussQ : Polynomial ℂ := Polynomial.C (-4) * Polynomial.X ^ 2 + Polynomial.C (-4)

/-- `E` read in `ℂ[y][x]`: `x² + (-4y² - 4)`. -/
def gaussPoly : Polynomial (Polynomial ℂ) := Polynomial.X ^ 2 + Polynomial.C gaussQ

/-- `E` read in `(ℂ[y])[x]` with `ℂ[y]` as `MvPolynomial (Fin 1) ℂ`. -/
def gaussPoly' : Polynomial (MvPolynomial (Fin 1) ℂ) :=
  Polynomial.X ^ 2 + Polynomial.C (MvPolynomial.C (-4) * MvPolynomial.X 0 ^ 2 + MvPolynomial.C (-4))

/-- The polynomial `E(x, y) = x² - 4y² - 4` of the Gaussian curve, with `x` the variable `0` and
`y` the variable `1`. -/
def gaussE : MvPolynomial (Fin 2) ℂ := (MvPolynomial.finSuccEquiv ℂ 1).symm gaussPoly'

/-- `ℂ[y] ≅ MvPolynomial (Fin 1) ℂ`. -/
def oneVarEquiv : MvPolynomial (Fin 1) ℂ ≃ₐ[ℂ] Polynomial ℂ :=
  (MvPolynomial.finSuccEquiv ℂ 0).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)))

theorem oneVarEquiv_X : oneVarEquiv (MvPolynomial.X 0) = Polynomial.X := by
  simp [oneVarEquiv, MvPolynomial.finSuccEquiv_X_zero]

theorem oneVarEquiv_C (c : ℂ) : oneVarEquiv (MvPolynomial.C c) = Polynomial.C c := by
  rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, Polynomial.algebraMap_eq]

theorem mapAlgEquiv_gaussPoly' : Polynomial.mapAlgEquiv oneVarEquiv gaussPoly' = gaussPoly := by
  rw [gaussPoly', gaussPoly, gaussQ]
  simp only [Polynomial.coe_mapAlgEquiv, Polynomial.map_X, Polynomial.map_C, RingHom.coe_coe,
    map_add, map_mul, map_pow, oneVarEquiv_C, oneVarEquiv_X]

/-- `E(a, b) = a² - 4b² - 4`. -/
theorem eval_gaussE (a b : ℂ) : MvPolynomial.eval ![a, b] gaussE = a ^ 2 - 4 * b ^ 2 - 4 := by
  show MvPolynomial.eval (Fin.cons a ![b]) gaussE = _
  rw [MvPolynomial.eval_eq_eval_mv_eval', gaussE, AlgEquiv.apply_symm_apply]
  simp [gaussPoly']
  try ring

/-- `(y - i) ⊂ ℂ[y]` is prime. -/
theorem isPrime_span_X_sub_I :
    (Ideal.span {Polynomial.X - Polynomial.C I} : Ideal (Polynomial ℂ)).IsPrime :=
  (Ideal.span_singleton_prime (Polynomial.X_sub_C_ne_zero I)).2 (Polynomial.prime_X_sub_C I)

theorem C_I_sq : (Polynomial.C I : Polynomial ℂ) ^ 2 = -1 := by
  rw [← Polynomial.C_pow, I_sq, Polynomial.C_neg, Polynomial.C_1]

/-- `-4y² - 4 = (y - i)(-4y - 4i)`. -/
theorem gaussQ_factor :
    gaussQ = (Polynomial.X - Polynomial.C I) *
      (Polynomial.C (-4) * Polynomial.X + Polynomial.C (-4) * Polynomial.C I) := by
  rw [gaussQ]
  linear_combination (Polynomial.C (-4 : ℂ)) * C_I_sq

theorem gaussPoly_coeff_zero : gaussPoly.coeff 0 = gaussQ := by
  rw [gaussPoly, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C,
    if_neg (show (0 : ℕ) ≠ 2 by norm_num), if_pos rfl, zero_add]

theorem gaussPoly_coeff_one : gaussPoly.coeff 1 = 0 := by
  rw [gaussPoly, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C,
    if_neg (show (1 : ℕ) ≠ 2 by norm_num), if_neg (show (1 : ℕ) ≠ 0 by norm_num), zero_add]

/-- `x² - (4y² + 4)` is Eisenstein at `(y - i)`: `-4y² - 4 = -4(y - i)(y + i)` is divisible by
`y - i` but not by `(y - i)²`. -/
theorem gaussPoly_isEisensteinAt :
    gaussPoly.IsEisensteinAt (Ideal.span {Polynomial.X - Polynomial.C I}) where
  leading := by
    rw [gaussPoly, Polynomial.leadingCoeff_X_pow_add_C two_pos]
    exact (Ideal.ne_top_iff_one _).1 isPrime_span_X_sub_I.ne_top
  mem := by
    intro n hn
    rw [gaussPoly, Polynomial.natDegree_X_pow_add_C] at hn
    interval_cases n
    · rw [gaussPoly_coeff_zero, gaussQ_factor]
      exact Ideal.mem_span_singleton.2 (dvd_mul_right _ _)
    · rw [gaussPoly_coeff_one]
      exact Ideal.zero_mem _
  notMem := by
    rw [gaussPoly_coeff_zero, gaussQ_factor, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton, pow_two]
    intro h
    have h1 := (mul_dvd_mul_iff_left (Polynomial.X_sub_C_ne_zero I)).1 h
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def] at h1
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      at h1
    exact I_ne_zero (by linear_combination (-1 / 8 : ℂ) * h1)

theorem irreducible_gaussPoly : Irreducible gaussPoly :=
  gaussPoly_isEisensteinAt.irreducible isPrime_span_X_sub_I
    (Polynomial.monic_X_pow_add_C gaussQ two_ne_zero).isPrimitive
    (by rw [gaussPoly, Polynomial.natDegree_X_pow_add_C]; norm_num)

/-- `E = x² - 4y² - 4` does not factorise. -/
theorem irreducible_gaussE : Irreducible gaussE := by
  have h1 : Irreducible gaussPoly' := by
    rw [← MulEquiv.irreducible_iff (Polynomial.mapAlgEquiv oneVarEquiv), mapAlgEquiv_gaussPoly']
    exact irreducible_gaussPoly
  rw [gaussE]
  exact (MulEquiv.irreducible_iff (MvPolynomial.finSuccEquiv ℂ 1).symm).2 h1

/-- The principal square root `√z = z ^ (1/2)`. -/
def rt (z : ℂ) : ℂ := z ^ (2⁻¹ : ℂ)

theorem rt_sq (z : ℂ) : rt z ^ 2 = z := Complex.cpow_ofNat_inv_pow z 2

theorem rt_ne_zero {z : ℂ} (hz : z ≠ 0) : rt z ≠ 0 := fun h =>
  hz ((Complex.cpow_eq_zero_iff _ _).1 h).1

theorem continuousAt_rt {z : ℂ} (hz : z ∈ slitPlane) : ContinuousAt rt z :=
  continuousAt_cpow_const hz

/-- The generic values of `x`: those with `x² - 4` off the closed negative real axis, where the
principal branch of `√(x² - 4)` is continuous. -/
def sheetDomain : Set ℂ := {x | x ^ 2 - 4 ∈ slitPlane}

theorem isOpen_sheetDomain : IsOpen sheetDomain :=
  isOpen_slitPlane.preimage (by fun_prop)

/-- Off the real and imaginary axes `x² - 4` has nonzero imaginary part, so lies in the slit
plane; those points are dense. -/
theorem dense_sheetDomain : Dense sheetDomain := by
  have h1 : Dense {x : ℂ | x.re ≠ 0} :=
    (dense_compl_singleton (0 : ℝ)).preimage Complex.isOpenMap_re
  have h2 : Dense {x : ℂ | x.im ≠ 0} :=
    (dense_compl_singleton (0 : ℝ)).preimage Complex.isOpenMap_im
  have h3 : IsOpen {x : ℂ | x.re ≠ 0} := isOpen_compl_singleton.preimage Complex.continuous_re
  refine (h1.inter_of_isOpen_left h2 h3).mono fun x hx => ?_
  show x ^ 2 - 4 ∈ slitPlane
  rw [mem_slitPlane_iff]
  right
  have : (x ^ 2 - 4).im = 2 * x.re * x.im := by
    simp [sq]
    ring
  rw [this]
  exact mul_ne_zero (mul_ne_zero two_ne_zero hx.1) hx.2

theorem sq_sub_four_ne_zero {x : ℂ} (hx : x ∈ sheetDomain) : x ^ 2 - 4 ≠ 0 :=
  slitPlane_ne_zero hx

/-- The signs `+1, -1` of the two sheets. -/
def sgn : Fin 2 → ℂ := ![1, -1]

theorem sgn_sq (i : Fin 2) : sgn i ^ 2 = 1 := by
  fin_cases i <;> simp [sgn]

theorem sgn_injective : Function.Injective sgn := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [sgn] at h)

/-- The sheet `p_i(x) = (x ± √(x² - 4))/2`, a finite point of `ℂP¹`. -/
def gaussSheet (i : Fin 2) (x : ℂ) : OnePoint ℂ :=
  (((x + sgn i * rt (x ^ 2 - 4)) / 2 : ℂ) : OnePoint ℂ)

theorem continuousOn_gaussSheet (i : Fin 2) : ContinuousOn (gaussSheet i) sheetDomain := by
  have h : ContinuousOn (fun x : ℂ => (x + sgn i * rt (x ^ 2 - 4)) / 2) sheetDomain := by
    intro x hx
    have h : ContinuousAt (fun x : ℂ => rt (x ^ 2 - 4)) x :=
      ContinuousAt.comp (f := fun x : ℂ => x ^ 2 - 4) (continuousAt_rt (z := x ^ 2 - 4) hx)
        (by fun_prop)
    exact ((continuousAt_id.add (continuousAt_const.mul h)).div_const 2).continuousWithinAt
  exact continuous_coe.comp_continuousOn h

/-- The two sheets over a generic `x` are the two roots of `z² - xz + 1`; their product is `1`. -/
theorem gaussSheet_mul {x : ℂ} (i : Fin 2) :
    (x + sgn i * rt (x ^ 2 - 4)) / 2 * ((x - sgn i * rt (x ^ 2 - 4)) / 2) = 1 := by
  linear_combination (-(rt (x ^ 2 - 4) ^ 2) / 4) * sgn_sq i - (1 / 4 : ℂ) * rt_sq (x ^ 2 - 4)

theorem injective_gaussSheet {x : ℂ} (hx : x ∈ sheetDomain) :
    Function.Injective fun i => gaussSheet i x := by
  intro i j h
  simp only [gaussSheet, coe_eq_coe] at h
  apply sgn_injective
  apply mul_right_cancel₀ (rt_ne_zero (sq_sub_four_ne_zero hx))
  linear_combination 2 * h

/-- The branch points of `x = z + 1/z` on `ℂP¹` are exactly `z = 1` and `z = -1`; the poles `0`,
`∞` are not branch points. -/
theorem isBranchPoint_gX_iff (p : OnePoint ℂ) :
    IsBranchPoint gX p ↔ p = ((1 : ℂ) : OnePoint ℂ) ∨ p = ((-1 : ℂ) : OnePoint ℂ) := by
  constructor
  · rintro ⟨hx, hd⟩
    obtain ⟨a, ha, rfl⟩ := (analyticAt_gX_chart_iff p).1 hx
    rw [gX_comp_coe, extChartAt_coe_apply, (hasDerivAt_add_inv ha).deriv] at hd
    have h2 : a * a = 1 := by
      have h' : (a ^ 2)⁻¹ = 1 := by linear_combination -hd
      rw [inv_eq_one] at h'
      rwa [← sq]
    rcases mul_self_eq_one_iff.1 h2 with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · refine ⟨?_, ?_⟩
      · rw [gX_comp_coe, extChartAt_coe_apply]
        exact analyticAt_add_inv one_ne_zero
      · rw [gX_comp_coe, extChartAt_coe_apply, (hasDerivAt_add_inv one_ne_zero).deriv]
        norm_num
    · refine ⟨?_, ?_⟩
      · rw [gX_comp_coe, extChartAt_coe_apply]
        exact analyticAt_add_inv (by norm_num)
      · rw [gX_comp_coe, extChartAt_coe_apply, (hasDerivAt_add_inv (by norm_num)).deriv]
        norm_num

/-- The zeros of `dx` are simple: `d²x/dz² = 2/z³ = ±2` at `z = ±1`. -/
theorem simple_branchPoint_gX (p : OnePoint ℂ) (hp : IsBranchPoint gX p) :
    deriv (deriv (gX ∘ (extChartAt 𝓘(ℂ) p).symm)) (extChartAt 𝓘(ℂ) p p) ≠ 0 := by
  rcases (isBranchPoint_gX_iff p).1 hp with rfl | rfl
  · rw [gX_comp_coe, extChartAt_coe_apply]
    exact deriv_deriv_add_inv_ne_zero one_ne_zero
  · rw [gX_comp_coe, extChartAt_coe_apply]
    exact deriv_deriv_add_inv_ne_zero (by norm_num)

/-- `y` is holomorphic at the branch points. -/
theorem analyticAt_gY_of_isBranchPoint (p : OnePoint ℂ) (hp : IsBranchPoint gX p) :
    AnalyticAt ℂ (gY ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) := by
  rcases (isBranchPoint_gX_iff p).1 hp with rfl | rfl
  · rw [gY_comp_coe, extChartAt_coe_apply]
    exact analyticAt_sub_inv_div one_ne_zero
  · rw [gY_comp_coe, extChartAt_coe_apply]
    exact analyticAt_sub_inv_div (by norm_num)

/-- `dy = (1 + z⁻²)/2 dz = dz ≠ 0` at `z = ±1`: `y` is a square root of `x ∓ 2` there. -/
theorem deriv_gY_ne_zero_of_isBranchPoint (p : OnePoint ℂ) (hp : IsBranchPoint gX p) :
    deriv (gY ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) ≠ 0 := by
  rcases (isBranchPoint_gX_iff p).1 hp with rfl | rfl
  · rw [gY_comp_coe, extChartAt_coe_apply, (hasDerivAt_sub_inv_div one_ne_zero).deriv]
    norm_num
  · rw [gY_comp_coe, extChartAt_coe_apply, (hasDerivAt_sub_inv_div (by norm_num)).deriv]
    norm_num

/-- The classical spectral curve of the Gaussian matrix model on the Riemann sphere `ℂP¹`
(Eynard–Orantin §10.1.2, Eqs. (10-10)–(10-12), the one-cut curve `y² = x²/4 - 1`; the definition
is §3, Eqs. (3-1)–(3-2)): `x = z + 1/z`, `y = (z - 1/z)/2`, both meromorphic (simple poles at `0`
and `∞`), on the irreducible conic `E = x² - 4y² - 4` (Eisenstein at `y - i`), with two simple
branch points `z = ±1` (`x(±1) = ±2`), at which `y` is holomorphic with `dy = dz ≠ 0`, and
`(x, y)` injective off `{0, ∞}` (`z = x/2 + y`). Non-degenerate: a compact connected carrier,
degree `2` in each variable, two branch points.
Catalogue: qt-def-spectral-curve-2. -/
def gaussianClassicalCurve_prepWitness : ClassicalSpectralCurve (OnePoint ℂ) where
  x := gX
  y := gY
  meromorphicAt_x := meromorphicAt_gX
  meromorphicAt_y := meromorphicAt_gY
  E := gaussE
  irreducible_E := irreducible_gaussE
  eval_E := fun p hx _ => by
    obtain ⟨a, ha, rfl⟩ := (analyticAt_gX_chart_iff p).1 hx
    rw [eval_gaussE, gX_coe, gY_coe]
    linear_combination 4 * mul_inv_cancel₀ ha
  simple_branchPoint := simple_branchPoint_gX
  analyticAt_y_of_isBranchPoint := analyticAt_gY_of_isBranchPoint
  deriv_y_ne_zero_of_isBranchPoint := deriv_gY_ne_zero_of_isBranchPoint
  exists_finite_injOn := injOn_gXY

/-- The branch values are `x(±1) = ±2`. -/
theorem gaussianClassicalCurve_prepWitness_x_one :
    gaussianClassicalCurve_prepWitness.x ((1 : ℂ) : OnePoint ℂ) = 2 := by
  show gX ((1 : ℂ) : OnePoint ℂ) = 2
  rw [gX_coe]
  norm_num

/-- `y² = x²/4 - 1` on the finite points. -/
theorem gaussianClassicalCurve_prepWitness_sq (z : ℂ) (hz : z ≠ 0) :
    gaussianClassicalCurve_prepWitness.y (z : OnePoint ℂ) ^ 2 =
      gaussianClassicalCurve_prepWitness.x (z : OnePoint ℂ) ^ 2 / 4 - 1 := by
  show gY (z : OnePoint ℂ) ^ 2 = gX (z : OnePoint ℂ) ^ 2 / 4 - 1
  rw [gX_coe, gY_coe]
  linear_combination (-1 : ℂ) * mul_inv_cancel₀ hz

/-- The sheets exhaust the fibre of `x` over a generic value (the poles `0`, `∞` lie over `∞`). -/
theorem mem_xFibre_gX_iff {x : ℂ} (p : OnePoint ℂ) :
    p ∈ xFibre gX x ↔ ∃ i, gaussSheet i x = p := by
  constructor
  · rintro ⟨hp, hpx⟩
    obtain ⟨a, ha, rfl⟩ := (analyticAt_gX_chart_iff p).1 hp
    rw [gX_coe] at hpx
    have hq : (a - (x + sgn 0 * rt (x ^ 2 - 4)) / 2) *
        (a - (x + sgn 1 * rt (x ^ 2 - 4)) / 2) = 0 := by
      simp only [sgn, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination a * hpx - mul_inv_cancel₀ ha - (1 / 4 : ℂ) * rt_sq (x ^ 2 - 4)
    rcases mul_eq_zero.1 hq with h0 | h1
    · exact ⟨0, by rw [gaussSheet, coe_eq_coe]; exact (sub_eq_zero.1 h0).symm⟩
    · exact ⟨1, by rw [gaussSheet, coe_eq_coe]; exact (sub_eq_zero.1 h1).symm⟩
  · rintro ⟨i, rfl⟩
    have hm := gaussSheet_mul (x := x) i
    refine ⟨?_, ?_⟩
    · rw [gaussSheet, gX_comp_coe, extChartAt_coe_apply]
      exact analyticAt_add_inv (left_ne_zero_of_mul_eq_one hm)
    · rw [gaussSheet, gX_coe, ← eq_inv_of_mul_eq_one_right hm]
      ring

/-- The two `x`-sheets of the Gaussian curve `x = z + 1/z` on `ℂP¹` (Eynard–Orantin §3.1.1,
Eq. (3-3), read on the Gaussian curve of §10.1.2): over the dense open set of `x` with `x² - 4`
off the closed negative real axis, the continuous branches `p_0(x) = (x + √(x² - 4))/2`,
`p_1(x) = (x - √(x² - 4))/2` (principal square root), distinct, exhausting the fibre
`{z : z + 1/z = x}` (the poles `0`, `∞` lie over `x = ∞`). Non-degenerate: `2` sheets of the
curve's own `x`.
Catalogue: qt-def-sheets-of-the-spectral-curve. -/
def gaussianSheets_prepWitness : SheetLabelling gX 2 where
  domain := sheetDomain
  isOpen_domain := isOpen_sheetDomain
  dense_domain := dense_sheetDomain
  sheet := gaussSheet
  continuousOn_sheet := continuousOn_gaussSheet
  injective_sheet := fun _ hx => injective_gaussSheet hx
  mem_xFibre_iff := fun _ _ => mem_xFibre_gX_iff

/-- The sheet labelling is one of the spectral curve's own `x`. -/
theorem gaussianSheets_prepWitness_x :
    gaussianClassicalCurve_prepWitness.x = gX := rfl

/-- Over `x = 5/2` the first sheet is `z = 2` (the other is `z = 1/2`). -/
theorem gaussianSheets_prepWitness_sheet_zero :
    gaussianSheets_prepWitness.sheet 0 (5 / 2) = ((2 : ℂ) : OnePoint ℂ) := by
  show (((5 / 2 + sgn 0 * rt ((5 / 2) ^ 2 - 4)) / 2 : ℂ) : OnePoint ℂ) = _
  have h : rt ((5 / 2 : ℂ) ^ 2 - 4) = 3 / 2 := by
    rw [show ((5 / 2 : ℂ) ^ 2 - 4) = (3 / 2) ^ 2 by norm_num]
    exact Complex.sq_cpow_two_inv (by norm_num)
  rw [h, coe_eq_coe]
  simp [sgn]
  norm_num

/-- `U(s) = s/2 + √(1 + s²/4)`, the root of `u² - su - 1 = 0` with `U(0) = 1`. -/
def bU (s : ℂ) : ℂ := s / 2 + rt (1 + s ^ 2 / 4)

theorem bU_mul (s : ℂ) : bU s * (rt (1 + s ^ 2 / 4) - s / 2) = 1 := by
  rw [bU]
  linear_combination rt_sq (1 + s ^ 2 / 4)

theorem bU_ne_zero (s : ℂ) : bU s ≠ 0 := left_ne_zero_of_mul_eq_one (bU_mul s)

theorem bU_inv (s : ℂ) : (bU s)⁻¹ = rt (1 + s ^ 2 / 4) - s / 2 :=
  inv_eq_of_mul_eq_one_right (bU_mul s)

/-- `U(s) - 1/U(s) = s`. -/
theorem bU_sub_inv (s : ℂ) : bU s - (bU s)⁻¹ = s := by
  rw [bU_inv, bU]
  ring

theorem bU_zero : bU 0 = 1 := by simp [bU, rt]

/-- `U² + 1 = 2U√(1 + s²/4)`. -/
theorem bU_sq_add_one (s : ℂ) : bU s ^ 2 + 1 = 2 * bU s * rt (1 + s ^ 2 / 4) := by
  rw [bU]
  linear_combination (-1 : ℂ) * rt_sq (1 + s ^ 2 / 4)

theorem bU_sq_add_one_ne_zero {s : ℂ} (hs : 1 + s ^ 2 / 4 ∈ slitPlane) : bU s ^ 2 + 1 ≠ 0 := by
  rw [bU_sq_add_one]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (bU_ne_zero s)) (rt_ne_zero (slitPlane_ne_zero hs))

theorem rt_one : rt 1 = 1 := by simp [rt]

/-- The principal square root has positive real part on the slit plane. -/
theorem re_rt_pos {w : ℂ} (hw : w ∈ slitPlane) : 0 < (rt w).re := by
  rw [rt, cpow_inv_two_re]
  apply Real.sqrt_pos.2
  rcases mem_slitPlane_iff.1 hw with h | h
  · have := norm_nonneg w
    linarith
  · have h1 := Complex.abs_re_lt_norm.2 h
    have h2 := neg_abs_le w.re
    linarith

/-- `√(u²) = u` when `Re u > 0`. -/
theorem rt_sq_of_re_pos {u : ℂ} (h : 0 < u.re) : rt (u ^ 2) = u := sq_cpow_two_inv h

theorem sq_mem_slitPlane {u : ℂ} (h : 0 < u.re) : u ^ 2 ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_cases him : u.im = 0
  · left
    have : (u ^ 2).re = u.re * u.re := by simp [sq, him]
    rw [this]
    positivity
  · right
    have : (u ^ 2).im = 2 * u.re * u.im := by
      simp [sq]
      ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero two_ne_zero h.ne') him

theorem re_one_add_sq_div_four (s : ℂ) :
    (1 + s ^ 2 / 4).re = 1 + (s.re ^ 2 - s.im ^ 2) / 4 := by
  simp [sq]

theorem sq_norm_eq (s : ℂ) : ‖s‖ ^ 2 = s.re ^ 2 + s.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

theorem re_one_add_sq_pos {s : ℂ} (hs : ‖s‖ < 1) : 0 < (1 + s ^ 2 / 4).re := by
  rw [re_one_add_sq_div_four]
  have h := sq_norm_eq s
  nlinarith [norm_nonneg s, sq_nonneg s.re, sq_nonneg s.im]

theorem one_add_sq_mem_slitPlane {s : ℂ} (hs : ‖s‖ < 1) : 1 + s ^ 2 / 4 ∈ slitPlane :=
  mem_slitPlane_iff.2 (Or.inl (re_one_add_sq_pos hs))

/-- On the unit disc `U` has positive real part (it is the root near `1`). -/
theorem re_bU_pos {s : ℂ} (hs : ‖s‖ < 1) : 0 < (bU s).re := by
  have hn : 1 - ‖s‖ ^ 2 / 4 ≤ ‖1 + s ^ 2 / 4‖ := by
    have h1 : ‖(1 : ℂ)‖ ≤ ‖1 + s ^ 2 / 4‖ + ‖s ^ 2 / 4‖ := by
      calc ‖(1 : ℂ)‖ = ‖(1 + s ^ 2 / 4) - s ^ 2 / 4‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
    have h2 : ‖s ^ 2 / 4‖ = ‖s‖ ^ 2 / 4 := by simp [norm_pow]
    rw [h2, norm_one] at h1
    linarith
  have hsq := sq_norm_eq s
  have hre := re_one_add_sq_div_four s
  have key : |s.re / 2| < √((‖1 + s ^ 2 / 4‖ + (1 + s ^ 2 / 4).re) / 2) := by
    apply Real.lt_sqrt_of_sq_lt
    rw [sq_abs]
    nlinarith [norm_nonneg s, sq_nonneg s.re, sq_nonneg s.im]
  have hs2 : (bU s).re = s.re / 2 + √((‖1 + s ^ 2 / 4‖ + (1 + s ^ 2 / 4).re) / 2) := by
    rw [bU, add_re, rt, cpow_inv_two_re]
    simp
  rw [hs2]
  linarith [neg_abs_le (s.re / 2)]

/-- `U(t - 1/t) = t` when `Re t > 0`. -/
theorem bU_sub_inv_of_re_pos {t : ℂ} (ht : 0 < t.re) : bU (t - t⁻¹) = t := by
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp at ht
  have hre : 0 < ((t + t⁻¹) / 2).re := by
    have hn : 0 < normSq t := normSq_pos.2 ht0
    simp only [div_ofNat_re, add_re, inv_re]
    positivity
  have h1 : 1 + (t - t⁻¹) ^ 2 / 4 = ((t + t⁻¹) / 2) ^ 2 := by
    field_simp
    ring
  rw [bU, h1, rt_sq_of_re_pos hre]
  ring

theorem analyticAt_bU {s : ℂ} (hs : 1 + s ^ 2 / 4 ∈ slitPlane) : AnalyticAt ℂ bU s := by
  have h : AnalyticAt ℂ (fun s : ℂ => rt (1 + s ^ 2 / 4)) s :=
    (analyticAt_const.add ((analyticAt_id.pow 2).div_const)).cpow analyticAt_const hs
  exact (analyticAt_id.div_const).add h

/-- `U' = U²/(U² + 1)`, from `U - 1/U = s`. -/
theorem hasDerivAt_bU {s : ℂ} (hs : 1 + s ^ 2 / 4 ∈ slitPlane) :
    HasDerivAt bU (bU s ^ 2 / (bU s ^ 2 + 1)) s := by
  have hd := (analyticAt_bU hs).differentiableAt.hasDerivAt
  have h1 := hd.sub (hd.inv (bU_ne_zero s))
  have h2 : bU - bU⁻¹ = fun y => y := funext fun y => bU_sub_inv y
  rw [h2] at h1
  have h3 := h1.unique (hasDerivAt_id' s)
  have ha := bU_ne_zero s
  have ha1 := bU_sq_add_one_ne_zero hs
  have e : deriv bU s - -deriv bU s / bU s ^ 2 = deriv bU s * (bU s ^ 2 + 1) / bU s ^ 2 := by
    field_simp
    ring
  rw [e, div_eq_one_iff_eq (pow_ne_zero 2 ha)] at h3
  have hD : deriv bU s = bU s ^ 2 / (bU s ^ 2 + 1) := by
    rw [eq_div_iff ha1]
    exact h3
  rw [← hD]
  exact hd

/-- The derivative of `ζ ↦ εU(ζ/c)²`. -/
theorem hasDerivAt_branchInv (ε c : ℂ) {z : ℂ} (hs : 1 + (z / c) ^ 2 / 4 ∈ slitPlane) :
    HasDerivAt (fun w => ε * bU (w / c) ^ 2)
      (ε * (2 * bU (z / c) * (bU (z / c) ^ 2 / (bU (z / c) ^ 2 + 1) * c⁻¹))) z := by
  have h1 : HasDerivAt (fun w => bU (w / c)) (bU (z / c) ^ 2 / (bU (z / c) ^ 2 + 1) * c⁻¹) z := by
    have := (hasDerivAt_bU hs).comp z ((hasDerivAt_id' z).div_const c)
    rw [one_div] at this
    exact this
  exact ((h1.pow 2).const_mul ε).congr_deriv (by norm_num)

theorem analyticAt_sqrtPart (ε : ℂ) {z : ℂ} (hz : ε * z ∈ slitPlane) :
    AnalyticAt ℂ (fun z => rt (ε * z) - (rt (ε * z))⁻¹) z := by
  have h : AnalyticAt ℂ (fun z => rt (ε * z)) z :=
    (analyticAt_const.mul analyticAt_id).cpow analyticAt_const hz
  exact h.sub (h.inv (rt_ne_zero (slitPlane_ne_zero hz)))

theorem analyticAt_branchInv (ε c : ℂ) {ζ : ℂ} (hζ : ‖ζ / c‖ < 1) :
    AnalyticAt ℂ (fun ζ => ε * bU (ζ / c) ^ 2) ζ := by
  have h1 : AnalyticAt ℂ (fun ζ : ℂ => ζ / c) ζ := analyticAt_id.div_const
  have h2 : AnalyticAt ℂ (fun ζ => bU (ζ / c)) ζ :=
    (analyticAt_bU (one_add_sq_mem_slitPlane hζ)).comp (f := fun ζ : ℂ => ζ / c) h1
  exact analyticAt_const.mul (h2.pow 2)

/-- The chart `ζ = c (√(εz) - 1/√(εz))` on `ℂ`, from a neighbourhood of `z = ε` onto the disc
`|ζ| < |c|`, with inverse `ζ ↦ εU(ζ/c)²`; for `ε² = 1`, `c² = εr` it is the square-root chart of
`r (z + 1/z)` at `z = ε`. -/
def sqrtChart (ε c : ℂ) (hε : ε ^ 2 = 1) (hc : c ≠ 0) : OpenPartialHomeomorph ℂ ℂ where
  toFun z := c * (rt (ε * z) - (rt (ε * z))⁻¹)
  invFun ζ := ε * bU (ζ / c) ^ 2
  source := {z | ε * z ∈ slitPlane} ∩ (fun z => rt (ε * z) - (rt (ε * z))⁻¹) ⁻¹' {w | ‖w‖ < 1}
  target := {ζ | ‖ζ / c‖ < 1}
  map_source' z hz := by
    show ‖c * (rt (ε * z) - (rt (ε * z))⁻¹) / c‖ < 1
    rw [mul_div_cancel_left₀ _ hc]
    exact hz.2
  map_target' ζ hζ := by
    have hre := re_bU_pos (show ‖ζ / c‖ < 1 from hζ)
    have he : ε * (ε * bU (ζ / c) ^ 2) = bU (ζ / c) ^ 2 := by
      rw [← mul_assoc, ← sq, hε, one_mul]
    refine ⟨?_, ?_⟩
    · show ε * (ε * bU (ζ / c) ^ 2) ∈ slitPlane
      rw [he]
      exact sq_mem_slitPlane hre
    · show ‖rt (ε * (ε * bU (ζ / c) ^ 2)) - (rt (ε * (ε * bU (ζ / c) ^ 2)))⁻¹‖ < 1
      rw [he, rt_sq_of_re_pos hre, bU_sub_inv]
      exact hζ
  left_inv' z hz := by
    have ht := re_rt_pos hz.1
    show ε * bU (c * (rt (ε * z) - (rt (ε * z))⁻¹) / c) ^ 2 = z
    rw [mul_div_cancel_left₀ _ hc, bU_sub_inv_of_re_pos ht, rt_sq, ← mul_assoc, ← sq, hε,
      one_mul]
  right_inv' ζ hζ := by
    have hre := re_bU_pos (show ‖ζ / c‖ < 1 from hζ)
    show c * (rt (ε * (ε * bU (ζ / c) ^ 2)) - (rt (ε * (ε * bU (ζ / c) ^ 2)))⁻¹) = ζ
    rw [← mul_assoc ε ε, ← sq, hε, one_mul, rt_sq_of_re_pos hre, bU_sub_inv,
      mul_div_cancel₀ _ hc]
  open_source := by
    refine ContinuousOn.isOpen_inter_preimage ?_
      (isOpen_slitPlane.preimage (continuous_const.mul continuous_id))
      (isOpen_lt continuous_norm continuous_const)
    exact fun z hz => (analyticAt_sqrtPart ε hz).continuousAt.continuousWithinAt
  open_target := isOpen_lt (continuous_norm.comp (continuous_id.div_const c)) continuous_const
  continuousOn_toFun := fun z hz =>
    (analyticAt_const.mul (analyticAt_sqrtPart ε hz.1)).continuousAt.continuousWithinAt
  continuousOn_invFun := fun ζ hζ =>
    (analyticAt_branchInv ε c (show ‖ζ / c‖ < 1 from hζ)).continuousAt.continuousWithinAt

theorem sqrtChart_symm_apply (ε c : ℂ) (hε : ε ^ 2 = 1) (hc : c ≠ 0) (ζ : ℂ) :
    (sqrtChart ε c hε hc).symm ζ = ε * bU (ζ / c) ^ 2 := rfl

/-- The square-root chart is a holomorphic change of coordinates on `ℂ`. -/
theorem sqrtChart_mem_groupoid (ε c : ℂ) (hε : ε ^ 2 = 1) (hc : c ≠ 0) :
    sqrtChart ε c hε hc ∈ contDiffGroupoid ⊤ 𝓘(ℂ) := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.comp_id, Function.id_comp, Set.preimage_id, Set.range_id, Set.inter_univ]
  refine ⟨?_, ?_⟩
  · have h : AnalyticOn ℂ (sqrtChart ε c hε hc) (sqrtChart ε c hε hc).source := fun z hz =>
      (analyticAt_const.mul (analyticAt_sqrtPart ε hz.1)).analyticWithinAt
    exact h.contDiffOn (sqrtChart ε c hε hc).open_source.uniqueDiffOn
  · have h : AnalyticOn ℂ (sqrtChart ε c hε hc).symm (sqrtChart ε c hε hc).target :=
      fun ζ hζ => (analyticAt_branchInv ε c (show ‖ζ / c‖ < 1 from hζ)).analyticWithinAt
    exact h.contDiffOn (sqrtChart ε c hε hc).open_target.uniqueDiffOn

/-- A chart of `ℂP¹` followed by a holomorphic change of coordinates is a holomorphic chart. -/
theorem trans_mem_maximalAtlas {e : OpenPartialHomeomorph (OnePoint ℂ) ℂ}
    {f : OpenPartialHomeomorph ℂ ℂ} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ⊤ (OnePoint ℂ))
    (hf : f ∈ contDiffGroupoid ⊤ 𝓘(ℂ)) :
    e.trans f ∈ IsManifold.maximalAtlas 𝓘(ℂ) ⊤ (OnePoint ℂ) := by
  refine mem_maximalAtlas_iff.2 fun e' he' => ?_
  obtain ⟨h1, h2⟩ := mem_maximalAtlas_iff.1 he e' he'
  refine ⟨?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc]
    exact (contDiffGroupoid ⊤ 𝓘(ℂ)).trans ((contDiffGroupoid ⊤ 𝓘(ℂ)).symm hf) h1
  · rw [← OpenPartialHomeomorph.trans_assoc]
    exact (contDiffGroupoid ⊤ 𝓘(ℂ)).trans h2 hf

/-- `r(z + 1/z) = r(ε + 1/ε) + c²(t - 1/t)²` when `z = εt²`, `c² = εr`, `ε² = 1`. -/
theorem gauss_eq_sq_aux {m r ε c z t : ℂ} (hε : ε ^ 2 = 1) (hcr : c ^ 2 = ε * r)
    (ht : t ^ 2 = ε * z) (ht0 : t ≠ 0) :
    m + r * (z + z⁻¹) = m + r * (ε + ε⁻¹) + (c * (t - t⁻¹)) ^ 2 := by
  have hεi : ε⁻¹ = ε := inv_eq_of_mul_eq_one_right (by rw [← sq, hε])
  have hz : z = ε * t ^ 2 := by rw [ht, ← mul_assoc, ← sq, hε, one_mul]
  have hzi : z⁻¹ = ε * t⁻¹ ^ 2 := by rw [hz, mul_inv, hεi, inv_pow]
  have htt : t * t⁻¹ = 1 := mul_inv_cancel₀ ht0
  rw [hzi, hεi, hz]
  linear_combination (-(t - t⁻¹) ^ 2) * hcr + (2 * ε * r) * htt

section AffineCurvePlumbing

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]

theorem analyticAt_const_add_mul_iff {f : ℂ → ℂ} {z : ℂ} (m : ℂ) {r : ℂ} (hr : r ≠ 0) :
    AnalyticAt ℂ (fun w => m + r * f w) z ↔ AnalyticAt ℂ f z := by
  refine ⟨fun h => ?_, fun h => analyticAt_const.add (analyticAt_const.mul h)⟩
  have h' : AnalyticAt ℂ (fun w => r⁻¹ * ((m + r * f w) - m)) z :=
    analyticAt_const.mul (h.sub analyticAt_const)
  refine h'.congr (Filter.Eventually.of_forall fun w => ?_)
  simp only
  rw [add_sub_cancel_left, inv_mul_cancel_left₀ hr]

theorem deriv_const_add_mul (f : ℂ → ℂ) (m r z : ℂ) :
    deriv (fun w => m + r * f w) z = r * deriv f z := by
  rw [deriv_const_add]
  exact congrFun (deriv_const_mul_field' r) z

theorem deriv_deriv_const_add_mul (f : ℂ → ℂ) (m r z : ℂ) :
    deriv (deriv fun w => m + r * f w) z = r * deriv (deriv f) z := by
  have : deriv (fun w => m + r * f w) = fun w => r * deriv f w :=
    funext fun w => deriv_const_add_mul f m r w
  rw [this]
  exact congrFun (deriv_const_mul_field' r) z

theorem comp_const_add_mul (f : Y → ℂ) (m r : ℂ) (p : Y) :
    (fun q => m + r * f q) ∘ (extChartAt 𝓘(ℂ) p).symm =
      fun w => m + r * (f ∘ (extChartAt 𝓘(ℂ) p).symm) w := rfl

end AffineCurvePlumbing

/-- The substitution `E(x, y) ↦ E((x - m)/r, y)`. -/
def affineSubst (m r : ℂ) : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.aeval
    ![MvPolynomial.C r⁻¹ * (MvPolynomial.X 0 - MvPolynomial.C m), MvPolynomial.X 1]

/-- Its inverse `E(x, y) ↦ E(rx + m, y)`. -/
def affineSubstInv (m r : ℂ) : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.aeval ![MvPolynomial.C r * MvPolynomial.X 0 + MvPolynomial.C m, MvPolynomial.X 1]

/-- The substitution is an automorphism of `ℂ[x, y]` (`r ≠ 0`). -/
def affineSubstEquiv (m : ℂ) {r : ℂ} (hr : r ≠ 0) :
    MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  AlgEquiv.ofAlgHom (affineSubst m r) (affineSubstInv m r)
    (MvPolynomial.algHom_ext fun i => by
      fin_cases i
      · simp only [affineSubst, affineSubstInv, AlgHom.comp_apply, MvPolynomial.aeval_X,
          AlgHom.coe_id, id_eq]
        simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, map_add, map_mul,
          MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq]
        rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hr, map_one, one_mul, sub_add_cancel]
      · simp [affineSubst, affineSubstInv])
    (MvPolynomial.algHom_ext fun i => by
      fin_cases i
      · simp only [affineSubst, affineSubstInv, AlgHom.comp_apply, MvPolynomial.aeval_X,
          AlgHom.coe_id, id_eq]
        simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, map_sub, map_mul,
          MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq]
        rw [add_sub_cancel_right, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hr, map_one, one_mul]
      · simp [affineSubst, affineSubstInv])

theorem eval_affineSubst (m : ℂ) {r : ℂ} (hr : r ≠ 0) (a b : ℂ) (E : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.eval ![m + r * a, b] (affineSubst m r E) = MvPolynomial.eval ![a, b] E := by
  have h1 : MvPolynomial.eval ![m + r * a, b] (affineSubst m r E) =
      ((MvPolynomial.aeval ![m + r * a, b]).comp (affineSubst m r)) E := rfl
  rw [h1, affineSubst, MvPolynomial.comp_aeval]
  have hf : (fun i => MvPolynomial.aeval ![m + r * a, b]
      (![MvPolynomial.C r⁻¹ * (MvPolynomial.X 0 - MvPolynomial.C m), MvPolynomial.X 1] i)) =
      ![a, b] := by
    funext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, map_mul, map_sub,
        MvPolynomial.aeval_C, MvPolynomial.aeval_X, Algebra.algebraMap_self, RingHom.id_apply]
      rw [add_sub_cancel_left, inv_mul_cancel_left₀ hr]
    · simp
  rw [hf]
  rfl

/-- The Bergman kernel `dz dz'/(z - z')²` of the Riemann sphere, as its coefficient in the charts
at its two points: `1/(z - z')²` at two finite points, `-1` when exactly one point is `∞`
(`dz/(z - b)² = -dw/(1 - bw)²` in `w = 1/z`), junk `0` at `(∞, ∞)`. -/
def sphereB (p q : OnePoint ℂ) : ℂ :=
  p.elim (q.elim 0 fun _ => -1) fun a => q.elim (-1) fun b => ((a - b) ^ 2)⁻¹

@[simp] theorem sphereB_coe_coe (a b : ℂ) :
    sphereB (a : OnePoint ℂ) (b : OnePoint ℂ) = ((a - b) ^ 2)⁻¹ := rfl

@[simp] theorem sphereB_infty_coe (b : ℂ) : sphereB ∞ (b : OnePoint ℂ) = -1 := rfl

@[simp] theorem sphereB_coe_infty (a : ℂ) : sphereB (a : OnePoint ℂ) ∞ = -1 := rfl

theorem extChartAt_coe_coe (a b : ℂ) :
    extChartAt 𝓘(ℂ) (a : OnePoint ℂ) (b : OnePoint ℂ) = b := rfl

theorem affine_invCoordSymm (w : ℂ) : affine (invCoordSymm w) = w⁻¹ := by
  by_cases hw : w = 0
  · rw [hw, invCoordSymm_zero, affine_infty, inv_zero]
  · rw [invCoordSymm_of_ne hw, affine_coe]

theorem invCoord_invCoordSymm (w : ℂ) : invCoord (invCoordSymm w) = w := by
  by_cases hw : w = 0
  · rw [hw, invCoordSymm_zero, invCoord_infty]
  · rw [invCoordSymm_of_ne hw, invCoord_coe, inv_inv]

/-- The removable part of the Bergman kernel in the square-root charts, in terms of
`a = U(ζ/c)`, `b = U(ζ'/c)`. -/
def bergG (a b c : ℂ) : ℂ :=
  -(((a * b + 1) ^ 2 + (a + b) ^ 2) * a ^ 2 * b ^ 2) /
    (c ^ 2 * (a + b) ^ 2 * (a * b + 1) ^ 2 * (a ^ 2 + 1) * (b ^ 2 + 1))

theorem analyticAt_bergG {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {A B C : E → ℂ}
    {x : E} (hA : AnalyticAt ℂ A x) (hB : AnalyticAt ℂ B x) (hC : AnalyticAt ℂ C x)
    (hA1 : A x = 1) (hB1 : B x = 1) (hC0 : C x ≠ 0) :
    AnalyticAt ℂ (fun u => bergG (A u) (B u) (C u)) x := by
  unfold bergG
  refine AnalyticAt.div (by fun_prop) (by fun_prop) ?_
  rw [hA1, hB1]
  norm_num
  exact hC0

/-- `dz dz'/(z - z')²` read in the chart `ζ = c(u - 1/u)`, `z = εu²`, is
`dζ dζ'/(ζ - ζ')² + bergG(u, u', c) dζ dζ'`. -/
theorem bergman_identity (a b c ε z w : ℂ) (hε : ε ^ 2 = 1) (hc : c ≠ 0) (ha : a ≠ 0)
    (hb : b ≠ 0) (hz : c * (a - a⁻¹) = z) (hw : c * (b - b⁻¹) = w) (hzw : z ≠ w)
    (hab : a + b ≠ 0) (habo : a * b + 1 ≠ 0) (ha1 : a ^ 2 + 1 ≠ 0) (hb1 : b ^ 2 + 1 ≠ 0) :
    ((ε * a ^ 2 - ε * b ^ 2) ^ 2)⁻¹ * (ε * (2 * a * (a ^ 2 / (a ^ 2 + 1) * c⁻¹))) *
        (ε * (2 * b * (b ^ 2 / (b ^ 2 + 1) * c⁻¹))) =
      ((z - w) ^ 2)⁻¹ + bergG a b c := by
  subst hz hw
  have hab' : a - b ≠ 0 := by
    intro h
    apply hzw
    rw [sub_eq_zero.1 h]
  have hsq : a ^ 2 - b ^ 2 ≠ 0 := by
    have : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
    rw [this]
    exact mul_ne_zero hab' hab
  have e1 : (ε * a ^ 2 - ε * b ^ 2) ^ 2 = (a ^ 2 - b ^ 2) ^ 2 := by
    linear_combination (a ^ 2 - b ^ 2) ^ 2 * hε
  have e2 : c * (a - a⁻¹) - c * (b - b⁻¹) = c * (a - b) * (a * b + 1) / (a * b) := by
    field_simp
    ring
  rw [e1, e2]
  have e3 : ε * (2 * a * (a ^ 2 / (a ^ 2 + 1) * c⁻¹)) * (ε * (2 * b * (b ^ 2 / (b ^ 2 + 1) * c⁻¹)))
      = (2 * a * (a ^ 2 / (a ^ 2 + 1) * c⁻¹)) * (2 * b * (b ^ 2 / (b ^ 2 + 1) * c⁻¹)) := by
    linear_combination (2 * a * (a ^ 2 / (a ^ 2 + 1) * c⁻¹)) *
      (2 * b * (b ^ 2 / (b ^ 2 + 1) * c⁻¹)) * hε
  rw [mul_assoc, e3]
  unfold bergG
  field_simp
  ring

/-- `r = (v₀ - v₁)/4`, the half-distance of the branch values over `2`. -/
def gaussR (v : Fin 2 → ℂ) : ℂ := (v 0 - v 1) / 4

/-- `m = (v₀ + v₁)/2`, the midpoint of the branch values. -/
def gaussM (v : Fin 2 → ℂ) : ℂ := (v 0 + v 1) / 2

/-- The base: branch values with `(v₀ - v₁)/4` off the closed negative real axis (so that `√r`
is holomorphic in `v`); it contains `(2, -2)`. -/
def gaussBase : Set (Fin 2 → ℂ) := gaussR ⁻¹' slitPlane

theorem continuous_gaussR : Continuous gaussR := by
  unfold gaussR
  fun_prop

theorem analyticAt_gaussR (v : Fin 2 → ℂ) : AnalyticAt ℂ gaussR v := by
  have h0 : AnalyticAt ℂ (fun v : Fin 2 → ℂ => v 0) v :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).analyticAt v
  have h1 : AnalyticAt ℂ (fun v : Fin 2 → ℂ => v 1) v :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).analyticAt v
  exact (h0.sub h1).div_const

/-- `r` on the base, `1` (junk) off it. -/
def gaussR' (v : Fin 2 → ℂ) : ℂ := by
  classical exact if gaussR v ∈ slitPlane then gaussR v else 1

theorem gaussR'_mem (v : Fin 2 → ℂ) : gaussR' v ∈ slitPlane := by
  unfold gaussR'
  split_ifs with h
  · exact h
  · exact one_mem_slitPlane

theorem gaussR'_ne_zero (v : Fin 2 → ℂ) : gaussR' v ≠ 0 := slitPlane_ne_zero (gaussR'_mem v)

/-- The branch points `z = 1`, `z = -1`. -/
def epsB : Fin 2 → ℂ := ![1, -1]

/-- `c₀ = √r`, `c₁ = i√r`, so that `c_i² = ε_i r`. -/
def gaussC (r : ℂ) (i : Fin 2) : ℂ := ![1, I] i * rt r

theorem epsB_sq (i : Fin 2) : epsB i ^ 2 = 1 := by
  fin_cases i <;> simp [epsB]

theorem epsB_injective : Function.Injective epsB := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [epsB] at h)

theorem gaussC_sq (r : ℂ) (i : Fin 2) : gaussC r i ^ 2 = epsB i * r := by
  rw [gaussC, mul_pow, rt_sq]
  fin_cases i <;> simp [epsB]

theorem gaussC_ne_zero {r : ℂ} (hr : r ≠ 0) (i : Fin 2) : gaussC r i ≠ 0 :=
  mul_ne_zero (by fin_cases i <;> simp) (rt_ne_zero hr)

/-- The square-root chart of `x = m + r(z + 1/z)` on `ℂP¹` at the branch point `z = ε`
(`ε = ±1`): `ζ = c(√(εz) - 1/√(εz))` with `c² = εr`, so that `x = x(ε) + ζ²`. -/
def gaussBranchChart (m : ℂ) {r ε c : ℂ} (hε : ε ^ 2 = 1) (hc : c ≠ 0) (hcr : c ^ 2 = ε * r) :
    SimpleBranchChart (fun p : OnePoint ℂ => m + r * gX p) ((ε : ℂ) : OnePoint ℂ) where
  chart := affineChart.trans (sqrtChart ε c hε hc)
  mem_maximalAtlas := trans_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas ((0 : ℂ) : OnePoint ℂ)) (sqrtChart_mem_groupoid ε c hε hc)
  mem_source := by
    have h1 : ε * ε = 1 := by rw [← sq, hε]
    refine ⟨Set.mem_compl_singleton_iff.2 (coe_ne_infty ε), ?_, ?_⟩
    · show ε * ε ∈ slitPlane
      rw [h1]
      exact one_mem_slitPlane
    · show ‖rt (ε * ε) - (rt (ε * ε))⁻¹‖ < 1
      rw [h1, rt_one]
      simp
  map_base := by
    have h1 : ε * ε = 1 := by rw [← sq, hε]
    show c * (rt (ε * ε) - (rt (ε * ε))⁻¹) = 0
    rw [h1, rt_one]
    simp
  neg_mem_target z hz := by
    rw [OpenPartialHomeomorph.trans_target] at hz ⊢
    refine ⟨?_, Set.mem_univ _⟩
    show ‖-z / c‖ < 1
    rw [neg_div, norm_neg]
    exact hz.1
  eq_sq q hq := by
    rw [OpenPartialHomeomorph.trans_source] at hq
    obtain ⟨z, rfl⟩ := ne_infty_iff_exists.1 (Set.mem_compl_singleton_iff.1 hq.1)
    have hz : ε * z ∈ slitPlane := hq.2.1
    show m + r * gX z = m + r * gX ε + (c * (rt (ε * z) - (rt (ε * z))⁻¹)) ^ 2
    rw [gX_coe, gX_coe]
    exact gauss_eq_sq_aux hε hcr (rt_sq _) (rt_ne_zero (slitPlane_ne_zero hz))

theorem gaussBranchChart_symm_apply (m : ℂ) {r ε c : ℂ} (hε : ε ^ 2 = 1) (hc : c ≠ 0)
    (hcr : c ^ 2 = ε * r) (ζ : ℂ) :
    (gaussBranchChart m hε hc hcr).chart.symm ζ = ((ε * bU (ζ / c) ^ 2 : ℂ) : OnePoint ℂ) :=
  rfl

section AffineCurve

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]

theorem isBranchPoint_const_add_mul_iff (f : Y → ℂ) (m : ℂ) {r : ℂ} (hr : r ≠ 0) (p : Y) :
    IsBranchPoint (fun q => m + r * f q) p ↔ IsBranchPoint f p := by
  unfold IsBranchPoint
  rw [comp_const_add_mul, analyticAt_const_add_mul_iff m hr, deriv_const_add_mul, mul_eq_zero,
    or_iff_right hr]

variable [IsManifold 𝓘(ℂ) ⊤ Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]

/-- The classical spectral curve `(m + r x, y)` obtained from `(x, y)` by an affine change of `x`
(`r ≠ 0`), with plane equation `E((x - m)/r, y)`. -/
def affineCurve (C : ClassicalSpectralCurve Y) (m : ℂ) {r : ℂ} (hr : r ≠ 0) :
    ClassicalSpectralCurve Y where
  x := fun p => m + r * C.x p
  y := C.y
  meromorphicAt_x := fun p =>
    (MeromorphicAt.const m _).add ((MeromorphicAt.const r _).mul (C.meromorphicAt_x p))
  meromorphicAt_y := C.meromorphicAt_y
  E := affineSubst m r C.E
  irreducible_E := (MulEquiv.irreducible_iff (affineSubstEquiv m hr)).2 C.irreducible_E
  eval_E := fun p hx hy => by
    show MvPolynomial.eval ![m + r * C.x p, C.y p] (affineSubst m r C.E) = 0
    rw [eval_affineSubst m hr]
    exact C.eval_E p ((analyticAt_const_add_mul_iff m hr).1 hx) hy
  simple_branchPoint := fun p hp => by
    rw [comp_const_add_mul, deriv_deriv_const_add_mul]
    exact mul_ne_zero hr
      (C.simple_branchPoint p ((isBranchPoint_const_add_mul_iff C.x m hr p).1 hp))
  analyticAt_y_of_isBranchPoint := fun p hp =>
    C.analyticAt_y_of_isBranchPoint p ((isBranchPoint_const_add_mul_iff C.x m hr p).1 hp)
  deriv_y_ne_zero_of_isBranchPoint := fun p hp =>
    C.deriv_y_ne_zero_of_isBranchPoint p ((isBranchPoint_const_add_mul_iff C.x m hr p).1 hp)
  exists_finite_injOn := by
    obtain ⟨s, hs, hinj⟩ := C.exists_finite_injOn
    refine ⟨s, hs, fun p hp q hq h => hinj hp hq ?_⟩
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨mul_left_cancel₀ hr (add_left_cancel h.1), h.2⟩

end AffineCurve

theorem chartCoeff_coe (η : OnePoint ℂ → ℂ) (a z : ℂ) :
    chartCoeff η (a : OnePoint ℂ) z = η (z : OnePoint ℂ) := by
  show η (z : OnePoint ℂ) * deriv (fun w : ℂ => w) z = η (z : OnePoint ℂ)
  rw [deriv_id'', mul_one]

theorem chartCoeff_infty_of_ne (η : OnePoint ℂ → ℂ) {w : ℂ} (hw : w ≠ 0) :
    chartCoeff η ∞ w = η ((w⁻¹ : ℂ) : OnePoint ℂ) * -(w ^ 2)⁻¹ := by
  show η (invCoordSymm w) * deriv (extChartAt 𝓘(ℂ) (invCoordSymm w) ∘ invCoordSymm) w = _
  rw [invCoordSymm_of_ne hw]
  show η _ * deriv (fun w' => affine (invCoordSymm w')) w = _
  simp_rw [affine_invCoordSymm]
  rw [deriv_inv]

theorem chartCoeff_infty_zero (η : OnePoint ℂ → ℂ) : chartCoeff η ∞ 0 = η ∞ := by
  show η (invCoordSymm 0) * deriv (extChartAt 𝓘(ℂ) (invCoordSymm 0) ∘ invCoordSymm) 0 = η ∞
  rw [invCoordSymm_zero]
  show η ∞ * deriv (fun w' => invCoord (invCoordSymm w')) 0 = η ∞
  simp_rw [invCoord_invCoordSymm]
  rw [deriv_id'', mul_one]

/-- `dz dz'/(z - z')²` is the Bergman kernel of `ℂP¹` (genus `0`: no cycles to normalise on). -/
theorem isBergmanKernel_sphereB :
    IsBergmanKernel (Fin.elim0 : Fin 0 → ℝ → OnePoint ℂ) sphereB := by
  intro q
  refine ⟨?_, ?_, fun i => i.elim0⟩
  · intro p hpq
    induction q using OnePoint.rec with
    | infty =>
      obtain ⟨a, rfl⟩ := ne_infty_iff_exists.1 hpq
      have : chartCoeff (sphereB · ∞) (a : OnePoint ℂ) = fun _ => -1 :=
        funext fun z => chartCoeff_coe _ a z
      rw [this]
      exact analyticAt_const
    | coe b =>
      induction p using OnePoint.rec with
      | infty =>
        show AnalyticAt ℂ (chartCoeff (sphereB · b) ∞) 0
        have hc : ContinuousAt (fun w : ℂ => 1 - b * w) 0 := by fun_prop
        have hev : (fun w : ℂ => -((1 - b * w) ^ 2)⁻¹) =ᶠ[𝓝 0] chartCoeff (sphereB · b) ∞ := by
          filter_upwards [hc.eventually_ne (by simp : (1 : ℂ) - b * 0 ≠ 0)] with w hw
          by_cases h0 : w = 0
          · subst h0
            rw [chartCoeff_infty_zero]
            simp
          · rw [chartCoeff_infty_of_ne _ h0, sphereB_coe_coe]
            have h1 : w⁻¹ - b = (1 - b * w) / w := by
              field_simp
            rw [h1]
            field_simp
        refine AnalyticAt.congr ?_ hev
        exact (((analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).pow 2).inv
          (by simp)).neg
      | coe a =>
        have hab : a - b ≠ 0 := sub_ne_zero.2 fun h => hpq (by rw [h])
        have : chartCoeff (sphereB · b) (a : OnePoint ℂ) = fun z => ((z - b) ^ 2)⁻¹ :=
          funext fun z => chartCoeff_coe _ a z
        rw [this, extChartAt_coe_apply]
        exact ((analyticAt_id.sub analyticAt_const).pow 2).inv (pow_ne_zero 2 hab)
  · induction q using OnePoint.rec with
    | infty =>
      refine ⟨fun _ => 0, analyticAt_const, ?_⟩
      rw [extChartAt_infty_apply]
      filter_upwards [self_mem_nhdsWithin] with w hw
      rw [chartCoeff_infty_of_ne _ hw, sphereB_coe_infty, sub_zero, add_zero]
      ring
    | coe b =>
      refine ⟨fun _ => 0, analyticAt_const, Filter.Eventually.of_forall fun z => ?_⟩
      rw [chartCoeff_coe, sphereB_coe_coe, extChartAt_coe_apply, add_zero]

/-- The curve at `v`: `x_v = (v₀ + v₁)/2 + ((v₀ - v₁)/4)(z + 1/z)`, `y = (z - 1/z)/2`. -/
def gaussCurve (v : Fin 2 → ℂ) : ClassicalSpectralCurve (OnePoint ℂ) :=
  affineCurve gaussianClassicalCurve_prepWitness (gaussM v) (gaussR'_ne_zero v)

/-- The square-root chart of `x_v` at `z = ε_i`. -/
def gaussChart (v : Fin 2 → ℂ) (i : Fin 2) :
    SimpleBranchChart (gaussCurve v).x ((epsB i : ℂ) : OnePoint ℂ) :=
  gaussBranchChart (gaussM v) (epsB_sq i) (gaussC_ne_zero (gaussR'_ne_zero v) i) (gaussC_sq _ i)

theorem gaussChart_symm_apply (v : Fin 2 → ℂ) (i : Fin 2) (ζ : ℂ) :
    (gaussChart v i).chart.symm ζ =
      ((epsB i * bU (ζ / gaussC (gaussR' v) i) ^ 2 : ℂ) : OnePoint ℂ) := rfl

/-- The holomorphic dependence of the Bergman kernel on the branch values, in the square-root
charts: `B - dζ dζ'/(ζ - ζ')² = bergG(U(ζ/c), U(ζ'/c), c) dζ dζ'`, `c = c_i(v)`. -/
theorem gauss_analyticAt_bergman (v₀ : Fin 2 → ℂ) (hv₀ : v₀ ∈ gaussBase) (i : Fin 2) :
    ∃ h : (Fin 2 → ℂ) × ℂ × ℂ → ℂ, AnalyticAt ℂ h (v₀, 0, 0) ∧
      ∀ᶠ u in 𝓝 (v₀, (0 : ℂ), (0 : ℂ)), u.2.1 ≠ u.2.2 →
        sphereB ((gaussChart u.1 i).chart.symm u.2.1) ((gaussChart u.1 i).chart.symm u.2.2) *
            deriv (fun w => extChartAt 𝓘(ℂ) ((gaussChart u.1 i).chart.symm u.2.1)
              ((gaussChart u.1 i).chart.symm w)) u.2.1 *
            deriv (fun w => extChartAt 𝓘(ℂ) ((gaussChart u.1 i).chart.symm u.2.2)
              ((gaussChart u.1 i).chart.symm w)) u.2.2 =
          ((u.2.1 - u.2.2) ^ 2)⁻¹ + h u := by
  have hr0 : gaussR v₀ ∈ slitPlane := hv₀
  have hcA : AnalyticAt ℂ (fun v => gaussC (gaussR v) i) v₀ :=
    analyticAt_const.mul ((analyticAt_gaussR v₀).cpow analyticAt_const hr0)
  have hc0 : gaussC (gaussR v₀) i ≠ 0 := gaussC_ne_zero (slitPlane_ne_zero hr0) i
  have hcA'' : AnalyticAt ℂ ((fun v => gaussC (gaussR v) i) ∘
      (fun u : (Fin 2 → ℂ) × ℂ × ℂ => u.1)) (v₀, 0, 0) := hcA.comp analyticAt_fst
  have hcA' : AnalyticAt ℂ (fun u : (Fin 2 → ℂ) × ℂ × ℂ => gaussC (gaussR u.1) i)
      (v₀, 0, 0) := hcA''
  have hsA : AnalyticAt ℂ (fun u : (Fin 2 → ℂ) × ℂ × ℂ => u.2.1 / gaussC (gaussR u.1) i)
      (v₀, 0, 0) := (analyticAt_fst.comp analyticAt_snd).div hcA' hc0
  have hsB : AnalyticAt ℂ (fun u : (Fin 2 → ℂ) × ℂ × ℂ => u.2.2 / gaussC (gaussR u.1) i)
      (v₀, 0, 0) := (analyticAt_snd.comp analyticAt_snd).div hcA' hc0
  have h0 : (1 : ℂ) + 0 ^ 2 / 4 ∈ slitPlane := by simp
  have hA : AnalyticAt ℂ (fun u : (Fin 2 → ℂ) × ℂ × ℂ => bU (u.2.1 / gaussC (gaussR u.1) i))
      (v₀, 0, 0) := (analyticAt_bU h0).comp_of_eq hsA (by simp)
  have hB : AnalyticAt ℂ (fun u : (Fin 2 → ℂ) × ℂ × ℂ => bU (u.2.2 / gaussC (gaussR u.1) i))
      (v₀, 0, 0) := (analyticAt_bU h0).comp_of_eq hsB (by simp)
  have hA1 : bU ((0 : ℂ) / gaussC (gaussR v₀) i) = 1 := by rw [zero_div, bU_zero]
  refine ⟨fun u => bergG (bU (u.2.1 / gaussC (gaussR u.1) i))
    (bU (u.2.2 / gaussC (gaussR u.1) i)) (gaussC (gaussR u.1) i),
    analyticAt_bergG hA hB hcA' hA1 hA1 hc0, ?_⟩
  have hbase : ∀ᶠ u in 𝓝 (v₀, (0 : ℂ), (0 : ℂ)), u.1 ∈ gaussBase :=
    continuousAt_fst.preimage_mem_nhds
      ((isOpen_slitPlane.preimage continuous_gaussR).mem_nhds hv₀)
  have hs1 : ∀ᶠ u in 𝓝 (v₀, (0 : ℂ), (0 : ℂ)), ‖u.2.1 / gaussC (gaussR u.1) i‖ < 1 :=
    hsA.continuousAt.norm.eventually_lt continuousAt_const (by simp)
  have hs2 : ∀ᶠ u in 𝓝 (v₀, (0 : ℂ), (0 : ℂ)), ‖u.2.2 / gaussC (gaussR u.1) i‖ < 1 :=
    hsB.continuousAt.norm.eventually_lt continuousAt_const (by simp)
  have h4 : ∀ᶠ u in 𝓝 (v₀, (0 : ℂ), (0 : ℂ)),
      bU (u.2.1 / gaussC (gaussR u.1) i) * bU (u.2.2 / gaussC (gaussR u.1) i) + 1 ≠ 0 :=
    ((hA.mul hB).add analyticAt_const).continuousAt.eventually_ne (by
      show bU ((0 : ℂ) / gaussC (gaussR v₀) i) * bU ((0 : ℂ) / gaussC (gaussR v₀) i) + 1 ≠ 0
      rw [hA1]
      norm_num)
  have h5 : ∀ᶠ u in 𝓝 (v₀, (0 : ℂ), (0 : ℂ)),
      bU (u.2.1 / gaussC (gaussR u.1) i) + bU (u.2.2 / gaussC (gaussR u.1) i) ≠ 0 :=
    (hA.add hB).continuousAt.eventually_ne (by
      show bU ((0 : ℂ) / gaussC (gaussR v₀) i) + bU ((0 : ℂ) / gaussC (gaussR v₀) i) ≠ 0
      rw [hA1]
      norm_num)
  filter_upwards [hbase, hs1, hs2, h4, h5] with u hu hu1 hu2 hu4 hu5 hne
  simp only [gaussChart_symm_apply, extChartAt_coe_coe]
  have hr' : gaussR' u.1 = gaussR u.1 := if_pos hu
  rw [hr', sphereB_coe_coe,
    (hasDerivAt_branchInv (epsB i) _ (one_add_sq_mem_slitPlane hu1)).deriv,
    (hasDerivAt_branchInv (epsB i) _ (one_add_sq_mem_slitPlane hu2)).deriv]
  have hc : gaussC (gaussR u.1) i ≠ 0 := gaussC_ne_zero (slitPlane_ne_zero hu) i
  exact bergman_identity _ _ _ _ _ _ (epsB_sq i) hc (bU_ne_zero _) (bU_ne_zero _)
    (by rw [bU_sub_inv, mul_div_cancel₀ _ hc]) (by rw [bU_sub_inv, mul_div_cancel₀ _ hc]) hne
    hu5 hu4 (bU_sq_add_one_ne_zero (one_add_sq_mem_slitPlane hu1))
    (bU_sq_add_one_ne_zero (one_add_sq_mem_slitPlane hu2))

/-- The Gaussian family of Eynard–Orantin §3.1.11 (Eq. (3-39)) over the branch values
`v = (v₀, v₁)`: on the Riemann sphere `ℂP¹` (genus `0`, so no `A`-cycles),
`x_v = (v₀ + v₁)/2 + ((v₀ - v₁)/4)(z + 1/z)`, `y = (z - 1/z)/2`, the two simple branch points
`z = ±1` with `x_v(±1) = v₀, v₁`, their square-root charts `ζ = c(√(±z) - 1/√(±z))` (`c = √r`,
`i√r`, `r = (v₀ - v₁)/4`), and the sphere's Bergman kernel `dz dz'/(z - z')²`, whose regular part
`bergG` in those charts is jointly analytic in `(v, ζ, ζ')`. Base: `(v₀ - v₁)/4` off the closed
negative real axis (contains `(2, -2)`, the Gaussian curve `y² = x²/4 - 1`). Non-degenerate:
`n = 2` branch values varying over a nonempty open set of `ℂ²`.
Catalogue: qt-def-bergman-tau-function. -/
def gaussianFamily_prepWitness : BranchValueFamily 2 0 (fun _ : Fin 2 → ℂ => OnePoint ℂ) where
  base := gaussBase
  isOpen_base := isOpen_slitPlane.preimage continuous_gaussR
  curve := gaussCurve
  cycles := fun _ =>
    { cycleA := Fin.elim0
      continuous_cycleA := fun i => i.elim0
      contMDiffOn_cycleA := fun i => i.elim0
      cycleA_zero := fun i => i.elim0
      form := Fin.elim0
      isFirstKind_form := fun i => i.elim0
      exists_eventuallyEq_sum_of_isFirstKind := fun η hη => ⟨Fin.elim0, by
        simp only [Fin.sum_univ_zero]
        set F : ℂ → ℂ := fun z => η z with hFdef
        have hloc : ∀ z, MeromorphicAt F z ∧ 0 ≤ meromorphicOrderAt F z := fun z => by
          have h1 := hη.1 (z : OnePoint ℂ)
          have h2 := hη.2 (z : OnePoint ℂ)
          rw [show chartCoeff η (z : OnePoint ℂ) = F from funext fun w => chartCoeff_coe η z w,
            extChartAt_coe_apply] at h1 h2
          exact ⟨h1, h2⟩
        have hM : MeromorphicOn F univ := fun z _ => (hloc z).1
        set G := toMeromorphicNFOn F univ
        have hFG : F =ᶠ[Filter.codiscrete ℂ] G := toMeromorphicNFOn_eqOn_codiscrete hM
        have hG : Differentiable ℂ G := fun z => by
          have hnf := meromorphicNFOn_toMeromorphicNFOn F univ (mem_univ z)
          refine (hnf.meromorphicOrderAt_nonneg_iff_analyticAt.1 ?_).differentiableAt
          rw [meromorphicOrderAt_toMeromorphicNFOn hM (mem_univ z)]
          exact (hloc z).2
        have hev : ∀ z, F =ᶠ[𝓝[≠] z] G := fun z => by
          have h := mem_codiscrete.1 hFG z
          rwa [disjoint_principal_right, compl_compl] at h
        have htend : ∀ z, Tendsto F (𝓝[≠] z) (𝓝 (G z)) := fun z =>
          ((hG z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (hev z).symm
        have hi1 := hη.1 (∞ : OnePoint ℂ)
        have hi2 := hη.2 (∞ : OnePoint ℂ)
        rw [extChartAt_infty_apply] at hi1 hi2
        set H := toMeromorphicNFAt (chartCoeff η ∞) 0
        have hH : AnalyticAt ℂ H 0 :=
          (hi1.meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt).1 hi2
        have hU : ∀ᶠ w in 𝓝 (0 : ℂ), AnalyticAt ℂ H w ∧
            (w ≠ 0 → chartCoeff η ∞ w = H w) := by
          have h := hi1.eq_nhdsNE_toMeromorphicNFAt
          rw [EventuallyEq, eventually_nhdsWithin_iff] at h
          filter_upwards [hH.eventually_analyticAt, h] with w hw1 hw2
          exact ⟨hw1, fun hw => hw2 hw⟩
        obtain ⟨U, hUsub, hUo, hU0⟩ := mem_nhds_iff.1 hU
        set S : Set ℂ := {0}ᶜ ∩ Inv.inv ⁻¹' U
        have hSo : IsOpen S :=
          continuousOn_inv₀.isOpen_inter_preimage isOpen_compl_singleton hUo
        set K : ℂ → ℂ := fun s => -(H s⁻¹ * s⁻¹ ^ 2)
        have hFK : ∀ z ∈ S, F =ᶠ[𝓝 z] K := fun z hz => by
          filter_upwards [hSo.mem_nhds hz] with s hs
          have hs0 : s ≠ 0 := hs.1
          have h := (hUsub hs.2).2 (inv_ne_zero hs0)
          rw [chartCoeff_infty_of_ne η (inv_ne_zero hs0), inv_inv] at h
          simp only [hFdef, K, ← h]
          field_simp
        have hKc : ∀ z ∈ S, ContinuousAt K z := fun z hz => by
          have hz0 : z ≠ 0 := hz.1
          have hHz : ContinuousAt H z⁻¹ := (hUsub hz.2).1.continuousAt
          exact ((hHz.comp (continuousAt_inv₀ hz0)).mul ((continuousAt_inv₀ hz0).pow 2)).neg
        have hGK : ∀ z ∈ S, G z = K z := fun z hz => by
          have h1 : Tendsto F (𝓝[≠] z) (𝓝 (K z)) :=
            ((hKc z hz).tendsto.mono_left nhdsWithin_le_nhds).congr'
              ((hFK z hz).filter_mono nhdsWithin_le_nhds).symm
          exact tendsto_nhds_unique (htend z) h1
        have hSb : ∀ᶠ z in Bornology.cobounded ℂ, z ∈ S := by
          filter_upwards [Bornology.eventually_ne_cobounded (0 : ℂ),
            Filter.tendsto_inv₀_cobounded.eventually (hUo.mem_nhds hU0)] with z h1 h2
          exact ⟨h1, h2⟩
        have hKt : Tendsto K (Bornology.cobounded ℂ) (𝓝 0) := by
          have h1 : Tendsto (fun s : ℂ => H s⁻¹) (Bornology.cobounded ℂ) (𝓝 (H 0)) :=
            hH.continuousAt.tendsto.comp Filter.tendsto_inv₀_cobounded
          have h2 : Tendsto (fun s : ℂ => s⁻¹ ^ 2) (Bornology.cobounded ℂ) (𝓝 (0 ^ 2)) :=
            Filter.tendsto_inv₀_cobounded.pow 2
          rw [show (0 : ℂ) = -(H 0 * 0 ^ 2) by simp]
          exact (h1.mul h2).neg
        have hGt : Tendsto G (cocompact ℂ) (𝓝 0) := by
          rw [← Metric.cobounded_eq_cocompact]
          refine hKt.congr' ?_
          filter_upwards [hSb] with z hz
          exact (hGK z hz).symm
        have hG0 : ∀ z, G z = 0 := fun z =>
          Differentiable.apply_eq_of_tendsto_cocompact hG z hGt
        refine mem_codiscrete.2 fun x => ?_
        rw [disjoint_principal_right, compl_compl]
        induction x using OnePoint.rec with
        | infty =>
          show ∀ᶠ y in 𝓝[≠] (∞ : OnePoint ℂ), η y = 0
          rw [nhdsNE_infty_eq, Filter.coclosedCompact_eq_cocompact,
            ← Metric.cobounded_eq_cocompact, Filter.eventually_map]
          filter_upwards [hSb] with z hz
          show F z = 0
          rw [(hFK z hz).eq_of_nhds, ← hGK z hz, hG0]
        | coe z =>
          have hFz : ∀ᶠ s in 𝓝[≠] z, F s = 0 := by
            filter_upwards [hev z] with s hs
            rw [hs, hG0]
          have hs : ∀ᶠ y in 𝓝[≠] (z : OnePoint ℂ), y ≠ ∞ :=
            nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds (coe_ne_infty z))
          have hte : Tendsto affine (𝓝[≠] (z : OnePoint ℂ)) (𝓝[≠] z) := by
            refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
            · exact (affineChart.continuousAt (show (z : OnePoint ℂ) ∈ affineChart.source from
                coe_ne_infty z)).tendsto.mono_left nhdsWithin_le_nhds
            · filter_upwards [hs, self_mem_nhdsWithin] with y hy hne
              obtain ⟨w, rfl⟩ := ne_infty_iff_exists.1 hy
              intro h
              change w = z at h
              subst h
              exact hne (Set.mem_singleton _)
          filter_upwards [hte.eventually hFz, hs] with y hy hys
          obtain ⟨w, rfl⟩ := ne_infty_iff_exists.1 hys
          exact hy⟩
      integralAlong_cycleA := fun i => i.elim0 }
  bergman := fun _ => sphereB
  isBergmanKernel := fun _ _ => isBergmanKernel_sphereB
  branchPoint := fun _ i => ((epsB i : ℂ) : OnePoint ℂ)
  injective_branchPoint := fun _ _ _ _ h => epsB_injective (OnePoint.coe_eq_coe.1 h)
  isBranchPoint_iff := fun v _ p => by
    show IsBranchPoint (fun q => gaussM v + gaussR' v * gX q) p ↔ _
    rw [isBranchPoint_const_add_mul_iff gX _ (gaussR'_ne_zero v), isBranchPoint_gX_iff]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
  branchChart := gaussChart
  x_branchPoint := fun v hv i => by
    show gaussM v + gaussR' v * gX (epsB i : ℂ) = v i
    rw [gaussR', if_pos (show gaussR v ∈ slitPlane from hv), gX_coe]
    fin_cases i <;> simp [gaussM, gaussR, epsB] <;> ring
  analyticAt_bergman := gauss_analyticAt_bergman

/-- `(2, -2)` lies in the base (the Gaussian curve `y² = x²/4 - 1`). -/
theorem gaussianFamily_prepWitness_mem_base :
    ![(2 : ℂ), -2] ∈ gaussianFamily_prepWitness.base := by
  show gaussR ![(2 : ℂ), -2] ∈ slitPlane
  rw [gaussR]
  norm_num

end Gaussian

end TopologicalRecursion.BergmanKernelSanity

namespace TopologicalRecursion.BergmanKernelSanity

/-- The doubled segment `t ↦ 2t` from `0` to `2`, a path distinct from `seg`. -/
def dblSeg : ℝ → ℂ := fun t => 2 * t

theorem dblSeg_ne_seg : dblSeg ≠ seg := by
  intro h
  have h1 := congrFun h 1
  norm_num [dblSeg, seg] at h1

/-- With `A_0 = seg`, `B_0 = dblSeg` and `τ = (3)`, the cycle `B̄_0 = B_0 - 3 A_0` has
coefficient `1` on `dblSeg` and `-3` on `seg`; the fallback `0` (and `B̄_0 = B_0`, forgetting the
`τ`-correction) is ruled out.
Catalogue: qt-def-modified-cycles-with-parameter-kappa. -/
theorem modifiedCycleB_oracle :
    modifiedCycleB (fun _ : Fin 1 => seg) (fun _ : Fin 1 => dblSeg) !![(3 : ℂ)] 0 dblSeg = 1 ∧
      modifiedCycleB (fun _ : Fin 1 => seg) (fun _ : Fin 1 => dblSeg) !![(3 : ℂ)] 0 seg = -3 := by
  have h := dblSeg_ne_seg
  simp [modifiedCycleB, h, h.symm]

/-- Test (negative direction): over the Gaussian family, whose base contains `(2, -2)`, the
function `0` is not a Bergman tau function; this rules out the junk value ⸤always True⸥.
Catalogue: qt-def-bergman-tau-function. -/
theorem not_isBergmanTau_gaussian_zero :
    ¬ BranchValueFamily.IsBergmanTau Gaussian.gaussianFamily_prepWitness 0 :=
  not_isBergmanTau_zero _ ⟨_, Gaussian.gaussianFamily_prepWitness_mem_base⟩

end TopologicalRecursion.BergmanKernelSanity

namespace TopologicalRecursion.BergmanKernelSanity

/-- Along a constant path every one-form integrates to `0` (the path has zero velocity). -/
theorem integralAlong_const_path {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (η : X → ℂ) (p : X) : integralAlong η (fun _ : ℝ => p) = 0 := by
  simp [integralAlong, Function.comp_def]

/-- A normalised `A`-cycle is never a constant loop: along a constant loop every period is `0`,
while `∮_{A_i} du_i = 1`.
Catalogue: qt-def-bergman-kernel. -/
theorem aNormalisedCycles_cycleA_ne_const {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    {g : ℕ} (C : ANormalisedCycles X g) (i : Fin g) (p : X) : C.cycleA i ≠ fun _ => p := by
  intro h
  have h1 := C.integralAlong_cycleA i i
  rw [h, integralAlong_const_path, if_pos rfl] at h1
  exact zero_ne_one h1

/-- A separating example: no family on the Riemann sphere has `g = 1` with its `A`-cycle the
constant loop at `∞` (a family whose kernel would be normalised on an empty condition). If
the cycles did not carry their forms, the Gaussian family re-read in this way would be such a
family.
Catalogue: qt-def-bergman-tau-function. -/
theorem not_exists_family_const_cycleA :
    ¬ ∃ F : BranchValueFamily 2 1 (fun _ : Fin 2 → ℂ => OnePoint ℂ),
      ∀ v, (F.cycles v).cycleA 0 = fun _ => (OnePoint.infty : OnePoint ℂ) := by
  rintro ⟨F, hF⟩
  exact aNormalisedCycles_cycleA_ne_const (F.cycles 0) 0 _ (hF 0)

/-- The genus-0 family, degenerate for the cycles, satisfies the structure: the
Gaussian family on the Riemann sphere (genus `0`, no cycles, the spanning of the holomorphic
forms by Liouville), over a base containing `(2, -2)`.
Catalogue: qt-def-bergman-tau-function. -/
theorem exists_family_base_nonempty :
    ∃ F : BranchValueFamily 2 0 (fun _ : Fin 2 → ℂ => OnePoint ℂ), F.base.Nonempty :=
  ⟨Gaussian.gaussianFamily_prepWitness, _, Gaussian.gaussianFamily_prepWitness_mem_base⟩

/-- The kernel of a family is normalised on the family's own cycles: `∮_{A_i} B(·, q) = 0` for
every `q` off `A_i`, at every point `v` of the base.
Catalogue: qt-def-bergman-tau-function. -/
theorem integralAlong_bergman_cycleA {n g : ℕ} {Y : (Fin n → ℂ) → Type*}
    [∀ v, TopologicalSpace (Y v)] [∀ v, ChartedSpace ℂ (Y v)] [∀ v, IsManifold 𝓘(ℂ) ω (Y v)]
    [∀ v, T2Space (Y v)] [∀ v, CompactSpace (Y v)] [∀ v, ConnectedSpace (Y v)]
    (F : BranchValueFamily n g Y) {v : Fin n → ℂ} (hv : v ∈ F.base) (q : Y v) (i : Fin g)
    (hq : q ∉ (F.cycles v).cycleA i '' Set.Icc 0 1) :
    integralAlong (F.bergman v · q) ((F.cycles v).cycleA i) = 0 :=
  (F.isBergmanKernel v hv q).2.2 i hq

/-! ### Normalised `A`-cycles are half of a symplectic basis -/

section Surface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {g : ℕ}

/-- Holomorphic forms that agree off a discrete set are equal. -/
theorem eq_of_eventuallyEq_codiscrete {η ζ : X → ℂ} (hη : IsHolomorphicForm η)
    (hζ : IsHolomorphicForm ζ) (h : η =ᶠ[codiscrete X] ζ) : η = ζ := by
  funext p
  have h1 : η =ᶠ[𝓝[≠] p] ζ := by
    have := mem_codiscrete.1 h p
    rwa [disjoint_principal_right, compl_compl] at this
  have h2 := (StableMappingClass.Moduli.tendsto_chartAt_symm_punctured p).eventually h1
  have h3 : chartCoeff η p =ᶠ[𝓝[≠] (chartAt ℂ p p)] chartCoeff ζ p :=
    h2.mono fun z hz => congrArg (· * _) hz
  have h4 := ((hη p).frequently_eq_iff_eventually_eq (hζ p)).1 h3.frequently
  rw [← chartCoeff_self η p, ← chartCoeff_self ζ p]
  exact h4.self_of_nhds

variable [RiemannSurface X] [CompactSpace X] [ConnectedSpace X]

/-- **The `A`-half of a symplectic basis of cycles**, with the dual forms, is a system of normalised
`A`-cycles. -/
theorem exists_aNormalisedCycles {A B : Fin g → ℝ → X} {η : Fin g → X → ℂ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (h : IsPeriodData A B η τ) :
    ∃ C : ANormalisedCycles X g, C.cycleA = A ∧ C.form = η := by
  have hA := fun i => (h.isMarking.contMDiff i).1
  refine ⟨⟨A, fun i => (hA i).continuous, fun i => (hA i).contMDiffOn,
    fun i => by simpa using ((h.isMarking.periodic i).1 0).symm,
    ⟨B, FurtherTheory.Marking.isCanonicalLoopSystem h.isMarking⟩, η,
    fun i => ⟨fun p => (h.holomorphic i p).meromorphicAt,
      fun p => (h.holomorphic i p).meromorphicOrderAt_nonneg⟩, fun ζ hζ => ?_, h.periodA⟩, rfl, rfl⟩
  obtain ⟨F, hF, hFa⟩ := ComplementaryLemmas.BranchedCover.exists_eventuallyEq_of_isFirstKind hζ
  have hg := FurtherTheory.Marking.finrank_eq h.isMarking
  have key : F = ∑ i, integralAlong F (A i) • η i :=
    FurtherTheory.RiemannRelations.eq_of_integralAlong_eq hg
      (FurtherTheory.Marking.isCanonicalLoopSystem h.isMarking) hFa
      (FurtherTheory.Marking.isHolomorphicForm_sum h.holomorphic _) fun j => by
        rw [FurtherTheory.Marking.integralAlong_sum h.holomorphic _ (hA j)]
        simp [h.periodA]
  refine ⟨fun i => integralAlong F (A i), hF.mono fun p hp => ?_⟩
  rw [← hp]
  simpa using congrFun key p

/-- Conversely normalised `A`-cycles are half of a symplectic basis. -/
theorem exists_isMarking (C : ANormalisedCycles X g) : ∃ B, IsMarking C.cycleA B := by
  obtain ⟨B, hB⟩ := C.exists_cycleB
  refine ⟨B, FurtherTheory.Marking.isMarking_iff.2 ⟨hB, ?_⟩⟩
  choose F hF hFa using fun i =>
    ComplementaryLemmas.BranchedCover.exists_eventuallyEq_of_isFirstKind (C.isFirstKind_form i)
  have hper : ∀ (c : Fin g → ℂ) j, integralAlong (∑ i, c i • F i) (C.cycleA j) = c j :=
      fun c j => by
    rw [FurtherTheory.Marking.integralAlong_sum hFa c (hB.isSimpleLoop_A j).contMDiff]
    simp [ComplementaryLemmas.BranchedCover.integralAlong_congr_codiscrete (hF _) (hB.isSimpleLoop_A j),
      C.integralAlong_cycleA]
  refine FurtherTheory.Marking.finrank_eq_of_basis hFa fun f hf => ?_
  obtain ⟨c, hc⟩ := C.exists_eventuallyEq_sum_of_isFirstKind f
    ⟨fun p => (hf p).meromorphicAt, fun p => (hf p).meromorphicOrderAt_nonneg⟩
  have hfc : f = ∑ i, c i • F i := eq_of_eventuallyEq_codiscrete hf
    (FurtherTheory.Marking.isHolomorphicForm_sum hFa c) (by
      filter_upwards [hc, eventually_all.2 hF] with p hp hq
      simp [hp, hq])
  exact ⟨c, hfc, fun d hd => funext fun j => by rw [← hper d j, ← hper c j, ← hfc, ← hd]⟩

/-- **The Bergman kernel is symmetric** at points off the cycles. -/
theorem bergman_symm (C : ANormalisedCycles X g) {K : X → X → ℂ} (hK : IsBergmanKernel C.cycleA K)
    {p q : X} (hpq : p ≠ q) (hp : ∀ i, p ∉ range (C.cycleA i))
    (hq : ∀ i, q ∉ range (C.cycleA i)) : K p q = K q p := by
  obtain ⟨B, hB⟩ := exists_isMarking C
  obtain ⟨N, hN⟩ := FurtherTheory.Marking.exists_isNormalised hB
  have hA : ∀ i, C.cycleA i '' Icc 0 1 = range (C.cycleA i) := fun i => by
    simpa using (hB.periodic i).1.image_Icc one_pos 0
  have key : ∀ {p q}, p ≠ q → (∀ i, q ∉ range (C.cycleA i)) → K p q = N p q := fun {p q} hpq hq => by
    rw [hN.symm p q]
    refine FurtherTheory.RiemannRelations.eq_of_hasDoublePole (FurtherTheory.Marking.finrank_eq hB)
      (FurtherTheory.Marking.isCanonicalLoopSystem hB) (c := 1) (w := (K · q)) ⟨(hK q).1, ?_⟩
      (FurtherTheory.Marking.hasDoublePole hN q) (fun i t h => hq i ⟨t, h⟩) (fun i => ?_) hpq
    · simpa only [one_div] using (hK q).2.1
    · rw [(hK q).2.2 i (hA i ▸ hq i), hN.integralAlong_eq_zero i q (hq i)]
  rw [key hpq hq, key hpq.symm hp, hN.symm]

end Surface

/-- The ovals `A₀`, `A₁` of a real curve of genus two are normalised `A`-cycles. -/
theorem exists_genusTwo : ∃ C : ANormalisedCycles (FloerAnalysis.Diag.Hyperelliptic.Curve 2) 2,
    C.cycleA = FurtherTheory.GenusTwo.cycleA := by
  obtain ⟨η, τ, h⟩ := FurtherTheory.Marking.exists_isPeriodData (FurtherTheory.Marking.isMarking_iff.2
    ⟨FurtherTheory.GenusTwo.isCanonicalLoopSystem, FurtherTheory.GenusTwo.finrank_eq_two⟩)
  obtain ⟨C, hC, -⟩ := exists_aNormalisedCycles h
  exact ⟨C, hC⟩

/-- **Loops that cross are no `A`-cycles**: on a curve of genus two no two of the `A`-cycles are a
pair `A₀`, `B₀` of a symplectic basis. -/
theorem not_exists_crossing_genusTwo :
    ¬ ∃ C : ANormalisedCycles (FloerAnalysis.Diag.Hyperelliptic.Curve 2) 2,
      C.cycleA = ![FurtherTheory.GenusTwo.cycleA 0, FurtherTheory.GenusTwo.cycleB 0] := by
  rintro ⟨C, hC⟩
  obtain ⟨B, hB⟩ := C.exists_cycleB
  obtain ⟨s, t, h⟩ := FurtherTheory.GenusTwo.isCanonicalLoopSystem.exists_crossing 0
  rw [hC] at hB
  exact Set.disjoint_left.1 (hB.disjoint_A_A 0 1 (by decide)) ⟨s, rfl⟩ ⟨t, h.symm⟩

end TopologicalRecursion.BergmanKernelSanity
