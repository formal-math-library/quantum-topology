/-
Tests for holomorphic functions on the points of an algebra and the extension to them.
-/
import Canon.AlgebraicGeometry.Analytic.HolomorphicExtension
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.RingTheory.MatrixAlgebra
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.Topology.LocallyConstant.Algebra

/-!
# Tests for the holomorphic extension

The holomorphic functions are those that near each point are analytic in the values of generators:
on the affine line the entire functions, on the punctured line those on `ℂ` without the origin.
Sums of series are pointwise sums; the exponential series has a sum although it does not converge
uniformly, and a moving spike has none although it tends to zero at every point.  In an algebra with
a finite basis the sum of a series is the sum of its coordinates, so there is at most one.

The extension is a module over the holomorphic functions, finite for a finite algebra.  On the
affine line the extension of the matrices of polynomials is the matrices of entire functions, the
extension of the coordinate ring of the origin is one dimensional, and the extension of the
coordinate ring of the line is more than that ring.
-/

noncomputable section

open Filter Topology TensorProduct Polynomial
open scoped LaurentPolynomial OnePoint

namespace AlgebraHolomorphicExtensionSanity

open Algebra

variable {A : Type*} [CommRing A] [Algebra ℂ A]

/-- An element of the algebra is the holomorphic function of its values. -/
theorem algebraMap_apply (a : A) (χ : A →ₐ[ℂ] ℂ) :
    (algebraMap A (holomorphicFunctions A) a).1 χ = χ a :=
  rfl

/-- The extension of the algebra itself is the algebra of holomorphic functions. -/
def extensionSelf : HolomorphicExtension A A ≃ₐ[A] holomorphicFunctions A :=
  Algebra.TensorProduct.rid A A (holomorphicFunctions A)

/-- Elements of the algebra pass through the tensor sign. -/
theorem extension_smul {U : Type*} [Ring U] [Algebra A U] (f : holomorphicFunctions A) (a : A)
    (u : U) :
    (f ⊗ₜ[A] (a • u) : HolomorphicExtension A U) = (algebraMap A _ a * f) ⊗ₜ[A] u := by
  rw [← smul_tmul, Algebra.smul_def]

/-- The value at a point of an element of the extension of the algebra itself. -/
def valueAt (χ : A →ₐ[ℂ] ℂ) (x : HolomorphicExtension A A) : ℂ :=
  (Algebra.TensorProduct.rid A A (holomorphicFunctions A) x).1 χ

theorem valueAt_sum {m : ℕ} (χ : A →ₐ[ℂ] ℂ) (f : Fin m → holomorphicFunctions A)
    (u : Fin m → A) :
    valueAt χ (∑ j, f j ⊗ₜ[A] u j) = ∑ j, χ (u j) * (f j).1 χ := by
  simp [valueAt, Algebra.smul_def, algebraMap_apply]

/-- A sum of a series is its sum at every point. -/
theorem sums_pointwise {x : ℕ → HolomorphicExtension A A} {y : HolomorphicExtension A A}
    (h : HolomorphicExtension.SeriesSumsTo x y) (χ : A →ₐ[ℂ] ℂ) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, valueAt χ (x n)) atTop (𝓝 (valueAt χ y)) := by
  let _ : TopologicalSpace (A →ₐ[ℂ] ℂ) := TopologicalSpace.induced (fun χ a => χ a) inferInstance
  obtain ⟨m, u, f, g, hx, hy, hlim⟩ := h
  simp only [hx, hy, valueAt_sum]
  refine (tendsto_finsetSum _ fun j _ => ((hlim j).tendstoLocallyUniformlyOn.tendsto_at
    (Set.mem_univ χ)).const_mul (χ (u j))).congr fun N => ?_
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

/-- The series `1 + 1 + ⋯` has no sum. -/
theorem not_sums_ones (χ : A →ₐ[ℂ] ℂ) (y : HolomorphicExtension A A) :
    ¬ HolomorphicExtension.SeriesSumsTo (fun _ => (1 : HolomorphicExtension A A)) y := by
  intro h
  have h1 := sums_pointwise h χ
  have h2 : ∀ N : ℕ, ∑ _n ∈ Finset.range N, valueAt χ (1 : HolomorphicExtension A A) = (N : ℂ) :=
    fun N => by simp [valueAt]
  simp only [h2] at h1
  have h3 := (h1.comp (tendsto_add_atTop_nat 1)).sub h1
  simp at h3

/-- A series with one term, the first, has that term as its sum. -/
theorem sums_first {U : Type*} [Ring U] [Algebra A U] (f : holomorphicFunctions A) (u : U) :
    HolomorphicExtension.SeriesSumsTo (fun n => if n = 0 then f ⊗ₜ[A] u else 0) (f ⊗ₜ[A] u) := by
  refine ⟨1, fun _ => u, fun n _ => if n = 0 then f else 0, fun _ => f, fun n => ?_, by simp,
    fun _ => ?_⟩
  · by_cases h : n = 0 <;> simp [h]
  · let _ : TopologicalSpace (A →ₐ[ℂ] ℂ) := TopologicalSpace.induced (fun χ a => χ a) inferInstance
    rw [← tendstoLocallyUniformlyOn_univ]
    intro v hv χ _
    refine ⟨Set.univ, univ_mem, ?_⟩
    filter_upwards [eventually_ne_atTop 0] with N hN ψ _
    obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
    rw [Finset.sum_range_succ']
    simpa using refl_mem_uniformity hv

/-- On the affine line the series `1 + c + 0 + ⋯` does not sum to `0` unless `c = -1`. -/
theorem not_sums_two_terms (c : ℂ) (hc : 1 + c ≠ 0) :
    ¬ HolomorphicExtension.SeriesSumsTo (fun n => if n = 0 then (1 : HolomorphicExtension ℂ[X] ℂ[X])
      else if n = 1 then c • (1 : HolomorphicExtension ℂ[X] ℂ[X]) else 0) 0 := by
  intro h
  have h1 := (sums_pointwise h (aeval 0)).comp (tendsto_add_atTop_nat 2)
  have h2 : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 2), valueAt (aeval (0 : ℂ))
      (if n = 0 then (1 : HolomorphicExtension ℂ[X] ℂ[X])
        else if n = 1 then c • (1 : HolomorphicExtension ℂ[X] ℂ[X]) else 0) = 1 + c := fun N => by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp [valueAt, Algebra.smul_def]
    ring
  have h3 : valueAt (aeval (0 : ℂ)) (0 : HolomorphicExtension ℂ[X] ℂ[X]) = 0 := by simp [valueAt]
  simp only [Function.comp_def, h2, h3] at h1
  exact hc (tendsto_nhds_unique tendsto_const_nhds h1)

/-! ### Generators -/

/-- For generators `a 1, …, a m` of `A` the holomorphic functions are those that near each point
are analytic in the values of the generators. -/
theorem mem_iff_of_adjoin_eq_top {m : ℕ} {a : Fin m → A} (ha : adjoin ℂ (Set.range a) = ⊤)
    (f : (A →ₐ[ℂ] ℂ) → ℂ) :
    f ∈ holomorphicFunctions A ↔ ∀ χ₀ : A →ₐ[ℂ] ℂ, ∃ g : (Fin m → ℂ) → ℂ,
      AnalyticAt ℂ g (fun i => χ₀ (a i)) ∧
        ∀ᶠ v in 𝓝 fun i => χ₀ (a i), ∀ χ : A →ₐ[ℂ] ℂ, (fun i => χ (a i)) = v → f χ = g v := by
  refine ⟨fun h χ₀ => ?_, fun h χ₀ => ?_⟩
  · obtain ⟨n, b, W, g, hW, hmem, hg, hfg⟩ := h χ₀
    have hP (k : Fin n) : ∃ P : MvPolynomial (Fin m) ℂ, MvPolynomial.aeval a P = b k := by
      have hb : b k ∈ adjoin ℂ (Set.range a) := ha ▸ mem_top
      rwa [adjoin_range_eq_range_aeval] at hb
    choose P hP using hP
    let L (v : Fin m → ℂ) (k : Fin n) : ℂ := MvPolynomial.eval v (P k)
    have hL (χ : A →ₐ[ℂ] ℂ) : L (fun i => χ (a i)) = fun k => χ (b k) := funext fun k => by
      rw [← hP k]
      exact (MvPolynomial.comp_aeval_apply a χ (P k)).symm
    have hLa (v : Fin m → ℂ) : AnalyticAt ℂ L v := AnalyticAt.pi fun k =>
      AnalyticAt.aeval_mvPolynomial
        (fun i => (ContinuousLinearMap.proj i : (Fin m → ℂ) →L[ℂ] ℂ).analyticAt v) (P k)
    have hmem' : L (fun i => χ₀ (a i)) ∈ W := by rwa [hL]
    refine ⟨fun v => g (L v), (hg _ hmem').comp (hLa _), ?_⟩
    filter_upwards [(hLa _).continuousAt.preimage_mem_nhds (hW.mem_nhds hmem')] with v hv χ hχ
    subst hχ
    rw [Set.mem_preimage, hL] at hv
    rw [hL, hfg χ hv]
  · obtain ⟨g, hg, hfg⟩ := h χ₀
    obtain ⟨W, hW, hWo, hmem⟩ := mem_nhds_iff.1 (hg.eventually_analyticAt.and hfg)
    exact ⟨m, a, W, g, hWo, hmem, fun v hv => (hW hv).1, fun χ hχ => (hW hχ).2 χ rfl⟩

/-! ### The affine line -/

/-- On the affine line the holomorphic functions are the entire functions. -/
theorem mem_line_iff (f : (ℂ[X] →ₐ[ℂ] ℂ) → ℂ) :
    f ∈ holomorphicFunctions ℂ[X] ↔ Differentiable ℂ fun z => f (aeval z) := by
  constructor
  · intro h z₀
    obtain ⟨m, a, W, g, hW, hmem, hg, hfg⟩ := h (aeval z₀)
    have ha : AnalyticAt ℂ (fun z : ℂ => fun i => aeval z (a i)) z₀ :=
      analyticAt_pi_iff.2 fun i => by
        simpa [Polynomial.coe_aeval_eq_eval] using (a i).differentiable.analyticAt z₀
    refine ((hg _ hmem).comp ha).differentiableAt.congr_of_eventuallyEq ?_
    filter_upwards [ha.continuousAt.preimage_mem_nhds (hW.mem_nhds hmem)] with z hz
    exact hfg _ hz
  · intro h χ₀
    refine ⟨1, fun _ => X, Set.univ, fun z => f (aeval (z 0)), isOpen_univ, trivial,
      fun z _ => (h.analyticAt _).comp
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).analyticAt z),
      fun χ _ => congrArg f (Polynomial.algHom_ext (by simp))⟩

/-- The exponential of the coordinate is holomorphic. -/
def expX : holomorphicFunctions ℂ[X] :=
  ⟨fun χ => Complex.exp (χ X), (mem_line_iff _).2 (by
    simp [Complex.differentiable_exp])⟩

/-- Complex conjugation of the coordinate is not holomorphic. -/
theorem conj_not_mem : (fun χ : ℂ[X] →ₐ[ℂ] ℂ => starRingEnd ℂ (χ X)) ∉
    holomorphicFunctions ℂ[X] := by
  rw [mem_line_iff]
  intro h
  have h' : DifferentiableAt ℂ (starRingEnd ℂ) 0 := by simpa using h 0
  obtain ⟨c, hc⟩ : ∃ c, HasDerivAt (starRingEnd ℂ) c ((0 : ℂ)) := ⟨_, h'.hasDerivAt⟩
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 (0 : ℝ) := by
    simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have e1 := (HasDerivAt.comp (0 : ℝ) (by simpa using hc) h1).unique
    (h1.congr_of_eventuallyEq (Eventually.of_forall fun t => Complex.conj_ofReal t))
  have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I (0 : ℝ) := by
    simpa using h1.mul_const Complex.I
  have e2 := (HasDerivAt.comp (0 : ℝ) (by simpa using hc) h2).unique
    (h2.neg.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp))
  simp only [mul_one] at e1
  norm_num [e1, Complex.ext_iff] at e2

/-! ### The punctured line -/

/-- The point `z ≠ 0` of the punctured line. -/
def pointAt (z : ℂˣ) : ℂ[T;T⁻¹] →ₐ[ℂ] ℂ :=
  { LaurentPolynomial.eval₂ (RingHom.id ℂ) z with
    commutes' := fun c => LaurentPolynomial.eval₂_C (RingHom.id ℂ) z c }

/-- The coordinate of the punctured line and its inverse generate the coordinate ring. -/
theorem adjoin_laurent : adjoin ℂ (Set.range ![(LaurentPolynomial.T 1 : ℂ[T;T⁻¹]),
    LaurentPolynomial.T (-1)]) = ⊤ := by
  refine top_unique fun p _ => ?_
  have h1 : (LaurentPolynomial.T 1 : ℂ[T;T⁻¹]) ∈ adjoin ℂ (Set.range
    ![(LaurentPolynomial.T 1 : ℂ[T;T⁻¹]), LaurentPolynomial.T (-1)]) := subset_adjoin ⟨0, rfl⟩
  have h2 : (LaurentPolynomial.T (-1) : ℂ[T;T⁻¹]) ∈ adjoin ℂ (Set.range
    ![(LaurentPolynomial.T 1 : ℂ[T;T⁻¹]), LaurentPolynomial.T (-1)]) := subset_adjoin ⟨1, rfl⟩
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => exact add_mem (hp trivial) (hq trivial)
  | C_mul_T n c =>
    rw [LaurentPolynomial.C_eq_algebraMap]
    refine mul_mem (algebraMap_mem _ c) ?_
    obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
    · simpa using pow_mem h1 k
    · simpa using pow_mem h2 k

/-- On the punctured line the holomorphic functions are those on `ℂ` without the origin. -/
theorem mem_punctured_line_iff (F : ℂ → ℂ) :
    (fun χ : ℂ[T;T⁻¹] →ₐ[ℂ] ℂ => F (χ (LaurentPolynomial.T 1))) ∈ holomorphicFunctions ℂ[T;T⁻¹] ↔
      DifferentiableOn ℂ F {0}ᶜ := by
  constructor
  · rintro h z₀ (hz₀ : z₀ ≠ 0)
    obtain ⟨g, hg, hfg⟩ := (mem_iff_of_adjoin_eq_top adjoin_laurent _).1 h
      (pointAt (Units.mk0 z₀ hz₀))
    have hpt (u : ℂˣ) : (fun i => pointAt u (![(LaurentPolynomial.T 1 : ℂ[T;T⁻¹]),
        LaurentPolynomial.T (-1)] i)) = ![(u : ℂ), (u : ℂ)⁻¹] := by
      funext i
      fin_cases i
      · exact (LaurentPolynomial.eval₂_T (RingHom.id ℂ) u 1).trans (by simp)
      · exact (LaurentPolynomial.eval₂_T (RingHom.id ℂ) u (-1)).trans (by simp)
    rw [hpt, Units.val_mk0] at hg hfg
    have hq : AnalyticAt ℂ (fun z : ℂ => ![z, z⁻¹]) z₀ := analyticAt_pi_iff.2 fun i => by
      fin_cases i
      · exact analyticAt_id
      · exact analyticAt_inv hz₀
    refine ((AnalyticAt.comp (f := fun z : ℂ => ![z, z⁻¹]) hg hq).differentiableAt
      |>.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hq.continuousAt.eventually hfg, isOpen_ne.mem_nhds hz₀] with z hz h0
    have h1 := hz (pointAt (Units.mk0 z h0)) (by rw [hpt, Units.val_mk0])
    rwa [show pointAt (Units.mk0 z h0) (LaurentPolynomial.T 1) = z from
      congrFun (hpt (Units.mk0 z h0)) 0] at h1
  · intro h χ₀
    have h0 : χ₀ (LaurentPolynomial.T 1) ≠ 0 :=
      ((LaurentPolynomial.isUnit_T 1).map χ₀).ne_zero
    exact ⟨1, fun _ => LaurentPolynomial.T 1, {v | v 0 ≠ 0}, fun v => F (v 0),
      isOpen_ne.preimage (continuous_apply 0), h0, fun v hv =>
        AnalyticAt.comp (g := F) (f := fun v : Fin 1 → ℂ => v 0)
          (h.analyticAt (isOpen_ne.mem_nhds hv))
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).analyticAt v),
      fun _ _ => rfl⟩

/-- Complex conjugation of the coordinate is not holomorphic on the punctured line. -/
theorem conj_not_mem_punctured_line :
    (fun χ : ℂ[T;T⁻¹] →ₐ[ℂ] ℂ => starRingEnd ℂ (χ (LaurentPolynomial.T 1))) ∉
      holomorphicFunctions ℂ[T;T⁻¹] := by
  rw [mem_punctured_line_iff]
  intro h
  have h1 : DifferentiableAt ℂ (starRingEnd ℂ) 1 :=
    h.differentiableAt (isOpen_ne.mem_nhds one_ne_zero)
  refine conj_not_mem ((mem_line_iff _).2 fun w => ?_)
  have h2 : DifferentiableAt ℂ (fun z => starRingEnd ℂ (z - w + 1) + starRingEnd ℂ (w - 1)) w :=
    (DifferentiableAt.comp w (by simpa using h1) (by fun_prop)).add_const _
  exact h2.congr_of_eventuallyEq (.of_forall fun z => by simp)

/-! ### Series and points -/

/-- Over a point the extension of the coordinate algebra is the algebra of functions. -/
theorem nonempty_point_extensionSelf :
    Nonempty (HolomorphicExtension (MvPolynomial Empty ℂ) (MvPolynomial Empty ℂ)
      ≃* holomorphicFunctions (MvPolynomial Empty ℂ)) :=
  ⟨extensionSelf.toMulEquiv⟩

/-- The exponential series of the coordinate has the exponential as its sum. -/
theorem sums_exp :
    HolomorphicExtension.SeriesSumsTo
      (fun n => algebraMap ℂ[X] (holomorphicFunctions ℂ[X]) (C ((n.factorial : ℂ)⁻¹) * X ^ n)
        ⊗ₜ[ℂ[X]] (1 : ℂ[X]))
      (expX ⊗ₜ[ℂ[X]] (1 : ℂ[X])) := by
  refine ⟨1, fun _ => 1,
    fun n _ => algebraMap ℂ[X] (holomorphicFunctions ℂ[X]) (C ((n.factorial : ℂ)⁻¹) * X ^ n),
    fun _ => expX, fun n => by simp, by simp, fun _ => ?_⟩
  let _ : TopologicalSpace (ℂ[X] →ₐ[ℂ] ℂ) :=
    TopologicalSpace.induced (fun χ a => χ a) inferInstance
  rw [← tendstoLocallyUniformlyOn_univ]
  intro u hu χ₀ _
  have hcont : Continuous fun χ : ℂ[X] →ₐ[ℂ] ℂ => ‖χ X‖ :=
    ((continuous_apply (X : ℂ[X])).comp continuous_induced_dom).norm
  refine ⟨{χ | ‖χ X‖ < ‖χ₀ X‖ + 1},
    mem_nhdsWithin_of_mem_nhds ((isOpen_lt hcont continuous_const).mem_nhds (by simp)), ?_⟩
  have := tendstoUniformlyOn_tsum_nat
    (f := fun n (χ : ℂ[X] →ₐ[ℂ] ℂ) => (n.factorial : ℂ)⁻¹ * χ X ^ n)
    (s := {χ | ‖χ X‖ < ‖χ₀ X‖ + 1}) (Real.summable_pow_div_factorial (‖χ₀ X‖ + 1))
    (fun n χ hχ => by
      rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast, inv_mul_eq_div]
      gcongr
      exact le_of_lt hχ) u hu
  filter_upwards [this] with N hN χ hχ
  convert hN χ hχ using 2
  · change Complex.exp (χ X) = _
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    simp
  · refine Finset.sum_congr rfl fun n _ => ?_
    change χ (C (n.factorial : ℂ)⁻¹ * X ^ n) = _
    rw [map_mul, map_pow, Polynomial.C_eq_algebraMap, AlgHom.commutes, Algebra.algebraMap_self_apply]

/-! ### A moving spike -/

/-- The functions on the one-point compactification of `ℕ` that are locally constant. -/
abbrev Spikes : Type := LocallyConstant (OnePoint ℕ) ℂ

/-- The value at a point. -/
def at' (p : OnePoint ℕ) : Spikes →ₐ[ℂ] ℂ := LocallyConstant.evalₐ ℂ p

/-- The spike at `n`. -/
def spike (n : ℕ) : Spikes :=
  LocallyConstant.charFn ℂ (U := ((↑) '' ({n} : Set ℕ) : Set (OnePoint ℕ)))
    ⟨OnePoint.isClosed_image_coe.2 ⟨isClosed_singleton, isCompact_singleton⟩,
      OnePoint.isOpen_image_coe.2 (isOpen_discrete {n})⟩

/-- A series whose partial sums are spikes moving to infinity tends to `0` at every point, but
does not sum to `0`. -/
theorem not_sums_spike (x : ℕ → HolomorphicExtension Spikes Spikes)
    (hx : ∀ N p, ∑ n ∈ Finset.range (N + 1), valueAt (at' p) (x n) = spike (N + 1) p) :
    ¬ HolomorphicExtension.SeriesSumsTo x 0 := by
  let _ : TopologicalSpace (Spikes →ₐ[ℂ] ℂ) :=
    TopologicalSpace.induced (fun χ a => χ a) inferInstance
  rintro ⟨m, u, f, g, hxu, hy, hlim⟩
  have hpath : Continuous at' :=
    continuous_induced_rng.2 (continuous_pi fun a => a.continuous)
  let pt : ℕ → Spikes →ₐ[ℂ] ℂ := fun N => at' (N : OnePoint ℕ)
  have hpt : Tendsto pt atTop (𝓝 (at' ∞)) :=
    hpath.continuousAt.tendsto.comp
      (OnePoint.tendsto_coe_infty.mono_left (by
        rw [coclosedCompact_eq_cocompact, cocompact_eq_cofinite, Nat.cofinite_eq_atTop]))
  let S : ℕ → Fin m → (Spikes →ₐ[ℂ] ℂ) → ℂ := fun N j χ => ∑ n ∈ Finset.range N, (f n j).1 χ
  have hS : ∀ j, Tendsto (fun N => S N j (pt N) - (g j).1 (pt N)) atTop (𝓝 0) := fun j => by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨t, ht, hev⟩ := Metric.tendstoLocallyUniformly_iff.1 (hlim j) ε hε (at' ∞)
    filter_upwards [hev, hpt.eventually_mem ht] with N h₁ h₂
    simpa [S, dist_eq_norm, norm_sub_rev] using h₁ (pt N) h₂
  have hu : ∀ j, Tendsto (fun N => pt N (u j)) atTop (𝓝 (at' ∞ (u j))) := fun j =>
    ((continuous_apply (u j)).comp continuous_induced_dom).continuousAt.tendsto.comp hpt
  have h0 := tendsto_finsetSum (Finset.univ : Finset (Fin m)) fun j _ => (hu j).mul (hS j)
  simp only [mul_zero, Finset.sum_const_zero] at h0
  refine one_ne_zero (α := ℂ) (tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h0)
  filter_upwards [eventually_ne_atTop 0] with N hN
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  have h1 := hx M ((M + 1 : ℕ) : OnePoint ℕ)
  have h2 : valueAt (pt (M + 1)) (0 : HolomorphicExtension Spikes Spikes) = 0 := by
    simp [valueAt]
  simp only [hxu, valueAt_sum] at h1
  rw [hy, valueAt_sum] at h2
  simp only [mul_sub, Finset.sum_sub_distrib, h2, sub_zero, S, Finset.mul_sum]
  rw [Finset.sum_comm, h1]
  simp [spike, LocallyConstant.coe_charFn]

/-- A series can tend to `0` at every point and not have the sum `0`. -/
theorem exists_pointwise_not_sums :
    ∃ x : ℕ → HolomorphicExtension Spikes Spikes,
      (∀ p, Tendsto (fun N => ∑ n ∈ Finset.range N, valueAt (at' p) (x n)) atTop (𝓝 0)) ∧
      ¬ HolomorphicExtension.SeriesSumsTo x 0 := by
  let c : ℕ → Spikes := fun n => if n = 0 then 0 else spike n
  let x : ℕ → HolomorphicExtension Spikes Spikes :=
    fun n => algebraMap Spikes _ (c (n + 1) - c n) ⊗ₜ[Spikes] 1
  have hx : ∀ N p, ∑ n ∈ Finset.range (N + 1), valueAt (at' p) (x n) = spike (N + 1) p := by
    intro N p
    refine (Eq.trans (Finset.sum_congr rfl fun n _ => by simp [x, valueAt, algebraMap_apply, at'])
      (Finset.sum_range_sub (fun n => c n p) (N + 1))).trans ?_
    simp [c]
  refine ⟨x, fun p => (tendsto_add_atTop_iff_nat 1).1 ?_, not_sums_spike x hx⟩
  refine tendsto_const_nhds.congr' ?_
  induction p using OnePoint.rec with
  | infty => filter_upwards with N; rw [hx]; simp [spike, LocallyConstant.coe_charFn]
  | coe k =>
    filter_upwards [eventually_ge_atTop k] with N hN
    rw [hx]
    simp [spike, LocallyConstant.coe_charFn, show k ≠ N + 1 by omega]

/-! ### Finite algebras -/

/-- Holomorphic functions act on the left factor. -/
theorem holomorphic_smul_tmul {U : Type*} [Ring U] [Algebra A U]
    (f g : holomorphicFunctions A) (u : U) :
    f • (g ⊗ₜ[A] u : HolomorphicExtension A U) = (f * g) ⊗ₜ[A] u := by
  rw [TensorProduct.smul_tmul', smul_eq_mul]

/-- A finite algebra has an extension that is finite over the holomorphic functions. -/
theorem finite_extension {U : Type*} [Ring U] [Algebra A U] [Module.Finite A U] :
    Module.Finite (holomorphicFunctions A) (HolomorphicExtension A U) :=
  Module.Finite.base_change A (holomorphicFunctions A) U

/-! ### Free algebras -/

/-- A holomorphic function is continuous on the points of `A`, for the topology of pointwise
convergence on `A`. -/
theorem continuous_holomorphic (f : holomorphicFunctions A) :
    letI : TopologicalSpace (A →ₐ[ℂ] ℂ) :=
      TopologicalSpace.induced (fun χ a => χ a) inferInstance
    Continuous f.1 := by
  let _ : TopologicalSpace (A →ₐ[ℂ] ℂ) := TopologicalSpace.induced (fun χ a => χ a) inferInstance
  refine continuous_iff_continuousAt.2 fun χ₀ => ?_
  obtain ⟨m, a, W, g, hW, hmem, hg, hfg⟩ := f.2 χ₀
  have ha : Continuous fun (χ : A →ₐ[ℂ] ℂ) (i : Fin m) => χ (a i) :=
    continuous_pi fun i => (continuous_apply (a i)).comp continuous_induced_dom
  refine ContinuousAt.congr (f := fun χ => g fun i => χ (a i))
    (ContinuousAt.comp (f := fun (χ : A →ₐ[ℂ] ℂ) (i : Fin m) => χ (a i)) (hg _ hmem).continuousAt
      ha.continuousAt) ?_
  filter_upwards [ha.continuousAt.preimage_mem_nhds (hW.mem_nhds hmem)] with χ hχ
  exact (hfg χ hχ).symm

/-- In an algebra with a finite basis the sum of a series is read off the coordinates: each of
them is a series of holomorphic functions that converges locally uniformly. -/
theorem sums_iff_coordinates {U : Type*} [Ring U] [Algebra A U] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι A U) (x : ℕ → HolomorphicExtension A U) (y : HolomorphicExtension A U) :
    letI : TopologicalSpace (A →ₐ[ℂ] ℂ) :=
      TopologicalSpace.induced (fun χ a => χ a) inferInstance
    HolomorphicExtension.SeriesSumsTo x y ↔ ∀ i, TendstoLocallyUniformly
      (fun N χ => ∑ n ∈ Finset.range N,
        ((Algebra.TensorProduct.basis (holomorphicFunctions A) b).repr (x n) i).1 χ)
      ((Algebra.TensorProduct.basis (holomorphicFunctions A) b).repr y i).1 atTop := by
  let _ : TopologicalSpace (A →ₐ[ℂ] ℂ) := TopologicalSpace.induced (fun χ a => χ a) inferInstance
  let B := Algebra.TensorProduct.basis (holomorphicFunctions A) b
  constructor
  · rintro ⟨m, u, f, g, hx, hy, hlim⟩ i
    have hrepr : ∀ (h : Fin m → holomorphicFunctions A) (χ : A →ₐ[ℂ] ℂ),
        (B.repr (∑ j, h j ⊗ₜ[A] u j) i).1 χ = ∑ j, (h j).1 χ * χ (b.repr (u j) i) := by
      intro h χ
      simp [B, Algebra.TensorProduct.basis_repr_tmul, algebraMap_apply]
    have hconst : ∀ j, TendstoLocallyUniformly
        (fun (_ : ℕ) (χ : A →ₐ[ℂ] ℂ) => χ (b.repr (u j) i)) (fun χ => χ (b.repr (u j) i)) atTop :=
      fun j v hv χ => ⟨Set.univ, univ_mem, .of_forall fun _ _ _ => refl_mem_uniformity hv⟩
    have key : ∀ s : Finset (Fin m), TendstoLocallyUniformly
        (fun N χ => ∑ j ∈ s, (∑ n ∈ Finset.range N, (f n j).1 χ) * χ (b.repr (u j) i))
        (fun χ => ∑ j ∈ s, (g j).1 χ * χ (b.repr (u j) i)) atTop := by
      intro s
      induction s using Finset.cons_induction with
      | empty =>
        exact fun v hv χ => ⟨Set.univ, univ_mem, .of_forall fun _ _ _ => by
          simpa using refl_mem_uniformity hv⟩
      | cons j s hj ih =>
        simp only [Finset.sum_cons]
        exact ((hlim j).fun_mul₀ (hconst j) (continuous_holomorphic (g j))
          ((continuous_apply _).comp continuous_induced_dom)).fun_add ih
    rw [hy]
    refine ((key Finset.univ).congr fun N χ => ?_).congr_right fun χ => (hrepr g χ).symm
    simp only [hx, Finset.sum_mul]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun n _ => (hrepr (f n) χ).symm)
  · intro h
    let e := Fintype.equivFin ι
    have hsum : ∀ z : HolomorphicExtension A U,
        z = ∑ j, B.repr z (e.symm j) ⊗ₜ[A] b (e.symm j) := fun z => by
      rw [e.symm.sum_comp fun i => B.repr z i ⊗ₜ[A] b i]
      conv_lhs => rw [← B.sum_repr z]
      exact Finset.sum_congr rfl fun i _ => Algebra.TensorProduct.basis_repr_symm_apply' b _ i
    exact ⟨Fintype.card ι, fun j => b (e.symm j), fun n j => B.repr (x n) (e.symm j),
      fun j => B.repr y (e.symm j), fun n => hsum (x n), hsum y, fun j => h (e.symm j)⟩

/-- In an algebra with a finite basis a series has at most one sum, whatever the families of
elements in which its terms are written. -/
theorem sums_unique {U : Type*} [Ring U] [Algebra A U] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι A U) {x : ℕ → HolomorphicExtension A U} {y y' : HolomorphicExtension A U}
    (h : HolomorphicExtension.SeriesSumsTo x y) (h' : HolomorphicExtension.SeriesSumsTo x y') :
    y = y' := by
  let _ : TopologicalSpace (A →ₐ[ℂ] ℂ) := TopologicalSpace.induced (fun χ a => χ a) inferInstance
  refine (Algebra.TensorProduct.basis (holomorphicFunctions A) b).repr.injective
    (Finsupp.ext fun i => Subtype.ext (funext fun χ => ?_))
  exact tendsto_nhds_unique
    (((sums_iff_coordinates b x y).1 h i).tendstoLocallyUniformlyOn.tendsto_at (Set.mem_univ χ))
    (((sums_iff_coordinates b x y').1 h' i).tendstoLocallyUniformlyOn.tendsto_at (Set.mem_univ χ))

/-! ### Matrices and a point -/

/-- The extension of the two by two matrices of polynomials is the algebra of two by two matrices
of entire functions, `f ⊗ M` going to the entries `f M i j`; it is finite over these functions. -/
theorem line_matrices :
    (∃ e : HolomorphicExtension ℂ[X] (Matrix (Fin 2) (Fin 2) ℂ[X]) ≃ₐ[ℂ[X]]
        Matrix (Fin 2) (Fin 2) (holomorphicFunctions ℂ[X]),
      ∀ f M i j, e (f ⊗ₜ[ℂ[X]] M) i j = f * algebraMap ℂ[X] _ (M i j)) ∧
      Module.Finite (holomorphicFunctions ℂ[X])
        (HolomorphicExtension ℂ[X] (Matrix (Fin 2) (Fin 2) ℂ[X])) :=
  ⟨⟨(matrixEquivTensor (Fin 2) ℂ[X] (holomorphicFunctions ℂ[X])).symm, fun f M i j => by
      rw [matrixEquivTensor_apply_symm, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]⟩,
    finite_extension⟩

/-- The coordinate ring of the origin of the affine line, a finite algebra over that of the
line. -/
abbrev Origin : Type := ℂ[X] ⧸ Ideal.span {(X : ℂ[X])}

/-- The extension of the coordinate ring of the origin has dimension one: an entire function
counts through its value at `0` alone. -/
theorem finrank_origin : Module.finrank ℂ (HolomorphicExtension ℂ[X] Origin) = 1 := by
  let H := holomorphicFunctions ℂ[X]
  let I := (Ideal.span {(X : ℂ[X])}).map (algebraMap ℂ[X] H)
  let e : (H ⧸ I) ≃ₐ[H] HolomorphicExtension ℂ[X] Origin :=
    Algebra.TensorProduct.quotIdealMapEquivTensorQuot H _
  have hI : I = Ideal.span {algebraMap ℂ[X] H X} := by
    simp only [I, Ideal.map_span, Set.image_singleton]
  refine finrank_eq_one (1 : HolomorphicExtension ℂ[X] Origin) ?_ fun w => ?_
  · intro h
    have h1 : (1 : H) ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp
      (e.injective (by rw [map_one, map_one, map_zero, h]))
    rw [hI, Ideal.mem_span_singleton'] at h1
    obtain ⟨g, hg⟩ := h1
    have := congrFun (congrArg Subtype.val hg) (aeval (0 : ℂ))
    change g.1 (aeval 0) * (aeval (0 : ℂ)) (X : ℂ[X]) = 1 at this
    rw [Polynomial.aeval_X, mul_zero] at this
    exact zero_ne_one this
  · obtain ⟨q, rfl⟩ := e.surjective w
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    let F : ℂ → ℂ := fun z => f.1 (aeval z)
    have hF : Differentiable ℂ (dslope F 0) := by
      rw [← differentiableOn_univ, Complex.differentiableOn_dslope univ_mem]
      exact ((mem_line_iff _).1 f.2).differentiableOn
    let g : H := ⟨fun χ => dslope F 0 (χ X), (mem_line_iff _).2 (by simpa using hF)⟩
    have hfg : f - algebraMap ℂ H (F 0) = g * algebraMap ℂ[X] H X := by
      refine Subtype.ext (funext fun χ => ?_)
      have hχ : χ = aeval (χ X) := Polynomial.algHom_ext (by simp)
      have h := sub_smul_dslope F 0 (χ X)
      simp only [sub_zero, smul_eq_mul] at h
      change f.1 χ - F 0 = dslope F 0 (χ X) * χ X
      rw [mul_comm, h]
      exact congrArg (fun ψ => f.1 ψ - F 0) hχ
    refine ⟨F 0, ?_⟩
    have hq : Ideal.Quotient.mk I f = algebraMap H (H ⧸ I) (algebraMap ℂ H (F 0)) := by
      refine (Ideal.Quotient.eq).mpr ?_
      rw [hfg, hI]
      exact Ideal.mem_span_singleton'.mpr ⟨g, rfl⟩
    rw [hq, e.commutes, Algebra.smul_def, mul_one]
    rfl

/-- The extension of the coordinate ring of the line is more than that ring: the exponential of
the coordinate is a unit of it, and the units of `ℂ[X]` are constants. -/
theorem not_exists_mulEquiv_polynomial :
    ¬ ∃ e : HolomorphicExtension ℂ[X] ℂ[X] ≃* ℂ[X], ∀ (c : ℂ) x, e (c • x) = c • e x := by
  rintro ⟨e, he⟩
  let v : holomorphicFunctions ℂ[X] :=
    ⟨fun χ => Complex.exp (-χ X), (mem_line_iff _).2 (by
      simp only [Polynomial.aeval_X]
      exact differentiable_id.neg.cexp)⟩
  have hv : (expX ⊗ₜ[ℂ[X]] (1 : ℂ[X]) : HolomorphicExtension ℂ[X] ℂ[X]) * (v ⊗ₜ 1) = 1 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, Algebra.TensorProduct.one_def,
      show expX * v = 1 from Subtype.ext (funext fun χ => by
        change Complex.exp (χ X) * Complex.exp (-χ X) = 1
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero])]
  obtain ⟨c, -, hc⟩ := Polynomial.isUnit_iff.mp (IsUnit.of_mul_eq_one _
    ((map_mul e _ _).symm.trans ((congrArg e hv).trans (map_one e))))
  have hu : (expX ⊗ₜ[ℂ[X]] (1 : ℂ[X]) : HolomorphicExtension ℂ[X] ℂ[X]) =
      c • (1 : HolomorphicExtension ℂ[X] ℂ[X]) := e.injective <| by
    rw [he, map_one, ← hc, Polynomial.smul_eq_C_mul, mul_one]
  have hval : ∀ z : ℂ, Complex.exp z = c := fun z => by
    have h := congrArg (valueAt (aeval z)) hu
    simpa [valueAt, expX, Algebra.smul_def, algebraMap_apply] using h
  have h1 := hval (Real.pi * Complex.I)
  rw [Complex.exp_pi_mul_I, ← hval 0, Complex.exp_zero] at h1
  norm_num at h1

end AlgebraHolomorphicExtensionSanity

end
