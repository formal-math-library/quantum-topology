/-
Normal operators, indicial roots and elliptic weights of uniformly degenerate operators.
-/
import Canon.Gauge.NahmPole.Linearisation
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Elliptic weights

The coefficients of a uniformly degenerate operator `L₀ = y L` of first order, frozen at a boundary
point, give its normal operator, which acts on functions on the half-space `ℝ⁴₊` with coordinates
`(w, s)`, `s > 0`.  A weight is elliptic for `L` when `s⁻¹` times the normal operator is invertible
between weighted Sobolev spaces on the half-space.

## Main definitions

* `FurtherTheorems.NahmPole.HalfSpaceLebesgue V lam`: the space `s^λ L²(ℝ⁴₊)`.
* `FurtherTheorems.NahmPole.HalfSpaceSobolev V lam`: the space `s^λ H¹₀(ℝ⁴₊)`.
* `FurtherTheorems.NahmPole.IsNormalOperator φ L₀ z₀ a b`: the normal operator at a boundary point.
* `FurtherTheorems.NahmPole.IsIndicialRoot P o L₀ x lam`: the indicial roots at a boundary point.
* `FurtherTheorems.NahmPole.IsEllipticWeight P o L₀ lam`: the elliptic weights of `L`.
-/

open MeasureTheory Set KapustinWitten
open scoped Manifold ContDiff Distributions ENNReal

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace FurtherTheorems.NahmPole

/-- The open half-space `ℝ⁴₊` of the points `(w, s)`, `s > 0`, with `s` the last coordinate. -/
def openHalfSpace : TopologicalSpace.Opens Coord :=
  ⟨{z | 0 < z 3}, isOpen_lt continuous_const (continuous_apply 3)⟩

/-- The measure `s^(-2λ) dw ds` on the half-space. -/
def halfSpaceMeasure (lam : ℝ) : Measure Coord :=
  (volume.restrict openHalfSpace).withDensity fun z => ENNReal.ofReal (z 3 ^ (-2 * lam))

/-- On a compact subset of the half-space the weighted measure dominates the volume. -/
theorem exists_restrict_le_smul_halfSpaceMeasure (lam : ℝ) {K : Set Coord} (hK : IsCompact K)
    (hKS : K ⊆ openHalfSpace) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ volume.restrict K ≤ C • halfSpaceMeasure lam := by
  have hc : ContinuousOn (fun z : Coord => z 3 ^ (2 * lam)) K :=
    (continuous_apply 3).continuousOn.rpow_const fun z hz => Or.inl (ne_of_gt (hKS hz))
  obtain ⟨C, hC⟩ := hK.bddAbove_image hc
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, Measure.le_iff.2 fun S hS => ?_⟩
  have hm : Measurable fun z : Coord => ENNReal.ofReal (z 3 ^ (-2 * lam)) := by fun_prop
  rw [Measure.smul_apply, halfSpaceMeasure, withDensity_apply _ hS, smul_eq_mul,
    ← lintegral_const_mul _ hm, Measure.restrict_restrict hS, Measure.restrict_apply hS,
    ← setLIntegral_one]
  refine (setLIntegral_mono' (hS.inter hK.measurableSet) fun z hz => ?_).trans
    (lintegral_mono_set (inter_subset_inter_right S hKS))
  have hz0 : 0 < z 3 := hKS hz.2
  have h1 : z 3 ^ (2 * lam) ≤ C := hC ⟨z, hz.2, rfl⟩
  rw [← ENNReal.ofReal_mul ((Real.rpow_nonneg hz0.le _).trans h1), ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (1 : ℝ) = z 3 ^ (2 * lam) * z 3 ^ (-2 * lam) := by rw [← Real.rpow_add hz0]; simp
    _ ≤ C * z 3 ^ (-2 * lam) := by gcongr

/-- What holds almost everywhere for the weighted measure does so for the volume. -/
theorem ae_restrict_of_ae_halfSpaceMeasure {lam : ℝ} {p : Coord → Prop}
    (h : ∀ᵐ z ∂halfSpaceMeasure lam, p z) : ∀ᵐ z ∂volume.restrict openHalfSpace, p z := by
  have hm : Measurable fun z : Coord => ENNReal.ofReal (z 3 ^ (-2 * lam)) := by fun_prop
  filter_upwards [(ae_withDensity_iff hm).1 h,
    ae_restrict_mem openHalfSpace.isOpen.measurableSet] with z hz hz0
  exact hz (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hz0 _)).ne'

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A continuous function with compact support in the half-space times a functional of a function
in `s^λ L²` is integrable. -/
theorem integrableOn_mul_of_memLp {lam : ℝ} {f : Coord → V} (hf : MemLp f 2 (halfSpaceMeasure lam))
    {g : Coord → ℝ} (hg : ContinuousOn g openHalfSpace) {K : Set Coord} (hK : IsCompact K)
    (hKS : K ⊆ openHalfSpace) (h0 : ∀ z ∉ K, g z = 0) (ℓ : V →L[ℝ] ℝ) :
    IntegrableOn (fun z => g z * ℓ (f z)) openHalfSpace := by
  obtain ⟨C, hC, hle⟩ := exists_restrict_le_smul_halfSpaceMeasure lam hK hKS
  have h1 : IntegrableOn (fun z => ℓ (f z)) K := by
    have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
    exact (ℓ.comp_memLp' (hf.of_measure_le_smul hC hle)).integrable one_le_two
  refine (h1.continuousOn_mul (hg.mono hKS) hK).of_forall_sdiff_eq_zero
    openHalfSpace.isOpen.measurableSet fun z hz => ?_
  simp [h0 z hz.2]

/-- In the family `(Ψ, Φ)` of functions on the half-space the component `Φᵤ` is the derivative
`s ∂ᵤ Ψ`, in the weak sense. -/
def IsEdgeJet (f : Coord → V × (Fin 4 → V)) : Prop :=
  ∀ (χ : 𝓓(openHalfSpace, ℝ)) (ℓ : V →L[ℝ] ℝ) (μ : Fin 4),
    ∫ z in openHalfSpace, fderiv ℝ χ z (Pi.single μ 1) * ℓ (f z).1 =
      -∫ z in openHalfSpace, χ z / z 3 * ℓ ((f z).2 μ)

theorem IsEdgeJet.congr {f g : Coord → V × (Fin 4 → V)} (hf : IsEdgeJet f)
    (h : g =ᵐ[volume.restrict openHalfSpace] f) : IsEdgeJet g := fun χ ℓ μ =>
  (integral_congr_ae (h.mono fun z hz => by simp only [hz])).trans ((hf χ ℓ μ).trans
    (congrArg Neg.neg (integral_congr_ae (h.mono fun z hz => by simp only [hz]))))

/-- The two integrands of the weak derivative condition are integrable. -/
theorem integrableOn_pairing {lam : ℝ} {f : Coord → V × (Fin 4 → V)}
    (hf : MemLp f 2 (halfSpaceMeasure lam)) (χ : 𝓓(openHalfSpace, ℝ)) (ℓ : V →L[ℝ] ℝ)
    (μ : Fin 4) :
    IntegrableOn (fun z => fderiv ℝ χ z (Pi.single μ 1) * ℓ (f z).1) openHalfSpace ∧
      IntegrableOn (fun z => χ z / z 3 * ℓ ((f z).2 μ)) openHalfSpace := by
  constructor
  · refine integrableOn_mul_of_memLp hf (K := tsupport χ) (χ.contDiff.continuous_fderiv
      (by simp) |>.clm_apply continuous_const).continuousOn χ.hasCompactSupport.isCompact
      χ.tsupport_subset (fun z hz => ?_) (ℓ.comp (ContinuousLinearMap.fst ℝ V (Fin 4 → V)))
    simp [fderiv_of_notMem_tsupport ℝ hz]
  · refine integrableOn_mul_of_memLp hf (K := tsupport χ) (χ.continuous.continuousOn.div
      (continuous_apply 3).continuousOn fun z hz => ne_of_gt hz) χ.hasCompactSupport.isCompact
      χ.tsupport_subset (fun z hz => ?_) (ℓ.comp ((ContinuousLinearMap.proj μ).comp
        (ContinuousLinearMap.snd ℝ V (Fin 4 → V))))
    simp [image_eq_zero_of_notMem_tsupport hz]

variable (V) in
/-- The weighted space `s^λ L²(ℝ⁴₊)` of functions on the half-space with values in `V`.  They are
the products of `s^λ` with square-integrable functions:
`FurtherTheorems.NahmPole.HalfSpaceLebesgue.exists_isometry_rpow_smul`.  Here they are the functions
square integrable for `s^(-2λ) dw ds`.

See more: mazzeo-witten-nahm-pole-boundary p.41
Convention: in dimension four. -/
abbrev HalfSpaceLebesgue (lam : ℝ) : Type _ :=
  Lp V 2 (halfSpaceMeasure lam)

variable (V) in
/-- The weighted space `s^λ H¹₀(ℝ⁴₊)` of functions on the half-space with values in `V`.  They are
the products of `s^λ` with the functions in `H¹₀(ℝ⁴₊)`:
`FurtherTheorems.NahmPole.HalfSpaceSobolev.exists_equiv_rpow_smul`.  Here they are the functions `Ψ`
such that `Ψ` and its weak derivatives `s ∂ᵤ Ψ` along the edge vector fields lie in `s^λ L²`.  An
element is the pair of `Ψ` and the family of the `s ∂ᵤ Ψ`, with the norm of `s^λ L²`.

See more: mazzeo-witten-nahm-pole-boundary p.41
Convention: in dimension four; the source asks `s ∂ᵤ (s^(-λ) Ψ) ∈ L²`, which is the same. -/
def HalfSpaceSobolev (lam : ℝ) : Submodule ℝ (HalfSpaceLebesgue (V × (Fin 4 → V)) lam) where
  carrier := {f | IsEdgeJet f}
  add_mem' {f g} hf hg := by
    refine IsEdgeJet.congr (f := fun z => f z + g z) (fun χ ℓ μ => ?_)
      (ae_restrict_of_ae_halfSpaceMeasure (Lp.coeFn_add f g))
    obtain ⟨p, q⟩ := integrableOn_pairing (Lp.memLp f) χ ℓ μ
    obtain ⟨p', q'⟩ := integrableOn_pairing (Lp.memLp g) χ ℓ μ
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, mul_add]
    rw [integral_add p p', integral_add q q', hf, hg, neg_add]
  zero_mem' := IsEdgeJet.congr (f := fun _ => 0) (fun χ ℓ μ => by simp)
    (ae_restrict_of_ae_halfSpaceMeasure (Lp.coeFn_zero _ _ _))
  smul_mem' r f hf := IsEdgeJet.congr (f := fun z => r • f z) (fun χ ℓ μ => by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, smul_eq_mul,
        mul_left_comm _ r, integral_const_mul, hf χ ℓ μ, mul_neg])
    (ae_restrict_of_ae_halfSpaceMeasure (Lp.coeFn_smul r f))

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The operator `∑ aᵘ (s ∂ᵤ) + b` with constant coefficients, on functions on the half-space, is
the **normal operator** at the boundary point with coordinates `z₀` of the uniformly degenerate
operator `L₀` of first order in the chart `φ`: where `y > 0`, it sends a differentiable `u` to
`∑ Aᵘ (y ∂ᵤ u) + B u`, with coefficients that tend to `aᵘ` and `b` at `z₀`. It is the limit of the
operators `u ↦ L₀ (u ∘ D⁻¹) ∘ D` for the dilations `D` towards `z₀`:
`FurtherTheorems.NahmPole.IsNormalOperator.iff_tendsto_dilation`. It does not depend on the chart, up
to the linear change of the variables by the derivative of the change of coordinates, and so acts on
the functions on the half-space of the inward-pointing tangent vectors:
`FurtherTheorems.NahmPole.normal_chart_change`.

See more: mazzeo-witten-nahm-pole-boundary p.38
Convention: first order, in dimension four; the operator on the half-space is given by its coefficients. -/
def IsNormalOperator (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4))
    (L₀ : (Coord → V) → Coord → F) (z₀ : Coord) (a : Fin 4 → V →L[ℝ] F) (b : V →L[ℝ] F) : Prop :=
  (z₀ ∈ domain φ ∧ z₀ 3 = 0) ∧ ∃ (A : Fin 4 → Coord → V →L[ℝ] F) (B : Coord → V →L[ℝ] F),
    (∀ μ, Filter.Tendsto (A μ) (nhdsWithin z₀ (domain φ ∩ {z | 0 < z 3})) (nhds (a μ))) ∧
    Filter.Tendsto B (nhdsWithin z₀ (domain φ ∩ {z | 0 < z 3})) (nhds b) ∧
    ∀ u : Coord → V, ∀ z ∈ domain φ, 0 < z 3 → DifferentiableAt ℝ u z →
      L₀ u z = ∑ μ, A μ z (z 3 • fderiv ℝ u z (Pi.single μ 1)) + B z (u z)

variable [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  {G : Submonoid 𝔸} (P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G) (o : Manifold.Orientation (𝓡∂ 4) W)
  (L₀ : OpenPartialHomeomorph W (EuclideanHalfSpace 4) → P.ι →
    (Coord → fieldValues G) → Coord → Target 𝔸)

/-- The number `λ` is an **indicial root** at the boundary point `x` of the uniformly degenerate
operator `L₀` from pairs of one-forms with values in the adjoint bundle to two-forms and two scalars
with values there, given by its expressions in charts and trivialisations: in a chart around `x`,
with normal operator `∑ aᵘ (s ∂ᵤ) + b` there, the map `λ a³ + b` of the indicial family has a
nontrivial kernel, so that some `s^λ p` with `p ≠ 0` is a solution that depends on `s` only. For the
linearisation at a Nahm pole all oriented charts and trivialisations around `x` give the same roots.
This is `FurtherTheorems.NahmPole.isIndicialRoot_iff_of_isNormalOperator`. They are the exponents of
the solutions `s^λ p` of the normal operator
(`FurtherTheorems.NahmPole.isIndicialRoot_iff_exists_solution`) and, at a Nahm pole, the finitely many
values at which the indicial family has no inverse
(`FurtherTheorems.NahmPole.isIndicialRoot_iff_not_invertible`,
`FurtherTheorems.NahmPole.finite_setOf_isIndicialRoot`).

See more: mazzeo-witten-nahm-pole-boundary p.39
Convention: real exponents; `L₀` and `y⁻¹ L₀` have the same roots; another chart changes the map by isomorphisms. -/
def IsIndicialRoot (x : W) (lam : ℝ) : Prop :=
  ∃ (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) (i : P.ι)
    (a : Fin 4 → fieldValues G →L[ℝ] Target 𝔸) (b : fieldValues G →L[ℝ] Target 𝔸),
    (IsOrientedChart o φ ∧ x ∈ φ.source ∧ φ.source ⊆ P.baseSet i) ∧
      IsNormalOperator φ (L₀ φ i) (coords φ x) a b ∧ ∃ p, p ≠ 0 ∧ lam • a 3 p + b p = 0

/-- The weight `λ` is **elliptic** for the operator `L = y⁻¹ L₀`, where `L₀` is a uniformly
degenerate operator from pairs of one-forms with values in the adjoint bundle to two-forms and two
scalars with values there: at every boundary point, in every oriented chart lying in a member of the
trivialising cover, `s⁻¹` times the normal operator of `L₀` is an isomorphism from
`s^(λ + 1/2) H¹₀(ℝ⁴₊)` to `s^(λ - 1/2) L²(ℝ⁴₊)`. This depends on the normal operators only
(`KapustinWitten.isIndicialRoot_and_isEllipticWeight_iff`). At a regular Nahm pole one chart at one
boundary point is enough (`KapustinWitten.isEllipticWeight_iff_of_isNormalOperator`), and the
elliptic weights are those between `-1` and `1` (`KapustinWitten.isEllipticWeight_iff_abs_lt`).

See more: mazzeo-witten-nahm-pole-boundary p.42
Convention: `L` is given by `L₀ = y L`, with `N(L) = s⁻¹ N(L₀)`; on a manifold without boundary every weight is elliptic. -/
def IsEllipticWeight (lam : ℝ) : Prop :=
  ∀ x ∈ (𝓡∂ 4).boundary W, ∀ φ, IsOrientedChart o φ → x ∈ φ.source →
    ∀ i : P.ι, φ.source ⊆ P.baseSet i →
    ∃ (a : Fin 4 → fieldValues G →L[ℝ] Target 𝔸) (b : fieldValues G →L[ℝ] Target 𝔸),
      IsNormalOperator φ (L₀ φ i) (coords φ x) a b ∧
      ∃ T : HalfSpaceSobolev (fieldValues G) (lam + 1 / 2) ≃L[ℝ]
          HalfSpaceLebesgue (equationValues G) (lam - 1 / 2),
        ∀ f, ∀ᵐ z ∂volume.restrict openHalfSpace,
          (T f z : Target 𝔸) = (z 3)⁻¹ • (∑ μ, a μ ((f.1 z).2 μ) + b (f.1 z).1)

end FurtherTheorems.NahmPole
