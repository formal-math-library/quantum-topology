/-
The Laplacian and the de Rham operator on the state as the differential of the integrands.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.GraphPointFactors
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.DeRham
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Laplacian

/-!
# The differential of the integrands on the operator side

With closed residual fields only boundary fields and propagators have differentials, so the
Laplacian and the de Rham operator together give the integrals of the differentials of the
integrands, up to the graphs with the two new coordinates at one bulk vertex.

## Main results

* `BVBFV.IsStokesGaugeData.hasResidualKernel`, `BVBFV.IsStokesGaugeData.feynmanStateConverges`
* `BVBFV.configurationIntegral_differentialIntegrand_eq_sum`: one term for each slot.
* `BVBFV.configurationIntegral_differentialIntegrand_of_closed`
* `BVBFV.coeff_laplacian_add_deRham_feynmanState`

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  {G : GaugeData n P.M P.N} {k : ℕ} {τ : Fin k → V.Monomial}
  {l : List (G.variables ι).Point}
  {Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}

/-- The data of Stokes' formula have a residual kernel. -/
theorem IsStokesGaugeData.hasResidualKernel (hG : IsStokesGaugeData P G) : HasResidualKernel G where
  deg_le := hG.deg_le
  incl_injective := hG.incl_eq ▸ injective_incl P
  incl_boundary y h := ((𝓡∂ (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).mp h
    (hG.incl_eq ▸ isBoundaryPoint_incl P y)
  extDeriv_eta := hG.extDeriv_eta

/-- For the data of Stokes' formula the Feynman integrals converge. -/
theorem IsStokesGaugeData.feynmanStateConverges (hG : IsStokesGaugeData P G)
    (V : Interaction n P.M ι) :
    FeynmanStateConverges V G P.orientation P.boundaryOrientation := by
  intro k τ l Pg hPg
  obtain ⟨L, ς, hL, heq⟩ :=
    exists_graphIntegrand_eq (G := G) hG.smooth_chi hG.smooth_chiDual Pg hPg
  rw [funext fun x => funext fun y => funext fun w => heq x y w]
  exact isConfigurationIntegrable_regular hG.incl_eq hG.smooth_eta L hL ς

/-- Each term of the differential of the integrand is integrable. -/
theorem isConfigurationIntegrable_differentialTerm (hG : IsStokesGaugeData P G)
    (hΓ : IsGraph V G τ l Γ) (i : Fin (graphSlots V G τ l Γ).length) :
    IsConfigurationIntegrable P.orientation P.boundaryOrientation (differentialTerm Γ i) :=
  (isConfigurationIntegrable_differentialSlot hG hΓ i).const_mul _

/-- The integral of the differential of the integrand is the sum over the slots. -/
theorem configurationIntegral_differentialIntegrand_eq_sum (hG : IsStokesGaugeData P G)
    (hΓ : IsGraph V G τ l Γ) :
    configurationIntegral P.orientation P.boundaryOrientation (differentialIntegrand Γ) =
      ∑ i, configurationIntegral P.orientation P.boundaryOrientation (differentialTerm Γ i) :=
  (configurationIntegral_finsetSum Finset.univ _
    fun i _ => isConfigurationIntegrable_differentialTerm hG hΓ i).2

/-- The term at a slot without differential has integral zero. -/
theorem configurationIntegral_differentialTerm_eq_zero
    (i : Fin (graphSlots V G τ l Γ).length)
    (hi : ∀ x y, slotDifferentialAt Γ x y ((graphSlots V G τ l Γ).get i) = 0) :
    configurationIntegral P.orientation P.boundaryOrientation (differentialTerm Γ i) = 0 := by
  have h0 : differentialTerm Γ i = fun x y w => (0 : ℂ) :=
    funext fun x => funext fun y => funext fun w => by
      rw [differentialTerm, wedgeValue_eq_zero_of_mem
        (q := slotDegree Γ ((graphSlots V G τ l Γ).get i) + 1) ?_, Complex.ofReal_zero, mul_zero]
      refine List.mem_of_getElem (i := i.1) (h := by simp) ?_
      rw [List.getElem_set_self, slotDifferentialHom, hi x y]
  rw [h0]
  simp [configurationIntegral, configurationIntegrand]

/-- **With closed residual fields** the differential of the integrand is that of the boundary
fields and of the propagators. -/
theorem configurationIntegral_differentialIntegrand_of_closed (hG : IsStokesGaugeData P G)
    (hΓ : IsGraph V G τ l Γ)
    (hclosed : ∀ a : Fin l.length,
      Manifold.extDeriv (𝓡∂ (n + 1)) (residualFieldForm (G := G) a) = 0) :
    configurationIntegral P.orientation P.boundaryOrientation (differentialIntegrand Γ) =
      (∑ i ∈ edgeSlotSet Γ,
          configurationIntegral P.orientation P.boundaryOrientation (differentialTerm Γ i)) +
        ∑ i ∈ boundarySlotSet Γ,
          configurationIntegral P.orientation P.boundaryOrientation (differentialTerm Γ i) := by
  classical
  have hdisj : Disjoint (edgeSlotSet Γ) (boundarySlotSet Γ) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    obtain ⟨g, g', hg, -⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨b, hb⟩ := (Finset.mem_filter.mp hi').2
    exact absurd (hg.symm.trans hb) (by simp)
  rw [configurationIntegral_differentialIntegrand_eq_sum hG hΓ, ← Finset.sum_union hdisj]
  refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
    configurationIntegral_differentialTerm_eq_zero i fun x y => ?_).symm
  rw [Finset.mem_union, not_or] at hi
  rcases hs : (graphSlots V G τ l Γ).get i with (v | b) | g
  · rfl
  · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, b, hs⟩) hi.2
  · rcases e : Γ g with g' | a
    · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, g, g', hs, e⟩) hi.1
    · show insertionDifferentialAt x y g (Γ g) = 0
      rw [e]
      show (_ : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin _]→L[ℝ] ℝ).compContinuousLinearMap _ = 0
      rw [hclosed a]
      rfl

open Classical in
/-- **The Laplacian and the de Rham operator on the state**: the integrals of the differentials
of the integrands, and the graphs with the two coordinates at one vertex. -/
theorem coeff_laplacian_add_deRham_feynmanState [Fintype ι] (hG : IsStokesGaugeData P G)
    (K : ℕ) (l : List (G.variables ι).Point)
    (hclosed : ∀ a : Fin l.length,
      Manifold.extDeriv (𝓡∂ (n + 1)) (residualFieldForm (G := G) a) = 0) :
    PowerSeries.coeff K (constantCoefficient 1 2 *
          residualLaplacian G (feynmanState V G P.orientation P.boundaryOrientation) l) +
        PowerSeries.coeff K
          (boundaryDeRhamOperator G (feynmanState V G P.orientation P.boundaryOrientation) l) =
      (K.factorial : ℂ)⁻¹ • ((∑ τ : Fin K → V.Monomial,
        ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ l),
          hbarMonomial ((-1) ^ (n + 1) * Complex.I * graphConstant Γ *
            configurationIntegral P.orientation P.boundaryOrientation (differentialIntegrand Γ))
            (graphExponent Γ + 1)) +
        ∑ r, hbarMonomial ((laplacianSign G r : ℤ) : ℂ) 2 *
          loopRemainder V l P.orientation P.boundaryOrientation K r) := by
  have hconv := hG.feynmanStateConverges V
  rw [coeff_residualLaplacian_feynmanState hG.hasResidualKernel hconv,
    coeff_boundaryDeRhamOperator_feynmanState hG.isClopen_aPart.isClosed
      hG.isClopen_aPart.compl.isClosed hconv, ← smul_add, add_right_comm,
    ← Finset.sum_add_distrib]
  congr 2
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Γ hΓ => ?_
  rw [configurationIntegral_differentialIntegrand_of_closed hG (Finset.mem_filter.mp hΓ).2 hclosed,
    mul_add]
  simp [hbarMonomial, map_add, add_mul]

end BVBFV
