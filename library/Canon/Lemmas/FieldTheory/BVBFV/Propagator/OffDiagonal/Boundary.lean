/-
Closed kernels off the diagonal on the boundary.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.ClosedExtension
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.GaugeFixingShape
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.OffDiagonal.Extension
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.OffDiagonal.Periods
import Canon.Lemmas.Manifold.LocalCohomology.ProductMembers

/-!
# Closed kernels on the boundary

## Main results

* `BVBFV.IsClosedKernel.boundaryKernelIntegral_snd`,
  `BVBFV.IsClosedKernel.boundaryKernelIntegral_fst`: the periods that vanish.
* `BVBFV.GaugeFixing.exists_closed_extension_fst`: extension of closed fields on `∂₂M`.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology
open Manifold Manifold.LocalCohomology FieldTheoryResults.BVBFV FieldTheoryResults.BV

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

section Boundary

variable {δ : P.PairForm n}

/-- The boundary part of a closed kernel is smooth. -/
theorem IsClosedKernel.isSmoothForm_boundaryPart (h : IsClosedKernel P δ) :
    IsSmoothForm ((𝓡 n).prod (𝓡 n)) (boundaryPart δ) := by
  refine isSmoothForm_of_forall_contDiffWithinAt fun z => ?_
  set e := extChartAt ((𝓡 n).prod (𝓡 n)) z
  by_cases hz : z.1 ∈ P.bPart ∧ z.2 ∈ P.aPart
  · refine (contDiffWithinAt_formInChart_pullback
      (Eventually.of_forall fun z' => (P.smooth_incl.prodMap P.smooth_incl) z')
      (h.smooth _ (incl_ne_incl hz))).congr_of_eventuallyEq_of_mem
      (formInChart_eventuallyEq_of_eventuallyEq z (mem_extChartAt_target z) ?_) (mem_range_self _)
    rw [e.left_inv (mem_extChartAt_source z)]
    filter_upwards [isClopen_boundaryPairs.isOpen.mem_nhds hz] with y hy
    exact boundaryPart_of_mem δ hy.1 hy.2
  · refine (isSmoothForm_zero z _ (mem_extChartAt_target z) |>.mono_of_mem_nhdsWithin
      (extChartAt_target_mem_nhdsWithin z)).congr_of_eventuallyEq_of_mem
      (formInChart_eventuallyEq_of_eventuallyEq z (mem_extChartAt_target z) ?_) (mem_range_self _)
    rw [e.left_inv (mem_extChartAt_source z)]
    filter_upwards [isClopen_boundaryPairs.isClosed.isOpen_compl.mem_nhds hz] with y hy
    exact boundaryPart_of_not_mem δ hy

/-- It is closed. -/
theorem IsClosedKernel.extDeriv_boundaryPart (h : IsClosedKernel P δ) :
    extDeriv ((𝓡 n).prod (𝓡 n)) (boundaryPart δ) = 0 := by
  funext z
  by_cases hz : z.1 ∈ P.bPart ∧ z.2 ∈ P.aPart
  · rw [extDeriv_congr_of_eqOn isClopen_boundaryPairs.isOpen
      (fun y hy => boundaryPart_of_mem δ hy.1 hy.2) hz,
      extDeriv_pullback_apply
        (Eventually.of_forall fun z' => (P.smooth_incl.prodMap P.smooth_incl) z')
        ((h.smooth _ (incl_ne_incl hz)).differentiableWithinAt
          (show (∞ : WithTop ℕ∞) ≠ 0 by simp))]
    exact BoundaryKernel.pullback_eq_zero_apply (h.closed _ (incl_ne_incl hz))
  · exact (extDeriv_congr_of_eqOn isClopen_boundaryPairs.isClosed.isOpen_compl (η' := 0)
      (fun y hy => boundaryPart_of_not_mem δ hy) hz).trans (extDeriv_zero_apply z)

variable {p q : ℕ} {ψ : (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ}
  {φ : (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ}

/-- The periods with a closed form on the manifold in the second point. -/
theorem IsClosedKernel.boundaryKernelIntegral_snd (h : IsClosedKernel P δ) (hpq : p + q = n)
    (hψ : IsSmoothForm (𝓡 n) ψ) (hψd : extDeriv (𝓡 n) ψ = 0) (hψA : ∀ y ∈ P.aPart, ψ y = 0)
    {Φ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hΦ : IsSmoothForm (𝓡∂ (n + 1)) Φ) (hΦd : extDeriv (𝓡∂ (n + 1)) Φ = 0)
    (hφA : ∀ y ∈ P.aPart, φ y = pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl Φ y)
    (hφ : ∀ y ∉ P.aPart, φ y = 0) : boundaryKernelIntegral δ ψ φ = 0 := by
  have h0 := h.integral_eq_zero hpq hψ hψd hψA hΦ hΦd hφA hφ
  set E₂ := pullback ((𝓡 n).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
    (Prod.map P.incl P.incl) δ
  set Ψ := pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) (Prod.fst : P.N × P.N → P.N) ψ
  set φ₂ := pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) (Prod.snd : P.N × P.N → P.N) φ
  have hl : integral ((𝓡 n).prod (𝓡 n)) (P.boundaryOrientation.prod P.boundaryOrientation)
      (wedgeForms (wedgeForms E₂ Ψ) φ₂) = (-1 : ℝ) ^ (n * p) * boundaryKernelIntegral δ ψ φ := by
    rw [wedgeForms_comm E₂ Ψ, wedgeForms_smul_left, integral_smul_form _ _ _ (by simp; omega),
      wedgeForms_castForm_left, integral_castForm, wedgeForms_assoc, integral_castForm]
    rfl
  rw [hl] at h0
  exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ (by norm_num))

/-- The periods with a closed form on the manifold in the first point. -/
theorem IsClosedKernel.boundaryKernelIntegral_fst (h : IsClosedKernel P δ) (hpq : p + q = n)
    (hψs : IsSmoothForm (𝓡 n) ψ) (hψ : ∀ y ∉ P.bPart, ψ y = 0) (hφ : IsSmoothForm (𝓡 n) φ)
    (hφd : extDeriv (𝓡 n) φ = 0) (hφB : ∀ y ∈ P.bPart, φ y = 0)
    {Ψ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ}
    (hΨ : IsSmoothForm (𝓡∂ (n + 1)) Ψ) (hΨd : extDeriv (𝓡∂ (n + 1)) Ψ = 0)
    (hψB : ∀ y ∈ P.bPart, ψ y = pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl Ψ y) :
    boundaryKernelIntegral δ ψ φ = 0 := by
  have h0 := h.opposite.integral_eq_zero ((add_comm q p).trans hpq) hφ hφd hφB hΨ hΨd hψB hψ
  set I₂ := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  have hσ := (contMDiff_swap (P := P)).mdifferentiable (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  set S : P.N × P.N → P.N × P.N := Prod.swap
  have hS : ContMDiff ((𝓡 n).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) ∞ S :=
    contMDiff_snd.prodMk contMDiff_fst
  have hSd := hS.mdifferentiable (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  have hii := (P.smooth_incl.prodMap P.smooth_incl).mdifferentiable
    (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  set E₂ := pullback ((𝓡 n).prod (𝓡 n)) I₂ (Prod.map P.incl P.incl) δ
  set ψ₁ := pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) (Prod.fst : P.N × P.N → P.N) ψ
  set φ₂ := pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) (Prod.snd : P.N × P.N → P.N) φ
  have hB : wedgeForms (wedgeForms E₂ φ₂) ψ₁ =
      wedgeForms (wedgeForms (boundaryPart δ) φ₂) ψ₁ := by
    funext z
    by_cases hz : z.1 ∈ P.bPart ∧ z.2 ∈ P.aPart
    · show wedgeAt (E := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
        (wedgeAt (E := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) _ _) _ = _
      rw [show E₂ z = boundaryPart δ z from (boundaryPart_of_mem δ hz.1 hz.2).symm]
      rfl
    · by_cases h₁ : z.1 ∈ P.bPart
      · have h₂ : z.2 ∈ P.bPart := fun h₂ => hz ⟨h₁, h₂⟩
        have h0 : φ₂ z = 0 := BoundaryKernel.pullback_eq_zero_apply (hφB _ h₂)
        exact (BoundaryKernel.wedgeForms_eq_zero_left
          (BoundaryKernel.wedgeForms_eq_zero_right h0)).trans
          (BoundaryKernel.wedgeForms_eq_zero_left
            (BoundaryKernel.wedgeForms_eq_zero_right h0)).symm
      · have h0 : ψ₁ z = 0 := BoundaryKernel.pullback_eq_zero_apply (hψ _ h₁)
        exact (BoundaryKernel.wedgeForms_eq_zero_right h0).trans
          (BoundaryKernel.wedgeForms_eq_zero_right h0).symm
  have hsm : IsSmoothForm ((𝓡 n).prod (𝓡 n)) (wedgeForms (wedgeForms E₂ φ₂) ψ₁) :=
    hB ▸ WedgeAlgebra.isSmoothForm_wedgeForms (WedgeAlgebra.isSmoothForm_wedgeForms
      h.isSmoothForm_boundaryPart (hφ.pullback contMDiff_snd)) (hψs.pullback contMDiff_fst)
  have e : wedgeForms (wedgeForms
      (pullback ((𝓡 n).prod (𝓡 n)) I₂ (Prod.map P.incl P.incl) (transposeForm δ))
      (pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.fst φ))
      (pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.snd ψ) =
      pullback ((𝓡 n).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) S (wedgeForms (wedgeForms E₂ φ₂) ψ₁) := by
    rw [WedgeAlgebra.pullback_wedgeForms, WedgeAlgebra.pullback_wedgeForms,
      ← pullback_comp hii hSd, ← pullback_comp mdifferentiable_snd hSd,
      ← pullback_comp mdifferentiable_fst hSd, transposeForm, ← pullback_comp hσ hii]
    rfl
  have h1 : integral ((𝓡 n).prod (𝓡 n)) (P.boundaryOrientation.prod P.boundaryOrientation)
      (pullback ((𝓡 n).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) S (wedgeForms (wedgeForms E₂ φ₂) ψ₁)) = 0 :=
    e ▸ h0
  rw [integral_pullback_prod_swap _ _ (𝓡 n).range_eq_univ (𝓡 n).range_eq_univ hsm,
    finrank_euclideanSpace_fin, wedgeForms_comm, integral_smul_form _ _ _ (by simp; omega),
    integral_castForm] at h1
  have hne : ∀ k : ℕ, (-1 : ℝ) ^ k ≠ 0 := fun k => pow_ne_zero _ (by norm_num)
  exact (mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (hne _))).resolve_left (hne _)

end Boundary

namespace GaugeFixing

variable (G : GaugeFixing P)

/-- **A closed `𝔹`-field orthogonal to the representatives of `H(M, ∂₁M)` extends to a closed
form on the manifold.** -/
theorem exists_closed_extension_fst {r : ℕ} (ψ : formsOn P P.bPart r)
    (hd : Manifold.extDeriv (𝓡 n) ψ.1 = 0)
    (h : ∀ (k : ℕ) (x : P.cohomologyA k), boundaryWedgeIntegral
      (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repA k x).1.1) ψ.1 = 0) :
    ∃ Ψ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin r]→L[ℝ] ℝ,
      IsSmoothForm (𝓡∂ (n + 1)) Ψ ∧ Manifold.extDeriv (𝓡∂ (n + 1)) Ψ = 0 ∧
      ∀ y ∈ P.bPart, ψ.1 y = pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl Ψ y :=
  G.opposite.exists_closed_extension ψ hd fun k x => by
    obtain ⟨y, rfl⟩ := (classOfEq P.aPart_eq_opposite_bPart k).surjective x
    have e : (G.opposite.repB k (classOfEq P.aPart_eq_opposite_bPart k y)).1.1 = (G.repA k y).1.1 :=
      repOfEq_classOfEq _ G.repA k y
    rw [e]
    exact h k y

/-- A form orthogonal to the representatives of a basis of `H(M, ∂₁M)` is so to all. -/
theorem boundaryWedgeIntegral_repA_eq_zero_of_basis (c : ResidualBases G) {r : ℕ}
    {θ : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin r]→L[ℝ] ℝ} (hθ : IsSmoothForm (𝓡 n) θ)
    (h : ∀ p i, boundaryWedgeIntegral θ
      (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repA _ (c.basisA p i)).1.1) = 0) (k : ℕ)
    (x : P.cohomologyA k) : boundaryWedgeIntegral θ
      (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repA k x).1.1) = 0 := by
  have hadd : ∀ {k} (a b : P.cohomologyA k), boundaryWedgeIntegral θ
      (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repA k (a + b)).1.1) =
      boundaryWedgeIntegral θ (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repA k a).1.1) +
        boundaryWedgeIntegral θ (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repA k b).1.1) :=
    fun {k} a b => by
      rw [map_add, show (G.repA k a + G.repA k b).1.1 =
        (G.repA k a).1.1 + (G.repA k b).1.1 from rfl, pullback_add]
      exact integral_wedgeForms_add_right _ hθ ((G.repA k a).1.2.1.pullback P.smooth_incl)
        ((G.repA k b).1.2.1.pullback P.smooth_incl)
  have hsmul : ∀ {k} (t : ℝ) (a : P.cohomologyA k), boundaryWedgeIntegral θ
      (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repA k (t • a)).1.1) =
      t * boundaryWedgeIntegral θ (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repA k a).1.1) :=
    fun {k} t a => by
      rw [map_smul, show (t • G.repA k a).1.1 = t • (G.repA k a).1.1 from rfl,
        Manifold.pullback_smul]
      exact integral_wedgeForms_smul_right _ _ _ _
  have hzero : ∀ k, boundaryWedgeIntegral θ
      (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repA k 0).1.1) = 0 := fun k => by
    have := hsmul (k := k) 0 0
    rwa [zero_smul, zero_mul] at this
  by_cases hk : k < n + 2
  · induction (c.basisA ⟨k, hk⟩).mem_span x using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h ⟨k, hk⟩ i
    | zero => exact hzero k
    | add a b _ _ ha hb => rw [hadd, ha, hb, add_zero]
    | smul t a _ ha => rw [hsmul, ha, mul_zero]
  · rw [P.cohomologyA_eq_zero (by omega) x]
    exact hzero k

/-- A form orthogonal to the representatives of a basis of `H(M, ∂₂M)` is so to all. -/
theorem boundaryWedgeIntegral_repB_eq_zero_of_basis (c : ResidualBases G) {r : ℕ}
    {θ : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin r]→L[ℝ] ℝ} (hθ : IsSmoothForm (𝓡 n) θ)
    (h : ∀ p i, boundaryWedgeIntegral θ
      (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repB _ (c.basisB p i)).1.1) = 0) (k : ℕ)
    (x : P.cohomologyB k) : boundaryWedgeIntegral θ
      (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repB k x).1.1) = 0 := by
  have hadd : ∀ {k} (a b : P.cohomologyB k), boundaryWedgeIntegral θ
      (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repB k (a + b)).1.1) =
      boundaryWedgeIntegral θ (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repB k a).1.1) +
        boundaryWedgeIntegral θ (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repB k b).1.1) :=
    fun {k} a b => by
      rw [map_add, show (G.repB k a + G.repB k b).1.1 =
        (G.repB k a).1.1 + (G.repB k b).1.1 from rfl, pullback_add]
      exact integral_wedgeForms_add_right _ hθ ((G.repB k a).1.2.1.pullback P.smooth_incl)
        ((G.repB k b).1.2.1.pullback P.smooth_incl)
  have hsmul : ∀ {k} (t : ℝ) (a : P.cohomologyB k), boundaryWedgeIntegral θ
      (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repB k (t • a)).1.1) =
      t * boundaryWedgeIntegral θ (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repB k a).1.1) :=
    fun {k} t a => by
      rw [map_smul, show (t • G.repB k a).1.1 = t • (G.repB k a).1.1 from rfl,
        Manifold.pullback_smul]
      exact integral_wedgeForms_smul_right _ _ _ _
  have hzero : ∀ k, boundaryWedgeIntegral θ
      (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repB k 0).1.1) = 0 := fun k => by
    have := hsmul (k := k) 0 0
    rwa [zero_smul, zero_mul] at this
  by_cases hk : k < n + 2
  · obtain ⟨p, hp, rfl⟩ : ∃ p, p < n + 2 ∧ k = n + 1 - p := ⟨n + 1 - k, by omega, by omega⟩
    induction (c.basisB ⟨p, hp⟩).mem_span x using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h ⟨p, hp⟩ i
    | zero => exact hzero _
    | add a b _ _ ha hb => rw [hadd, ha, hb, add_zero]
    | smul t a _ ha => rw [hsmul, ha, mul_zero]
  · rw [P.cohomologyB_eq_zero (by omega) x]
    exact hzero k

end GaugeFixing

end BVBFV
