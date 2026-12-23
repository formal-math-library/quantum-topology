/-
Regular points of maps read in parameters.
-/
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Regular points of maps read in parameters

A point of `ℂ × ℂ` is regular for a map into a manifold when the map is smooth there with
bijective differential and the value is an interior point.  A regular map read in parameters of
full rank is regular near the point.

## Main results

* `DiscEmbedding.eventually_isRegularAt_comp`: a regular map after parameters of full rank.
* `DiscEmbedding.eventually_contDiffAt_fibred`, `injective_fderiv_fibred`: parameters preserving
  the fibres.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  (J : ModelWithCorners ℝ EM HM) {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- The map is smooth at the point with bijective differential and an interior value. -/
structure IsRegularAt (G : ℂ × ℂ → M) (q : ℂ × ℂ) : Prop where
  /-- It is smooth at the point. -/
  contMDiffAt : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) J ∞ G q
  /-- The differential there is bijective. -/
  bijective_mfderiv : Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) J G q)
  /-- The value is an interior point. -/
  mem_interior : G q ∈ J.interior M

variable {J}

/-- Regularity is local. -/
theorem IsRegularAt.congr {G H : ℂ × ℂ → M} {q : ℂ × ℂ} (h : IsRegularAt J G q)
    (heq : H =ᶠ[𝓝 q] G) : IsRegularAt J H q := by
  refine ⟨h.contMDiffAt.congr_of_eventuallyEq heq, ?_, heq.self_of_nhds ▸ h.mem_interior⟩
  rw [heq.mfderiv_eq]
  exact h.bijective_mfderiv

/-- A point near which the map is a regular one is near regular points. -/
theorem eventually_isRegularAt_congr {G H : ℂ × ℂ → M} {q : ℂ × ℂ}
    (h : ∀ᶠ q' in 𝓝 q, IsRegularAt J G q') (heq : H =ᶠ[𝓝 q] G) :
    ∀ᶠ q' in 𝓝 q, IsRegularAt J H q' := by
  filter_upwards [h, heq.eventually_nhds] with q' h1 h2
  exact h1.congr h2

/-- **A regular map read in parameters of full rank is regular near the point.** -/
theorem eventually_isRegularAt_comp {S : Set (ℂ × ℂ)} (hS : IsOpen S) {G : ℂ × ℂ → M}
    (hG : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) J ∞ G S)
    (hb : ∀ p ∈ S, Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) J G p)) (hi : ∀ p ∈ S, G p ∈ J.interior M)
    {φ : ℂ × ℂ → ℂ × ℂ} {q : ℂ × ℂ} (hφ : ∀ᶠ q' in 𝓝 q, ContDiffAt ℝ ∞ φ q') (hq : φ q ∈ S)
    (hinj : Injective (fderiv ℝ φ q)) : ∀ᶠ q' in 𝓝 q, IsRegularAt J (G ∘ φ) q' := by
  have hc : ContinuousAt (fderiv ℝ φ) q :=
    (hφ.self_of_nhds.fderiv_right (m := 0) (by simp)).continuousAt
  have hbij : Bijective (fderiv ℝ φ q) :=
    ⟨hinj, (LinearMap.injective_iff_surjective (f := (fderiv ℝ φ q : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ))).1 hinj⟩
  have hopen : ∀ᶠ q' in 𝓝 q, fderiv ℝ φ q' ∈
      range ((↑) : ((ℂ × ℂ) ≃L[ℝ] ℂ × ℂ) → (ℂ × ℂ →L[ℝ] ℂ × ℂ)) :=
    hc.preimage_mem_nhds (ContinuousLinearEquiv.isOpen.mem_nhds
      ⟨(LinearEquiv.ofBijective (fderiv ℝ φ q : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) hbij).toContinuousLinearEquiv,
        ContinuousLinearMap.ext fun _ => rfl⟩)
  filter_upwards [hφ, hopen, hφ.self_of_nhds.continuousAt.preimage_mem_nhds (hS.mem_nhds hq)]
    with q' h1 ⟨L, hL⟩ h3
  have hGd : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) J G (φ q') :=
    (hG.contMDiffAt (hS.mem_nhds h3)).mdifferentiableAt (by simp)
  refine ⟨(hG.contMDiffAt (hS.mem_nhds h3)).comp q' h1.contMDiffAt, ?_, hi _ h3⟩
  rw [mfderiv_comp q' hGd (h1.contMDiffAt.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, ← hL]
  exact (hb _ h3).comp L.bijective

variable {ψ m : ℂ → ℂ} {p : ℂ} (β : ℂ) (K : ℂ →L[ℝ] ℂ)

/-- Parameters preserving the fibres are smooth. -/
theorem eventually_contDiffAt_fibred (hψ : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ ψ x)
    (hm : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ m x) :
    ∀ᶠ q in 𝓝 (p, (0 : ℂ)), ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => (ψ q.1, β + m q.1 * K q.2)) q := by
  filter_upwards [(continuous_fst.tendsto (p, (0 : ℂ))).eventually (hψ.and hm)] with q hq
  exact (hq.1.comp q contDiffAt_fst).prodMk
    (contDiffAt_const.add ((hq.2.comp q contDiffAt_fst).mul (K.contDiff.contDiffAt.comp q
      contDiffAt_snd)))

/-- Parameters preserving the fibres have full rank where their parts have. -/
theorem injective_fderiv_fibred (hψ : DifferentiableAt ℝ ψ p) (hψi : Injective (fderiv ℝ ψ p))
    (hm : DifferentiableAt ℝ m p) (hm0 : m p ≠ 0) (hK : Injective K) :
    Injective (fderiv ℝ (fun q : ℂ × ℂ => (ψ q.1, β + m q.1 * K q.2)) (p, 0)) := by
  have h1 := hψ.hasFDerivAt.comp (p, (0 : ℂ)) (f := Prod.fst) hasFDerivAt_fst
  have h2 := ((hm.hasFDerivAt.comp (p, (0 : ℂ)) (f := Prod.fst) hasFDerivAt_fst).fun_mul
    (K.hasFDerivAt.comp (p, (0 : ℂ)) (f := Prod.snd) hasFDerivAt_snd)).const_add β
  have h3 := h1.prodMk h2
  simp only [Function.comp_def] at h3
  rw [h3.fderiv, injective_iff_map_eq_zero]
  rintro ⟨a, b⟩ hab
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', add_apply, smul_apply,
    map_zero, zero_mul, add_zero, Prod.mk_eq_zero, smul_eq_mul] at hab
  exact Prod.ext ((injective_iff_map_eq_zero _).1 hψi _ hab.1)
    ((injective_iff_map_eq_zero _).1 hK _ ((mul_eq_zero.1 hab.2).resolve_left hm0))

end DiscEmbedding
