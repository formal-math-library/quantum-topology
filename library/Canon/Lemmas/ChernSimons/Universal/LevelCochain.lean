/-
Integral cocycles pulled back to smooth chains and real cochains with prescribed coboundary.
-/
import Canon.Geometry.Manifold.SmoothSingularChains.IntegralCohomology
import Canon.Lemmas.ChernSimons.SurfaceCycles
import Canon.Lemmas.Geometry.Manifold.CharacteristicPair
import Canon.Lemmas.SingularCohomology.Chains
import Mathlib.Algebra.Category.Grp.Injective

/-!
# Cochains on smooth chains from classes of the classifying space

An integral singular cocycle on a space `Y` and a continuous map `γ : M → Y` give an integral
cocycle on the smooth chains of `M`. On cycles its values depend only on the class of the cocycle
and the homotopy class of `γ`. A real homomorphism on chains that vanishes on cycles is the
composite of one on chains of one degree less with the boundary, the real numbers being divisible.

## Main results

* `Manifold.pulledCochain_mem_smoothCocycles`: the pulled back cochain is a cocycle.
* `Manifold.pulledCochain_eq_of_homotopic`: its values on cycles do not change under a homotopy.
* `Manifold.pulledCochain_eq_of_mk_eq`: nor with the choice of the cocycle in its class.
* `Manifold.exists_cochain_chainBoundary`: a real cochain with prescribed coboundary.
-/

open CategoryTheory Simplicial AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  {Y : Type} [TopologicalSpace Y] {k : ℕ}

/-- The values of a singular cochain on the images of smooth chains under a continuous map. -/
abbrev pulledCochain (I : ModelWithCorners ℝ E H) (γ : C(M, Y)) (α : singularCochain Y ℤ k) :
    (SmoothSimplex I M k →₀ ℤ) →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ fun σ => singularCochainMap ℤ ℤ k γ α σ.toSingular

/-- The pulled back cochain as a sum over the simplices of a chain. -/
theorem pulledCochain_apply (γ : C(M, Y)) (α : singularCochain Y ℤ k)
    (z : SmoothSimplex I M k →₀ ℤ) :
    pulledCochain I γ α z = z.sum fun σ m => m * singularCochainMap ℤ ℤ k γ α σ.toSingular := by
  simp [pulledCochain, Finsupp.linearCombination_apply]

variable [IsManifold I ∞ M]

/-- The coboundary of a cochain evaluates on a smooth chain as the cochain on its boundary. -/
theorem linearCombination_coboundary_eq_chainBoundary (b : singularCochain M ℤ k)
    (z : SmoothSimplex I M (k + 1) →₀ ℤ) :
    Finsupp.linearCombination ℤ
        (fun σ : SmoothSimplex I M (k + 1) => singularCoboundary ℤ M ℤ k b σ.toSingular) z =
      Finsupp.linearCombination ℤ b (toSingularChain k (chainBoundary k z)) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, hc, hd]
  | single σ n =>
    rw [← Finsupp.smul_single_one σ n, map_smul, map_smul, map_smul, map_smul,
      chainBoundary_single, map_sum, map_sum, Finsupp.linearCombination_single, one_smul]
    simp [singularCoboundary, toSingularChain_single, SmoothSimplex.δ_toSingular]

/-- A cocycle of `Y` pulls back to a cocycle on smooth chains. -/
theorem pulledCochain_mem_smoothCocycles (γ : C(M, Y))
    (α : singularCocyclesB ℤ Y ℤ (k + 1)) : pulledCochain I γ α.1 ∈ smoothCocycles I M k := by
  rw [smoothCocycles, LinearMap.mem_ker]
  refine LinearMap.ext fun z => ?_
  show pulledCochain I γ α.1 (chainBoundary (k + 1) z) = 0
  have h0 : singularCoboundary ℤ M ℤ (k + 1) (singularCochainMap ℤ ℤ (k + 1) γ α.1) = 0 := by
    rw [← singularCochainMap_singularCoboundary, show singularCoboundary ℤ Y ℤ (k + 1) α.1 = 0
      from α.2, map_zero]
  have h := linearCombination_coboundary_eq_chainBoundary (I := I)
    (singularCochainMap ℤ ℤ (k + 1) γ α.1) z
  rw [h0, toSingularChain, Finsupp.lmapDomain_apply, Finsupp.linearCombination_mapDomain] at h
  exact h.symm.trans (by simp [Finsupp.linearCombination_apply])

/-- A coboundary vanishes on smooth cycles. -/
theorem linearCombination_eq_zero_of_mem_singularCoboundaries {φ : singularCochain M ℤ (k + 1)}
    (hφ : φ ∈ singularCoboundariesB ℤ M ℤ (k + 1)) {z : SmoothSimplex I M (k + 1) →₀ ℤ}
    (hz : chainBoundary k z = 0) :
    Finsupp.linearCombination ℤ (fun σ : SmoothSimplex I M (k + 1) => φ σ.toSingular) z = 0 := by
  obtain ⟨b, rfl⟩ := hφ
  rw [linearCombination_coboundary_eq_chainBoundary, hz, map_zero, map_zero]

/-- Homotopic maps pull a cocycle back to cochains with equal values on cycles. -/
theorem pulledCochain_eq_of_homotopic {γ γ' : C(M, Y)} (h : γ.Homotopic γ')
    (α : singularCocyclesB ℤ Y ℤ (k + 1)) {z : SmoothSimplex I M (k + 1) →₀ ℤ}
    (hz : chainBoundary k z = 0) :
    pulledCochain I γ α.1 z = pulledCochain I γ' α.1 z := by
  obtain ⟨H⟩ := h
  have := linearCombination_eq_zero_of_mem_singularCoboundaries (I := I)
    (singularCochainMap_sub_mem_singularCoboundaries ℤ ℤ (k + 1) H α) hz
  rw [← sub_eq_zero]
  rw [← this]
  simp [Finsupp.linearCombination_apply, mul_sub, Finsupp.sum_sub]

/-- Cocycles of one class pull back to cochains with equal values on cycles. -/
theorem pulledCochain_eq_of_mk_eq (γ : C(M, Y)) {α α' : singularCocyclesB ℤ Y ℤ (k + 1)}
    (h : (Submodule.Quotient.mk α : singularCohomologyB ℤ Y ℤ (k + 1)) = Submodule.Quotient.mk α')
    {z : SmoothSimplex I M (k + 1) →₀ ℤ} (hz : chainBoundary k z = 0) :
    pulledCochain I γ α.1 z = pulledCochain I γ α'.1 z := by
  obtain ⟨β, hβ⟩ : α.1 - α'.1 ∈ singularCoboundariesB ℤ Y ℤ (k + 1) :=
    (Submodule.Quotient.eq
      ((singularCoboundariesB ℤ Y ℤ (k + 1)).submoduleOf (singularCocyclesB ℤ Y ℤ (k + 1)))).1 h
  have := linearCombination_eq_zero_of_mem_singularCoboundaries (I := I)
    (φ := singularCochainMap ℤ ℤ (k + 1) γ (α.1 - α'.1))
    ⟨singularCochainMap ℤ ℤ k γ β, by rw [← singularCochainMap_singularCoboundary, hβ]⟩ hz
  rw [← sub_eq_zero]
  rw [← this]
  simp [Finsupp.linearCombination_apply, mul_sub, Finsupp.sum_sub, map_sub]

/-- **A cochain with prescribed coboundary.** A real homomorphism on chains that vanishes on
cycles is the composite of a homomorphism on chains of one degree less with the boundary. -/
theorem exists_cochain_chainBoundary (φ : (SmoothSimplex I M (k + 1) →₀ ℤ) →+ ℝ)
    (hφ : ∀ z, chainBoundary k z = 0 → φ z = 0) :
    ∃ h : (SmoothSimplex I M k →₀ ℤ) →+ ℝ, ∀ C, h (chainBoundary k C) = φ C := by
  classical
  let d := (chainBoundary (I := I) (M := M) k).toAddMonoidHom
  have hker : d.ker ≤ φ.ker := fun C hC => hφ C hC
  let g : d.range →+ ℝ := (QuotientAddGroup.lift d.ker φ hker).comp
    (QuotientAddGroup.quotientKerEquivRange d).symm.toAddMonoidHom
  have hbaer : Module.Baer ℤ ℝ := Module.Baer.of_divisible ℝ
  obtain ⟨h, hh⟩ := hbaer.extension_property_addMonoidHom d.range.subtype
    Subtype.val_injective g
  refine ⟨h, fun C => ?_⟩
  have := DFunLike.congr_fun hh ⟨d C, C, rfl⟩
  refine this.trans ?_
  show QuotientAddGroup.lift d.ker φ hker
    ((QuotientAddGroup.quotientKerEquivRange d).symm ⟨d C, C, rfl⟩) = φ C
  rw [show (QuotientAddGroup.quotientKerEquivRange d).symm ⟨d C, C, rfl⟩ =
      (QuotientAddGroup.mk C : _ ⧸ d.ker) from
    (QuotientAddGroup.quotientKerEquivRange d).symm_apply_eq.2 rfl]
  exact QuotientAddGroup.lift_mk _ _ _

omit [IsManifold I ∞ M] in
/-- Pulling back along a composite with a smooth map is pulling back on pushed chains. -/
theorem pulledCochain_pushChain {E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type} [TopologicalSpace N]
    [ChartedSpace H' N] {f : M → N} (hf : ContMDiff I J ∞ f) (γ : C(N, Y))
    (α : singularCochain Y ℤ k) (z : SmoothSimplex I M k →₀ ℤ) :
    pulledCochain J γ α (pushChain hf k z) =
      pulledCochain I (γ.comp ⟨f, hf.continuous⟩) α z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single σ n =>
    rw [pushChain_single, pulledCochain, pulledCochain, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single]
    rfl

end Manifold
