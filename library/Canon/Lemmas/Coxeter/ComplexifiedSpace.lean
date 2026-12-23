/-
The complement of a complexified reflection arrangement, in the complexified space itself.
-/
import Canon.Coxeter.ArtinOrbitSpace
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Homeomorph.Quotient

/-!
# The complexified reflection arrangement in `ℂ ⊗ V`

The library writes a vector `x + iy` of the complexification of `V` as the pair `(x, y)`.  Here the
pairs are compared with the tensor product `ℂ ⊗ V`, on which the Coxeter group acts complex
linearly: the complement of the arrangement is what the hyperplanes `ℂ ⊗ H_r` leave of it.

## Main results

* `CoxeterMatrix.exists_homeomorph_complexification`: the comparison of the spaces, with their
  topologies, actions and arrangements.
* `CoxeterMatrix.nonempty_homeomorph_orbitSpace`: the comparison of the orbit spaces.
-/

open TensorProduct

namespace CoxeterMatrix

/-- The pair `(x, y)` as the vector `1 ⊗ x + i ⊗ y` of the complexification. -/
private noncomputable def pairEquiv (E : Type*) [AddCommGroup E] [Module ℝ E] :
    (E × E) ≃ₗ[ℝ] ℂ ⊗[ℝ] E :=
  (LinearEquiv.prodCongr (TensorProduct.lid ℝ E).symm (TensorProduct.lid ℝ E).symm).trans
    ((TensorProduct.prodLeft ℝ ℝ ℝ ℝ E).symm.trans
      (TensorProduct.congr Complex.equivRealProdLm.symm (LinearEquiv.refl ℝ E)))

private theorem pairEquiv_apply {E : Type*} [AddCommGroup E] [Module ℝ E] (p : E × E) :
    pairEquiv E p = (1 : ℂ) ⊗ₜ[ℝ] p.1 + Complex.I ⊗ₜ[ℝ] p.2 := by
  have h : (LinearEquiv.prodCongr (TensorProduct.lid ℝ E).symm (TensorProduct.lid ℝ E).symm p) =
      TensorProduct.prodLeft ℝ ℝ ℝ ℝ E ((1, 0) ⊗ₜ p.1 + (0, 1) ⊗ₜ p.2) := by
    simp
  simp only [pairEquiv, LinearEquiv.trans_apply, h, LinearEquiv.symm_apply_apply, map_add,
    TensorProduct.congr_tmul, LinearEquiv.refl_apply]
  rfl

variable {B : Type*} [Finite B] (M : CoxeterMatrix B) [TopologicalSpace (ℂ ⊗[ℝ] (B → ℝ))]
  [IsTopologicalAddGroup (ℂ ⊗[ℝ] (B → ℝ))] [ContinuousSMul ℂ (ℂ ⊗[ℝ] (B → ℝ))]
  [T2Space (ℂ ⊗[ℝ] (B → ℝ))]

/-- **The complexified arrangement in `ℂ ⊗ V`.**  The pair `(x, y)` stands for the vector
`1 ⊗ x + i ⊗ y`.  This is a homeomorphism for the topology of `ℂ ⊗ V` as a complex vector space of
finite dimension, it carries the diagonal action of the Coxeter group to the complex linear one, and
the complement of the arrangement to the vectors outside the hyperplanes `ℂ ⊗ H_r`. -/
theorem exists_homeomorph_complexification :
    ∃ e : (B → ℝ) × (B → ℝ) ≃ₜ ℂ ⊗[ℝ] (B → ℝ),
      (∀ p, e p = (1 : ℂ) ⊗ₜ[ℝ] p.1 + Complex.I ⊗ₜ[ℝ] p.2) ∧
      (∀ w p, e (M.titsRepresentation w p.1, M.titsRepresentation w p.2) =
        (M.titsRepresentation w).baseChange ℂ (e p)) ∧
      ∀ p, p ∈ M.complexArrangementComplement ↔ ∀ r, M.toCoxeterSystem.IsReflection r →
        e p ∉ (LinearMap.eqLocus (M.titsRepresentation r) LinearMap.id).baseChange ℂ := by
  have hsmul : ContinuousSMul ℝ (ℂ ⊗[ℝ] (B → ℝ)) := ⟨by
    have h : (fun p : ℝ × (ℂ ⊗[ℝ] (B → ℝ)) => p.1 • p.2) = fun p => (p.1 : ℂ) • p.2 :=
      funext fun p => (algebraMap_smul ℂ p.1 p.2).symm
    rw [h]
    fun_prop⟩
  have hw (f : Module.End ℝ (B → ℝ)) (p : (B → ℝ) × (B → ℝ)) :
      pairEquiv _ (f p.1, f p.2) = f.baseChange ℂ (pairEquiv _ p) := by
    simp [pairEquiv_apply]
  refine ⟨(pairEquiv (B → ℝ)).toContinuousLinearEquiv.toHomeomorph, pairEquiv_apply,
    fun w => hw _, fun p => forall₂_congr fun r _ => not_congr ?_⟩
  change _ ↔ pairEquiv _ p ∈ _
  constructor
  · rintro ⟨hx, hy⟩
    rw [pairEquiv_apply]
    exact add_mem (Submodule.tmul_mem_baseChange_of_mem _ hx)
      (Submodule.tmul_mem_baseChange_of_mem _ hy)
  · intro h
    have h2 : (M.titsRepresentation r).baseChange ℂ (pairEquiv _ p) = pairEquiv _ p := by
      rw [Submodule.baseChange_eq_span] at h
      generalize pairEquiv _ p = u at h
      induction h using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨x, hx, rfl⟩ := hv
        exact congrArg (TensorProduct.mk ℝ ℂ (B → ℝ) 1) hx
      | zero => exact map_zero _
      | add v w _ _ hv hw => rw [map_add, hv, hw]
      | smul c v _ hv => rw [map_smul, hv]
    rw [← hw] at h2
    exact Prod.ext_iff.1 ((pairEquiv _).injective h2)

/-- **The orbit space of the complement in `ℂ ⊗ V`**, with the quotient topology, is the orbit space
of the pairs. -/
theorem nonempty_homeomorph_orbitSpace
    (Y : Set (ℂ ⊗[ℝ] (B → ℝ)))
    (hY : ∀ v, v ∈ Y ↔ ∀ r, M.toCoxeterSystem.IsReflection r →
      v ∉ (LinearMap.eqLocus (M.titsRepresentation r) LinearMap.id).baseChange ℂ)
    [MulAction M.Group Y]
    (hsmul : ∀ (w : M.Group) (v : Y),
      ((w • v : Y) : ℂ ⊗[ℝ] (B → ℝ)) = (M.titsRepresentation w).baseChange ℂ v) :
    Nonempty (M.titsRepresentation.DiagonalOrbitSpace M.complexArrangementComplement ≃ₜ
      MulAction.orbitRel.Quotient M.Group Y) := by
  obtain ⟨e, -, hw, hp⟩ := M.exists_homeomorph_complexification
  let f : M.complexArrangementComplement ≃ₜ Y :=
    e.subtype fun p => (hp p).trans (hY _).symm
  refine ⟨Homeomorph.Quotient.congr f fun p q => ?_⟩
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  have key (w : M.Group) (p q : M.complexArrangementComplement) :
      w • f p = f q ↔ (M.titsRepresentation w p.1.1, M.titsRepresentation w p.1.2) = q.1 := by
    rw [← Subtype.coe_inj, hsmul]
    exact (Eq.congr_left (hw w p.1).symm).trans e.injective.eq_iff
  constructor
  · rintro ⟨w, h⟩
    exact ⟨w⁻¹, inv_smul_eq_iff.2 ((key w p q).2 h).symm⟩
  · rintro ⟨w, h⟩
    exact ⟨w⁻¹, (key _ p q).1 (inv_smul_eq_iff.2 h.symm)⟩

end CoxeterMatrix
