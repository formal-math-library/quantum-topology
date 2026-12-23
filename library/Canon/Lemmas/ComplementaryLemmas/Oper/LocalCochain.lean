/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Algebra.Lie.ChevalleyEilenberg
import Canon.RepresentationTheory.GeometricLanglands.KacMoody.Wakimoto
import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# The linear term of a local functional on the loop space

The translation `T` of the jet coordinates `y_{α,m}` raises `m`. So a polynomial `p` in them whose
integral `∫ p dz` vanishes has no term `y_{α,0}`.
-/

open LieAlgebra MvPolynomial
open scoped TensorProduct

namespace ComplementaryLemmas

variable {k σ g : Type*} [CommRing k] [LieRing g] [LieAlgebra k g]

/-- The translation `T` has its values in the ideal of the `y_{α,m}` with `m ≠ 0`. -/
theorem translation_mem (q : JetSpace.coordinateRing k σ) :
    JetSpace.translation k σ q ∈
      Ideal.span (X '' {p : σ × ℕ | p.2 ≠ 0} : Set (JetSpace.coordinateRing k σ)) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [JetSpace.translation]
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [Derivation.leibniz, JetSpace.translation, mkDerivation_X]
    refine add_mem (Ideal.mul_mem_left _ _ (Submodule.smul_of_tower_mem _ _
      (Ideal.subset_span ⟨_, by simp, rfl⟩))) (Ideal.mul_mem_left _ _ hp)

/-- `T q` has no term `y_{α,0}`. -/
theorem coeff_translation (α : σ) (q : JetSpace.coordinateRing k σ) :
    coeff (Finsupp.single (α, 0) 1) (JetSpace.translation k σ q) = 0 := by
  by_contra h
  obtain ⟨i, hi, h0⟩ := mem_ideal_span_X_image.1 (translation_mem q) _ (mem_support_iff.2 h)
  rw [Finsupp.single_apply_ne_zero] at h0
  exact hi (h0.1 ▸ rfl)

/-- A polynomial `p` in the jet coordinates as a `0`-cochain of `L₊𝔤`. -/
theorem chevalleyCochainMap_elim0 (p : JetSpace.coordinateRing k σ)
    (v : Fin 0 → PowerSeries k ⊗[k] g) :
    chevalleyCochainMap k g _ 0 (p ⊗ₜ exteriorPower.ιMulti k 0 Fin.elim0) v = p := by
  simp [chevalleyCochainMap, exteriorPower.alternatingMapLinearEquiv_symm_apply]

/-- If the local `0`-cochain `∫ p dz` vanishes, then `p` has no term `y_{α,0}`. -/
theorem coeff_chevalleyCochainMap_zero (α : σ)
    {x : JetSpace.coordinateRing k σ ⊗[k] ⋀[k]^0 (ℕ →₀ Module.Dual k g)}
    (hx : x ∈ Submodule.comap (chevalleyCochainMap k g (JetSpace.coordinateRing k σ) 0)
      (LinearMap.range (JetSpace.superderivation k σ g 0 ∘ₗ
          chevalleyCochainMap k g (JetSpace.coordinateRing k σ) 0) ⊔
        Submodule.span k {c | 0 = 0 ∧ ∀ v, c v = 1})) :
    coeff (Finsupp.single (α, 0) 1) (chevalleyCochainMap k g _ 0 x Fin.elim0) = 0 := by
  obtain ⟨_, ⟨B, rfl⟩, z, hz, h⟩ := Submodule.mem_sup.1 hx
  have hz0 : coeff (Finsupp.single (α, 0) 1) (z Fin.elim0) = 0 := by
    clear h
    induction hz using Submodule.span_induction with
    | mem c hc =>
      classical rw [hc.2, coeff_one, if_neg (Finsupp.single_ne_zero.2 one_ne_zero).symm]
    | zero => rfl
    | add a b _ _ ha hb => rw [AlternatingMap.add_apply, coeff_add, ha, hb, add_zero]
    | smul r a _ ha => rw [AlternatingMap.smul_apply, coeff_smul, ha, smul_zero]
  have hT : JetSpace.superderivation k σ g 0 (chevalleyCochainMap k g _ 0 B) Fin.elim0 =
      JetSpace.translation k σ (chevalleyCochainMap k g _ 0 B Fin.elim0) := by
    simp [JetSpace.superderivation, LieModule.Cohomology.cochainDerivation]
  rw [← h, AlternatingMap.add_apply, coeff_add, hz0, add_zero]
  exact hT ▸ coeff_translation α _

end ComplementaryLemmas
