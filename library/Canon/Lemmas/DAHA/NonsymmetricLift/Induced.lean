/-
The nonsymmetric module as an induced module, against any other one.
-/
import Canon.DAHA.RankOne.InducedModule.Basic
import Canon.Lemmas.DAHA.NonsymmetricLift.FreeModule
import Canon.Lemmas.DAHA.RankOne.Retraction
import Canon.Lemmas.Skein.QuantumTorusSymmetric

/-!
# The induced module among the nonsymmetric modules

Over a `ℚ`-algebra the induced module `A_q ⊗ M` is a nonsymmetric module of
`M`. It maps to every nonsymmetric module compatibly with `M`, and as
`(q⁴ - 1) v` is a combination of monomials applied to invariant vectors, this map has kernel and
cokernel killed by `q⁴ - 1`: every nonsymmetric module is the induced one once `q⁴ - 1` is
inverted.

## Main results

* `DAHA.RankOne.isNonsymmetricModule_inducedModule`
* `DAHA.RankOne.exists_inducedModule_comparison`
-/

open Skein FurtherNotions.NonsymmetricModule
open scoped TensorProduct

noncomputable section

namespace DAHA.RankOne

variable {R : Type*} [CommRing R] [Algebra ℚ R] {q : Rˣ} {M : Type*} [AddCommGroup M] [Module R M]
  (ρ : QuantumTorus.symmetricSubalgebra q detForm →ₐ[R] Module.End R M)

/-- **The induced module is a nonsymmetric module**, whatever `q`. -/
theorem isNonsymmetricModule_inducedModule : IsNonsymmetricModule ρ (toInducedModule ρ) := by
  let h2 : Invertible (2 : R) := ⟨algebraMap ℚ R (1 / 2), by
      rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num, by
      rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num⟩
  obtain ⟨π, hπ⟩ := exists_retraction_inducedModule ρ
  have hs := s_smul_toInducedModule ρ
  have hsingle : ∀ (g : Multiplicative (ZMod 2)) (u : QuantumTorus R q detForm) m,
      (SkewMonoidAlgebra.single g u : CrossedProduct R q) • toInducedModule ρ m =
        ofTorus q u • toInducedModule ρ m := fun g u m => by
    rcases ((by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) g.toAdd) with h | h
    · obtain rfl : g = 1 := h
      rfl
    · obtain rfl : g = Multiplicative.ofAdd 1 := h
      conv_rhs => rw [← hs m, ← mul_smul]
      congr 1
      rw [ofTorus_apply, s, SkewMonoidAlgebra.single_mul_single, one_mul, one_smul, mul_one]
  refine ⟨fun a b h => by rw [← hπ a, h, hπ], fun x => ⟨?_, fun hx => ?_⟩,
    toInducedModule_action ρ⟩
  · rintro ⟨m, rfl⟩
    exact (symmetrizer_smul_eq_self_iff _).2 (hs m)
  rw [← hx]
  clear hx
  obtain ⟨y, rfl⟩ := (inducedRelations ρ).mkQ_surjective x
  induction y using TensorProduct.induction_on with
  | zero => exact ⟨0, by rw [map_zero, map_zero, smul_zero]⟩
  | add a b ha hb =>
    obtain ⟨u, hu⟩ := ha
    obtain ⟨v, hv⟩ := hb
    exact ⟨u + v, by rw [map_add, map_add, smul_add, hu, hv]⟩
  | tmul b m =>
    rw [← smul_toInducedModule]
    induction b using SkewMonoidAlgebra.induction_on with
    | zero => exact ⟨0, by rw [map_zero, zero_smul, smul_zero]⟩
    | add a b ha hb =>
      obtain ⟨u, hu⟩ := ha
      obtain ⟨v, hv⟩ := hb
      exact ⟨u + v, by rw [map_add, add_smul, smul_add, hu, hv]⟩
    | single g u =>
      refine ⟨algebraMap ℚ R (1 / 2) • ρ (QuantumTorus.symmetrization q detForm u) m, ?_⟩
      rw [hsingle, map_smul, toInducedModule_action, QuantumTorus.coe_symmetrization, symmetrizer,
        smul_assoc, add_smul, one_smul, ← mul_smul (s q), s_mul_ofTorus,
        mul_smul (ofTorus q _) (s q), hs, map_add, add_smul]

/-- **Comparison.** The induced module maps to every module with symmetric part `M` compatibly
with `M`, with kernel and cokernel killed by `q⁴ - 1`. -/
theorem exists_inducedModule_comparison {N : Type*} [AddCommGroup N]
    [Module (CrossedProduct R q) N] [Module R N] [IsScalarTower R (CrossedProduct R q) N]
    {η : M →ₗ[R] N} (hη : IsNonsymmetricModule ρ η) :
    ∃ φ : InducedModule ρ →ₗ[CrossedProduct R q] N,
      (∀ m, φ (toInducedModule ρ m) = η m) ∧
        (∀ z, φ z = 0 → ((q : R) ^ 4 - 1) • z = 0) ∧
          ∀ y, ((q : R) ^ 4 - 1) • y ∈ LinearMap.range φ := by
  obtain ⟨φ, hφ⟩ := exists_hom
    (fun m => (symmetrizer_smul_eq_self_iff _).1 ((hη.2.1 _).1 ⟨m, rfl⟩)) hη.2.2
  let τ := TorusRep.ofModule q (InducedModule ρ)
  let σ := TorusRep.ofModule q N
  have hφR : ∀ (r : R) z, φ (r • z) = r • φ z := fun r z => by
    rw [← algebraMap_smul (CrossedProduct R q) r z, map_smul, algebraMap_smul]
  have hφm : ∀ i k z, φ (τ.mono i k z) = σ.mono i k (φ z) := fun i k z => by
    rw [TorusRep.ofModule_mono_apply, TorusRep.ofModule_mono_apply, hφR, map_smul]
  have hφe : ∀ z, φ (τ.e z) = σ.e (φ z) := fun z => by
    rw [TorusRep.e_apply, TorusRep.e_apply, map_add, TorusRep.ofModule_s_apply,
      TorusRep.ofModule_s_apply, map_smul]
  have hrange : ∀ v, σ.e v ∈ LinearMap.range φ := fun v => by
    obtain ⟨m, hm⟩ := (hη.2.1 _).2 ((symmetrizer_smul_eq_self_iff _).2 (σ.s_e_apply v))
    exact ⟨toInducedModule ρ m, (hφ m).trans hm⟩
  have hmono : ∀ i k v, v ∈ LinearMap.range φ → σ.mono i k v ∈ LinearMap.range φ := by
    rintro i k _ ⟨z, rfl⟩
    exact ⟨τ.mono i k z, hφm i k z⟩
  refine ⟨φ, hφ, fun z hz => TorusRep.pow_four_sub_one_smul_eq_zero (ρ := τ) fun i k => ?_,
    fun y => ?_⟩
  · obtain ⟨m, hm⟩ := ((isNonsymmetricModule_inducedModule ρ).2.1 _).2
      ((symmetrizer_smul_eq_self_iff _).2 (τ.s_e_apply (τ.mono i k z)))
    have h0 : η m = 0 := by rw [← hφ, hm, hφe, hφm, hz, map_zero, map_zero]
    rw [← hm, hη.1 (h0.trans (map_zero η).symm), map_zero]
  · rw [σ.pow_four_sub_one_smul y]
    refine add_mem (sub_mem (sub_mem ?_ ?_) ?_) ?_
    any_goals exact hmono _ _ _ (hrange _)
    rw [← algebraMap_smul (CrossedProduct R q) ((q : R) ^ 2)]
    exact Submodule.smul_mem _ _ (hmono _ _ _ (hrange _))

end DAHA.RankOne

end
