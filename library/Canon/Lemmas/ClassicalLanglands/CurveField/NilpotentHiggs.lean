import Canon.Lemmas.ClassicalLanglands.CurveField.Deformation

/-!
# Nilpotent Higgs fields on a versal bundle of Lie algebras

A Higgs field on a bundle of semisimple Lie algebras is a section of the bundle with values in the
differentials. The residues of its products with a deformation are those of traces; a nilpotent
field has zero trace with derivations that keep a flag of its kernels, so by the residue theorem it
is orthogonal to all deformations. If these span the first cohomology, it is zero by duality.

## Main result

* `CurveField.eq_zero_of_isNilpotent_of_isDeformation`.
-/

open AlgebraicSet LieAlgebra Module

universe u

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [CharZero k]
  [IsCurveField k K] {ω : Ω[K⁄k]} {V : Type u} [LieRing V] [LieAlgebra K V] [Module k V]
  [IsScalarTower k K V] [IsKilling K V] {L : Place k K → Submodule k V}

/-- **A nilpotent Higgs field on a versal bundle of Lie algebras is zero.** The field is `φ` times
the differential `ω`. -/
theorem eq_zero_of_isNilpotent_of_isDeformation (hL : IsLatticeFamily L)
    (hb : ∀ x, ∀ u ∈ L x, ∀ v ∈ L x, ⁅u, v⁆ ∈ L x) (hω : ω ≠ 0) {φ : V}
    (hφ : IsNilpotent (ad K V φ))
    (hφL : ∀ x, ∃ f : K, f ≠ 0 ∧ f • φ ∈ L x ∧ f⁻¹ • ω ∈ regularForms x) {S : Set (adeles L)}
    (hS : Submodule.span k (Submodule.mkQ _ '' S) = (⊤ : Submodule k (H1 L)))
    (h : ∀ a ∈ S, ∃ D δ δ', IsDeformation L D δ δ' a) : φ = 0 := by
  choose f hf0 hf hfω using hφL
  have h1 (x) {T : End K V} (hT : ∀ v ∈ L x, T v ∈ L x) :
      LinearMap.trace K V (ad K V φ * T) • ω ∈ regularForms x := by
    obtain ⟨b, hbx⟩ := hL.exists_basis x
    have h2 : f x * LinearMap.trace K V (ad K V φ * T) ∈ x.ring := by
      rw [← smul_eq_mul, ← map_smul, ← smul_mul_assoc, ← map_smul]
      refine trace_mem_ring b fun v hv => ?_
      rw [← hbx] at hv ⊢
      exact hb x _ (hf x) _ (hT v hv)
    have h3 := smul_mem_regularForms h2 (hfω x)
    rwa [smul_smul, mul_right_comm, mul_inv_cancel₀ (hf0 x), one_mul] at h3
  let Φ : V →ₗ[K] Ω[K⁄k] := LinearMap.toSpanSingleton K _ ω ∘ₗ killingForm K V φ
  have hΦ : Φ ∈ dualForms L := fun x v hv => h1 x (hb x v hv)
  have h2 : dualityPairing hL ⟨Φ, hΦ⟩ = 0 := by
    refine LinearMap.ext_on hS ?_
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨D, δ, δ', h⟩ := h a ha
    obtain ⟨c, hc⟩ := exists_forall_trace_sub_eq h.ring_mem hL hφ h.leibniz h.leibniz' h.mem
      (A := fun x => ad K V (a.1 x)) h.lie_eq
    refine (finsum_congr fun x => ?_).trans (finsum_placeResidue_eq_zero (k := k) (c • ω))
    obtain ⟨C, hC, hC'⟩ := hc x
    have h3 := placeResidue_eq_zero (h1 x hC)
    rwa [← hC', sub_smul, map_sub, sub_eq_zero] at h3
  have h3 : Φ = 0 := congrArg Subtype.val
    ((bijective_dualityPairing hL).1 (h2.trans (map_zero _).symm))
  refine (IsKilling.killingForm_nondegenerate K V).1 φ fun v => ?_
  exact (smul_eq_zero.1 (LinearMap.congr_fun h3 v)).resolve_right hω

end CurveField
