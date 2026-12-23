import Canon.Lemmas.ClassicalLanglands.CurveField.Duality.Canonical
import Canon.Lemmas.LanglandsStatement.LocalSystems.ConnectionEuler
import Canon.Lemmas.FurtherProofs.SemistableCriterion.Restrict

/-!
# Horizontal subspaces of a bundle with connection

A subspace of the generic fibre that is stable under a connection cuts out a subbundle with
connection, which has degree zero. So in genus at least two its product with the differentials has
positive Euler characteristic, and there are sections.

## Main result

* `CurveField.exists_mem_of_connection`.
-/

open AlgebraicSet Module

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [CharZero k]
  [IsCurveField k K] {ω : Ω[K⁄k]} {V : Type*} [AddCommGroup V] [Module K V] [Module k V]
  [IsScalarTower k K V] [FiniteDimensional K V] {L : Place k K → Submodule k V}

/-- **A subspace that is stable under a connection has sections with values in the differentials**,
in genus at least two. The section is `φ` times the differential `ω`. -/
theorem exists_mem_of_connection (hg : 2 ≤ genus k K) (hL : IsLatticeFamily L) (hω : ω ≠ 0)
    {δ : Derivation k K K} (hδ : ∀ f, KaehlerDifferential.D k K f = δ f • ω) {D : V →+ V}
    (hD : ∀ (f : K) v, D (f • v) = δ f • v + f • D v)
    (hDL : ∀ x, ∃ f : K, f ≠ 0 ∧ ord x f = formOrder x ω ∧ ∀ v ∈ L x, f • D v ∈ L x)
    {N : Submodule K V} (hN : N ≠ ⊥) (hDN : ∀ v ∈ N, D v ∈ N) :
    ∃ φ ∈ N, φ ≠ 0 ∧ ∀ x, ∃ f : K, f ≠ 0 ∧ f • φ ∈ L x ∧ f⁻¹ • ω ∈ regularForms x := by
  choose f hf0 hf hfD using hDL
  let D' : N →+ N := (D.comp N.subtype.toAddMonoidHom).codRestrict N.toAddSubgroup
    fun v => hDN v v.2
  have h1 := chi_twist (L := restrict L N) (nabla := D') (c := formDivisor ω)
    (fun g => (hδ g).symm) (fun x h => by
      rw [smul_mem_regularForms_iff x hω, le_placeOrd_iff, formDivisor_apply]) (hL.restrict N)
    (fun a v => Subtype.ext (hD a v)) (fun x v hv h hh => by
      have h2 := mul_mem_ordGE hh (Or.inr (ord_inv x _).ge : (f x)⁻¹ ∈ ordGE x (-ord x (f x)))
      rw [hf, formDivisor_apply, add_neg_cancel, ordGE_zero] at h2
      have h3 := hL.smul_mem h2 (hfD x v hv)
      rwa [smul_smul, inv_mul_cancel_right₀ (hf0 x)] at h3) (formDivisor ω)
  rw [degree_formDivisor hω, chi] at h1
  have h2 : 0 < (finrank K N : ℤ) * (1 - genus k K + (2 * genus k K - 2)) :=
    mul_pos (mod_cast Submodule.one_le_finrank_iff.2 hN) (by omega)
  have h3 : H0 (twist (restrict L N) (formDivisor ω)) ≠ ⊥ := fun h => by
    rw [h, finrank_bot] at h1
    omega
  obtain ⟨φ, hφ, hφ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h3
  exact ⟨φ, φ.2, fun h => hφ0 (Subtype.ext h), fun x => ⟨f x, hf0 x,
    mem_H0.1 hφ x _ (Or.inr (hf x).ge), (smul_mem_regularForms_iff x hω _).2
      (Or.inr (by rw [ord_inv, hf]))⟩⟩

end CurveField
