/-
The terms of a Hamiltonian twisted by the charge of a region.
-/
import Canon.Lemmas.FurtherTheory.ChargeAction

/-!
# The charge of a region and the twisted terms of a Hamiltonian

Kapustin and Fidkowski (*Local commuting projector Hamiltonians and the quantum Hall effect*,
Section II) let `Q(Γ)` be the sum of the on-site charges of the sites of `Γ`, and thread flux by
conjugating terms `Φ(Γ)` that commute with `Q(Γ)` with `exp (-i β Q(S))`. That the sum is over the
sites of the region, and that the charges are integral, is used there in this way: the twisted term
is again an element of the algebra of `Γ`, it is `2π`-periodic in `β`, and it differs from `Φ(Γ)`
only if `Γ` meets both the region `S` and its complement
(`Checks.RegionCharge.exists_twistedTerm`).
-/

open Quantum.Lattice
open scoped CStarAlgebra

namespace Checks.RegionCharge

variable {V : Type*} [DecidableEq V] [Countable V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}

/-- **Twisted terms.** Let the on-site charges `Q j` be self-adjoint with integral eigenvalues and
let `a` be an operator of the volume `Γ` that commutes with the charge of `Γ`. Conjugation with
`exp (-i β Q_S)`, for the charge `Q_S` of a volume `S`, gives operators `b β` of the same volume
`Γ`, with period `2π` in `β`, and `b β = a` if `Γ` lies in `S` or does not meet `S`. -/
theorem exists_twistedTerm (hι : IsQuasiLocalAlgebra d ι) {Q : ∀ j : V, VolumeOp d {j}}
    (hsa : ∀ j, IsSelfAdjoint (Q j)) (hz : ∀ j, ∀ z ∈ spectrum ℂ (Q j), ∃ n : ℤ, z = n)
    (S Γ : Finset V) (a : VolumeOp d Γ) (ha : Commute (ι Γ a) (regionCharge hι Q Γ)) :
    ∃ b : ℝ → VolumeOp d Γ,
      (∀ β : ℝ, ι Γ (b β) = NormedSpace.exp (-((Complex.I * β) • regionCharge hι Q S)) * ι Γ a *
        NormedSpace.exp ((Complex.I * β) • regionCharge hι Q S)) ∧
      (∀ β, b (β + 2 * Real.pi) = b β) ∧
      (Γ ⊆ S ∨ Disjoint Γ S → ∀ β, b β = a) := by
  classical
  let Q' (j : V) : VolumeOp d {j} := if j ∈ S then Q j else 0
  have hQ' (X : Finset V) : regionCharge hι Q' X = regionCharge hι Q (X ∩ S) := by
    simp only [regionCharge, Q', apply_ite (ι _), map_zero, Finset.sum_ite_mem]
  obtain ⟨ρ, hρ⟩ := FurtherTheory.exists_chargeAction hι (Q := Q')
    (fun j => by
      by_cases hj : j ∈ S
      · exact (show Q' j = Q j from if_pos hj) ▸ hsa j
      · exact (show Q' j = 0 from if_neg hj) ▸ IsSelfAdjoint.zero (VolumeOp d {j}))
    (fun j z h => by
      by_cases hj : j ∈ S
      · exact hz j z ((show Q' j = Q j from if_pos hj) ▸ h)
      · refine ⟨0, by_contra fun h0 => h ?_⟩
        rw [show Q' j = 0 from if_neg hj, spectrum.mem_resolventSet_iff, sub_zero]
        exact (IsUnit.mk0 z (by simpa using h0)).map (algebraMap ℂ _))
  let q : VolumeOp d Γ := ∑ j : Γ, includeOp (Finset.singleton_subset_iff.2 j.2) (Q' j)
  have hq : ι Γ q = regionCharge hι Q' Γ := by
    rw [map_sum, regionCharge, ← Finset.sum_coe_sort Γ]
    exact Finset.sum_congr rfl fun j _ => hι.apply_includeOp _ (Q' j)
  have hexp (x : VolumeOp d Γ) : ι Γ (NormedSpace.exp x) = NormedSpace.exp (ι Γ x) := by
    let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
    let +nondep : NormedAlgebra ℚ (VolumeOp d Γ) := .restrictScalars ℚ ℂ (VolumeOp d Γ)
    exact NormedSpace.map_exp (ι Γ) (map_continuous (ι Γ)) x
  have hb (β : ℝ) : ι Γ (NormedSpace.exp (-((Complex.I * β) • q)) * a *
      NormedSpace.exp ((Complex.I * β) • q)) = ρ (-β) (ι Γ a) := by
    rw [hρ.apply_local, map_mul, map_mul, hexp, hexp, map_neg, map_smul, hq, Complex.ofReal_neg,
      mul_neg, neg_smul, neg_neg]
  refine ⟨fun β => NormedSpace.exp (-((Complex.I * β) • q)) * a *
    NormedSpace.exp ((Complex.I * β) • q), fun β => ?_, fun β => hι.injective Γ ?_,
    fun h β => hι.injective Γ ?_⟩
  · have h := hρ.apply_local (-β) (Γ ∪ S) (includeOp Finset.subset_union_left a)
    rw [hι.apply_includeOp, hQ', Finset.union_inter_cancel_right, Complex.ofReal_neg, mul_neg,
      neg_smul, neg_neg] at h
    exact (hb β).trans h
  · rw [hb, hb, ← hρ.periodic]
    congr 2
    ring
  · have hc (x : A) (hx : Commute (ι Γ a) x) :
        NormedSpace.exp x * ι Γ a * NormedSpace.exp (-x) = ι Γ a := by
      let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
      rw [← hx.exp_right.eq, mul_assoc, ← NormedSpace.exp_add_of_commute
        (Commute.refl x).neg_right, add_neg_cancel, NormedSpace.exp_zero, mul_one]
    rw [hb, hρ.apply_local, hQ']
    refine hc _ (Commute.smul_right ?_ _)
    rcases h with h | h
    · rwa [Finset.inter_eq_left.2 h]
    · rw [Finset.disjoint_iff_inter_eq_empty.1 h]
      exact Commute.zero_right _

end Checks.RegionCharge
