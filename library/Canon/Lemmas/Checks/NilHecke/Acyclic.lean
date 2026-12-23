/-
For which residues the p-DG nilHecke algebra on p strands is acyclic.
-/
import Canon.Lemmas.Checks.NilHecke.PolynomialModule
import Canon.Lemmas.NilHecke.SmallPlus.Twist

/-!
# Acyclic p-DG nilHecke algebras

On `p` strands `(NH_p, ∂_a)` is acyclic, that is `1` is a boundary, exactly when `a` is not zero in
the prime field (Khovanov and Qi, p. 4).  For `a = 0` it is not acyclic on any number of strands.
-/

noncomputable section

open MvPolynomial

namespace Checks.NilHecke

open _root_.NilHecke

universe u

variable {k : Type u} [CommRing k] [IsDomain k]

variable {p : ℕ} {n : ℕ} {a : k} {A : PDG.Alg k p 2} {φ : StrandAlgebra k n ≃ₐ[k] A.carrier}

/-- The differential of `NH_n` is the commutator with the twisted derivation of polynomials whose
coefficients rise by `a` from strand to strand. -/
theorem commutator_eq (hA : IsNilHeckePDG a A φ) {α : Fin n → k}
    (hα : ∀ j : Fin (n - 1), α (rightStrand j) = α (leftStrand j) + a) (x : StrandAlgebra k n) :
    twistOp α * strandRepHom k n x - strandRepHom k n x * twistOp α =
      strandRepHom k n (φ.symm (A.d (φ x))) :=
  twistOp_commutator_strandRepHom (D := φ.symm.toLinearMap ∘ₗ A.d ∘ₗ φ.toLinearMap) hα
    (fun u v => by simp [A.isPDGAlgebra.leibniz (φ u) (φ v)]) (fun i => by simp [hA.d_dot])
    (fun j => by simp [hA.d_crossing]) x

/-- For `a = 0` the unit is not a boundary, whatever the number of strands: otherwise the
polynomial `1` would be of the form `∑ x_i² ∂P/∂x_i`. -/
theorem d_ne_one (hA : IsNilHeckePDG 0 A φ) (b : A.carrier) : A.d b ≠ 1 := fun h => by
  have h1 := LinearMap.congr_fun
    (commutator_eq hA (α := 0) (fun j => by simp) (φ.symm b)) (1 : MvPolynomial (Fin n) k)
  have h0 : twistOp (0 : Fin n → k) 1 = 0 := by simp [twistOp_apply]
  have hc : ∀ P : MvPolynomial (Fin n) k, constantCoeff (twistOp (0 : Fin n → k) P) = 0 := by
    intro P
    simp only [twistOp_apply, Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, add_zero]
    induction P using MvPolynomial.induction_on with
    | C c => simp
    | add P Q hP hQ => simp [hP, hQ]
    | mul_X P i hP => simp [hP]
  have h2 : φ.symm 1 = 1 := map_one φ.symm
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, h0, map_zero, sub_zero,
    AlgEquiv.apply_symm_apply, h, h2, map_one (strandRepHom k n), Module.End.one_apply] at h1
  simpa [hc] using congrArg constantCoeff h1

variable [Fact p.Prime] [CharP k p]

/-- On `p` strands the unit is a boundary for every other residue. -/
theorem exists_d_eq_one {A : PDG.Alg k p 2} {φ : StrandAlgebra k p ≃ₐ[k] A.carrier} {e : ℕ}
    (he : ¬ p ∣ e) (hA : IsNilHeckePDG (e : k) A φ) : ∃ b, A.d b = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, (Nat.succ_pred_prime Fact.out).symm⟩
  let D := mkDerivation k fun i : Fin (m + 1) => (X i ^ 2 : MvPolynomial (Fin (m + 1)) k)
  have hD : ∀ i, D (X i) = X i ^ 2 := fun i => mkDerivation_X k _ i
  obtain ⟨b, hb, hb1, -⟩ := exists_commutator_staircaseDifferential_eq_one hD (n := m)
    (p := m + 1) (by omega) le_rfl (CharP.cast_eq_zero k (m + 1))
  rw [mem_adjoin_operators_iff] at hb
  -- a permutation that turns the coefficients `e i` into those of the staircase
  have he0 : (e : ZMod (m + 1)) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  let σ : Fin (m + 1) ≃ Fin (m + 1) :=
    (Equiv.subRight (m : ZMod (m + 1))).trans
      (Equiv.mulLeft₀ (e : ZMod (m + 1))⁻¹ (inv_ne_zero he0))
  have hσ : ∀ i : Fin (m + 1), (e : k) * ((σ i : ℕ) : k) = (i : ℕ) - m := fun i => by
    have h1 : (e : ZMod (m + 1)) * (show ZMod (m + 1) from σ i) = (show ZMod (m + 1) from i) - m :=
      mul_inv_cancel_left₀ he0 _
    have h2 := congrArg (ZMod.castHom (dvd_refl (m + 1)) k) h1
    rw [map_mul, map_sub, map_natCast, map_natCast, ZMod.castHom_apply, ZMod.castHom_apply,
      ZMod.cast_eq_val, ZMod.cast_eq_val] at h2
    exact h2
  have hT : ∀ P, twistOp (fun i : Fin (m + 1) => (e : k) * (i : ℕ)) (rename σ P) =
      rename σ (staircaseDifferential D P) := fun P => by
    rw [twistOp_apply, derivation_rename_of_sq hD hD, staircaseDifferential, LinearMap.add_apply,
      map_add, LinearMap.mulLeft_apply, map_mul, map_sum, ← Equiv.sum_comp σ]
    simp [hσ, smul_eq_C_mul, D]
  have hT' : ∀ P, rename σ.symm (twistOp (fun i : Fin (m + 1) => (e : k) * (i : ℕ)) P) =
      staircaseDifferential D (rename σ.symm P) := fun P => by
    apply rename_injective σ σ.injective
    rw [← hT, rename_rename, rename_rename]
    simp
  obtain ⟨x, hx⟩ := exists_strandRepHom_eq (k := k)
    (Φ := (rename σ).toLinearMap ∘ₗ b ∘ₗ (rename σ.symm).toLinearMap) fun s hs P => by
      have h1 := (mem_symmetricSubalgebra s).1 hs
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, h1 σ.symm]
      rw [hb s hs, map_mul, h1 σ]
  refine ⟨φ x, φ.symm.injective (strandRepHom_injective k (m + 1) ?_)⟩
  rw [← commutator_eq hA (α := fun i : Fin (m + 1) => (e : k) * (i : ℕ)) (fun j => by
    simp [leftStrand, rightStrand, mul_add]) x, hx]
  refine LinearMap.ext fun P => ?_
  have h := congrArg (rename σ) (LinearMap.congr_fun hb1 (rename σ.symm P))
  simpa [hT, hT', rename_rename] using h

/-- On `p` strands `(NH_p, ∂_a)` is acyclic exactly when `a` is not zero. -/
theorem exists_d_eq_one_iff {A : PDG.Alg k p 2} {φ : StrandAlgebra k p ≃ₐ[k] A.carrier} {e : ℕ}
    (hA : IsNilHeckePDG (e : k) A φ) : (∃ b, A.d b = 1) ↔ ¬ p ∣ e :=
  ⟨fun ⟨b, hb⟩ h => d_ne_one (by rwa [(CharP.cast_eq_zero_iff k p e).2 h] at hA) b hb,
    fun h => exists_d_eq_one h hA⟩

end Checks.NilHecke
