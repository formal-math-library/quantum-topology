/-
The integral form of the small quantum group becomes the small quantum group at a root of unity.
-/
import Canon.Algebra.SmallQuantumGroup
import Canon.Lemmas.NilHecke.SmallPlus.Cyclotomic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The small quantum group at a root of unity

Khovanov and Qi (p. 50) define `u⁺` at a primitive `2p`-th root of unity `ζ` as the algebra with one
generator `E` and the relation `E^p = 0`, with the divided powers `E^n/[n]!` for the quantum
integers `[n] = (ζ^n - ζ^(-n))/(ζ - ζ⁻¹)`.  Here `SmallQuantumPlus p` is shown to be the form of
this algebra over `O_p`: the map `q ↦ ζ` turns one into the other, with its divided powers (p. 51).
-/

noncomputable section

open Polynomial TensorProduct

namespace Checks.SmallQuantum

open SmallQuantumPlus

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {ζ : K}

/-- The quantum factorial of p. 50. -/
def factorial (ζ : K) (n : ℕ) : K :=
  ∏ i ∈ Finset.range n, (ζ ^ (i + 1) - ζ⁻¹ ^ (i + 1)) / (ζ - ζ⁻¹)

/-- A ring homomorphism that sends the unit `v` to `ζ` sends quantum factorials to those of `ζ`. -/
theorem map_qFactorial {R : Type} [CommRing R] (f : R →+* K) (v : Rˣ) (hv : f v = ζ)
    (hζ : ζ - ζ⁻¹ ≠ 0) (n : ℕ) : f (QuantumGroup.qFactorial v n) = factorial ζ n := by
  rw [QuantumGroup.qFactorial, map_prod]
  have hz : ∀ m : ℤ, f ((v ^ m : Rˣ) : R) = ζ ^ m := fun m => by
    have h := congrArg Units.val (map_zpow (Units.map (f : R →* K)) v m)
    rw [Units.val_zpow_eq_zpow_val] at h
    exact h.trans (by rw [← hv]; rfl)
  refine Finset.prod_congr rfl fun i _ => (eq_div_iff hζ).2 ?_
  rw [QuantumGroup.qInt, show ((i : ℤ) + 1).natAbs = i + 1 by omega,
    Int.sign_eq_one_of_pos (by omega), Int.cast_one, one_mul, map_sum, Finset.sum_mul]
  have h0 : ζ ≠ 0 := fun h => hζ (by simp [h])
  have h1 : ∀ k : ℕ, f ((v ^ (((i + 1 : ℕ) : ℤ) - 1 - 2 * k) : Rˣ) : R) * (ζ - ζ⁻¹) =
      ζ ^ ((i : ℤ) + 1 - 2 * k) - ζ ^ ((i : ℤ) + 1 - 2 * (k + 1 : ℕ)) := fun k => by
    rw [hz, mul_sub, ← zpow_add_one₀ h0, ← zpow_sub_one₀ h0]
    congr 2 <;> push_cast <;> ring
  rw [Finset.sum_congr rfl fun k _ => h1 k,
    Finset.sum_range_sub' fun k : ℕ => ζ ^ ((i : ℤ) + 1 - 2 * k)]
  simp only [← zpow_natCast, inv_zpow', Nat.cast_zero, mul_zero, sub_zero]
  congr 2
  push_cast
  ring

/-- Base change along `q ↦ ζ` turns the integral form into the algebra with `E^p = 0` of p. 50, and
its divided powers into those of the page. -/
theorem exists_baseChange (hζ : IsPrimitiveRoot ζ (2 * p)) :
    ∃ (_ : Algebra (SmallQuantumRing p) K)
      (e : K ⊗[SmallQuantumRing p] SmallQuantumPlus p ≃ₐ[K] AdjoinRoot (X ^ p : K[X])),
      algebraMap (SmallQuantumRing p) K (SmallQuantumRing.q p) = ζ ∧
      e (1 ⊗ₜ gen p) = AdjoinRoot.root (X ^ p) ∧
      ∀ n < p, factorial ζ n ≠ 0 ∧
        e (1 ⊗ₜ dividedPower p n) = (factorial ζ n)⁻¹ • AdjoinRoot.root (X ^ p) ^ n := by
  have hp := (Fact.out : p.Prime).two_le
  have h0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have h2 : ζ ^ 2 ≠ 1 := hζ.pow_ne_one_of_pos_of_lt two_ne_zero (by omega)
  have hne : ζ - ζ⁻¹ ≠ 0 := fun h => h2 (by
    rw [sub_eq_zero] at h
    rw [pow_two]
    nth_rw 1 [h]
    exact inv_mul_cancel₀ h0)
  have hsum : ∑ i ∈ Finset.range p, ζ ^ (2 * i) = 0 := by
    have h := geom_sum_mul (ζ ^ 2) p
    rw [← pow_mul, hζ.pow_eq_one, sub_self] at h
    simpa [pow_mul] using (mul_eq_zero.1 h).resolve_right (sub_ne_zero.2 h2)
  let f : SmallQuantumRing p →+* K :=
    AdjoinRoot.lift (Int.castRingHom K) ζ (by simpa [eval₂_finsetSum] using hsum)
  have hf : f (SmallQuantumRing.q p) = ζ := AdjoinRoot.lift_root _
  let := f.toAlgebra
  let B := AdjoinRoot (X ^ p : K[X])
  have hB : (AdjoinRoot.root (X ^ p : K[X])) ^ p = 0 := by
    rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]
  let g : SmallQuantumPlus p →ₐ[SmallQuantumRing p] B :=
    AdjoinRoot.liftAlgHom (X ^ p) (Algebra.ofId _ _) (AdjoinRoot.root _) (by simpa using hB)
  have hg : g (gen p) = AdjoinRoot.root _ := AdjoinRoot.liftAlgHom_root _ _ _ _
  let F : K ⊗[SmallQuantumRing p] SmallQuantumPlus p →ₐ[K] B :=
    Algebra.TensorProduct.lift (Algebra.ofId K B) g fun _ _ => Commute.all _ _
  let G : B →ₐ[K] K ⊗[SmallQuantumRing p] SmallQuantumPlus p :=
    AdjoinRoot.liftAlgHom (X ^ p) (Algebra.ofId _ _) (1 ⊗ₜ gen p) (by
      simp [Algebra.TensorProduct.tmul_pow, root_pow_eq_zero])
  have hG : G (AdjoinRoot.root _) = 1 ⊗ₜ gen p := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hF : F (1 ⊗ₜ gen p) = AdjoinRoot.root _ := by simp [F, hg]
  have hFG : F.comp G = AlgHom.id K B :=
    AdjoinRoot.algHom_ext ((congrArg F hG).trans hF)
  have hGF : G.comp F = AlgHom.id K _ := by
    refine Algebra.TensorProduct.ext (Subsingleton.elim _ _) ?_
    exact AdjoinRoot.algHom_ext (f := (X ^ p : (SmallQuantumRing p)[X]))
      ((congrArg G hF).trans hG)
  have hu := qFactorial_eq_symFact (SmallQuantumRing.q p)
  refine ⟨f.toAlgebra, AlgEquiv.ofAlgHom F G hFG hGF, hf, hF, fun n hn => ?_⟩
  have h1 : f (Ring.inverse (QuantumGroup.qFactorial (SmallQuantumRing.q p) n)) *
      factorial ζ n = 1 := by
    rw [← map_qFactorial f _ hf hne, ← map_mul, Ring.inverse_mul_cancel _
      (by rw [hu]; exact isUnit_symFact_q p hn), map_one]
  refine ⟨right_ne_zero_of_mul_eq_one h1, ?_⟩
  rw [← eq_inv_of_mul_eq_one_left h1]
  show F (1 ⊗ₜ (_ • gen p ^ n)) = _
  rw [TensorProduct.tmul_smul, ← algebraMap_smul K, map_smul, ← hF, ← map_pow,
    Algebra.TensorProduct.tmul_pow, one_pow]
  rfl

end Checks.SmallQuantum
