/-
The root lattice of a Cartan datum and the root lattice of a root system.
-/
import Mathlib.LinearAlgebra.RootSystem.Base
import Canon.QuantumGroup.RootLattice

/-!
# The root lattice of a root system

Let `α_i` be the simple roots of a finite crystallographic root system, with coroots `H_i`, and
let `( , )` be an invariant form with `(α_i, α_i) = 2 d i`.  The numbers `a i j = α_j(H_i)` and
`d i` form a Cartan datum `C`, and `QuantumGroup.RootDatum.rootLattice C` is the `ℤ`-span of the
roots, with the simple roots as its basis and with the given form, so `(α_i, α_j) = d i * a i j`.

## Main statement

* `Checks.RootLattice.exists_equiv_rootSpan`
-/

open QuantumGroup

namespace Checks.RootLattice

variable {ι R M N : Type*} [Field R] [CharZero R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [Finite ι]

/-- The root lattice of a finite crystallographic root system with base `b` and invariant form `B`,
where the simple root `α_i` has square length `2 d i`.  The Cartan matrix `a j i = α_i(H_j)`, with
`H_j` the simple coroots, and the numbers `d i` form a Cartan datum `C`.  The lattice of
`RootDatum.rootLattice C` is isomorphic to the `ℤ`-span of the roots; the isomorphism sends its
`i`-th simple root to `α_i` and its form to `B`. -/
theorem exists_equiv_rootSpan (P : RootPairing ι R M N) [P.IsCrystallographic] (b : P.Base)
    (B : P.InvariantForm) (d : b.support → ℕ)
    (hd : ∀ i : b.support, B.form (P.root i) (P.root i) = 2 * d i) :
    ∃ C : CartanDatum b.support, C.d = d ∧ (∀ i j : b.support, C.cartan j i = P.pairingIn ℤ i j) ∧
      ∃ e : (b.support →₀ ℤ) ≃ₗ[ℤ] P.rootSpan ℤ,
        (∀ i, (e ((RootDatum.rootLattice C).root i) : M) = P.root i) ∧
        ∀ (i : b.support) (x : b.support →₀ ℤ),
          ((RootDatum.rootLattice C).pairing i x : R) = B.form (e x : M) (P.root i) := by
  have hform (i j : b.support) :
      B.form (P.root i) (P.root j) = d i * (P.pairingIn ℤ j i : ℤ) := by
    have h := B.two_mul_apply_root_root j i
    rw [hd, ← B.symm.eq, RingHom.id_apply, ← P.algebraMap_pairingIn ℤ] at h
    simp only [algebraMap_int_eq, eq_intCast] at h
    have h2 : (2 : R) ≠ 0 := two_ne_zero
    refine mul_left_cancel₀ h2 ?_
    rw [h]
    ring
  let C : CartanDatum b.support :=
    { cartan := fun j i => P.pairingIn ℤ i j
      d := d
      cartan_diag := fun i => P.pairingIn_same ℤ i
      cartan_nonpos := fun j i h =>
        b.pairingIn_le_zero_of_ne (fun h' => h (Subtype.ext h'.symm)) i.2 j.2
      d_pos := fun i => by
        refine Nat.pos_of_ne_zero fun h => B.ne_zero i ?_
        rw [hd, h, Nat.cast_zero, mul_zero]
      symm := fun i j => by
        have h : (d i * (P.pairingIn ℤ j i : ℤ) : R) = d j * (P.pairingIn ℤ i j : ℤ) := by
          rw [← hform, ← hform, ← B.symm.eq, RingHom.id_apply]
        exact_mod_cast h }
  refine ⟨C, rfl, fun _ _ => rfl, b.toWeightBasisInt.repr.symm, fun i => ?_, fun i x => ?_⟩
  · simp [RootDatum.rootLattice]
  · induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single j n => simp [RootDatum.rootLattice, C, hform]

end Checks.RootLattice
