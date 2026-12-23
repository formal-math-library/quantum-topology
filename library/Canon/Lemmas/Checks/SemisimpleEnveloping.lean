/-
The enveloping algebra of every complex semisimple Lie algebra comes from a Cartan datum.
-/
import Canon.Lemmas.Lie.SimpleCartanDatum
import Canon.Lemmas.QuantumGroup.SerreEnvelopingChevalley
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Semisimple Lie algebras and Cartan data

A finite-dimensional complex Lie algebra with trivial radical has Chevalley generators of the type
of a Cartan datum of finite type, so its enveloping algebra is the one of that datum.

## Main results

* `Checks.SemisimpleEnveloping.exists_basis_cartanDatum`: the generators and the datum.
* `Checks.SemisimpleEnveloping.exists_algEquiv`: the isomorphism.
-/

open LieAlgebra QuantumGroup

universe u

namespace Checks.SemisimpleEnveloping

variable (L : Type u) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [HasTrivialRadical ℂ L]

/-- **A semisimple Lie algebra has Chevalley generators of the type of a Cartan datum of finite
type.** -/
theorem exists_basis_cartanDatum :
    ∃ (I : Type u) (_ : Fintype I) (H : LieSubalgebra ℂ L) (_ : H.IsCartanSubalgebra)
      (b : LieAlgebra.Basis I H) (C : CartanDatum I),
      C.IsFiniteType ∧ ∀ i j, b.A i j = C.cartan j i := by
  obtain ⟨H, hH, b₀, b, hA⟩ := IsKilling.exists_cartanSubalgebra_base_basis ℂ L
  obtain ⟨d, hd, hsymm⟩ := b.exists_symmetrizer
  let C : CartanDatum b₀.support :=
    { cartan := Matrix.of fun i j => b.A j i
      d := d
      cartan_diag := b.A_diag_eq_two_of_field
      cartan_nonpos := fun i j hij => by
        change b.A j i ≤ 0
        rw [hA]
        exact b₀.cartanMatrix_le_zero_of_ne _ _ hij.symm
      d_pos := hd
      symm := hsymm }
  exact ⟨_, inferInstance, H, hH, b, C, b.isFiniteType C fun i j => rfl, fun i j => rfl⟩

/-- **The enveloping algebra of a semisimple Lie algebra is that of a Cartan datum of finite
type.** -/
theorem exists_algEquiv :
    ∃ (I : Type u) (_ : Fintype I) (_ : DecidableEq I) (C : CartanDatum I), C.IsFiniteType ∧
      Nonempty (C.Enveloping ≃ₐ[ℂ] UniversalEnvelopingAlgebra ℂ L) := by
  classical
  obtain ⟨I, _, H, -, b, C, hC, hb⟩ := exists_basis_cartanDatum L
  obtain ⟨Φ, -⟩ := CartanDatum.Enveloping.exists_algEquiv_universalEnveloping C b hC hb
  exact ⟨I, inferInstance, inferInstance, C, hC, ⟨Φ⟩⟩

end Checks.SemisimpleEnveloping
