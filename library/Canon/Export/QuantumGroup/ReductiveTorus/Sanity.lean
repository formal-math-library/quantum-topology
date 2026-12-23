/-
Tests of the lattice data of the quantum group of a reductive group.
-/
import Canon.Export.QuantumGroup.ReductiveTorus
import Canon.Lemmas.QuantumGroup.ReductiveDatumExamples

/-!
# The lattice data of a reductive quantum group, tested

Its values on a general datum, and on `SL₂` and `GL₂`: for `SL₂` the coweight `1` pairs to `2`
with the root and is the coweight of `K`; for `GL₂` the first coordinate coweight pairs to `1`, so
it is not in the root lattice's torus.
-/

namespace Export.ReductiveTorusSanity

open QuantumGroup

section General

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ)

/-- The coweight of `K_i` takes the value `d_i ⟨x, α_i^∨⟩` on a weight `x`. -/
theorem root_apply (i : I) (x : Λ) :
    (reductiveLatticeDatum G).root i x = (G.cartan.d i : ℤ) * G.coroot i x := by
  rw [reductiveLatticeDatum, ReductiveDatum.latticeDatum_root, AddMonoidHom.smul_apply,
    smul_eq_mul]

/-- The exponent of a coweight at `α_j` is the value of the coweight at the root. -/
theorem pairing_apply (j : I) (μ : Λ →+ ℤ) :
    (reductiveLatticeDatum G).pairing j μ = μ (G.root j) :=
  rfl

/-- The coweights of the `K_i` pair with the roots to the symmetrised Cartan matrix. -/
theorem pairing_root (i j : I) :
    (reductiveLatticeDatum G).pairing j ((reductiveLatticeDatum G).root i) =
      (G.cartan.d i : ℤ) * G.cartan.cartan i j :=
  (reductiveLatticeDatum G).pairing_root i j

end General

/-- In `GL₂` the coweight of `K` is the difference of the coordinates, it pairs to `2` with the
root, and the first coordinate pairs to `1`: the torus is bigger than that of the root lattice. -/
theorem gl2_values :
    (reductiveLatticeDatum ReductiveDatum.gl2).root 0 (1, 0) = 1 ∧
      (reductiveLatticeDatum ReductiveDatum.gl2).root 0 (0, 1) = -1 ∧
      (reductiveLatticeDatum ReductiveDatum.gl2).pairing 0 (AddMonoidHom.fst ℤ ℤ) = 1 ∧
      (reductiveLatticeDatum ReductiveDatum.gl2).pairing 0
        ((reductiveLatticeDatum ReductiveDatum.gl2).root 0) = 2 := by
  refine ⟨?_, ?_, rfl, ?_⟩ <;> decide

/-- In `SL₂` the coweight `1` is the coweight of `K` and pairs to `2` with the root. -/
theorem sl2_values :
    (reductiveLatticeDatum ReductiveDatum.sl2).root 0 = AddMonoidHom.id ℤ ∧
      (reductiveLatticeDatum ReductiveDatum.sl2).pairing 0 (AddMonoidHom.id ℤ) = 2 := by
  refine ⟨AddMonoidHom.ext fun x => ?_, rfl⟩
  rw [root_apply, show (ReductiveDatum.sl2.cartan.d 0 : ℤ) = 1 from by decide, one_mul]
  rfl

end Export.ReductiveTorusSanity
