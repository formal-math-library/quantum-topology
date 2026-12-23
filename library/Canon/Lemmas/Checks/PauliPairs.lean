import Canon.Lemmas.Quantum.Stabilizer.PauliBits
import Canon.ToricCode.NoisyMemory

/-!
# Pauli operators up to phase on the toric code

Dennis, Kitaev, Landahl and Preskill write every Pauli operator on the links of the lattice as a
product of operators `X` times a product of operators `Z`, and read the two factors as chains.
`ToricCode.PauliError` is the type of these pairs of chains.  It is the Pauli group modulo the
phases: nothing is lost and nothing is added, and products become sums.

## Main results

* `Checks.exists_pauliClass`: the Pauli group of a register modulo the phases.
* `Checks.exists_pauliErrorClass`: the case of the links of the square lattice on the torus.
-/

open Quantum

namespace Checks

/-- **The Pauli operators modulo phase are the pairs of bit patterns.**  Some surjective
homomorphism from the Pauli group sends exactly the multiples of `X(x) Z(z)` by powers of `i` to
the pair `(x, z)`. -/
theorem exists_pauliClass (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∃ c : pauliGroup ι →* Multiplicative ((ι → ZMod 2) × (ι → ZMod 2)),
      Function.Surjective c ∧ ∀ (P : pauliGroup ι) (x z : ι → ZMod 2),
        c P = Multiplicative.ofAdd (x, z) ↔ ∃ a : ℕ,
          (P.1 : QubitSpace ι →L[ℂ] QubitSpace ι) =
            Complex.I ^ a • (pauliXString x * pauliZString z) := by
  choose a x z h using fun P : pauliGroup ι => P.2
  have hc : ∀ (P : pauliGroup ι) (b : ℕ) (x' z' : ι → ZMod 2),
      (P.1 : QubitSpace ι →L[ℂ] QubitSpace ι) =
        Complex.I ^ b • (pauliXString x' * pauliZString z') → (x P, z P) = (x', z') :=
    fun P b x' z' hP => by
      obtain ⟨h1, h2, -⟩ := smul_pauliString_inj (pow_ne_zero _ Complex.I_ne_zero)
        ((h P).symm.trans hP)
      rw [h1, h2]
  refine ⟨MonoidHom.mk' (fun P => Multiplicative.ofAdd (x P, z P)) fun P Q => ?_,
    fun v => ?_, fun P x' z' => ⟨fun hP => ?_, fun ⟨b, hb⟩ => ?_⟩⟩
  · obtain ⟨b, hb⟩ := exists_I_pow_smul_pauliString_mul (a P) (a Q) (x P) (z P) (x Q) (z Q)
    exact congrArg Multiplicative.ofAdd (hc (P * Q) b (x P + x Q) (z P + z Q)
      (by rw [Subgroup.coe_mul, Submonoid.coe_mul, h P, h Q, hb]))
  · obtain ⟨⟨x', z'⟩, rfl⟩ := Multiplicative.ofAdd.surjective v
    have h0 : pauliXString x' * pauliZString z' =
        Complex.I ^ 0 • (pauliXString x' * pauliZString z') := by rw [pow_zero, one_smul]
    exact ⟨⟨⟨_, pauliXString_mul_pauliZString_mem_unitary x' z'⟩, 0, x', z', h0⟩,
      congrArg Multiplicative.ofAdd (hc _ 0 x' z' h0)⟩
  · have h' : (x P, z P) = (x', z') := Multiplicative.ofAdd.injective hP
    rw [Prod.mk.injEq] at h'
    exact ⟨a P, by rw [h P, h'.1, h'.2]⟩
  · exact congrArg Multiplicative.ofAdd (hc P b x' z' hb)

/-- The pairs of chains of `ToricCode.PauliError` are the Pauli operators on the links of the
lattice modulo phase: the classes of `X(x) Z(z)`, multiplied as the pairs `(x, z)` are added. -/
theorem exists_pauliErrorClass (L : ℕ) [NeZero L] :
    ∃ c : pauliGroup (ZMod L × ZMod L × Fin 2) →* Multiplicative (ToricCode.PauliError L),
      Function.Surjective c ∧ ∀ P E, c P = Multiplicative.ofAdd E ↔ ∃ a : ℕ,
        (P.1 : QubitSpace (ZMod L × ZMod L × Fin 2) →L[ℂ] QubitSpace (ZMod L × ZMod L × Fin 2)) =
          Complex.I ^ a • (pauliXString E.1 * pauliZString E.2) := by
  obtain ⟨c, hc, h⟩ := exists_pauliClass (ZMod L × ZMod L × Fin 2)
  exact ⟨c, hc, fun P E => h P E.1 E.2⟩

end Checks
