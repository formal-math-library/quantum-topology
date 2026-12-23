import Canon.Lemmas.Quantum.PauliProduct
import Canon.ToricCode.NoisyMemory
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# The noise of the toric code as a quantum channel

In every round each qubit of the toric code passes through the channel
`ρ ↦ (1 - p)² ρ + p (1 - p) X ρ X + p (1 - p) Z ρ Z + p² Y ρ Y`, independently of all others, and
each syndrome bit is read wrongly with probability `q`.  The weights of the histories of errors and
faulty checks describe exactly this noise: summed over the errors, they turn a state into its image
under `T` rounds of the channel, times the probability of the faulty checks.

See more: Dennis–Kitaev–Landahl–Preskill, *Topological quantum memory*, IV.A.

## Main results

* `Checks.NoiseChannel.prod_qubitChannel`: one round.
* `Checks.NoiseChannel.sum_noiseWeight_smul`: `T` rounds with faulty checks.
-/

namespace Checks.NoiseChannel

open Quantum ToricCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The channel of a qubit `i` that suffers a bit flip and a phase flip, independently and with
probability `p` each. -/
noncomputable def qubitChannel (p : ℝ) (i : ι) :
    Module.End ℂ (QubitSpace ι →L[ℂ] QubitSpace ι) where
  toFun ρ := ((1 - p) ^ 2 : ℂ) • ρ + (p * (1 - p) : ℂ) • (pauliX i * ρ * pauliX i) +
    (p * (1 - p) : ℂ) • (pauliZ i * ρ * pauliZ i) + (p ^ 2 : ℂ) • (pauliY i * ρ * pauliY i)
  map_add' ρ ρ' := by simp only [mul_add, add_mul, smul_add]; abel
  map_smul' c ρ := by
    simp only [mul_smul_comm, smul_mul_assoc, smul_add, RingHom.id_apply, smul_comm c]

/-- The adjoint of a Pauli string. -/
theorem star_pauliString (x z : ι → ZMod 2) :
    star (pauliString x z) = bitSign (z ⬝ᵥ x) • pauliString x z := by
  have h := pauliZString_mul_pauliXString z x
  rw [pauliString, star_mul, star_pauliXString, star_pauliZString, h]
  rfl

/-- The action of the Pauli operator with flips `x` and signs `z` on states. -/
noncomputable def conj (x z : ι → ZMod 2) :
    Module.End ℂ (QubitSpace ι →L[ℂ] QubitSpace ι) :=
  LinearMap.mulLeftRight ℂ (pauliString x z, star (pauliString x z))

/-- A Pauli operator `P` acts on a state `ρ` by `P ρ P*`. -/
theorem conj_apply (x z : ι → ZMod 2) (ρ : QubitSpace ι →L[ℂ] QubitSpace ι) :
    conj x z ρ = pauliString x z * ρ * star (pauliString x z) := rfl

/-- The phase of a Pauli operator does not matter for its action, so the actions multiply. -/
theorem conj_mul (x z x' z' : ι → ZMod 2) :
    conj x z * conj x' z' = conj (x + x') (z + z') := by
  refine LinearMap.ext fun ρ => ?_
  rw [Module.End.mul_apply, conj_apply, conj_apply, conj_apply]
  have h := pauliString_mul x z x' z'
  have h' : pauliString (x + x') (z + z') =
      bitSign (z ⬝ᵥ x') • (pauliString x z * pauliString x' z') := by
    rw [h, smul_smul, bitSign_mul_self, one_smul]
  have hs : star (bitSign (z ⬝ᵥ x')) = bitSign (z ⬝ᵥ x') := by
    rcases bit_eq_zero_or_one (z ⬝ᵥ x') with h | h <;> simp [h, bitSign]
  rw [h', star_smul, star_mul, hs]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, bitSign_mul_self, one_smul, mul_assoc]

/-- The Pauli operators up to phase act on states. -/
noncomputable def pauliAction :
    Multiplicative ((ι → ZMod 2) × (ι → ZMod 2)) →*
      Module.End ℂ (QubitSpace ι →L[ℂ] QubitSpace ι) where
  toFun P := conj P.toAdd.1 P.toAdd.2
  map_one' := LinearMap.ext fun ρ => by
    change conj (0 : ι → ZMod 2) 0 ρ = ρ
    rw [conj_apply, pauliString_zero, star_one, one_mul, mul_one]
  map_mul' P Q := (conj_mul _ _ _ _).symm

/-- The channel of a qubit in the group algebra of the Pauli operators up to phase. -/
noncomputable def qubitElement (p : ℝ) (i : ι) :
    AddMonoidAlgebra ℂ ((ι → ZMod 2) × (ι → ZMod 2)) :=
  ∑ b : ZMod 2 × ZMod 2, .single (Pi.single i b.1, Pi.single i b.2)
    ((if b.1 = 0 then 1 - p else p) * (if b.2 = 0 then 1 - p else p))

/-- The element of a qubit acts as its channel. -/
theorem lift_qubitElement (p : ℝ) (i : ι) :
    AddMonoidAlgebra.lift ℂ _ _ pauliAction (qubitElement p i) = qubitChannel p i := by
  have hs : ∀ F : ZMod 2 × ZMod 2 → Module.End ℂ (QubitSpace ι →L[ℂ] QubitSpace ι),
      ∑ b, F b = F (0, 0) + F (1, 0) + F (0, 1) + F (1, 1) := fun F => by
    rw [Fintype.sum_prod_type]
    change ∑ a : Fin 2, ∑ b : Fin 2, F (a, b) = _
    simp only [Fin.sum_univ_two]
    change F (0, 0) + F (0, 1) + (F (1, 0) + F (1, 1)) = _
    abel
  rw [qubitElement, map_sum]
  simp only [AddMonoidAlgebra.lift_single, hs]
  have h0 : (Pi.single i 0 : ι → ZMod 2) = 0 := Pi.single_zero i
  have hX : ∀ ρ, conj (Pi.single i 1 : ι → ZMod 2) 0 ρ = pauliX i * ρ * pauliX i := fun ρ => by
    rw [conj_apply, star_pauliString, zero_dotProduct, bitSign_zero, one_smul,
      ← pauliX_eq_pauliString]
  have hZ : ∀ ρ, conj 0 (Pi.single i 1 : ι → ZMod 2) ρ = pauliZ i * ρ * pauliZ i := fun ρ => by
    rw [conj_apply, star_pauliString, dotProduct_zero, bitSign_zero, one_smul,
      ← pauliZ_eq_pauliString]
  have hY : ∀ ρ, conj (Pi.single i 1 : ι → ZMod 2) (Pi.single i 1) ρ =
      pauliY i * ρ * pauliY i := fun ρ => by
    rw [conj_apply, star_pauliString, single_one_dotProduct, Pi.single_eq_same, bitSign_one,
      pauliY_eq_pauliString]
    rw [mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, smul_smul, Complex.I_mul_I]
  have h1 : (1 : ZMod 2) ≠ 0 := one_ne_zero
  refine LinearMap.ext fun ρ => ?_
  simp only [LinearMap.add_apply, LinearMap.smul_apply, h0, if_true, if_neg h1]
  change _ • conj (0 : ι → ZMod 2) 0 ρ + _ • conj (Pi.single i 1 : ι → ZMod 2) 0 ρ +
    _ • conj 0 (Pi.single i 1 : ι → ZMod 2) ρ +
      _ • conj (Pi.single i 1 : ι → ZMod 2) (Pi.single i 1) ρ =
    ((1 - p) ^ 2 : ℂ) • ρ + (p * (1 - p) : ℂ) • (pauliX i * ρ * pauliX i) +
    (p * (1 - p) : ℂ) • (pauliZ i * ρ * pauliZ i) + (p ^ 2 : ℂ) • (pauliY i * ρ * pauliY i)
  rw [hX, hZ, hY, conj_apply, pauliString_zero, star_one, one_mul, mul_one, Complex.ofReal_sub,
    Complex.ofReal_one, mul_comm (1 - (p : ℂ)) p, sq, sq]

/-- The elements of all qubits multiply to the distribution of the errors. -/
theorem prod_qubitElement (p : ℝ) :
    ∏ i : ι, qubitElement p i = ∑ P : (ι → ZMod 2) × (ι → ZMod 2),
      .single P ((bernoulliWeight p P.1 * bernoulliWeight p P.2 : ℝ) : ℂ) := by
  simp only [qubitElement]
  rw [Fintype.prod_sum, ← (Equiv.arrowProdEquivProdArrow ι _ _).sum_comp]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [AddMonoidAlgebra.prod_single]
  congr 1
  · refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
      simp [Prod.fst_sum, Prod.snd_sum, Equiv.arrowProdEquivProdArrow]
  · simp only [bernoulliWeight, Finset.prod_mul_distrib, Complex.ofReal_mul, Complex.ofReal_prod]
    rfl

/-- The state `ρ` after the error `P`, the product `E` of the bit flips at `P.1` and the phase flips
at `P.2`: it is `E ρ E†`. -/
noncomputable def errorAction (P : (ι → ZMod 2) × (ι → ZMod 2))
    (ρ : QubitSpace ι →L[ℂ] QubitSpace ι) : QubitSpace ι →L[ℂ] QubitSpace ι :=
  pauliXString P.1 * pauliZString P.2 * ρ * star (pauliXString P.1 * pauliZString P.2)

/-- The element of an error acts on states as the error does. -/
theorem lift_single (P : (ι → ZMod 2) × (ι → ZMod 2)) (c : ℂ)
    (ρ : QubitSpace ι →L[ℂ] QubitSpace ι) :
    AddMonoidAlgebra.lift ℂ _ _ pauliAction (.single P c) ρ = c • errorAction P ρ := by
  rw [AddMonoidAlgebra.lift_single]
  rfl

/-- The channels of the qubits, one after the other in any order, as one element. -/
theorem prod_map_qubitChannel (p : ℝ) {l : List ι} (hl : l.Nodup) (hm : ∀ i, i ∈ l) :
    (l.map (qubitChannel p)).prod =
      AddMonoidAlgebra.lift ℂ _ _ pauliAction (∏ i : ι, qubitElement p i) := by
  have h : (Finset.univ : Finset ι) = l.toFinset := by ext i; simp [hm i]
  rw [h, List.prod_toFinset _ hl, map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i _ => (lift_qubitElement p i).symm)

/-- **One round of noise.** The channels of all qubits, one after the other in any order, turn a
state into the mixture of its images under all errors, with the weights of independent bit flips
and phase flips. -/
theorem prod_qubitChannel (p : ℝ) {l : List ι} (hl : l.Nodup) (hm : ∀ i, i ∈ l)
    (ρ : QubitSpace ι →L[ℂ] QubitSpace ι) :
    (l.map (qubitChannel p)).prod ρ = ∑ P : (ι → ZMod 2) × (ι → ZMod 2),
      ((bernoulliWeight p P.1 * bernoulliWeight p P.2 : ℝ) : ℂ) • errorAction P ρ := by
  rw [prod_map_qubitChannel p hl hm, prod_qubitElement, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun P _ => lift_single _ _ _

/-- **The noise of the toric code.** For given faults `f` of the checks, the states after the
accumulated errors of `T` rounds, with the weights of the histories, add up to the image of the
state under `T` rounds of the channel, times the probability of the faults: `q` for each wrong
syndrome bit and `1 - q` for each right one. -/
theorem sum_noiseWeight_smul {L T : ℕ} [NeZero L] (p q : ℝ) (f : Fin T → Check L → ZMod 2)
    {l : List (ZMod L × ZMod L × Fin 2)} (hl : l.Nodup) (hm : ∀ i, i ∈ l)
    (ρ : QubitSpace (ZMod L × ZMod L × Fin 2) →L[ℂ] QubitSpace (ZMod L × ZMod L × Fin 2)) :
    ∑ e : Fin T → PauliError L, (noiseWeight L p q (e, f) : ℂ) • errorAction (∑ t, e t) ρ =
      ((∏ t, ∏ c, if f t c = 0 then 1 - q else q : ℝ) : ℂ) •
        ((l.map (qubitChannel p)).prod ^ T) ρ := by
  have hT : (∏ i, qubitElement p i) ^ T = ∑ e : Fin T → PauliError L, .single (∑ t, e t)
      ((∏ t, bernoulliWeight p (e t).1 * bernoulliWeight p (e t).2 : ℝ) : ℂ) := by
    rw [← Fin.prod_const, prod_qubitElement, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [AddMonoidAlgebra.prod_single, Complex.ofReal_prod]
  rw [prod_map_qubitChannel p hl hm, ← map_pow, hT, map_sum, LinearMap.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [lift_single, smul_smul, ← Complex.ofReal_mul, mul_comm]
  rfl

end Checks.NoiseChannel
