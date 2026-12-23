/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Checks.Quantum.UndetectableError
import Canon.Quantum.ProductOperator
import Canon.Quantum.Stabilizer.EnergyBarrier

/-!
# Weights, distances and energy barriers of stabilizer codes

Bravyi and Terhal take the weight of a Pauli operator `P₁ ⊗ … ⊗ Pₙ` to be the number of factors that
are not the identity, the distance of a code to be the least weight of an undetectable error (p. 4)
and its energy barrier to be a minimum over walks of a maximum along the walk (p. 6).

## Main results

* `Checks.mem_pauliGroup_iff_tensorOp`, `Checks.weight_smul_tensorOp`: Pauli operators and their
  weights, by tensor factors.
* `Checks.isLeast_stabilizerDistance`: the distance, by undetectable errors.
* `Checks.energyBarrier_eq_iInf`: the energy barrier, by the source's formula.
-/

open Quantum

namespace Checks

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Weights -/

/-- The Pauli matrix that flips a bit or not and signs it or not. -/
def pauliFactor (x z : ZMod 2) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  if x = 0 then if z = 0 then 1 else sigmaZ else if z = 0 then sigmaX else sigmaY

/-- The entries of the Pauli matrices. -/
theorem pauliFactor_apply (x z a b : ZMod 2) : pauliFactor x z a b =
    if a = b + x then (if x * z = 0 then 1 else Complex.I) * bitSign (z * b) else 0 := by
  rcases bit_eq_zero_or_one x with rfl | rfl <;> rcases bit_eq_zero_or_one z with rfl | rfl <;>
    rcases bit_eq_zero_or_one a with rfl | rfl <;> rcases bit_eq_zero_or_one b with rfl | rfl <;>
    simp [pauliFactor, bitSign, sigmaX_apply, sigmaY_apply, sigmaZ_apply]

/-- A matrix is a Pauli matrix exactly when it is given by a flip and a sign. -/
theorem exists_eq_pauliFactor_iff (m : Matrix (ZMod 2) (ZMod 2) ℂ) :
    (∃ x z, m = pauliFactor x z) ↔
      m ∈ ({1, sigmaX, sigmaY, sigmaZ} : Set (Matrix (ZMod 2) (ZMod 2) ℂ)) := by
  constructor
  · rintro ⟨x, z, rfl⟩
    unfold pauliFactor
    split_ifs <;> simp
  · rintro (h | h | h | h)
    exacts [⟨0, 0, h⟩, ⟨1, 0, h⟩, ⟨1, 1, h⟩, ⟨0, 1, h⟩]

/-- The identity is the Pauli matrix without flip and sign. -/
theorem pauliFactor_eq_one_iff (x z : ZMod 2) : pauliFactor x z = 1 ↔ x = 0 ∧ z = 0 := by
  refine ⟨fun h => ?_, fun ⟨hx, hz⟩ => by rw [pauliFactor, if_pos hx, if_pos hz]⟩
  have h0 := congrFun₂ h 0 0
  have h1 := congrFun₂ h 1 1
  rw [pauliFactor_apply, Matrix.one_apply_eq] at h0 h1
  rcases bit_eq_zero_or_one x with rfl | rfl
  · rcases bit_eq_zero_or_one z with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · norm_num [bitSign] at h1
  · norm_num at h0

/-- The product operator of Pauli matrices is a Pauli string, up to a fourth root of unity. -/
theorem exists_tensorOp_pauliFactor (x z : ι → ZMod 2) :
    ∃ a : ℕ, tensorOp (fun j => pauliFactor (x j) (z j)) = Complex.I ^ a • pauliString x z := by
  have hsign : ∀ (s : Finset ι) (f : ι → ZMod 2), ∏ j ∈ s, bitSign (f j) = bitSign (∑ j ∈ s, f j) :=
    fun s f => by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons j s hj ih => rw [Finset.prod_cons, Finset.sum_cons, bitSign_add, ih]
  refine ⟨(Finset.univ.filter fun j => x j * z j ≠ 0).card, ext_single fun y => ?_⟩
  ext w
  rw [smul_apply, pauliString_single, tensorOp, toEuclideanCLM_single_apply, Matrix.of_apply]
  simp only [pauliFactor_apply, Finset.prod_ite_zero, Finset.mem_univ, true_implies,
    Finset.prod_mul_distrib, hsign, Finset.prod_ite, Finset.prod_const_one, Finset.prod_const,
    one_mul, mul_one, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, mul_ite, mul_zero,
    funext_iff, Pi.add_apply, dotProduct, ne_eq]

/-- The Pauli operators are the operators `λ P₁ ⊗ … ⊗ Pₙ` with `λ` a fourth root of unity and each
`Pⱼ` the identity or a Pauli matrix. -/
theorem mem_pauliGroup_iff_tensorOp (P : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) :
    P ∈ pauliGroup ι ↔ ∃ (a : ℕ) (u : ι → Matrix (ZMod 2) (ZMod 2) ℂ),
      (∀ j, u j ∈ ({1, sigmaX, sigmaY, sigmaZ} : Set (Matrix (ZMod 2) (ZMod 2) ℂ))) ∧
        (P : QubitSpace ι →L[ℂ] QubitSpace ι) = Complex.I ^ a • tensorOp u := by
  simp only [← exists_eq_pauliFactor_iff]
  constructor
  · rintro ⟨a, x, z, hP⟩
    obtain ⟨b, hb⟩ := exists_tensorOp_pauliFactor x z
    refine ⟨a + 3 * b, _, fun j => ⟨x j, z j, rfl⟩, ?_⟩
    rw [hb, smul_smul, ← pow_add, show a + 3 * b + b = a + 4 * b by ring, pow_add, pow_mul,
      Complex.I_pow_four, one_pow, mul_one]
    exact hP
  · rintro ⟨a, u, hu, hP⟩
    choose x z hxz using hu
    obtain ⟨b, hb⟩ := exists_tensorOp_pauliFactor x z
    refine ⟨a + b, x, z, ?_⟩
    rw [hP, funext hxz, hb, smul_smul, ← pow_add]
    rfl

/-- **Weights by tensor factors.**  The weight of a Pauli operator `λ P₁ ⊗ … ⊗ Pₙ` is the number of
factors that are not the identity. -/
theorem weight_smul_tensorOp {c : ℂ} (hc : c ≠ 0) {u : ι → Matrix (ZMod 2) (ZMod 2) ℂ}
    (hu : ∀ j, u j ∈ ({1, sigmaX, sigmaY, sigmaZ} : Set (Matrix (ZMod 2) (ZMod 2) ℂ))) :
    weight (c • tensorOp u) = {j | u j ≠ 1}.ncard := by
  simp only [← exists_eq_pauliFactor_iff] at hu
  choose x z hxz using hu
  obtain ⟨b, hb⟩ := exists_tensorOp_pauliFactor x z
  rw [funext hxz, hb, smul_smul, weight,
    support_smul_pauliString (mul_ne_zero hc (pow_ne_zero b Complex.I_ne_zero))]
  simp only [ne_eq, pauliFactor_eq_one_iff, not_and_or]

/-! ### Distances -/

variable {S : Subgroup (unitary (QubitSpace ι →L[ℂ] QubitSpace ι))}

/-- **The distance of a code.**  If there are undetectable errors, the distance is the least weight
of a Pauli operator that preserves the code space and acts on it by no scalar. -/
theorem isLeast_stabilizerDistance (hS : IsStabilizerGroup S)
    (h : ∃ P, IsNontrivialLogical S P) :
    IsLeast {d : ℕ∞ | ∃ P ∈ pauliGroup ι,
      (∀ ψ ∈ stabilizerCodeSpace S,
        (P : QubitSpace ι →L[ℂ] QubitSpace ι) ψ ∈ stabilizerCodeSpace S) ∧
      (¬∃ c : ℂ, ∀ ψ ∈ stabilizerCodeSpace S,
        (P : QubitSpace ι →L[ℂ] QubitSpace ι) ψ = c • ψ) ∧
      d = weight (P : QubitSpace ι →L[ℂ] QubitSpace ι)} (stabilizerDistance S) := by
  have hset : {d : ℕ∞ | ∃ P ∈ pauliGroup ι,
      (∀ ψ ∈ stabilizerCodeSpace S,
        (P : QubitSpace ι →L[ℂ] QubitSpace ι) ψ ∈ stabilizerCodeSpace S) ∧
      (¬∃ c : ℂ, ∀ ψ ∈ stabilizerCodeSpace S,
        (P : QubitSpace ι →L[ℂ] QubitSpace ι) ψ = c • ψ) ∧
      d = weight (P : QubitSpace ι →L[ℂ] QubitSpace ι)} =
      Set.range fun P : {P // IsNontrivialLogical S P} =>
        (weight (P.1 : QubitSpace ι →L[ℂ] QubitSpace ι) : ℕ∞) := by
    ext d
    constructor
    · rintro ⟨P, hP, h1, h2, rfl⟩
      exact ⟨⟨P, (UndetectableError.isNontrivialLogical_iff hS).2 ⟨hP, h1, h2⟩⟩, rfl⟩
    · rintro ⟨⟨P, hP⟩, rfl⟩
      obtain ⟨h0, h1, h2⟩ := (UndetectableError.isNontrivialLogical_iff hS).1 hP
      exact ⟨P, h0, h1, h2, rfl⟩
  have : Nonempty {P // IsNontrivialLogical S P} := nonempty_subtype.2 h
  rw [hset, stabilizerDistance, iInf_subtype']
  exact ⟨ciInf_mem _, fun d ⟨P, hP⟩ => hP ▸ iInf_le _ P⟩

/-! ### Energy barriers -/

/-- **The energy barrier.**  It is the least value, over the nontrivial logical operators `E` and
the walks from the identity to `E`, of the largest energy cost along the walk. -/
theorem energyBarrier_eq_iInf {N : ℕ} (g : Fin N → unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) :
    energyBarrier g = ⨅ (E : unitary (QubitSpace ι →L[ℂ] QubitSpace ι))
      (_ : IsNontrivialLogical (Subgroup.closure (Set.range g)) E) (T : ℕ)
      (γ : Fin (T + 1) → unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) (_ : IsPauliWalk γ 1 E),
      ⨆ t, (energyCost g (γ t) : ℕ∞) := by
  refine le_antisymm (le_iInf₂ fun E hE => le_iInf₂ fun T γ => le_iInf fun hγ => ?_)
    (le_iInf₂ fun M ⟨E, T, γ, hE, hγ, hM⟩ => ?_)
  · refine (iInf₂_le (Finset.univ.sup fun t => energyCost g (γ t))
      ⟨E, T, γ, hE, hγ, fun t =>
        Finset.le_sup (f := fun t => energyCost g (γ t)) (Finset.mem_univ t)⟩).trans ?_
    obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup _ Finset.univ_nonempty fun t => energyCost g (γ t)
    rw [ht]
    exact le_iSup (fun t => (energyCost g (γ t) : ℕ∞)) t
  · exact (iInf₂_le E hE).trans ((iInf₂_le T γ).trans ((iInf_le _ hγ).trans
      (iSup_le fun t => Nat.cast_le.2 (hM t))))

end Checks
