import Canon.Lemmas.Cluster.ToricFrame
import Mathlib.Data.List.Sort
import Mathlib.Data.Fintype.Basic

/-!
# The toric frame of a quantum seed as ordered monomials in its cluster variables

For a quantum seed whose indices are numbered `0, ..., N - 1`, the monomial of a lattice vector
`α` is, up to a power of `v`, the ordered product of the powers of the cluster variables.

* `Cluster.QuantumSeed.prod_ofFn_M_single_zpow`: the ordered product of the powers
  `M eᵢ ^ αᵢ` is `v ^ (∑ i < j, Λ i j * αᵢ * αⱼ) • M α`.
* `Cluster.QuantumSeed.M_eq_smul_prod_ofFn`: so `M α` is the ordered product with the opposite
  power of `v` in front.
* `List.prod_ofFn_zpow_single`: an ordered product of powers with a basis vector as exponent
  has one factor.
* `Cluster.QuantumSeed.M_sub_eq`: `M (β' - β) = v ^ Λ(β, β') • ((M β)⁻¹ * M β')`.
* `Cluster.QuantumSeed.zpow_eq_one_of_M_eq_smul`: a power of `v` that fixes a monomial is `1`.
-/

/-- The ordered product of the powers `y i ^ (eₑ) i`, for the basis vector of `e`, is `y e`. -/
theorem List.prod_ofFn_zpow_single {K : Type*} [DivisionRing K] {N : ℕ} (y : Fin N → K)
    (e : Fin N) : (List.ofFn fun i => y i ^ (Pi.single e 1 : Fin N → ℤ) i).prod = y e := by
  have key : ∀ l : List (Fin N), l.Nodup →
      (l.map fun i => y i ^ (Pi.single e 1 : Fin N → ℤ) i).prod = if e ∈ l then y e else 1 := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a t ih =>
      intro hl
      rw [List.nodup_cons] at hl
      rw [List.map_cons, List.prod_cons, ih hl.2]
      by_cases hae : a = e
      · subst hae
        simp [hl.1]
      · have hea : e ≠ a := fun h => hae h.symm
        simp [hea]
  rw [List.ofFn_eq_map, key _ (List.nodup_finRange N), if_pos (List.mem_finRange e)]

namespace Cluster

namespace QuantumSeed

open Matrix

variable {k : Type*} [CommRing k] {v : kˣ} {K : Type*} [DivisionRing K] [Algebra k K]
  {N : ℕ} {ex : Finset (Fin N)}

/-- The product of the powers `M eᵢ ^ αᵢ` of the cluster variables along an increasing list of
indices is the monomial of the part of `α` on the list, up to the power of `v` that counts the
pairs `i < j` of the list with the weight `Λ i j * αᵢ * αⱼ`. -/
theorem prod_map_M_single_zpow (S : QuantumSeed v K ex) (α : Fin N → ℤ) :
    ∀ l : List (Fin N), l.Pairwise (· < ·) →
      (l.map fun i => S.M (Pi.single i 1) ^ α i).prod =
        (v ^ (∑ i ∈ l.toFinset, ∑ j ∈ l.toFinset,
          if i < j then S.Λ i j * α i * α j else 0)) •
          S.M (fun j => if j ∈ l then α j else 0) := by
  intro l
  induction l with
  | nil =>
    intro _
    have h0 : (fun j : Fin N => if j ∈ ([] : List (Fin N)) then α j else 0) = 0 := by
      funext j
      simp
    rw [h0, S.M_zero]
    simp
  | cons a t ih =>
    intro hl
    rw [List.pairwise_cons] at hl
    obtain ⟨hat, ht⟩ := hl
    have hat' : a ∉ t := fun h => lt_irrefl a (hat a h)
    have hat'' : a ∉ t.toFinset := fun h => hat' (List.mem_toFinset.1 h)
    have h1 : (α a • (Pi.single a 1 : Fin N → ℤ)) + (fun j => if j ∈ t then α j else 0) =
        fun j => if j ∈ a :: t then α j else 0 := by
      funext j
      by_cases hj : j = a
      · subst hj
        simp [hat']
      · simp [hj]
    have h2 : (α a • (Pi.single a 1 : Fin N → ℤ)) ⬝ᵥ S.Λ *ᵥ (fun j => if j ∈ t then α j else 0) =
        ∑ j ∈ t.toFinset, S.Λ a j * α a * α j := by
      have hf : (Finset.univ.filter fun j => j ∈ t) = t.toFinset := by
        ext j
        simp
      rw [← hf, Finset.sum_filter, smul_dotProduct, single_dotProduct, one_mul, smul_eq_mul,
        Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    have h3 : (∑ i ∈ (a :: t).toFinset, ∑ j ∈ (a :: t).toFinset,
          if i < j then S.Λ i j * α i * α j else 0) =
        (∑ i ∈ t.toFinset, ∑ j ∈ t.toFinset, if i < j then S.Λ i j * α i * α j else 0) +
          ∑ j ∈ t.toFinset, S.Λ a j * α a * α j := by
      have e1 : (∑ j ∈ insert a t.toFinset, if a < j then S.Λ a j * α a * α j else 0) =
          ∑ j ∈ t.toFinset, S.Λ a j * α a * α j := by
        rw [Finset.sum_insert hat'', if_neg (lt_irrefl a), zero_add]
        exact Finset.sum_congr rfl fun j hj => if_pos (hat j (List.mem_toFinset.1 hj))
      have e2 : ∀ i ∈ t.toFinset,
          (∑ j ∈ insert a t.toFinset, if i < j then S.Λ i j * α i * α j else 0) =
            ∑ j ∈ t.toFinset, if i < j then S.Λ i j * α i * α j else 0 := by
        intro i hi
        rw [Finset.sum_insert hat'', if_neg (not_lt.2 (hat i (List.mem_toFinset.1 hi)).le),
          zero_add]
      rw [List.toFinset_cons, Finset.sum_insert hat'', e1, Finset.sum_congr rfl e2, add_comm]
    rw [List.map_cons, List.prod_cons, ih ht, S.M_zpow, mul_smul_comm, S.M_mul, smul_smul,
      ← zpow_add, h1, h2, h3]

/-- The ordered product of the powers `M eᵢ ^ αᵢ` of the cluster variables of a quantum seed is
the monomial of `α` up to a power of `v`: the exponent is the sum of `Λ i j * αᵢ * αⱼ` over the
pairs `i < j`. -/
theorem prod_ofFn_M_single_zpow (S : QuantumSeed v K ex) (α : Fin N → ℤ) :
    (List.ofFn fun i => S.M (Pi.single i 1) ^ α i).prod =
      (v ^ (∑ i, ∑ j, if i < j then S.Λ i j * α i * α j else 0)) • S.M α := by
  have h := S.prod_map_M_single_zpow α (List.finRange N) (List.sortedLT_finRange N).pairwise
  rw [List.ofFn_eq_map, h, List.toFinset_finRange]
  congr 2
  funext j
  rw [if_pos (List.mem_finRange j)]

/-- The monomial of a lattice vector `α` in a quantum seed is the normalised ordered product of
the powers of the cluster variables:
`M α = v ^ (-∑ i < j, Λ i j * αᵢ * αⱼ) • (M e₀ ^ α₀ * ⋯ * M e_{N-1} ^ α_{N-1})`. -/
theorem M_eq_smul_prod_ofFn (S : QuantumSeed v K ex) (α : Fin N → ℤ) :
    S.M α = (v ^ (-∑ i, ∑ j, if i < j then S.Λ i j * α i * α j else 0)) •
      (List.ofFn fun i => S.M (Pi.single i 1) ^ α i).prod := by
  rw [S.prod_ofFn_M_single_zpow, smul_smul, ← zpow_add, neg_add_cancel, zpow_zero, one_smul]

/-- The monomial of a difference: `M (β' - β) = v ^ Λ(β, β') • ((M β)⁻¹ * M β')`. -/
theorem M_sub_eq (S : QuantumSeed v K ex) (β β' : Fin N → ℤ) :
    S.M (β' - β) = (v ^ (β ⬝ᵥ S.Λ *ᵥ β')) • ((S.M β)⁻¹ * S.M β') := by
  have h : (-β) ⬝ᵥ S.Λ *ᵥ β' = -(β ⬝ᵥ S.Λ *ᵥ β') := S.form_neg_left β β'
  rw [← S.M_neg, S.M_mul, smul_smul, ← zpow_add, h, add_neg_cancel, zpow_zero, one_smul,
    neg_add_eq_sub]

/-- A monomial of a quantum seed is fixed by a power of `v` only when that power is `1`. -/
theorem zpow_eq_one_of_M_eq_smul (S : QuantumSeed v K ex) {n : ℤ} {α : Fin N → ℤ}
    (h : S.M α = (v ^ n) • S.M α) : v ^ n = 1 := by
  have h2 : (((v ^ n : kˣ) : k) - 1) • S.M α = 0 := by
    rw [sub_smul, one_smul, ← Units.smul_def, ← h, sub_self]
  exact Units.ext (sub_eq_zero.1 ((S.smul_eq_zero_iff _ (S.M_ne_zero α)).1 h2))

end QuantumSeed

end Cluster
