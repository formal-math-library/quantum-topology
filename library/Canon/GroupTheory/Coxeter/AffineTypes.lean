import Canon.GroupTheory.Coxeter.AffineWeyl
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Int.Interval
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic.LinearCombination

namespace Equiv.Perm

/-- The generator `s_m` (`m ∈ ℤ/n`) of the affine symmetric group: `s_m(z) = z + 1` if `z ≡ m`,
`s_m(z) = z - 1` if `z ≡ m + 1`, `s_m(z) = z` otherwise (mod `n`).
See more: Lusztig, *Hecke algebras with unequal parameters*, §1.12.
Catalogue: rt-def-affine-weyl-group-type-n-1. -/
def affineSimpleRefl (n : ℕ) (m : ZMod n) : Perm ℤ where
  toFun z := if (z : ZMod n) = m then z + 1 else if (z : ZMod n) = m + 1 then z - 1 else z
  invFun z := if (z : ZMod n) = m + 1 then z - 1 else if (z : ZMod n) = m then z + 1 else z
  left_inv z := by
    try dsimp only
    by_cases h₁ : (z : ZMod n) = m
    · rw [if_pos h₁, Int.cast_add, Int.cast_one, h₁, if_pos rfl, add_sub_cancel_right]
    by_cases h₂ : (z : ZMod n) = m + 1
    · have h₃ : (z : ZMod n) - 1 ≠ m + 1 := fun h ↦ h₁ (by linear_combination 2 * h₂ - h)
      have h₄ : (z : ZMod n) - 1 = m := by rw [h₂]; ring
      rw [if_neg h₁, if_pos h₂, Int.cast_sub, Int.cast_one, if_neg h₃, if_pos h₄, sub_add_cancel]
    · rw [if_neg h₁, if_neg h₂, if_neg h₂, if_neg h₁]
  right_inv z := by
    try dsimp only
    by_cases h₂ : (z : ZMod n) = m + 1
    · have h₄ : (z : ZMod n) - 1 = m := by rw [h₂]; ring
      rw [if_pos h₂, Int.cast_sub, Int.cast_one, if_pos h₄, sub_add_cancel]
    by_cases h₁ : (z : ZMod n) = m
    · have h₃ : (z : ZMod n) + 1 ≠ m := fun h ↦ h₂ (by linear_combination 2 * h₁ - h)
      rw [if_neg h₂, if_pos h₁, Int.cast_add, Int.cast_one, if_neg h₃, h₁, if_pos rfl,
        add_sub_cancel_right]
    · rw [if_neg h₂, if_neg h₁, if_neg h₁, if_neg h₂]

/-- The affine Weyl group `W̃' = ker χ` of type `Ã_{n-1}` (the affine symmetric group): the
permutations `σ` of `ℤ` with `σ(z + n) = σ(z) + n` and `χ(σ) = ∑_{k ∈ [0, n)} (σ(k) - k) = 0`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §1.12.
Catalogue: rt-def-affine-weyl-group-type-n-1. -/
def affineSymmetricGroup (n : ℕ) : Subgroup (Perm ℤ) :=
  have key : ∀ (τ : Perm ℤ) (f : ℤ → ℤ), (∀ z, τ (z + n) = τ z + n) → Function.Periodic f n →
      ∑ k ∈ Finset.Ico (0 : ℤ) n, f (τ k) = ∑ k ∈ Finset.Ico (0 : ℤ) n, f k := by
    intro τ f hτ hf
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [CharP.cast_eq_zero, Std.le_refl, Finset.Ico_eq_empty_of_le, Finset.sum_empty]
    have hn' : (0 : ℤ) < n := by exact_mod_cast hn
    have mulq : ∀ ρ : Perm ℤ, (∀ z, ρ (z + n) = ρ z + n) → ∀ z q : ℤ,
        ρ (z + q * n) = ρ z + q * n := by
      intro ρ hρ z q
      have hp : Function.Periodic (fun z ↦ ρ z - z) (n : ℤ) := fun z ↦ by simp only [hρ]; ring
      have := hp.int_mul q z
      simp only [Int.cast_id] at this
      linarith
    have ia : ∀ (ρ : Perm ℤ) x, ρ⁻¹ (ρ x) = x := fun ρ x ↦ ρ.symm_apply_apply x
    have back : ∀ ρ : Perm ℤ, (∀ z, ρ (z + n) = ρ z + n) → ∀ k ∈ Finset.Ico (0 : ℤ) n,
        ρ⁻¹ (ρ k % n) % n = k := by
      intro ρ hρ k hk
      have hρi : ∀ z, ρ⁻¹ (z + n) = ρ⁻¹ z + n := fun z ↦ ρ.injective (by
        rw [hρ]; simp only [coe_inv, apply_symm_apply])
      rw [Finset.mem_Ico] at hk
      have e : ρ k % n = ρ k + (-(ρ k / n)) * n := by rw [Int.emod_def]; ring
      rw [e, mulq ρ⁻¹ hρi, ia, Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt hk.1 hk.2]
    have hτi : ∀ z, τ⁻¹ (z + n) = τ⁻¹ z + n := fun z ↦ τ.injective (by
      rw [hτ]; simp only [coe_inv, apply_symm_apply])
    have mem : ∀ z, z % (n : ℤ) ∈ Finset.Ico (0 : ℤ) n := fun z ↦
      Finset.mem_Ico.2 ⟨Int.emod_nonneg _ hn'.ne', Int.emod_lt_of_pos _ hn'⟩
    refine Finset.sum_nbij' (fun k ↦ τ k % n) (fun k ↦ τ⁻¹ k % n) (fun k _ ↦ mem _)
      (fun k _ ↦ mem _) (back τ hτ)
      (fun k hk ↦ by simpa only [coe_inv, inv_inv] using back τ⁻¹ hτi k hk) ?_
    intro k _
    have := hf.int_mul (τ k / n) (τ k % n)
    have e : τ k % n + τ k / n * n = τ k := by rw [Int.emod_def]; ring
    rw [Int.cast_id, e] at this
    exact this
  { carrier := {σ | (∀ z, σ (z + n) = σ z + n) ∧ ∑ k ∈ Finset.Ico (0 : ℤ) n, (σ k - k) = 0}
    one_mem' := by
      rw [Set.mem_ofPred_eq]
      exact ⟨fun z ↦ rfl, by simp only [coe_one, id_eq, sub_self, Finset.sum_const_zero]⟩
    mul_mem' := by
      rintro σ τ ⟨hσ, sσ⟩ ⟨hτ, sτ⟩
      rw [Set.mem_ofPred_eq]
      refine ⟨fun z ↦ by simp only [Perm.mul_apply, hτ, hσ], ?_⟩
      have hp : Function.Periodic (fun z ↦ σ z - z) (n : ℤ) := fun z ↦ by simp only [hσ]; ring
      have := key τ _ hτ hp
      rw [Finset.sum_congr rfl fun k _ ↦ show (σ * τ) k - k = (σ (τ k) - τ k) + (τ k - k) by
        simp only [Perm.mul_apply]; ring, Finset.sum_add_distrib, this, sσ, sτ, add_zero]
    inv_mem' := by
      rintro τ ⟨hτ, sτ⟩
      have hτi : ∀ z, τ⁻¹ (z + n) = τ⁻¹ z + n := fun z ↦ τ.injective (by
        rw [hτ]; simp only [coe_inv, apply_symm_apply])
      rw [Set.mem_ofPred_eq]
      refine ⟨hτi, ?_⟩
      have hp : Function.Periodic (fun z ↦ τ⁻¹ z - z) (n : ℤ) := fun z ↦ by simp only [hτi]; ring
      have := key τ _ hτ hp
      simp only [show ∀ x, τ⁻¹ (τ x) = x from τ.symm_apply_apply] at this
      rw [← this, ← neg_eq_zero, ← Finset.sum_neg_distrib]
      exact (Finset.sum_congr rfl fun k _ ↦ by ring).trans sτ }

/-- The affine Weyl group `W` of type `C̃_p` (`n = 2p`): the permutations of `ℤ` commuting with
`ρ_{2p} : z ↦ z + 2p` and with the involution `z ↦ 1 - z`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §1.13.
Catalogue: rt-def-affine-weyl-group-type-c-p. -/
def affineWeylC (p : ℕ) : Subgroup (Perm ℤ) :=
  Subgroup.centralizer {Equiv.addRight ((2 * p : ℕ) : ℤ), Equiv.subLeft (1 : ℤ)}

/-- The generators `s'_0 = s_0`, `s'_i = s_i s_{-i}` (`0 < i < p`), `s'_p = s_p` of the group of
type `C̃_p`, with `s_m` taken for `n = 2p`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §1.13.
Catalogue: rt-def-affine-weyl-group-type-c-p. -/
def affineWeylCGen (p : ℕ) (i : Fin (p + 1)) : Perm ℤ :=
  if (i : ℕ) = 0 ∨ (i : ℕ) = p then affineSimpleRefl (2 * p) (i : ℕ)
  else affineSimpleRefl (2 * p) (i : ℕ) * affineSimpleRefl (2 * p) (-((i : ℕ) : ZMod (2 * p)))

/-- The character `χ'(σ) = (-1)^{l'(σ)}`, `l'(σ)` the signed number of mirrors `1/2 + 2pℤ` crossed
by the paths `i → σ(i)`, `i ∈ [1, p]`: `l'(σ) = ∑ᵢ (⌊(σ(i) - 1)/2p⌋ - ⌊(i - 1)/2p⌋)`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §1.13.
Catalogue: rt-def-affine-weyl-group-type-b-p. -/
def affineWeylBChar (p : ℕ) (σ : Perm ℤ) : ℤˣ :=
  (-1) ^ ∑ i ∈ Finset.range p, ((σ (i + 1) - 1) / (2 * p) - (i : ℤ) / (2 * p))

/-- The generators `s'_0 s'_1 s'_0, s'_1, …, s'_p` of the group `W' = ker χ'` of type `B̃_p`
(index `0` is the vertex `1̃`).
See more: Lusztig, *Hecke algebras with unequal parameters*, §1.13.
Catalogue: rt-def-affine-weyl-group-type-b-p. -/
def affineWeylBGen (p : ℕ) (i : Fin (p + 1)) : Perm ℤ :=
  if i = 0 then affineWeylCGen p 0 * affineWeylCGen p 1 * affineWeylCGen p 0 else affineWeylCGen p i

/-- The affine Weyl group `W'` of type `B̃_p`: the subgroup generated by `affineWeylBGen p`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §1.13.
Catalogue: rt-def-affine-weyl-group-type-b-p. -/
def affineWeylB (p : ℕ) : Subgroup (Perm ℤ) := Subgroup.closure (Set.range (affineWeylBGen p))

/-- The character `χ''(σ) = (-1)^{l''(σ)}`, `l''(σ)` the signed number of mirrors `p + 1/2 + 2pℤ`
crossed by the paths `i → σ(i)`, `i ∈ [1, p]`: `∑ᵢ (⌊(σ(i) - p - 1)/2p⌋ - ⌊(i - p - 1)/2p⌋)`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §1.13.
Catalogue: rt-def-affine-weyl-group-type-d-p. -/
def affineWeylDChar (p : ℕ) (σ : Perm ℤ) : ℤˣ :=
  (-1) ^ ∑ i ∈ Finset.range p, ((σ (i + 1) - (p + 1)) / (2 * p) - ((i : ℤ) - p) / (2 * p))

/-- The generators `s'_0 s'_1 s'_0, s'_1, …, s'_{p-1}, s'_p s'_{p-1} s'_p` of the group `W''` of
type `D̃_p` (index `0` is `1̃`, index `p` is `(p-1)^`).
See more: Lusztig, *Hecke algebras with unequal parameters*, §1.13.
Catalogue: rt-def-affine-weyl-group-type-d-p. -/
def affineWeylDGen (p : ℕ) (i : Fin (p + 1)) : Perm ℤ :=
  if i = 0 then affineWeylCGen p 0 * affineWeylCGen p 1 * affineWeylCGen p 0
  else if i = Fin.last p then affineWeylCGen p (Fin.last p) *
    affineWeylCGen p ⟨p - 1, by omega⟩ * affineWeylCGen p (Fin.last p)
  else affineWeylCGen p i

/-- The affine Weyl group `W''` of type `D̃_p`: the subgroup generated by `affineWeylDGen p`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §1.13.
Catalogue: rt-def-affine-weyl-group-type-d-p. -/
def affineWeylD (p : ℕ) : Subgroup (Perm ℤ) := Subgroup.closure (Set.range (affineWeylDGen p))

end Equiv.Perm

set_option backward.isDefEq.respectTransparency false in
/-- The Coxeter matrix of type `D̃₄`: the star with centre `0` joined to `1, 2, 3, 4`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §1.14.
Catalogue: rt-def-affine-weyl-group-type-g-2. -/
def CoxeterMatrix.affineD₄ : CoxeterMatrix (Fin 5) where
  M := !![1, 3, 3, 3, 3; 3, 1, 2, 2, 2; 3, 2, 1, 2, 2; 3, 2, 2, 1, 2; 3, 2, 2, 2, 1]

namespace CoxeterSystem

variable {W : Type*} [Group W]

/-- The generators `s_{1,0,0}, s_{2,0,0}, s_{3,0,0}, s_{0,2,0}s_{0,0,2}, s_{0,1,0}s_{0,0,1}` of the
subgroup of type `F̃₄` of `W(Ẽ₆)` (the double bond joins the third and fourth).
See more: Lusztig, *Hecke algebras with unequal parameters*, §1.14.
Catalogue: rt-def-affine-weyl-group-type-f-4. -/
noncomputable def affineF₄Generator (cs : CoxeterSystem CoxeterMatrix.affineE₆ W) : Fin 5 → W :=
  ![cs.simple (some ⟨0, ⟨1, by decide⟩⟩), cs.simple (some ⟨0, ⟨0, by decide⟩⟩), cs.simple none,
    cs.simple (some ⟨1, ⟨0, by decide⟩⟩) * cs.simple (some ⟨2, ⟨0, by decide⟩⟩),
    cs.simple (some ⟨1, ⟨1, by decide⟩⟩) * cs.simple (some ⟨2, ⟨1, by decide⟩⟩)]

/-- The subgroup `W' ⊆ W(Ẽ₆)` of type `F̃₄`, generated by `cs.affineF₄Generator`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §1.14.
Catalogue: rt-def-affine-weyl-group-type-f-4. -/
noncomputable def affineF₄Subgroup (cs : CoxeterSystem CoxeterMatrix.affineE₆ W) : Subgroup W :=
  Subgroup.closure (Set.range cs.affineF₄Generator)

/-- The generators `s₁, s₀, s₂s₃s₄` of the subgroup of type `G̃₂` of `W(D̃₄)` (the triple bond
joins the second and third).
See more: Lusztig, *Hecke algebras with unequal parameters*, §1.14.
Catalogue: rt-def-affine-weyl-group-type-g-2. -/
def affineG₂Generator (cs : CoxeterSystem CoxeterMatrix.affineD₄ W) : Fin 3 → W :=
  ![cs.simple 1, cs.simple 0, cs.simple 2 * cs.simple 3 * cs.simple 4]

/-- The subgroup `W' ⊆ W(D̃₄)` of type `G̃₂`, generated by `cs.affineG₂Generator`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §1.14.
Catalogue: rt-def-affine-weyl-group-type-g-2. -/
def affineG₂Subgroup (cs : CoxeterSystem CoxeterMatrix.affineD₄ W) : Subgroup W :=
  Subgroup.closure (Set.range cs.affineG₂Generator)

end CoxeterSystem
