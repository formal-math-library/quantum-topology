/-
Tests for the lower central series of a group.
-/
import Canon.GroupTheory.LowerCentralTerm
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Tests for `Group.lowerCentralTerm`

The terms are compared with Mathlib's lower central series, their first properties are proved
(they decrease, they are normal, each is the smallest subgroup modulo which the previous one is
central, the second one is trivial exactly for commutative groups), and they are computed for the
symmetric group on three letters, which is not nilpotent, and for the dihedral group of order
eight, which is nilpotent of class two.
-/

namespace Group

open scoped commutatorElement

variable {G : Type*} [Group G]

/-- The commutator subgroup of two subgroups is Mathlib's commutator of the two subgroups: the
commutators `h⁻¹ k⁻¹ h k` and `h k h⁻¹ k⁻¹` generate the same subgroup. -/
theorem commutatorSubgroup_eq_commutator (H K : Subgroup G) : commutatorSubgroup H K = ⁅H, K⁆ := by
  apply le_antisymm
  · refine (Subgroup.closure_le _).2 ?_
    rintro x ⟨h, hh, k, hk, rfl⟩
    have h1 : ⁅h⁻¹, k⁻¹⁆ ∈ ⁅H, K⁆ := Subgroup.commutator_mem_commutator (inv_mem hh) (inv_mem hk)
    simpa [commutatorElement_def] using h1
  · rw [Subgroup.commutator_le]
    intro h hh k hk
    refine Subgroup.subset_closure ⟨h⁻¹, inv_mem hh, k⁻¹, inv_mem hk, ?_⟩
    simp [commutatorElement_def]

/-- The term of index `k + 1` is the term of index `k` of Mathlib's lower central series, which
is numbered from `0`. -/
theorem lowerCentralTerm_succ_eq_lowerCentralSeries (k : ℕ) :
    lowerCentralTerm G (k + 1) = (⊤ : Subgroup G).lowerCentralSeries k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Subgroup.lowerCentralSeries_succ, ← ih, Subgroup.commutator_comm]
    exact commutatorSubgroup_eq_commutator _ _

/-- The first term is the whole group. -/
theorem lowerCentralTerm_one_eq_top : lowerCentralTerm G 1 = ⊤ :=
  rfl

/-- The second term is the commutator subgroup of the group. -/
theorem lowerCentralTerm_two_eq_commutator : lowerCentralTerm G 2 = commutator G := by
  rw [lowerCentralTerm_succ_eq_lowerCentralSeries]
  rfl

/-- The commutator of any element of the group with an element of a term lies in the next
term. -/
theorem commutator_mem_lowerCentralTerm_succ (k : ℕ) (g : G) {x : G}
    (hx : x ∈ lowerCentralTerm G (k + 1)) : g⁻¹ * x⁻¹ * g * x ∈ lowerCentralTerm G (k + 2) :=
  Subgroup.subset_closure ⟨g, Subgroup.mem_top g, x, hx, rfl⟩

/-- The next term is the smallest subgroup containing the commutators of the elements of the
group with the elements of a term. -/
theorem lowerCentralTerm_succ_le_iff (k : ℕ) (N : Subgroup G) :
    lowerCentralTerm G (k + 2) ≤ N ↔
      ∀ g : G, ∀ x ∈ lowerCentralTerm G (k + 1), g⁻¹ * x⁻¹ * g * x ∈ N := by
  change Subgroup.closure _ ≤ N ↔ _
  rw [Subgroup.closure_le]
  constructor
  · intro h g x hx
    exact h ⟨g, Subgroup.mem_top g, x, hx, rfl⟩
  · rintro h _ ⟨g, -, x, hx, rfl⟩
    exact h g x hx

/-- The terms of the lower central series decrease. -/
theorem lowerCentralTerm_succ_le (k : ℕ) :
    lowerCentralTerm G (k + 2) ≤ lowerCentralTerm G (k + 1) := by
  rw [lowerCentralTerm_succ_eq_lowerCentralSeries, lowerCentralTerm_succ_eq_lowerCentralSeries]
  exact Subgroup.lowerCentralSeries_antitone _ (Nat.le_succ k)

/-- Every term of the lower central series is a normal subgroup. -/
theorem normal_lowerCentralTerm (k : ℕ) : (lowerCentralTerm G k).Normal := by
  cases k with
  | zero => exact Subgroup.normal_top
  | succ k =>
    rw [lowerCentralTerm_succ_eq_lowerCentralSeries]
    infer_instance

/-- The second term is trivial exactly when the group is commutative. -/
theorem lowerCentralTerm_two_eq_bot_iff :
    lowerCentralTerm G 2 = ⊥ ↔ ∀ a b : G, a * b = b * a := by
  rw [← le_bot_iff, lowerCentralTerm_succ_le_iff]
  constructor
  · intro h a b
    have h1 := h a⁻¹ b⁻¹ (Subgroup.mem_top _)
    rw [Subgroup.mem_bot] at h1
    simp only [inv_inv] at h1
    have h2 : a * b = a * b * (a⁻¹ * b⁻¹) * (b * a) := by group
    have h3 : a * b * (a⁻¹ * b⁻¹) = 1 := by simpa [mul_assoc] using h1
    rw [h2, h3, one_mul]
  · intro h g x _
    rw [Subgroup.mem_bot, mul_assoc g⁻¹, h x⁻¹ g]
    group

/-- A homomorphism of groups maps every term of the lower central series of its source into the
term of the same index of its target. -/
theorem map_lowerCentralTerm_le {H : Type*} [Group H] (f : G →* H) (k : ℕ) :
    (lowerCentralTerm G k).map f ≤ lowerCentralTerm H k := by
  match k with
  | 0 => exact le_top
  | 1 => exact le_top
  | k + 2 =>
    rw [Subgroup.map_le_iff_le_comap, lowerCentralTerm_succ_le_iff]
    intro g x hx
    have hfx : f x ∈ lowerCentralTerm H (k + 1) :=
      map_lowerCentralTerm_le f (k + 1) (Subgroup.mem_map_of_mem f hx)
    have h := commutator_mem_lowerCentralTerm_succ k (f g) hfx
    simpa [Subgroup.mem_comap] using h

/-! ### The symmetric group on three letters -/

/-- The cyclic permutation `0 ↦ 1 ↦ 2 ↦ 0` of three letters. -/
def threeCycle : Equiv.Perm (Fin 3) :=
  finRotate 3

/-- The cyclic permutation of three letters lies in every term of the lower central series of
the symmetric group on three letters: its commutator with the transposition of `0` and `1` is
its inverse. -/
theorem threeCycle_mem_lowerCentralTerm (k : ℕ) :
    threeCycle ∈ lowerCentralTerm (Equiv.Perm (Fin 3)) (k + 1) := by
  induction k with
  | zero => exact Subgroup.mem_top _
  | succ k ih =>
    have h := commutator_mem_lowerCentralTerm_succ k (Equiv.swap (0 : Fin 3) 1) ih
    have h2 : (Equiv.swap (0 : Fin 3) 1)⁻¹ * threeCycle⁻¹ * Equiv.swap (0 : Fin 3) 1 * threeCycle =
        threeCycle⁻¹ := by decide
    rw [h2] at h
    exact inv_mem_iff.1 h

/-- From the second one on, the terms of the lower central series of the symmetric group on
three letters are all equal to the alternating group: the series never reaches the trivial
subgroup. -/
theorem lowerCentralTerm_perm_three (k : ℕ) :
    lowerCentralTerm (Equiv.Perm (Fin 3)) (k + 2) = alternatingGroup (Fin 3) := by
  apply le_antisymm
  · have h1 : lowerCentralTerm (Equiv.Perm (Fin 3)) (k + 2) ≤
        lowerCentralTerm (Equiv.Perm (Fin 3)) 2 := by
      induction k with
      | zero => exact le_rfl
      | succ k ih => exact (lowerCentralTerm_succ_le (k + 1)).trans ih
    refine h1.trans ((lowerCentralTerm_succ_le_iff 0 _).2 fun g x _ => ?_)
    rw [Equiv.Perm.mem_alternatingGroup]
    simp only [map_mul, map_inv, Int.units_inv_eq_self]
    rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign x) with h' | h' <;> rw [h, h'] <;> rfl
  · intro σ hσ
    rw [Equiv.Perm.mem_alternatingGroup] at hσ
    have h3 := threeCycle_mem_lowerCentralTerm (k + 1)
    have key : ∀ τ : Equiv.Perm (Fin 3), Equiv.Perm.sign τ = 1 →
        τ = 1 ∨ τ = threeCycle ∨ τ = threeCycle⁻¹ := by decide
    rcases key σ hσ with rfl | rfl | rfl
    · exact one_mem _
    · exact h3
    · exact inv_mem h3

/-- The lower central series of the symmetric group on three letters does not reach the trivial
subgroup. -/
theorem lowerCentralTerm_perm_three_ne_bot (k : ℕ) :
    lowerCentralTerm (Equiv.Perm (Fin 3)) k ≠ ⊥ := by
  intro h
  have h1 : threeCycle ∈ lowerCentralTerm (Equiv.Perm (Fin 3)) k := by
    cases k with
    | zero => exact Subgroup.mem_top _
    | succ k => exact threeCycle_mem_lowerCentralTerm k
  rw [h, Subgroup.mem_bot] at h1
  exact absurd h1 (by decide)

/-- The second term of the lower central series of the symmetric group on three letters is not
the whole group: it does not contain the transposition of `0` and `1`. -/
theorem swap_notMem_lowerCentralTerm_perm_three :
    Equiv.swap (0 : Fin 3) 1 ∉ lowerCentralTerm (Equiv.Perm (Fin 3)) 2 := by
  rw [lowerCentralTerm_perm_three 0, Equiv.Perm.mem_alternatingGroup]
  decide

/-! ### The dihedral group of order eight -/

/-- The second term of the lower central series of the dihedral group of order eight consists of
the identity and the half turn. -/
theorem mem_lowerCentralTerm_two_dihedralGroup_four (x : DihedralGroup 4) :
    x ∈ lowerCentralTerm (DihedralGroup 4) 2 ↔ x = 1 ∨ x = DihedralGroup.r 2 := by
  constructor
  · intro hx
    have hle : lowerCentralTerm (DihedralGroup 4) 2 ≤
        Subgroup.zpowers (DihedralGroup.r (2 : ZMod 4)) := by
      rw [lowerCentralTerm_succ_le_iff]
      intro g y _
      have key : ∀ a b : DihedralGroup 4,
          a⁻¹ * b⁻¹ * a * b = 1 ∨ a⁻¹ * b⁻¹ * a * b = DihedralGroup.r 2 := by decide
      rcases key g y with h | h
      · rw [h]
        exact one_mem _
      · rw [h]
        exact Subgroup.mem_zpowers _
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hle hx)
    have h2 : (DihedralGroup.r (2 : ZMod 4)) ^ (2 : ℤ) = 1 := by decide
    rcases Int.emod_two_eq_zero_or_one n with h | h
    · left
      rw [← Int.emod_add_mul_ediv n 2, h, zero_add, zpow_mul, h2, one_zpow]
    · right
      rw [← Int.emod_add_mul_ediv n 2, h, zpow_add, zpow_mul, h2, one_zpow, mul_one, zpow_one]
  · rintro (rfl | rfl)
    · exact one_mem _
    · have h := commutator_mem_lowerCentralTerm_succ 0 (DihedralGroup.sr (0 : ZMod 4))
        (Subgroup.mem_top (DihedralGroup.r (1 : ZMod 4)))
      have h2 : (DihedralGroup.sr (0 : ZMod 4))⁻¹ * (DihedralGroup.r (1 : ZMod 4))⁻¹ *
          DihedralGroup.sr (0 : ZMod 4) * DihedralGroup.r (1 : ZMod 4) = DihedralGroup.r 2 := by
        decide
      rwa [h2] at h

/-- The third term of the lower central series of the dihedral group of order eight is trivial,
while the second one is not: the group is nilpotent of class two. -/
theorem lowerCentralTerm_three_dihedralGroup_four :
    lowerCentralTerm (DihedralGroup 4) 3 = ⊥ ∧ lowerCentralTerm (DihedralGroup 4) 2 ≠ ⊥ := by
  constructor
  · rw [← le_bot_iff, lowerCentralTerm_succ_le_iff]
    intro g x hx
    rw [Subgroup.mem_bot]
    rcases (mem_lowerCentralTerm_two_dihedralGroup_four x).1 hx with rfl | rfl
    · group
    · revert g
      decide
  · intro h
    have h1 := (mem_lowerCentralTerm_two_dihedralGroup_four (DihedralGroup.r 2)).2 (Or.inr rfl)
    rw [h, Subgroup.mem_bot] at h1
    exact absurd h1 (by decide)

end Group
