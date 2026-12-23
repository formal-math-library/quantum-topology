/-
Braids that a knot closes: the permutation is one cycle; block sums joined by a crossing.
-/
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Braid.GammaGroup.CycleBraid

/-!
# Braids that a knot closes

A closure of a braid has one component for each cycle of the permutation of the braid, so a
knot closes a braid exactly if the braid has at least one strand and its permutation is one
cycle.  This file proves the two directions, and shows that the condition is kept by the
operations of the closure model of the Goussarov groups: multiplication by a pure braid, and the
sum of two blocks joined by one crossing.

## Main statements

* `Braid.exists_isClosure_of_sameCycle`: a knot closes every braid on at least one strand whose
  permutation is one cycle (the converse of `Braid.IsClosure.sameCycle_toPerm`).
* `Braid.exists_isClosure_iff`, `Braid.exists_isClosure_mul_iff`: the criterion, and its
  invariance under multiplication by a pure braid.
* `Braid.sameCycle_mul_swap`: a permutation with two cycles, followed by the transposition of
  a point of the first and a point of the second, is one cycle.
* `Braid.sameCycle_toPerm_block`: the permutation of two blocks with one-cycle permutations,
  joined by a crossing of the last strand of the first block and the first strand of the
  second, is one cycle.
-/

open scoped Manifold

namespace Braid

variable {N : ℕ}

/-! ### The permutation of a braid that a knot closes -/

/-- A braid that a knot closes has at least one strand. -/
theorem IsClosure.one_le {β : BraidGroup N}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsClosure β K) : 1 ≤ N := by
  obtain ⟨q⟩ := (Nat.card_eq_one_iff_unique.1 h.card_eq).2
  induction q using Quotient.inductionOn with
  | h i => exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)

/-- **A knot closes every braid on at least one strand whose permutation is one cycle.** -/
theorem exists_isClosure_of_sameCycle (hN : 1 ≤ N) {β : BraidGroup N}
    (h : ∀ i j : Fin N, (BraidGroup.toPerm N β).SameCycle i j) :
    ∃ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      IsClosure β K := by
  obtain ⟨m, L, hL⟩ := ClosedBraid.exists_link_isClosure β
  have h1 : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (BraidGroup.toPerm N β))) = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => ?_⟩, ⟨Quotient.mk _ ⟨0, hN⟩⟩⟩
    induction a using Quotient.inductionOn with
    | h i =>
      induction b using Quotient.inductionOn with
      | h j => exact Quotient.sound (h i j)
  have hc := hL.card_eq
  rw [h1] at hc
  subst hc
  exact ⟨L, hL⟩

/-- A knot closes a braid exactly if the braid has at least one strand and its permutation is
one cycle. -/
theorem exists_isClosure_iff {β : BraidGroup N} :
    (∃ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        IsClosure β K) ↔
      1 ≤ N ∧ ∀ i j : Fin N, (BraidGroup.toPerm N β).SameCycle i j :=
  ⟨fun ⟨_, h⟩ => ⟨h.one_le, h.sameCycle_toPerm⟩, fun h => exists_isClosure_of_sameCycle h.1 h.2⟩

/-- Multiplication by a pure braid does not change the permutation of a braid. -/
theorem toPerm_mul_of_mem_pureBraidGroup {p : BraidGroup N} (hp : p ∈ PureBraidGroup N)
    (β : BraidGroup N) : BraidGroup.toPerm N (p * β) = BraidGroup.toPerm N β := by
  rw [map_mul, MonoidHom.mem_ker.1 hp, one_mul]

/-- A knot closes the product of a pure braid and a braid exactly if a knot closes the
braid. -/
theorem exists_isClosure_mul_iff {p : BraidGroup N} (hp : p ∈ PureBraidGroup N)
    (β : BraidGroup N) :
    (∃ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        IsClosure (p * β) K) ↔
      ∃ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        IsClosure β K := by
  rw [exists_isClosure_iff, exists_isClosure_iff, toPerm_mul_of_mem_pureBraidGroup hp]

/-! ### Joining two cycles by a transposition -/

/-- A subset that a permutation of a finite set maps into itself contains the cycle of each of
its points. -/
theorem mem_of_sameCycle_of_forall_mem {α : Type*} [Finite α] {π : Equiv.Perm α} {T : Set α}
    (hT : ∀ x ∈ T, π x ∈ T) {x y : α} (hx : x ∈ T) (h : π.SameCycle x y) : y ∈ T := by
  have key : ∀ i : ℕ, (π ^ i) x ∈ T := fun i => by
    induction i with
    | zero => simpa using hx
    | succ i ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact hT _ ih
  obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
  exact key i

/-- **Joining two cycles.**  Let a permutation `π` of a finite set have exactly two cycles, a
set `S` and its complement.  Then `π` composed with the transposition of a point of `S` and a
point of the complement is one cycle. -/
theorem sameCycle_mul_swap {α : Type*} [Finite α] [DecidableEq α] {π : Equiv.Perm α}
    {S : Set α} {a b : α} (hS : ∀ x, π x ∈ S ↔ x ∈ S) (ha : a ∈ S) (hb : b ∉ S)
    (h₁ : ∀ x ∈ S, π.SameCycle a x) (h₂ : ∀ x, x ∉ S → π.SameCycle b x) (x y : α) :
    (π * Equiv.swap a b).SameCycle x y := by
  set ρ : Equiv.Perm α := π * Equiv.swap a b with hρ
  have hρx : ∀ z, z ≠ a → z ≠ b → ρ z = π z := fun z hza hzb => by
    rw [hρ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hza hzb]
  have hρa : ρ a = π b := by rw [hρ, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  -- the cycle of `a` contains `b`
  have hab : ρ.SameCycle a b := by
    by_contra hab
    have hT : ∀ z ∈ {z | ρ.SameCycle a z ∧ z ∉ S}, π z ∈ {z | ρ.SameCycle a z ∧ z ∉ S} := by
      rintro z ⟨hz, hzS⟩
      have hza : z ≠ a := fun h => hzS (h ▸ ha)
      have hzb : z ≠ b := fun h => hab (h ▸ hz)
      refine ⟨?_, fun h => hzS ((hS z).1 h)⟩
      rw [← hρx z hza hzb]
      exact hz.apply_right
    have hπb : π b ∈ {z | ρ.SameCycle a z ∧ z ∉ S} := by
      refine ⟨?_, fun h => hb ((hS b).1 h)⟩
      rw [← hρa]
      exact (Equiv.Perm.SameCycle.refl ρ a).apply_right
    have hπ : π.SameCycle (π b) b := (Equiv.Perm.SameCycle.refl π b).apply_left
    exact hab (mem_of_sameCycle_of_forall_mem hT hπb hπ).1
  -- every cycle contains `a` or `b`
  have key : ∀ z, ρ.SameCycle a z := by
    intro z
    by_contra hz
    have hzb : ¬ ρ.SameCycle b z := fun h => hz (hab.trans h)
    have hT : ∀ w ∈ {w | ρ.SameCycle z w}, π w ∈ {w | ρ.SameCycle z w} := by
      intro w hw
      have hwa : w ≠ a := fun h => hz (h ▸ hw).symm
      have hwb : w ≠ b := fun h => hzb (h ▸ hw).symm
      show ρ.SameCycle z (π w)
      rw [← hρx w hwa hwb]
      exact Equiv.Perm.SameCycle.apply_right hw
    by_cases hzS : z ∈ S
    · exact hz (mem_of_sameCycle_of_forall_mem hT (Equiv.Perm.SameCycle.refl ρ z)
        (h₁ z hzS).symm).symm
    · exact hzb (mem_of_sameCycle_of_forall_mem hT (Equiv.Perm.SameCycle.refl ρ z)
        (h₂ z hzS).symm).symm
  exact (key x).symm.trans (key y)

/-- A map that intertwines two permutations carries the cycles of the first into cycles of the
second. -/
theorem sameCycle_map {α β : Type*} [Finite α] {π : Equiv.Perm α} {π' : Equiv.Perm β}
    {f : α → β} (hf : ∀ x, π' (f x) = f (π x)) {x y : α} (h : π.SameCycle x y) :
    π'.SameCycle (f x) (f y) := by
  have key : ∀ n : ℕ, (π' ^ n) (f x) = f ((π ^ n) x) := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hf, pow_succ', Equiv.Perm.mul_apply]
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  exact ⟨n, by rw [zpow_natCast, key]⟩

/-! ### Two blocks joined by a crossing -/

section block

variable {N₁ N₂ : ℕ}

/-- The permutation of two blocks of braids acts on the first block by the permutation of the
first braid. -/
theorem toPerm_shiftHom_mul_shiftHom_castAdd (β₁ : BraidGroup N₁) (β₂ : BraidGroup N₂)
    (i : Fin N₁) :
    BraidGroup.toPerm (N₁ + N₂) (BraidGroup.shiftHom 0 (n := N₁) (by omega) β₁ *
        BraidGroup.shiftHom N₁ (n := N₂) (by omega) β₂) (Fin.castAdd N₂ i) =
      Fin.castAdd N₂ (BraidGroup.toPerm N₁ β₁ i) := by
  rw [map_mul, Equiv.Perm.mul_apply,
    BraidGroup.toPerm_shiftHom_apply_of_notMem (s := N₁) _ β₂ _ (Or.inl (by simp))]
  have h := BraidGroup.toPerm_shiftHom_apply (s := 0) (show 0 + N₁ ≤ N₁ + N₂ by omega) β₁ i
  have e : ∀ k : Fin N₁, (⟨0 + k.val, by have := k.isLt; omega⟩ : Fin (N₁ + N₂)) =
      Fin.castAdd N₂ k := fun k => Fin.ext (by simp)
  rwa [e, e] at h

/-- The permutation of two blocks of braids acts on the second block by the permutation of the
second braid. -/
theorem toPerm_shiftHom_mul_shiftHom_natAdd (β₁ : BraidGroup N₁) (β₂ : BraidGroup N₂)
    (i : Fin N₂) :
    BraidGroup.toPerm (N₁ + N₂) (BraidGroup.shiftHom 0 (n := N₁) (by omega) β₁ *
        BraidGroup.shiftHom N₁ (n := N₂) (by omega) β₂) (Fin.natAdd N₁ i) =
      Fin.natAdd N₁ (BraidGroup.toPerm N₂ β₂ i) := by
  rw [map_mul, Equiv.Perm.mul_apply]
  have h := BraidGroup.toPerm_shiftHom_apply (s := N₁) (show N₁ + N₂ ≤ N₁ + N₂ by omega) β₂ i
  have e : ∀ k : Fin N₂, (⟨N₁ + k.val, by have := k.isLt; omega⟩ : Fin (N₁ + N₂)) =
      Fin.natAdd N₁ k := fun k => Fin.ext (by simp)
  rw [e, e] at h
  rw [h, BraidGroup.toPerm_shiftHom_apply_of_notMem (s := 0) _ β₁ _ (Or.inr (by simp))]

/-- Two blocks of braids whose permutations are one cycle each, followed by a braid whose
permutation is the transposition of the last strand of the first block and the first strand of
the second, form a braid whose permutation is one cycle. -/
theorem sameCycle_toPerm_block_mul (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) {β₁ : BraidGroup N₁}
    {β₂ : BraidGroup N₂} (h₁ : ∀ i j : Fin N₁, (BraidGroup.toPerm N₁ β₁).SameCycle i j)
    (h₂ : ∀ i j : Fin N₂, (BraidGroup.toPerm N₂ β₂).SameCycle i j) {c : BraidGroup (N₁ + N₂)}
    (hc : BraidGroup.toPerm (N₁ + N₂) c =
      Equiv.swap (⟨N₁ - 1, by omega⟩ : Fin (N₁ + N₂)) ⟨N₁, by omega⟩) (i j : Fin (N₁ + N₂)) :
    (BraidGroup.toPerm (N₁ + N₂) (BraidGroup.shiftHom 0 (n := N₁) (by omega) β₁ *
      BraidGroup.shiftHom N₁ (n := N₂) (by omega) β₂ * c)).SameCycle i j := by
  rw [map_mul _ _ c, hc]
  have ea : (⟨N₁ - 1, by omega⟩ : Fin (N₁ + N₂)) = Fin.castAdd N₂ ⟨N₁ - 1, by omega⟩ := rfl
  have eb : (⟨N₁, by omega⟩ : Fin (N₁ + N₂)) = Fin.natAdd N₁ ⟨0, by omega⟩ := Fin.ext (by simp)
  refine sameCycle_mul_swap (S := {x | x.val < N₁}) (fun x => ?_) (by simp; omega) (by simp)
    (fun x hx => ?_) (fun x hx => ?_) i j
  · rcases lt_or_ge x.val N₁ with hx | hx
    · have e : x = Fin.castAdd N₂ ⟨x.val, hx⟩ := rfl
      refine ⟨fun _ => hx, fun _ => ?_⟩
      rw [e, toPerm_shiftHom_mul_shiftHom_castAdd]
      simp
    · have e : x = Fin.natAdd N₁ ⟨x.val - N₁, by omega⟩ := Fin.ext (by simp; omega)
      refine ⟨fun h => absurd h ?_, fun h => absurd h (not_lt.2 hx)⟩
      rw [e, toPerm_shiftHom_mul_shiftHom_natAdd]
      simp
  · have e : x = Fin.castAdd N₂ ⟨x.val, hx⟩ := rfl
    rw [ea, e]
    exact sameCycle_map (toPerm_shiftHom_mul_shiftHom_castAdd β₁ β₂) (h₁ _ _)
  · have hx' : N₁ ≤ x.val := not_lt.1 hx
    have e : x = Fin.natAdd N₁ ⟨x.val - N₁, by omega⟩ := Fin.ext (by simp; omega)
    rw [eb, e]
    exact sameCycle_map (toPerm_shiftHom_mul_shiftHom_natAdd β₁ β₂) (h₂ _ _)

/-- The permutation of the generator that crosses the last strand of the first of two blocks
and the first strand of the second. -/
theorem toPerm_σNat_block (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) :
    BraidGroup.toPerm (N₁ + N₂) (BraidGroup.σNat (N₁ + N₂) (N₁ - 1)) =
      Equiv.swap (⟨N₁ - 1, by omega⟩ : Fin (N₁ + N₂)) ⟨N₁, by omega⟩ := by
  rw [BraidGroup.σNat_of_lt (show N₁ - 1 < N₁ + N₂ - 1 by omega), BraidGroup.toPerm_σ_eq_swap]
  congr 1
  exact Fin.ext (by simp; omega)

/-- **The permutation of two blocks joined by a crossing is one cycle**, if the permutations of
the two blocks are. -/
theorem sameCycle_toPerm_block (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) {β₁ : BraidGroup N₁}
    {β₂ : BraidGroup N₂} (h₁ : ∀ i j : Fin N₁, (BraidGroup.toPerm N₁ β₁).SameCycle i j)
    (h₂ : ∀ i j : Fin N₂, (BraidGroup.toPerm N₂ β₂).SameCycle i j) (i j : Fin (N₁ + N₂)) :
    (BraidGroup.toPerm (N₁ + N₂) (BraidGroup.shiftHom 0 (n := N₁) (by omega) β₁ *
      BraidGroup.shiftHom N₁ (n := N₂) (by omega) β₂ *
        BraidGroup.σNat (N₁ + N₂) (N₁ - 1))).SameCycle i j :=
  sameCycle_toPerm_block_mul hN₁ hN₂ h₁ h₂ (toPerm_σNat_block hN₁ hN₂) i j

end block

end Braid
