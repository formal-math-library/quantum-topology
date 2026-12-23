import Canon.Honeycomb.BondOperator
import Canon.Honeycomb.EffectivePlaquette.Sanity

/-!
# Tests for the bond operators of the honeycomb model

The bond operators are computed on every wave function and on basis states, which shows the two
spins that each kind of link joins and the kind of its Pauli operators.  Each bond operator
squares to the identity; the bond operators of two links at one spin anticommute, those of two
`x`-links, of two `z`-links, or of an `x`-link and a `z`-link with no common spin commute.  Three
links, one of each kind, meet at every spin, and six links of the kinds `z`, `x`, `y`, `z`, `x`,
`y` go around a hexagon.  A product of Pauli operators of another kind at the ends of a link is
not its bond operator.  The Pauli operators on wave functions are tested in
`Canon.Honeycomb.EffectivePlaquette.Sanity`, where they are shown to be the Pauli operators of a
register of qubits when the spins are finitely many.
-/

namespace Honeycomb

namespace BondOperatorTest

/-- A bit is `0` or `1`. -/
theorem bit_cases (t : ZMod 2) : t = 0 ∨ t = 1 := by
  revert t
  decide

/-- Two flips of a bit undo each other. -/
theorem one_add_one_bit : (1 : ZMod 2) + 1 = 0 := by
  decide

/-! ### Values -/

/-- The bond operator of an `x`-link flips the spins at its two ends, the upper end of the
`z`-link `j` and the lower end of the `z`-link `j + n₁`: its value at a configuration is the value
of the wave function at the configuration with these two spins flipped. -/
theorem bondOperator_zero_apply (j : ℤ × ℤ) (ψ : ((ℤ × ℤ) × Fin 2 → ZMod 2) → ℂ)
    (s : (ℤ × ℤ) × Fin 2 → ZMod 2) :
    bondOperator 0 j ψ s =
      ψ (s + Pi.single (j, (1 : Fin 2)) 1 + Pi.single (j + (1, 1), (0 : Fin 2)) 1) :=
  rfl

/-- The bond operator of a `y`-link flips the spins at its two ends, the upper end of the `z`-link
`j` and the lower end of the `z`-link `j + n₂`, with the sign `-1` if the two spins are equal and
`1` if they are opposite. -/
theorem bondOperator_one_apply (j : ℤ × ℤ) (ψ : ((ℤ × ℤ) × Fin 2 → ZMod 2) → ℂ)
    (s : (ℤ × ℤ) × Fin 2 → ZMod 2) :
    bondOperator 1 j ψ s =
      (if s (j, 1) = s (j + (0, 1), 0) then -1 else 1) *
        ψ (s + Pi.single (j, (1 : Fin 2)) 1 + Pi.single (j + (0, 1), (0 : Fin 2)) 1) := by
  have h0 : bondOperator 1 j ψ s =
      waveY (j, (1 : Fin 2)) (waveY (j + (0, 1), (0 : Fin 2)) ψ) s := rfl
  have h : (Pi.single (j, (1 : Fin 2)) (1 : ZMod 2) : (ℤ × ℤ) × Fin 2 → ZMod 2)
      (j + (0, 1), (0 : Fin 2)) = 0 :=
    Pi.single_eq_of_ne (fun h => absurd (congrArg Prod.snd h) zero_ne_one) _
  rw [h0, EffectivePlaquetteSanity.waveY_apply, EffectivePlaquetteSanity.waveY_apply,
    Pi.add_apply, h, add_zero, ← mul_assoc]
  congr 1
  rcases bit_cases (s (j, (1 : Fin 2))) with h1 | h1 <;>
    rcases bit_cases (s (j + (0, 1), (0 : Fin 2))) with h2 | h2 <;>
    simp [h1, h2]

/-- The bond operator of a `z`-link flips no spin: it multiplies the value at a configuration by
`1` if the two spins of the link are equal there and by `-1` if they are opposite. -/
theorem bondOperator_two_apply (j : ℤ × ℤ) (ψ : ((ℤ × ℤ) × Fin 2 → ZMod 2) → ℂ)
    (s : (ℤ × ℤ) × Fin 2 → ZMod 2) :
    bondOperator 2 j ψ s = (if s (j, 0) = s (j, 1) then 1 else -1) * ψ s := by
  have h0 : bondOperator 2 j ψ s =
      (if s (j, 0) = 0 then 1 else -1) * ((if s (j, 1) = 0 then 1 else -1) * ψ s) := rfl
  rw [h0, ← mul_assoc]
  congr 1
  rcases bit_cases (s (j, (0 : Fin 2))) with h1 | h1 <;>
    rcases bit_cases (s (j, (1 : Fin 2))) with h2 | h2 <;>
    simp [h1, h2]

/-- The bond operator of an `x`-link sends the basis state of a configuration to the basis state
of the configuration with the two spins of the link flipped. -/
theorem bondOperator_zero_single [DecidableEq ((ℤ × ℤ) × Fin 2 → ZMod 2)] (j : ℤ × ℤ)
    (s : (ℤ × ℤ) × Fin 2 → ZMod 2) (c : ℂ) :
    bondOperator 0 j (Pi.single s c) =
      Pi.single (s + Pi.single (j, (1 : Fin 2)) 1 + Pi.single (j + (1, 1), (0 : Fin 2)) 1) c := by
  funext t
  have k : ∀ a b c d : ZMod 2, a + b + c + b + c = a := by decide
  rw [bondOperator_zero_apply, Pi.single_apply, Pi.single_apply]
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro rfl
    exact funext fun x => (k _ _ _ 0).symm
  · rintro rfl
    exact funext fun x => k _ _ _ 0

/-- The bond operator of a `y`-link sends the basis state in which every spin is `0` to minus the
basis state in which the two spins of the link are `1`. -/
theorem bondOperator_one_single_zero [DecidableEq ((ℤ × ℤ) × Fin 2 → ZMod 2)] (j : ℤ × ℤ) :
    bondOperator 1 j (Pi.single 0 1) =
      -Pi.single (Pi.single (j, (1 : Fin 2)) 1 + Pi.single (j + (0, 1), (0 : Fin 2)) 1) 1 := by
  funext t
  have k : ∀ a b c : ZMod 2, a + b + c = 0 ↔ a = b + c := by decide
  have h : (Pi.single (j, (1 : Fin 2)) (1 : ZMod 2) : (ℤ × ℤ) × Fin 2 → ZMod 2)
      (j + (0, 1), (0 : Fin 2)) = 0 :=
    Pi.single_eq_of_ne (fun h => absurd (congrArg Prod.snd h) zero_ne_one) _
  have h' : (Pi.single (j + (0, 1), (0 : Fin 2)) (1 : ZMod 2) : (ℤ × ℤ) × Fin 2 → ZMod 2)
      (j, (1 : Fin 2)) = 0 :=
    Pi.single_eq_of_ne (fun h => absurd (congrArg Prod.snd h) one_ne_zero) _
  have hiff : t + Pi.single (j, (1 : Fin 2)) 1 + Pi.single (j + (0, 1), (0 : Fin 2)) 1 = 0 ↔
      t = Pi.single (j, (1 : Fin 2)) 1 + Pi.single (j + (0, 1), (0 : Fin 2)) 1 :=
    ⟨fun h0 => funext fun x => (k _ _ _).1 (congrFun h0 x),
      fun h0 => funext fun x => (k _ _ _).2 (congrFun h0 x)⟩
  rw [bondOperator_one_apply, Pi.neg_apply, Pi.single_apply, Pi.single_apply]
  by_cases ht : t = Pi.single (j, (1 : Fin 2)) 1 + Pi.single (j + (0, 1), (0 : Fin 2)) 1
  · have hs : t (j, 1) = t (j + (0, 1), 0) := by
      rw [ht, Pi.add_apply, Pi.add_apply, h, h', Pi.single_eq_same, Pi.single_eq_same, add_zero,
        zero_add]
    rw [if_pos hs, if_pos (hiff.2 ht), if_pos ht, mul_one]
  · rw [if_neg (fun h0 => ht (hiff.1 h0)), if_neg ht, mul_zero, neg_zero]

/-- The basis state of a configuration is an eigenvector of the bond operator of a `z`-link, with
the eigenvalue `1` if the two spins of the link are equal and `-1` if they are opposite. -/
theorem bondOperator_two_single [DecidableEq ((ℤ × ℤ) × Fin 2 → ZMod 2)] (j : ℤ × ℤ)
    (s : (ℤ × ℤ) × Fin 2 → ZMod 2) (c : ℂ) :
    bondOperator 2 j (Pi.single s c) =
      (if s (j, 0) = s (j, 1) then (1 : ℂ) else -1) • Pi.single s c := by
  funext t
  rw [bondOperator_two_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  by_cases ht : t = s
  · rw [ht]
  · rw [if_neg ht, mul_zero, mul_zero]

/-! ### Relations -/

/-- The square of a bond operator is the identity. -/
theorem bondOperator_mul_self (α : Fin 3) (j : ℤ × ℤ) :
    bondOperator α j * bondOperator α j = 1 := by
  have k : ∀ a b c : ZMod 2, a + b + c + b + c = a := by decide
  refine LinearMap.ext fun ψ => funext fun s => ?_
  rw [Module.End.mul_apply, Module.End.one_apply]
  fin_cases α
  · change bondOperator 0 j (bondOperator 0 j ψ) s = _
    rw [bondOperator_zero_apply, bondOperator_zero_apply]
    exact congrArg ψ (funext fun x => k _ _ _)
  · change bondOperator 1 j (bondOperator 1 j ψ) s = _
    have h0 : (Pi.single (j, (1 : Fin 2)) (1 : ZMod 2) : (ℤ × ℤ) × Fin 2 → ZMod 2)
        (j + (0, 1), (0 : Fin 2)) = 0 :=
      Pi.single_eq_of_ne (fun h => absurd (congrArg Prod.snd h) zero_ne_one) _
    have h1 : (Pi.single (j + (0, 1), (0 : Fin 2)) (1 : ZMod 2) : (ℤ × ℤ) × Fin 2 → ZMod 2)
        (j, (1 : Fin 2)) = 0 :=
      Pi.single_eq_of_ne (fun h => absurd (congrArg Prod.snd h) one_ne_zero) _
    rw [bondOperator_one_apply, bondOperator_one_apply]
    simp only [Pi.add_apply, h0, h1, Pi.single_eq_same, add_zero, add_left_inj]
    rw [← mul_assoc, show (s + Pi.single (j, (1 : Fin 2)) 1 + Pi.single (j + (0, 1), (0 : Fin 2)) 1 +
        Pi.single (j, (1 : Fin 2)) 1 + Pi.single (j + (0, 1), (0 : Fin 2)) 1 :
        (ℤ × ℤ) × Fin 2 → ZMod 2) = s from funext fun x => k _ _ _]
    split_ifs <;> simp
  · change bondOperator 2 j (bondOperator 2 j ψ) s = _
    rw [bondOperator_two_apply, bondOperator_two_apply, ← mul_assoc]
    split_ifs <;> simp

/-- The bond operators of the `x`-link and of the `z`-link at the upper end of a `z`-link, which
have this one spin in common, anticommute. -/
theorem bondOperator_zero_mul_bondOperator_two (j : ℤ × ℤ) :
    bondOperator 0 j * bondOperator 2 j = -(bondOperator 2 j * bondOperator 0 j) := by
  refine LinearMap.ext fun ψ => funext fun s => ?_
  rw [Module.End.mul_apply, LinearMap.neg_apply, Pi.neg_apply, Module.End.mul_apply,
    bondOperator_zero_apply, bondOperator_two_apply, bondOperator_two_apply,
    bondOperator_zero_apply, ← neg_mul]
  congr 1
  have h0 : (s + Pi.single (j, (1 : Fin 2)) 1 + Pi.single (j + (1, 1), (0 : Fin 2)) 1 :
      (ℤ × ℤ) × Fin 2 → ZMod 2) (j, 0) = s (j, 0) := by
    simp
  have h1 : (s + Pi.single (j, (1 : Fin 2)) 1 + Pi.single (j + (1, 1), (0 : Fin 2)) 1 :
      (ℤ × ℤ) × Fin 2 → ZMod 2) (j, 1) = s (j, 1) + 1 := by
    simp
  rw [h0, h1]
  rcases bit_cases (s (j, (0 : Fin 2))) with h2 | h2 <;>
    rcases bit_cases (s (j, (1 : Fin 2))) with h3 | h3 <;>
    simp [h2, h3, one_add_one_bit]

/-- The bond operators of the `y`-link and of the `z`-link at the upper end of a `z`-link, which
have this one spin in common, anticommute. -/
theorem bondOperator_one_mul_bondOperator_two (j : ℤ × ℤ) :
    bondOperator 1 j * bondOperator 2 j = -(bondOperator 2 j * bondOperator 1 j) := by
  refine LinearMap.ext fun ψ => funext fun s => ?_
  rw [Module.End.mul_apply, LinearMap.neg_apply, Pi.neg_apply, Module.End.mul_apply,
    bondOperator_one_apply, bondOperator_two_apply, bondOperator_two_apply,
    bondOperator_one_apply, ← mul_assoc, ← mul_assoc, ← neg_mul]
  congr 1
  have h0 : (s + Pi.single (j, (1 : Fin 2)) 1 + Pi.single (j + (0, 1), (0 : Fin 2)) 1 :
      (ℤ × ℤ) × Fin 2 → ZMod 2) (j, 0) = s (j, 0) := by
    simp
  have h1 : (s + Pi.single (j, (1 : Fin 2)) 1 + Pi.single (j + (0, 1), (0 : Fin 2)) 1 :
      (ℤ × ℤ) × Fin 2 → ZMod 2) (j, 1) = s (j, 1) + 1 := by
    simp
  rw [h0, h1]
  rcases bit_cases (s (j, (0 : Fin 2))) with h2 | h2 <;>
    rcases bit_cases (s (j, (1 : Fin 2))) with h3 | h3 <;>
    rcases bit_cases (s (j + (0, 1), (0 : Fin 2))) with h4 | h4 <;>
    simp [h2, h3, h4, one_add_one_bit]

/-- The bond operators of the `x`-link and of the `y`-link at the upper end of a `z`-link, which
have this one spin in common, anticommute. -/
theorem bondOperator_zero_mul_bondOperator_one (j : ℤ × ℤ) :
    bondOperator 0 j * bondOperator 1 j = -(bondOperator 1 j * bondOperator 0 j) := by
  refine LinearMap.ext fun ψ => funext fun s => ?_
  rw [Module.End.mul_apply, LinearMap.neg_apply, Pi.neg_apply, Module.End.mul_apply,
    bondOperator_zero_apply, bondOperator_one_apply, bondOperator_one_apply,
    bondOperator_zero_apply, ← neg_mul]
  have h0 : (s + Pi.single (j, (1 : Fin 2)) 1 + Pi.single (j + (1, 1), (0 : Fin 2)) 1 :
      (ℤ × ℤ) × Fin 2 → ZMod 2) (j + (0, 1), 0) = s (j + (0, 1), 0) := by
    simp
  have h1 : (s + Pi.single (j, (1 : Fin 2)) 1 + Pi.single (j + (1, 1), (0 : Fin 2)) 1 :
      (ℤ × ℤ) × Fin 2 → ZMod 2) (j, 1) = s (j, 1) + 1 := by
    simp
  rw [h0, h1]
  congr 1
  · rcases bit_cases (s (j, (1 : Fin 2))) with h3 | h3 <;>
      rcases bit_cases (s (j + (0, 1), (0 : Fin 2))) with h4 | h4 <;>
      simp [h3, h4, one_add_one_bit]
  · exact congrArg ψ (by abel)

/-- The bond operator of an `x`-link and that of the `z`-link at its other end, which have this
one spin in common, anticommute. -/
theorem bondOperator_zero_mul_bondOperator_two_add (j : ℤ × ℤ) :
    bondOperator 0 j * bondOperator 2 (j + (1, 1)) =
      -(bondOperator 2 (j + (1, 1)) * bondOperator 0 j) := by
  refine LinearMap.ext fun ψ => funext fun s => ?_
  rw [Module.End.mul_apply, LinearMap.neg_apply, Pi.neg_apply, Module.End.mul_apply,
    bondOperator_zero_apply, bondOperator_two_apply, bondOperator_two_apply,
    bondOperator_zero_apply, ← neg_mul]
  congr 1
  have h0 : (s + Pi.single (j, (1 : Fin 2)) 1 + Pi.single (j + (1, 1), (0 : Fin 2)) 1 :
      (ℤ × ℤ) × Fin 2 → ZMod 2) (j + (1, 1), 0) = s (j + (1, 1), 0) + 1 := by
    simp
  have h1 : (s + Pi.single (j, (1 : Fin 2)) 1 + Pi.single (j + (1, 1), (0 : Fin 2)) 1 :
      (ℤ × ℤ) × Fin 2 → ZMod 2) (j + (1, 1), 1) = s (j + (1, 1), 1) := by
    simp
  rw [h0, h1]
  rcases bit_cases (s (j + (1, 1), (0 : Fin 2))) with h2 | h2 <;>
    rcases bit_cases (s (j + (1, 1), (1 : Fin 2))) with h3 | h3 <;>
    simp [h2, h3, one_add_one_bit]

/-- The bond operators of two `z`-links commute. -/
theorem bondOperator_two_mul_bondOperator_two (j j' : ℤ × ℤ) :
    bondOperator 2 j * bondOperator 2 j' = bondOperator 2 j' * bondOperator 2 j := by
  refine LinearMap.ext fun ψ => funext fun s => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, bondOperator_two_apply, bondOperator_two_apply,
    bondOperator_two_apply, bondOperator_two_apply]
  exact mul_left_comm _ _ _

/-- The bond operators of two `x`-links commute. -/
theorem bondOperator_zero_mul_bondOperator_zero (j j' : ℤ × ℤ) :
    bondOperator 0 j * bondOperator 0 j' = bondOperator 0 j' * bondOperator 0 j := by
  refine LinearMap.ext fun ψ => funext fun s => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, bondOperator_zero_apply, bondOperator_zero_apply,
    bondOperator_zero_apply, bondOperator_zero_apply]
  exact congrArg ψ (by abel)

/-- The bond operator of an `x`-link commutes with the bond operator of a `z`-link that has no
end in common with it. -/
theorem bondOperator_zero_mul_bondOperator_two_of_ne (j j' : ℤ × ℤ) (h : j' ≠ j)
    (h' : j' ≠ j + (1, 1)) :
    bondOperator 0 j * bondOperator 2 j' = bondOperator 2 j' * bondOperator 0 j := by
  refine LinearMap.ext fun ψ => funext fun s => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, bondOperator_zero_apply, bondOperator_two_apply,
    bondOperator_two_apply, bondOperator_zero_apply]
  have h0 : (s + Pi.single (j, (1 : Fin 2)) 1 + Pi.single (j + (1, 1), (0 : Fin 2)) 1 :
      (ℤ × ℤ) × Fin 2 → ZMod 2) (j', 0) = s (j', 0) := by
    simp [h']
  have h1 : (s + Pi.single (j, (1 : Fin 2)) 1 + Pi.single (j + (1, 1), (0 : Fin 2)) 1 :
      (ℤ × ℤ) × Fin 2 → ZMod 2) (j', 1) = s (j', 1) := by
    simp [h]
  rw [h0, h1]

/-! ### The lattice -/

/-- The two ends of the link of kind `α` named by the `z`-link `j`: the two spins on which its
bond operator acts (`bondOperator_zero_apply`, `bondOperator_one_apply`,
`bondOperator_two_apply`). -/
def ends (α : Fin 3) (j : ℤ × ℤ) : ((ℤ × ℤ) × Fin 2) × ((ℤ × ℤ) × Fin 2) :=
  ![((j, 1), (j + (1, 1), 0)), ((j, 1), (j + (0, 1), 0)), ((j, 0), (j, 1))] α

/-- The bond operator of an `x`-link moves a wave function by the flip of its two ends. -/
theorem bondOperator_zero_apply_ends (j : ℤ × ℤ) (ψ : ((ℤ × ℤ) × Fin 2 → ZMod 2) → ℂ)
    (s : (ℤ × ℤ) × Fin 2 → ZMod 2) :
    bondOperator 0 j ψ s = ψ (s + Pi.single (ends 0 j).1 1 + Pi.single (ends 0 j).2 1) :=
  rfl

/-- The bond operator of a `y`-link moves a wave function by the flip of its two ends, with a
sign read off the spins at the two ends. -/
theorem bondOperator_one_apply_ends (j : ℤ × ℤ) (ψ : ((ℤ × ℤ) × Fin 2 → ZMod 2) → ℂ)
    (s : (ℤ × ℤ) × Fin 2 → ZMod 2) :
    bondOperator 1 j ψ s =
      (if s (ends 1 j).1 = s (ends 1 j).2 then -1 else 1) *
        ψ (s + Pi.single (ends 1 j).1 1 + Pi.single (ends 1 j).2 1) :=
  bondOperator_one_apply j ψ s

/-- The bond operator of a `z`-link multiplies a wave function by a sign read off the spins at
its two ends. -/
theorem bondOperator_two_apply_ends (j : ℤ × ℤ) (ψ : ((ℤ × ℤ) × Fin 2 → ZMod 2) → ℂ)
    (s : (ℤ × ℤ) × Fin 2 → ZMod 2) :
    bondOperator 2 j ψ s = (if s (ends 2 j).1 = s (ends 2 j).2 then 1 else -1) * ψ s :=
  bondOperator_two_apply j ψ s

/-- A link joins a lower end of a `z`-link to an upper end of a `z`-link; in particular its two
ends are different spins. -/
theorem ends_snd (α : Fin 3) (j : ℤ × ℤ) :
    ((ends α j).1.2 = 0 ∧ (ends α j).2.2 = 1) ∨ ((ends α j).1.2 = 1 ∧ (ends α j).2.2 = 0) := by
  fin_cases α
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩

/-- Three links meet at every spin, one of each kind: the honeycomb lattice is trivalent, and
every link is named once. -/
theorem existsUnique_ends (α : Fin 3) (v : (ℤ × ℤ) × Fin 2) :
    ∃! j : ℤ × ℤ, v = (ends α j).1 ∨ v = (ends α j).2 := by
  obtain ⟨k, b⟩ := v
  fin_cases α <;> fin_cases b
  · refine ⟨k - (1, 1), Or.inr ?_, ?_⟩
    · change (k, (0 : Fin 2)) = (k - (1, 1) + (1, 1), 0)
      rw [sub_add_cancel]
    · rintro j (h | h)
      · exact absurd (congrArg Prod.snd h) zero_ne_one
      · exact eq_sub_of_add_eq (congrArg Prod.fst h).symm
  · refine ⟨k, Or.inl rfl, ?_⟩
    rintro j (h | h)
    · exact (congrArg Prod.fst h).symm
    · exact absurd (congrArg Prod.snd h) one_ne_zero
  · refine ⟨k - (0, 1), Or.inr ?_, ?_⟩
    · change (k, (0 : Fin 2)) = (k - (0, 1) + (0, 1), 0)
      rw [sub_add_cancel]
    · rintro j (h | h)
      · exact absurd (congrArg Prod.snd h) zero_ne_one
      · exact eq_sub_of_add_eq (congrArg Prod.fst h).symm
  · refine ⟨k, Or.inl rfl, ?_⟩
    rintro j (h | h)
    · exact (congrArg Prod.fst h).symm
    · exact absurd (congrArg Prod.snd h) one_ne_zero
  · refine ⟨k, Or.inl rfl, ?_⟩
    rintro j (h | h)
    · exact (congrArg Prod.fst h).symm
    · exact absurd (congrArg Prod.snd h) zero_ne_one
  · refine ⟨k, Or.inr rfl, ?_⟩
    rintro j (h | h)
    · exact absurd (congrArg Prod.snd h) one_ne_zero
    · exact (congrArg Prod.fst h).symm

/-- The links around a hexagon: starting from the `z`-link `p`, six links of the kinds `z`, `x`,
`y`, `z`, `x`, `y` follow each other, each beginning at the spin where the one before ends, and
the last ends where the first begins. -/
theorem ends_hexagon (p : ℤ × ℤ) :
    (ends 2 p).2 = (ends 0 p).1 ∧ (ends 0 p).2 = (ends 1 (p + (1, 0))).2 ∧
      (ends 1 (p + (1, 0))).1 = (ends 2 (p + (1, 0))).2 ∧
      (ends 2 (p + (1, 0))).1 = (ends 0 (p - (0, 1))).2 ∧
      (ends 0 (p - (0, 1))).1 = (ends 1 (p - (0, 1))).1 ∧
      (ends 1 (p - (0, 1))).2 = (ends 2 p).1 := by
  obtain ⟨a, b⟩ := p
  refine ⟨rfl, ?_, rfl, ?_, rfl, ?_⟩
  · change ((a, b) + (1, 1), (0 : Fin 2)) = ((a, b) + (1, 0) + (0, 1), 0)
    simp
  · change ((a, b) + (1, 0), (0 : Fin 2)) = ((a, b) - (0, 1) + (1, 1), 0)
    simp
  · change ((a, b) - (0, 1) + (0, 1), (0 : Fin 2)) = ((a, b), 0)
    simp

/-! ### An operator that is not the bond operator -/

/-- The product of the Pauli operators `σˣ` at the two ends of a `z`-link is not the bond operator
of the link. -/
theorem waveX_mul_waveX_ne_bondOperator_two (j : ℤ × ℤ) :
    waveX (j, (0 : Fin 2)) * waveX (j, (1 : Fin 2)) ≠
      bondOperator 2 j := by
  intro h
  have h1 := congrFun (LinearMap.congr_fun h (fun _ => 1)) (Pi.single (j, (0 : Fin 2)) 1)
  rw [bondOperator_two_apply] at h1
  have h2 : (Pi.single (j, (0 : Fin 2)) (1 : ZMod 2) : (ℤ × ℤ) × Fin 2 → ZMod 2) (j, 1) = 0 :=
    Pi.single_eq_of_ne (fun h => absurd (congrArg Prod.snd h) one_ne_zero) _
  rw [Pi.single_eq_same, h2, if_neg one_ne_zero] at h1
  have h3 : (waveX (j, (0 : Fin 2)) * waveX (j, (1 : Fin 2)))
      (fun _ => (1 : ℂ)) (Pi.single (j, (0 : Fin 2)) 1) = 1 := rfl
  rw [h3] at h1
  norm_num at h1

end BondOperatorTest

end Honeycomb
