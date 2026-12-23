import Canon.Lemmas.Braid.Homological.Leray.LaurentParity

/-!
# Blocks of a combination of sheets

A finite integral combination `c` of names `(i, j, a, b)` of sheets is the same as the family of
its *blocks*, the elements `∑ c (i, j, a, b) • monomial a b` of the group ring `Λ` of `ℤ × ℤ`, one
for every pair `(i, j)` of indices.  This file translates into blocks the operations on the
sheets of the Lawrence–Krammer cover over the pairs of chambers, and the conditions that define
`Braid.Leray.sheetKernel n`.

## Main definitions

* `Braid.Leray.blocks c i j`, `Braid.Leray.ofBlocks C`: the blocks of a combination of names, and
  the combination with given blocks.
* `Braid.Leray.swapBlocks C`: the blocks of the combination exchanged by `Sheet.swap`.
* `Braid.Leray.halfDefect C`, `Braid.Leray.stripDefect C`: the blocks of the images of a
  combination over `chamber × half plane` and over `chamber × strip`.

## Main results

* `Braid.Leray.mem_sheetKernel_iff`: membership in `sheetKernel n` in terms of blocks.
* `Braid.Leray.mapDomain_shift_mem_sheetKernel`, `Braid.Leray.mapDomain_swap_mem_sheetKernel`:
  `sheetKernel n` is stable under the two covering transformations.
-/

namespace Braid

namespace Leray

section Blocks

variable {I J : Type*}

/-- The name `(i, j, a, b)` of a sheet with given indices `i` and `j`, as a function of the
element `(a, b)` of the group `ℤ × ℤ` written multiplicatively. -/
def sheetName (i : I) (j : J) (g : Multiplicative (ℤ × ℤ)) : I × J × ℤ × ℤ :=
  (i, j, (Multiplicative.toAdd g).1, (Multiplicative.toAdd g).2)

/-- For fixed indices `i` and `j`, the name `(i, j, a, b)` of a sheet is an injective function of
the element `(a, b)` of `ℤ × ℤ`. -/
theorem sheetName_injective (i : I) (j : J) : Function.Injective (sheetName i j) := fun _ _ hgh =>
  Multiplicative.toAdd.injective (congrArg (fun s : I × J × ℤ × ℤ => s.2.2) hgh)

/-- The block of indices `i`, `j` of a combination `c` of names of sheets: the element of `Λ`
whose coefficient at `(a, b)` is the coefficient of `c` at `(i, j, a, b)`. -/
noncomputable def blocks (c : I × J × ℤ × ℤ →₀ ℤ) (i : I) (j : J) :
    MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)) :=
  MonoidAlgebra.ofCoeff (c.comapDomain (sheetName i j) (sheetName_injective i j).injOn)

/-- The coefficient at `(a, b)` of the block of indices `i`, `j` of `c` is the coefficient of `c` at
the name `(i, j, a, b)`. -/
theorem coeff_blocks (c : I × J × ℤ × ℤ →₀ ℤ) (i : I) (j : J) (a b : ℤ) :
    (blocks c i j).coeff (Multiplicative.ofAdd (a, b)) = c (i, j, a, b) :=
  rfl

/-- The blocks of the zero combination are zero. -/
theorem blocks_zero (i : I) (j : J) : blocks (0 : I × J × ℤ × ℤ →₀ ℤ) i j = 0 := by
  apply ext_coeff
  intro a b
  rw [coeff_blocks]
  rfl

/-- A block of the sum of two combinations is the sum of their blocks. -/
theorem blocks_add (c d : I × J × ℤ × ℤ →₀ ℤ) (i : I) (j : J) :
    blocks (c + d) i j = blocks c i j + blocks d i j := by
  apply ext_coeff
  intro a b
  rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_blocks, coeff_blocks, coeff_blocks,
    Finsupp.add_apply]

/-- A block of a finite sum of combinations is the sum of their blocks. -/
theorem blocks_sum {ι : Type*} (s : Finset ι) (f : ι → (I × J × ℤ × ℤ →₀ ℤ)) (i : I) (j : J) :
    blocks (∑ x ∈ s, f x) i j = ∑ x ∈ s, blocks (f x) i j :=
  map_sum (⟨⟨fun c => blocks c i j, blocks_zero i j⟩, fun c d => blocks_add c d i j⟩ :
    (I × J × ℤ × ℤ →₀ ℤ) →+ MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) f s

/-- The block of indices `i`, `j` of the combination `single (i, j, a, b) r` is `single (a, b) r`,
that is `r` times the monomial `q ^ a * t ^ b`. -/
theorem blocks_single_self (i : I) (j : J) (a b r : ℤ) :
    blocks (Finsupp.single (i, j, a, b) r) i j =
      MonoidAlgebra.single (Multiplicative.ofAdd (a, b)) r := by
  classical
  apply ext_coeff
  intro a' b'
  rw [coeff_blocks, MonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
  by_cases h : (a, b) = (a', b')
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [if_pos rfl, if_pos rfl]
  · have h1 : ¬((i, j, a, b) : I × J × ℤ × ℤ) = (i, j, a', b') := fun h' =>
      h (congrArg (fun s : I × J × ℤ × ℤ => s.2.2) h')
    have h2 : ¬(Multiplicative.ofAdd (a, b) : Multiplicative (ℤ × ℤ)) =
        Multiplicative.ofAdd (a', b') := fun h' => h (Multiplicative.ofAdd.injective h')
    rw [if_neg h1, if_neg h2]

/-- The block of indices `i`, `j` of the combination `single (i', j', a, b) r` is zero unless both
`i' = i` and `j' = j` hold. -/
theorem blocks_single_of_ne {i' i : I} {j' j : J} (h : ¬(i' = i ∧ j' = j)) (a b r : ℤ) :
    blocks (Finsupp.single (i', j', a, b) r) i j = 0 := by
  classical
  apply ext_coeff
  intro a' b'
  rw [coeff_blocks, Finsupp.single_apply, if_neg]
  · rfl
  · intro h'
    exact h ⟨congrArg (fun s : I × J × ℤ × ℤ => s.1) h',
      congrArg (fun s : I × J × ℤ × ℤ => s.2.1) h'⟩

/-- A combination of names of sheets is determined by its blocks. -/
theorem blocks_injective :
    Function.Injective
      (blocks : (I × J × ℤ × ℤ →₀ ℤ) → I → J → MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) := by
  intro c d h
  ext ⟨i, j, a, b⟩
  exact congrArg (fun C : I → J → MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)) =>
    (C i j).coeff (Multiplicative.ofAdd (a, b))) h

/-- A combination of names of sheets is zero exactly when all its blocks are zero. -/
theorem eq_zero_iff_blocks (c : I × J × ℤ × ℤ →₀ ℤ) : c = 0 ↔ ∀ i j, blocks c i j = 0 := by
  constructor
  · rintro rfl i j
    exact blocks_zero i j
  · intro h
    apply blocks_injective
    funext i j
    rw [h, blocks_zero]

/-- The combination of names of sheets with given blocks. -/
noncomputable def ofBlocks [Fintype I] [Fintype J]
    (C : I → J → MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) : I × J × ℤ × ℤ →₀ ℤ :=
  ∑ i, ∑ j, (C i j).coeff.mapDomain (sheetName i j)

/-- The combination that carries the coefficients of `x` to the names of indices `i'`, `j'` has the
block `x` at these indices and the block `0` at all other indices. -/
theorem blocks_mapDomain_sheetName [DecidableEq I] [DecidableEq J]
    (x : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) (i' : I) (j' : J) (i : I) (j : J) :
    blocks (x.coeff.mapDomain (sheetName i' j')) i j = if i' = i ∧ j' = j then x else 0 := by
  apply ext_coeff
  intro a b
  rw [coeff_blocks]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    exact Finsupp.mapDomain_apply (sheetName_injective i' j') x.coeff (Multiplicative.ofAdd (a, b))
  · rw [Finsupp.mapDomain_of_notMem_range]
    · rfl
    · rintro ⟨g, hg⟩
      exact h ⟨congrArg (fun s : I × J × ℤ × ℤ => s.1) hg,
        congrArg (fun s : I × J × ℤ × ℤ => s.2.1) hg⟩

/-- The blocks of the combination `ofBlocks C` are the family `C`. -/
theorem blocks_ofBlocks [Fintype I] [Fintype J]
    (C : I → J → MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) : blocks (ofBlocks C) = C := by
  classical
  funext i j
  unfold ofBlocks
  rw [blocks_sum]
  simp_rw [blocks_sum, blocks_mapDomain_sheetName]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · rw [if_pos ⟨rfl, rfl⟩]
    · intro j' _ hj'
      rw [if_neg fun h => hj' h.2]
    · intro h
      exact absurd (Finset.mem_univ j) h
  · intro i' _ hi'
    apply Finset.sum_eq_zero
    intro j' _
    rw [if_neg fun h => hi' h.1]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- A combination of names of sheets is the combination `ofBlocks` of its blocks. -/
theorem ofBlocks_blocks [Fintype I] [Fintype J] (c : I × J × ℤ × ℤ →₀ ℤ) :
    ofBlocks (blocks c) = c :=
  blocks_injective (blocks_ofBlocks (blocks c))

end Blocks

variable {n : ℕ}

/-- The names in the support of a combination of sheets are valid if and only if the diagonal
blocks of the combination only involve the monomials `monomial a 0`. -/
theorem forall_isValid_iff (c : Sheet n →₀ ℤ) :
    (∀ j ∈ c.support, j.IsValid) ↔ ∀ α, evalT (blocks c α α) = blocks c α α := by
  constructor
  · intro h α
    apply MonoidAlgebra.ext
    rw [evalT, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.coeff_mapDomain]
    refine (Finsupp.mapDomain_congr fun g hg => ?_).trans Finsupp.mapDomain_id
    have hne : (blocks c α α).coeff g ≠ 0 := Finsupp.mem_support_iff.1 hg
    have hj : ((α, α, (Multiplicative.toAdd g).1, (Multiplicative.toAdd g).2) : Sheet n) ∈
        c.support := Finsupp.mem_support_iff.2 hne
    have h0 : (Multiplicative.toAdd g).2 = 0 := h _ hj rfl
    apply Multiplicative.toAdd.injective
    show ((Multiplicative.toAdd g).1, (0 : ℤ)) = Multiplicative.toAdd g
    exact Prod.ext rfl h0.symm
  · rintro h ⟨α, β, a, b⟩ hj hαβ
    have hαβ' : α = β := hαβ
    subst hαβ'
    by_contra hb
    have h1 : (evalT (blocks c α α)).coeff (Multiplicative.ofAdd (a, b)) = 0 := by
      rw [evalT, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.coeff_mapDomain]
      apply Finsupp.mapDomain_of_notMem_range
      rintro ⟨g, hg⟩
      exact hb (congrArg (fun p : ℤ × ℤ => p.2) (congrArg Multiplicative.toAdd hg)).symm
    rw [h α, coeff_blocks] at h1
    exact Finsupp.mem_support_iff.1 hj h1

/-- The blocks of the combination exchanged by `Sheet.swap`: the block of indices `(β, α)` is
the block of indices `(α, β)` of the given family, multiplied by `monomial 0 1` if `α` comes
before `β`. -/
noncomputable def swapBlocks (C : Chamber n → Chamber n → MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))
    (β α : Chamber n) : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)) :=
  monomial 0 (if α.2 < β.2 ∨ (α.2 = β.2 ∧ α.1 = false ∧ β.1 = true) then 1 else 0) * C α β

/-- The block of indices `β`, `α` of the image of a combination of sheets under `Sheet.swap` is
`swapBlocks (blocks c) β α`. -/
theorem blocks_mapDomain_swap (c : Sheet n →₀ ℤ) (β α : Chamber n) :
    blocks (c.mapDomain Sheet.swap) β α = swapBlocks (blocks c) β α := by
  induction c using Finsupp.induction_linear with
  | zero => rw [Finsupp.mapDomain_zero, swapBlocks, blocks_zero, blocks_zero, mul_zero]
  | add c d hc hd =>
    rw [Finsupp.mapDomain_add, blocks_add, hc, hd, swapBlocks, swapBlocks, swapBlocks, blocks_add,
      mul_add]
  | single s r =>
    obtain ⟨α', β', a, b⟩ := s
    rw [Finsupp.mapDomain_single, swapBlocks]
    show blocks (Finsupp.single (β', α', a,
      if α'.2 < β'.2 ∨ (α'.2 = β'.2 ∧ α'.1 = false ∧ β'.1 = true) then b + 1 else b) r) β α = _
    by_cases h : α' = α ∧ β' = β
    · obtain ⟨rfl, rfl⟩ := h
      have e : (if α'.2 < β'.2 ∨ (α'.2 = β'.2 ∧ α'.1 = false ∧ β'.1 = true) then b + 1 else b) =
          (if α'.2 < β'.2 ∨ (α'.2 = β'.2 ∧ α'.1 = false ∧ β'.1 = true) then (1 : ℤ) else 0) +
            b := by
        split_ifs <;> ring
      rw [blocks_single_self, blocks_single_self, monomial_mul_single, e, zero_add]
    · rw [blocks_single_of_ne h, mul_zero, blocks_single_of_ne fun h' => h ⟨h'.2, h'.1⟩]

/-- The blocks of the image of a combination of sheets under `Sheet.swap` are `swapBlocks` of its
blocks. -/
theorem blocks_mapDomain_swap_eq (c : Sheet n →₀ ℤ) :
    blocks (c.mapDomain Sheet.swap) = swapBlocks (blocks c) :=
  funext fun β => funext fun α => blocks_mapDomain_swap c β α

/-- The blocks of the image of a combination of sheets under `Sheet.shift` are its blocks multiplied
by `q`. -/
theorem blocks_mapDomain_shift (c : Sheet n →₀ ℤ) (α β : Chamber n) :
    blocks (c.mapDomain Sheet.shift) α β = monomial 1 0 * blocks c α β := by
  induction c using Finsupp.induction_linear with
  | zero => rw [Finsupp.mapDomain_zero, blocks_zero, mul_zero]
  | add c d hc hd => rw [Finsupp.mapDomain_add, blocks_add, hc, hd, blocks_add, mul_add]
  | single s r =>
    obtain ⟨α', β', a, b⟩ := s
    rw [Finsupp.mapDomain_single]
    show blocks (Finsupp.single (α', β', a + 1, b) r) α β = _
    by_cases h : α' = α ∧ β' = β
    · obtain ⟨rfl, rfl⟩ := h
      rw [blocks_single_self, blocks_single_self, monomial_mul_single, zero_add, add_comm 1 a]
    · rw [blocks_single_of_ne h, blocks_single_of_ne h, mul_zero]

/-- The block, of indices a chamber `α` and a half plane `h`, of the image over
`chamber × half plane` of the combination of sheets with blocks `C`. -/
noncomputable def halfDefect (C : Chamber n → Chamber n → MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))
    (α : Chamber n) (h : Bool) : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)) :=
  if α.1 = h then evalT (∑ l, C α (h, l))
  else ∑ l, monomial 0 (if l < α.2 ∧ α.1 = false then -1 else 0) * C α (h, l)

/-- The blocks of the image of a combination of sheets under `Sheet.toHalf` are `halfDefect` of its
blocks. -/
theorem blocks_mapDomain_toHalf (c : Sheet n →₀ ℤ) (α : Chamber n) (h : Bool) :
    blocks (c.mapDomain Sheet.toHalf) α h = halfDefect (blocks c) α h := by
  induction c using Finsupp.induction_linear with
  | zero =>
    rw [Finsupp.mapDomain_zero, blocks_zero, halfDefect]
    simp only [blocks_zero, mul_zero, Finset.sum_const_zero, map_zero, ite_self]
  | add c d hc hd =>
    rw [Finsupp.mapDomain_add, blocks_add, hc, hd, halfDefect, halfDefect, halfDefect]
    simp only [blocks_add, mul_add, Finset.sum_add_distrib, map_add]
    split_ifs <;> rfl
  | single s r =>
    obtain ⟨α', ⟨h', l'⟩, a, b⟩ := s
    rw [Finsupp.mapDomain_single, halfDefect]
    show blocks (Finsupp.single (α', h', a,
      if α'.1 = h' then 0 else if l' < α'.2 ∧ α'.1 = false then b - 1 else b) r) α h = _
    by_cases hα : α' = α
    · subst hα
      by_cases hh : h' = h
      · subst hh
        have key : ∀ l : Fin (n + 1),
            blocks (Finsupp.single (α', ((h', l') : Chamber n), a, b) r) α' (h', l) =
              if l' = l then MonoidAlgebra.single (Multiplicative.ofAdd (a, b)) r else 0 := by
          intro l
          by_cases hl : l' = l
          · subst hl
            rw [if_pos rfl, blocks_single_self]
          · rw [if_neg hl, blocks_single_of_ne fun h => hl (congrArg Prod.snd h.2)]
        simp only [key, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        rw [blocks_single_self]
        by_cases h1 : α'.1 = h'
        · rw [if_pos h1, if_pos h1, evalT_single]
        · rw [if_neg h1, if_neg h1, monomial_mul_single, zero_add]
          by_cases h2 : l' < α'.2 ∧ α'.1 = false
          · rw [if_pos h2, if_pos h2, neg_add_eq_sub]
          · rw [if_neg h2, if_neg h2, zero_add]
      · have key : ∀ l : Fin (n + 1),
            blocks (Finsupp.single (α', ((h', l') : Chamber n), a, b) r) α' (h, l) = 0 := fun l =>
          blocks_single_of_ne (fun h => hh (congrArg Prod.fst h.2)) _ _ _
        rw [blocks_single_of_ne fun h => hh h.2]
        simp only [key, mul_zero, Finset.sum_const_zero, map_zero, ite_self]
    · have key : ∀ β : Chamber n,
          blocks (Finsupp.single (α', ((h', l') : Chamber n), a, b) r) α β = 0 := fun β =>
        blocks_single_of_ne (fun h => hα h.1) _ _ _
      rw [blocks_single_of_ne fun h => hα h.1]
      simp only [key, mul_zero, Finset.sum_const_zero, map_zero, ite_self]

/-- The block, of indices a chamber `α` and a strip `l`, of the image over `chamber × strip` of
the combination of sheets with blocks `C`. -/
noncomputable def stripDefect (C : Chamber n → Chamber n → MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))
    (α : Chamber n) (l : Fin (n + 1)) : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)) :=
  if α.2 = l then evalT (C α (true, l) + monomial (-((n : ℤ) - (l : ℕ))) 0 * C α (false, l))
  else C α (true, l) + monomial (-((n : ℤ) - (l : ℕ))) 0 * C α (false, l)

/-- The blocks of the image of a combination of sheets under `Sheet.toStrip` are `stripDefect` of
its blocks. -/
theorem blocks_mapDomain_toStrip (c : Sheet n →₀ ℤ) (α : Chamber n) (l : Fin (n + 1)) :
    blocks (c.mapDomain Sheet.toStrip) α l = stripDefect (blocks c) α l := by
  induction c using Finsupp.induction_linear with
  | zero =>
    rw [Finsupp.mapDomain_zero, blocks_zero, stripDefect]
    simp only [blocks_zero, mul_zero, add_zero, map_zero, ite_self]
  | add c d hc hd =>
    rw [Finsupp.mapDomain_add, blocks_add, hc, hd, stripDefect, stripDefect, stripDefect]
    simp only [blocks_add, mul_add, map_add]
    split_ifs <;> ring
  | single s r =>
    obtain ⟨α', ⟨h', l'⟩, a, b⟩ := s
    rw [Finsupp.mapDomain_single, stripDefect]
    show blocks (Finsupp.single (α', l', (if h' = false then a - ((n : ℤ) - (l' : ℕ)) else a),
      if α'.2 = l' then 0 else b) r) α l = _
    by_cases hα : α' = α
    · subst hα
      by_cases hl : l' = l
      · subst hl
        rw [blocks_single_self]
        cases h' with
        | true =>
          rw [blocks_single_self, blocks_single_of_ne (j' := ((true, l') : Chamber n))
            (j := ((false, l') : Chamber n)) (fun h => Bool.noConfusion (congrArg Prod.fst h.2)),
            mul_zero, add_zero, if_neg (by decide : ¬(true = false))]
          by_cases h1 : α'.2 = l'
          · rw [if_pos h1, if_pos h1, evalT_single]
          · rw [if_neg h1, if_neg h1]
        | false =>
          rw [blocks_single_self, blocks_single_of_ne (j' := ((false, l') : Chamber n))
            (j := ((true, l') : Chamber n)) (fun h => Bool.noConfusion (congrArg Prod.fst h.2)),
            zero_add, if_pos rfl, monomial_mul_single, zero_add, neg_add_eq_sub]
          by_cases h1 : α'.2 = l'
          · rw [if_pos h1, if_pos h1, evalT_single]
          · rw [if_neg h1, if_neg h1]
      · rw [blocks_single_of_ne fun h => hl h.2,
          blocks_single_of_ne fun h => hl (congrArg Prod.snd h.2),
          blocks_single_of_ne fun h => hl (congrArg Prod.snd h.2)]
        simp only [mul_zero, add_zero, map_zero, ite_self]
    · rw [blocks_single_of_ne fun h => hα h.1, blocks_single_of_ne fun h => hα h.1,
        blocks_single_of_ne fun h => hα h.1]
      simp only [mul_zero, add_zero, map_zero, ite_self]

section Special

variable (C : Chamber n → Chamber n → MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))

/-- The block `swapBlocks C (true, k) (true, l)` is `C (true, l) (true, k)`, multiplied by `t` when
`l < k`. -/
theorem swapBlocks_true_true (k l : Fin (n + 1)) :
    swapBlocks C (true, k) (true, l) =
      monomial 0 (if l < k then 1 else 0) * C (true, l) (true, k) := by
  simp [swapBlocks]

/-- The block `swapBlocks C (true, k) (false, l)` is `C (false, l) (true, k)`, multiplied by `t`
when `l ≤ k`. -/
theorem swapBlocks_true_false (k l : Fin (n + 1)) :
    swapBlocks C (true, k) (false, l) =
      monomial 0 (if l ≤ k then 1 else 0) * C (false, l) (true, k) := by
  simp [swapBlocks, le_iff_lt_or_eq]

/-- The block `swapBlocks C (false, k) (true, l)` is `C (true, l) (false, k)`, multiplied by `t`
when `l < k`. -/
theorem swapBlocks_false_true (k l : Fin (n + 1)) :
    swapBlocks C (false, k) (true, l) =
      monomial 0 (if l < k then 1 else 0) * C (true, l) (false, k) := by
  simp [swapBlocks]

/-- The block `swapBlocks C (false, k) (false, l)` is `C (false, l) (false, k)`, multiplied by `t`
when `l < k`. -/
theorem swapBlocks_false_false (k l : Fin (n + 1)) :
    swapBlocks C (false, k) (false, l) =
      monomial 0 (if l < k then 1 else 0) * C (false, l) (false, k) := by
  simp [swapBlocks]

/-- The block `halfDefect C (true, k) true` is the image under `t ↦ 1` of the sum over `l` of the
blocks `C (true, k) (true, l)`. -/
theorem halfDefect_true_true (k : Fin (n + 1)) :
    halfDefect C (true, k) true = evalT (∑ l, C (true, k) (true, l)) :=
  rfl

/-- The block `halfDefect C (true, k) false` is the sum of the blocks `C (true, k) (false, l)` over
`l`. -/
theorem halfDefect_true_false (k : Fin (n + 1)) :
    halfDefect C (true, k) false = ∑ l, C (true, k) (false, l) := by
  simp [halfDefect, monomial_zero_zero]

/-- The block `halfDefect C (false, k) true` is the sum of the blocks `C (false, k) (true, l)` over
`l`, where those with `l < k` are divided by `t`. -/
theorem halfDefect_false_true (k : Fin (n + 1)) :
    halfDefect C (false, k) true =
      ∑ l, monomial 0 (if l < k then -1 else 0) * C (false, k) (true, l) := by
  simp [halfDefect]

/-- The block `halfDefect C (false, k) false` is the image under `t ↦ 1` of the sum over `l` of the
blocks `C (false, k) (false, l)`. -/
theorem halfDefect_false_false (k : Fin (n + 1)) :
    halfDefect C (false, k) false = evalT (∑ l, C (false, k) (false, l)) :=
  rfl

/-- The block `stripDefect C (ε, k) k` is the image under `t ↦ 1` of the sum of `C (ε, k) (true, k)`
and of `q ^ (k - n) * C (ε, k) (false, k)`. -/
theorem stripDefect_self (ε : Bool) (k : Fin (n + 1)) :
    stripDefect C (ε, k) k =
      evalT (C (ε, k) (true, k) + monomial (-((n : ℤ) - k)) 0 * C (ε, k) (false, k)) :=
  if_pos rfl

/-- For `k ≠ l`, the block `stripDefect C (ε, k) l` is `C (ε, k) (true, l)` plus `q ^ (l - n)` times
`C (ε, k) (false, l)`. -/
theorem stripDefect_of_ne (ε : Bool) {k l : Fin (n + 1)} (h : k ≠ l) :
    stripDefect C (ε, k) l =
      C (ε, k) (true, l) + monomial (-((n : ℤ) - l)) 0 * C (ε, k) (false, l) :=
  if_neg h

end Special

/-- Membership in `sheetKernel n` in terms of blocks. -/
theorem mem_sheetKernel_iff (c : Sheet n →₀ ℤ) :
    c ∈ sheetKernel n ↔ (∀ α, evalT (blocks c α α) = blocks c α α) ∧
      (∀ α h, halfDefect (blocks c) α h = 0) ∧ (∀ α l, stripDefect (blocks c) α l = 0) ∧
      (∀ α h, halfDefect (swapBlocks (blocks c)) α h = 0) ∧
      ∀ α l, stripDefect (swapBlocks (blocks c)) α l = 0 := by
  have h1 : c.mapDomain Sheet.toHalf = 0 ↔ ∀ α h, halfDefect (blocks c) α h = 0 := by
    rw [eq_zero_iff_blocks]
    simp only [blocks_mapDomain_toHalf]
  have h2 : c.mapDomain Sheet.toStrip = 0 ↔ ∀ α l, stripDefect (blocks c) α l = 0 := by
    rw [eq_zero_iff_blocks]
    simp only [blocks_mapDomain_toStrip]
  have h3 : (c.mapDomain Sheet.swap).mapDomain Sheet.toHalf = 0 ↔
      ∀ α h, halfDefect (swapBlocks (blocks c)) α h = 0 := by
    rw [eq_zero_iff_blocks]
    simp only [blocks_mapDomain_toHalf, blocks_mapDomain_swap_eq]
  have h4 : (c.mapDomain Sheet.swap).mapDomain Sheet.toStrip = 0 ↔
      ∀ α l, stripDefect (swapBlocks (blocks c)) α l = 0 := by
    rw [eq_zero_iff_blocks]
    simp only [blocks_mapDomain_toStrip, blocks_mapDomain_swap_eq]
  rw [← forall_isValid_iff, ← h1, ← h2, ← h3, ← h4]
  rfl

/-- The group `sheetKernel n` is stable under the covering transformation `q`. -/
theorem mapDomain_shift_mem_sheetKernel {c : Sheet n →₀ ℤ} (hc : c ∈ sheetKernel n) :
    c.mapDomain Sheet.shift ∈ sheetKernel n := by
  classical
  obtain ⟨hv, h1, h2, h3, h4⟩ := hc
  have e1 : Sheet.toHalf ∘ (Sheet.shift : Sheet n → Sheet n) =
      (fun j : HalfSheet n => (j.1, j.2.1, j.2.2.1 + 1, j.2.2.2)) ∘ Sheet.toHalf := rfl
  have e2 : Sheet.toStrip ∘ (Sheet.shift : Sheet n → Sheet n) =
      (fun j : StripSheet n => (j.1, j.2.1, j.2.2.1 + 1, j.2.2.2)) ∘ Sheet.toStrip := by
    funext ⟨α, ⟨h, l⟩, a, b⟩
    cases h
    · show ((α, l, a + 1 - ((n : ℤ) - (l : ℕ)), if α.2 = l then 0 else b) : StripSheet n) =
        (α, l, a - ((n : ℤ) - (l : ℕ)) + 1, if α.2 = l then 0 else b)
      rw [sub_add_eq_add_sub]
    · rfl
  have e3 : Sheet.swap ∘ (Sheet.shift : Sheet n → Sheet n) = Sheet.shift ∘ Sheet.swap := rfl
  refine ⟨fun j hj => ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨j', hj', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hj)
    exact hv j' hj'
  · rw [← Finsupp.mapDomain_comp, e1, Finsupp.mapDomain_comp, h1, Finsupp.mapDomain_zero]
  · rw [← Finsupp.mapDomain_comp, e2, Finsupp.mapDomain_comp, h2, Finsupp.mapDomain_zero]
  · rw [← Finsupp.mapDomain_comp (f := Sheet.shift) (g := Sheet.swap), e3, Finsupp.mapDomain_comp,
      ← Finsupp.mapDomain_comp (f := Sheet.shift) (g := Sheet.toHalf), e1, Finsupp.mapDomain_comp,
      h3, Finsupp.mapDomain_zero]
  · rw [← Finsupp.mapDomain_comp (f := Sheet.shift) (g := Sheet.swap), e3, Finsupp.mapDomain_comp,
      ← Finsupp.mapDomain_comp (f := Sheet.shift) (g := Sheet.toStrip), e2, Finsupp.mapDomain_comp,
      h4, Finsupp.mapDomain_zero]

/-- The group `sheetKernel n` is stable under the covering transformation `t`. -/
theorem mapDomain_swap_mem_sheetKernel {c : Sheet n →₀ ℤ} (hc : c ∈ sheetKernel n) :
    c.mapDomain Sheet.swap ∈ sheetKernel n := by
  classical
  obtain ⟨hv, h1, h2, h3, h4⟩ := hc
  have e1 : Sheet.toHalf ∘ Sheet.swap ∘ (Sheet.swap : Sheet n → Sheet n) =
      (fun j : HalfSheet n => (j.1, j.2.1, j.2.2.1,
        if j.1.1 = j.2.1 then j.2.2.2 else j.2.2.2 + 1)) ∘ Sheet.toHalf := by
    funext ⟨⟨ε, k⟩, ⟨δ, l⟩, a, b⟩
    simp only [Function.comp, Sheet.swap, Sheet.toHalf]
    rcases lt_trichotomy k l with h | h | h
    · have h' : ¬ l < k := not_lt.2 h.le
      have h'' : ¬ k = l := h.ne
      have h''' : ¬ l = k := h.ne'
      cases ε <;> cases δ <;> simp [h, h', h'', h''']
    · subst h
      cases ε <;> cases δ <;> simp
    · have h' : ¬ k < l := not_lt.2 h.le
      have h'' : ¬ k = l := h.ne'
      have h''' : ¬ l = k := h.ne
      cases ε <;> cases δ <;> simp [h, h', h'', h''']
  have e2 : Sheet.toStrip ∘ Sheet.swap ∘ (Sheet.swap : Sheet n → Sheet n) =
      (fun j : StripSheet n => (j.1, j.2.1, j.2.2.1,
        if j.1.2 = j.2.1 then j.2.2.2 else j.2.2.2 + 1)) ∘ Sheet.toStrip := by
    funext ⟨⟨ε, k⟩, ⟨δ, l⟩, a, b⟩
    simp only [Function.comp, Sheet.swap, Sheet.toStrip]
    rcases lt_trichotomy k l with h | h | h
    · have h' : ¬ l < k := not_lt.2 h.le
      have h'' : ¬ k = l := h.ne
      have h''' : ¬ l = k := h.ne'
      cases ε <;> cases δ <;> simp [h, h', h'', h''']
    · subst h
      cases ε <;> cases δ <;> simp
    · have h' : ¬ k < l := not_lt.2 h.le
      have h'' : ¬ k = l := h.ne'
      have h''' : ¬ l = k := h.ne
      cases ε <;> cases δ <;> simp [h, h', h'', h''']
  refine ⟨fun j hj => ?_, h3, h4, ?_, ?_⟩
  · obtain ⟨j', hj', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hj)
    intro heq
    have heq' : j'.2.1 = j'.1 := heq
    have hif : ¬(j'.1.2 < j'.2.1.2 ∨ (j'.1.2 = j'.2.1.2 ∧ j'.1.1 = false ∧ j'.2.1.1 = true)) := by
      rw [heq']
      rintro (h | ⟨-, h5, h6⟩)
      · exact lt_irrefl _ h
      · rw [h5] at h6
        exact Bool.noConfusion h6
    show (if j'.1.2 < j'.2.1.2 ∨ (j'.1.2 = j'.2.1.2 ∧ j'.1.1 = false ∧ j'.2.1.1 = true) then
      j'.2.2.2 + 1 else j'.2.2.2) = 0
    rw [if_neg hif]
    exact hv j' hj' heq'.symm
  · rw [← Finsupp.mapDomain_comp (f := Sheet.swap) (g := Sheet.swap),
      ← Finsupp.mapDomain_comp (f := Sheet.swap ∘ Sheet.swap) (g := Sheet.toHalf), e1,
      Finsupp.mapDomain_comp, h1, Finsupp.mapDomain_zero]
  · rw [← Finsupp.mapDomain_comp (f := Sheet.swap) (g := Sheet.swap),
      ← Finsupp.mapDomain_comp (f := Sheet.swap ∘ Sheet.swap) (g := Sheet.toStrip), e2,
      Finsupp.mapDomain_comp, h2, Finsupp.mapDomain_zero]

end Leray

end Braid
