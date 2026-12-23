import Canon.GroupTheory.Coxeter.AffineTypes

namespace Equiv.Perm.AffineTypesSanity

open Equiv Equiv.Perm

/-- Membership in `W̃'` unfolds to periodicity and `χ = 0`. -/
theorem mem_affineSymmetricGroup {n : ℕ} {σ : Perm ℤ} : σ ∈ affineSymmetricGroup n ↔
    (∀ z, σ (z + n) = σ z + n) ∧ ∑ k ∈ Finset.Ico (0 : ℤ) n, (σ k - k) = 0 := Iff.rfl

/-- `s_m² = 1` for every `m ∈ ℤ/n`, `n ≠ 1`.
Catalogue: rt-def-affine-weyl-group-type-n-1. -/
theorem affineSimpleRefl_mul_self {n : ℕ} (hn : n ≠ 1) (m : ZMod n) :
    affineSimpleRefl n m * affineSimpleRefl n m = 1 := by
  have := ZMod.nontrivial_iff.2 hn
  ext z
  simp only [Perm.mul_apply, Perm.one_apply, affineSimpleRefl, Equiv.coe_fn_mk]
  by_cases h₁ : (z : ZMod n) = m
  · have h₃ : (z : ZMod n) + 1 ≠ m := fun h ↦ one_ne_zero (by linear_combination h - h₁)
    rw [if_pos h₁, Int.cast_add, Int.cast_one, if_neg h₃, h₁, if_pos rfl, add_sub_cancel_right]
  by_cases h₂ : (z : ZMod n) = m + 1
  · have h₄ : (z : ZMod n) - 1 = m := by rw [h₂]; ring
    rw [if_neg h₁, if_pos h₂, Int.cast_sub, Int.cast_one, if_pos h₄, sub_add_cancel]
  · rw [if_neg h₁, if_neg h₂, if_neg h₁, if_neg h₂]

/-- `s_0` for `n = 3` moves `3 ↦ 4` (periodicity), `1 ↦ 0`, and fixes `2`.
Catalogue: rt-def-affine-weyl-group-type-n-1. -/
theorem affineSimpleRefl_three_zero :
    affineSimpleRefl 3 0 3 = 4 ∧ affineSimpleRefl 3 0 1 = 0 ∧ affineSimpleRefl 3 0 2 = 2 := by
  decide

/-- `s_m(z + n) = s_m(z) + n`. -/
theorem affineSimpleRefl_add (n : ℕ) (m : ZMod n) (z : ℤ) :
    affineSimpleRefl n m (z + n) = affineSimpleRefl n m z + n := by
  simp only [affineSimpleRefl, Equiv.coe_fn_mk, Int.cast_add, Int.cast_natCast, ZMod.natCast_self,
    add_zero]
  split_ifs <;> ring

/-- Each `s_m` (`n = 3`) lies in `W̃' = ker χ`.
Catalogue: rt-def-affine-weyl-group-type-n-1. -/
theorem affineSimpleRefl_mem (m : ZMod 3) : affineSimpleRefl 3 m ∈ affineSymmetricGroup 3 :=
  mem_affineSymmetricGroup.2 ⟨affineSimpleRefl_add 3 m, by revert m; decide⟩

/-- `χ(ρ₁) = n ≠ 0`: the shift `z ↦ z + 1` is not in `W̃'` (`n = 3`).
Catalogue: rt-def-affine-weyl-group-type-n-1. -/
theorem addRight_one_notMem : Equiv.addRight (1 : ℤ) ∉ affineSymmetricGroup 3 :=
  fun h ↦ absurd (mem_affineSymmetricGroup.1 h).2 (by decide)

/-- The transposition `(0 1)` of `ℤ` (not periodic) is not in `W̃'` (`n = 3`).
Catalogue: rt-def-affine-weyl-group-type-n-1. -/
theorem swap_notMem : Equiv.swap (0 : ℤ) 1 ∉ affineSymmetricGroup 3 :=
  fun h ↦ absurd ((mem_affineSymmetricGroup.1 h).1 0) (by decide)

/-- Degenerate case `n = 1`: every `z` is `≡ m`, the first clause wins, and `s_m = ρ₁`.
Catalogue: rt-def-affine-weyl-group-type-n-1. -/
theorem affineSimpleRefl_one (m : ZMod 1) : affineSimpleRefl 1 m = Equiv.addRight 1 := by
  ext z
  simp only [affineSimpleRefl, Equiv.coe_fn_mk, Equiv.coe_addRight]
  rw [if_pos (Subsingleton.elim _ _)]

/-- The displacement of `s_m` at a residue. -/
def dispS {n : ℕ} (m r : ZMod n) : ℤ := if r = m then 1 else if r = m + 1 then -1 else 0

/-- The displacement of `s'_i` at a residue mod `2p`. -/
def dispC (p : ℕ) (i : Fin (p + 1)) (r : ZMod (2 * p)) : ℤ :=
  if (i : ℕ) = 0 ∨ (i : ℕ) = p then dispS ((i : ℕ) : ZMod (2 * p)) r
  else dispS (-((i : ℕ) : ZMod (2 * p))) r + dispS ((i : ℕ) : ZMod (2 * p))
    (r + (dispS (-((i : ℕ) : ZMod (2 * p))) r : ZMod (2 * p)))

theorem affineSimpleRefl_eq (n : ℕ) (m : ZMod n) (z : ℤ) :
    affineSimpleRefl n m z = z + dispS m (z : ZMod n) := by
  simp only [affineSimpleRefl, Equiv.coe_fn_mk, dispS]
  split_ifs <;> ring

theorem affineWeylCGen_eq (p : ℕ) (i : Fin (p + 1)) (z : ℤ) :
    affineWeylCGen p i z = z + dispC p i (z : ZMod (2 * p)) := by
  unfold affineWeylCGen dispC
  split_ifs
  · exact affineSimpleRefl_eq _ _ z
  · rw [Perm.mul_apply, affineSimpleRefl_eq, affineSimpleRefl_eq]
    push_cast
    ring

theorem mem_affineWeylC_of_disp {p : ℕ} {σ : Perm ℤ} (D : ZMod (2 * p) → ℤ)
    (hσ : ∀ z, σ z = z + D z) (hD : ∀ r, D (1 - r) = -D r) : σ ∈ affineWeylC p := by
  rw [affineWeylC, Subgroup.mem_centralizer_iff]
  rintro g (rfl | rfl) <;> ext z <;> simp only [Perm.mul_apply]
  · show σ z + ((2 * p : ℕ) : ℤ) = σ (z + ((2 * p : ℕ) : ℤ))
    rw [hσ, hσ]
    simp only [Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero]
    ring
  · show 1 - σ z = σ (1 - z)
    rw [hσ, hσ]
    simp only [Int.cast_sub, Int.cast_one, hD]
    ring

theorem affineWeylCGen_mem_of {p : ℕ} (h : ∀ i (r : ZMod (2 * p)), dispC p i (1 - r) = -dispC p i r)
    (i : Fin (p + 1)) : affineWeylCGen p i ∈ affineWeylC p :=
  mem_affineWeylC_of_disp _ (affineWeylCGen_eq p i) (h i)

/-- The generators `s'_0, …, s'_3` lie in the group `W` of type `C̃_3` (they commute with
`z ↦ z + 6` and `z ↦ 1 - z`).
Catalogue: rt-def-affine-weyl-group-type-c-p. -/
theorem affineWeylCGen_mem (i : Fin 4) : affineWeylCGen 3 i ∈ affineWeylC 3 :=
  affineWeylCGen_mem_of (by decide : ∀ (i : Fin 4) (r : ZMod 6), dispC 3 i (1 - r) = -dispC 3 i r) i

theorem affineWeylCGen_mem_four (i : Fin 5) : affineWeylCGen 4 i ∈ affineWeylC 4 :=
  affineWeylCGen_mem_of (by decide : ∀ (i : Fin 5) (r : ZMod 8), dispC 4 i (1 - r) = -dispC 4 i r) i

/-- Each generator `s'_i` of `C̃_3` is an involution.
Catalogue: rt-def-affine-weyl-group-type-c-p. -/
theorem affineWeylCGen_mul_self (i : Fin 4) : affineWeylCGen 3 i * affineWeylCGen 3 i = 1 := by
  have h : ∀ (i : Fin 4) (r : ZMod 6),
      dispC 3 i r + dispC 3 i (r + (dispC 3 i r : ZMod 6)) = 0 := by decide
  ext z
  rw [Perm.mul_apply, affineWeylCGen_eq, affineWeylCGen_eq, Perm.one_apply]
  push_cast
  linarith [h i z]

/-- `s_1` alone (`n = 6`) is not in the group of type `C̃_3`: it does not commute with `z ↦ 1 - z`.
Catalogue: rt-def-affine-weyl-group-type-c-p. -/
theorem affineSimpleRefl_one_notMem : affineSimpleRefl 6 1 ∉ affineWeylC 3 := by
  intro h
  have := congrArg (fun f : Perm ℤ ↦ f 0) (Subgroup.mem_centralizer_iff.1 h (Equiv.subLeft 1)
    (Set.mem_insert_of_mem _ rfl))
  revert this
  decide

/-- The involution `z ↦ 1 - z` is not in the group of type `C̃_3`: it does not commute with
`z ↦ z + 6`.
Catalogue: rt-def-affine-weyl-group-type-c-p. -/
theorem subLeft_one_notMem : Equiv.subLeft (1 : ℤ) ∉ affineWeylC 3 := by
  intro h
  have := congrArg (fun f : Perm ℤ ↦ f 0) (Subgroup.mem_centralizer_iff.1 h
    (Equiv.addRight ((2 * 3 : ℕ) : ℤ)) (Set.mem_insert _ _))
  revert this
  decide

/-- Degenerate case `p = 0` (the centraliser of `z ↦ 1 - z` alone): the non-periodic
transposition `(0 1)` of `ℤ` lies in it, since `z ↦ 1 - z` conjugates `(0 1)` to `(1 0)`.
Catalogue: rt-def-affine-weyl-group-type-c-p. -/
theorem swap_mem_affineWeylC_zero : Equiv.swap (0 : ℤ) 1 ∈ affineWeylC 0 := by
  rw [affineWeylC, Subgroup.mem_centralizer_iff]
  rintro g (rfl | rfl) <;> ext z <;> simp only [Perm.mul_apply]
  · show Equiv.swap (0 : ℤ) 1 z + ((2 * 0 : ℕ) : ℤ) = Equiv.swap (0 : ℤ) 1 (z + ((2 * 0 : ℕ) : ℤ))
    simp only [mul_zero, Nat.cast_zero, add_zero]
  · show 1 - Equiv.swap (0 : ℤ) 1 z = Equiv.swap (0 : ℤ) 1 (1 - z)
    rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
    split_ifs <;> omega

/-- `χ'(s'_0) = -1` and `χ'(s'_i) = 1` for `i = 1, 2, 3` (`p = 3`).
Catalogue: rt-def-affine-weyl-group-type-b-p. -/
theorem affineWeylBChar_gen :
    ∀ i : Fin 4, affineWeylBChar 3 (affineWeylCGen 3 i) = if i = 0 then -1 else 1 := by
  decide

/-- Every listed generator of the group of type `B̃_3` has `χ' = 1`.
Catalogue: rt-def-affine-weyl-group-type-b-p. -/
theorem affineWeylBChar_bGen : ∀ i : Fin 4, affineWeylBChar 3 (affineWeylBGen 3 i) = 1 := by
  decide

/-- The group of type `B̃_3` lies in the group of type `C̃_3`.
Catalogue: rt-def-affine-weyl-group-type-b-p. -/
theorem affineWeylB_le : affineWeylB 3 ≤ affineWeylC 3 := by
  rw [affineWeylB, Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  unfold affineWeylBGen
  split_ifs
  · exact mul_mem (mul_mem (affineWeylCGen_mem 0) (affineWeylCGen_mem 1)) (affineWeylCGen_mem 0)
  · exact affineWeylCGen_mem i

/-- Degenerate case `p = 0`: the window `[1, p]` is empty, so `χ' = 1` identically.
Catalogue: rt-def-affine-weyl-group-type-b-p. -/
theorem affineWeylBChar_zero (σ : Perm ℤ) : affineWeylBChar 0 σ = 1 := by
  simp only [affineWeylBChar, Finset.range_zero, Finset.sum_empty, zpow_zero]

/-- `χ''(s'_4) = -1` and `χ''(s'_i) = 1` for `i = 0, …, 3` (`p = 4`).
Catalogue: rt-def-affine-weyl-group-type-d-p. -/
theorem affineWeylDChar_gen :
    ∀ i : Fin 5, affineWeylDChar 4 (affineWeylCGen 4 i) = if i = 4 then -1 else 1 := by
  decide

/-- Every listed generator of the group of type `D̃_4` has `χ' = χ'' = 1`.
Catalogue: rt-def-affine-weyl-group-type-d-p. -/
theorem affineWeylDChar_dGen : ∀ i : Fin 5,
    affineWeylBChar 4 (affineWeylDGen 4 i) = 1 ∧ affineWeylDChar 4 (affineWeylDGen 4 i) = 1 := by
  decide

/-- The group of type `D̃_4` lies in the group of type `C̃_4`.
Catalogue: rt-def-affine-weyl-group-type-d-p. -/
theorem affineWeylD_le : affineWeylD 4 ≤ affineWeylC 4 := by
  rw [affineWeylD, Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  unfold affineWeylDGen
  split_ifs
  · exact mul_mem (mul_mem (affineWeylCGen_mem_four 0) (affineWeylCGen_mem_four 1))
      (affineWeylCGen_mem_four 0)
  · exact mul_mem (mul_mem (affineWeylCGen_mem_four _) (affineWeylCGen_mem_four _))
      (affineWeylCGen_mem_four _)
  · exact affineWeylCGen_mem_four i

/-- Degenerate case `p = 0`: the window `[1, p]` is empty, so `χ'' = 1` identically.
Catalogue: rt-def-affine-weyl-group-type-d-p. -/
theorem affineWeylDChar_zero (σ : Perm ℤ) : affineWeylDChar 0 σ = 1 := by
  simp only [affineWeylDChar, Finset.range_zero, Finset.sum_empty, zpow_zero]

end Equiv.Perm.AffineTypesSanity

namespace CoxeterSystem.AffineTypesSanity

open CoxeterMatrix

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

theorem comm_of_two (cs : CoxeterSystem M W) (x y : B) (h : M x y = 2) :
    cs.simple y * cs.simple x = cs.simple x * cs.simple y := by
  have h2 := cs.simple_mul_simple_pow x y
  rw [h, pow_two] at h2
  calc cs.simple y * cs.simple x = (cs.simple x * cs.simple y)⁻¹ := by
        rw [mul_inv_rev, cs.inv_simple, cs.inv_simple]
    _ = cs.simple x * cs.simple y := (eq_inv_of_mul_eq_one_left h2).symm

theorem three_sub : ∀ b : Fin 3, (![3, 3, 3] : Fin 3 → ℕ) b - 1 = 2 := by decide

/-- The diagram automorphism of `Ẽ₆` exchanging arms `1` and `2`. -/
def armSwap : ThreeArmVertex 3 3 3 → ThreeArmVertex 3 3 3
  | none => none
  | some ⟨a, k⟩ => some ⟨Equiv.swap 1 2 a, ⟨k, lt_of_lt_of_eq k.2 ((three_sub a).trans
      (three_sub _).symm)⟩⟩

theorem armSwap_adj (x y : ThreeArmVertex 3 3 3) :
    (threeArmGraph 3 3 3).Adj (armSwap x) (armSwap y) ↔ (threeArmGraph 3 3 3).Adj x y := by
  revert x y
  simp only [threeArmGraph, SimpleGraph.fromRel_adj]
  decide

theorem armSwap_inj (x y : ThreeArmVertex 3 3 3) : armSwap x = armSwap y ↔ x = y := by
  revert x y
  decide

theorem affineE₆_armSwap (i i' : ThreeArmVertex 3 3 3) :
    affineE₆ (armSwap i) (armSwap i') = affineE₆ i i' := by
  simp only [affineE₆, threeArm, ofSimpleGraph, Matrix.of_apply, armSwap_inj]
  split_ifs <;> simp_all [armSwap_adj]

theorem affineE₆_eq_two {x y : ThreeArmVertex 3 3 3} (hxy : x ≠ y)
    (hadj : ¬ (threeArmGraph 3 3 3).Adj x y) : affineE₆ x y = 2 := by
  simp [affineE₆, threeArm, ofSimpleGraph, hxy, hadj]

/-- The automorphism of `W(Ẽ₆)` induced by `armSwap`. -/
noncomputable def armSwapHom (cs : CoxeterSystem affineE₆ W) : W →* W :=
  cs.lift ⟨fun v ↦ cs.simple (armSwap v), fun i i' ↦ by
    rw [← affineE₆_armSwap i i']
    exact cs.simple_mul_simple_pow _ _⟩

variable (cs : CoxeterSystem affineE₆ W)

theorem e₆_two₀ : affineE₆ (some ⟨1, ⟨0, by decide⟩⟩) (some ⟨2, ⟨0, by decide⟩⟩) = 2 :=
  affineE₆_eq_two (by decide) (by simp only [threeArmGraph, SimpleGraph.fromRel_adj]; decide)

theorem e₆_two₁ : affineE₆ (some ⟨1, ⟨1, by decide⟩⟩) (some ⟨2, ⟨1, by decide⟩⟩) = 2 :=
  affineE₆_eq_two (by decide) (by simp only [threeArmGraph, SimpleGraph.fromRel_adj]; decide)

/-- Each generator of the `F̃₄` subgroup is an involution (the products pair non-adjacent
vertices `(0,2,0), (0,0,2)` and `(0,1,0), (0,0,1)`).
Catalogue: rt-def-affine-weyl-group-type-f-4. -/
theorem affineF₄Generator_sq (i : Fin 5) : cs.affineF₄Generator i ^ 2 = 1 := by
  fin_cases i
  · exact cs.simple_sq _
  · exact cs.simple_sq _
  · exact cs.simple_sq _
  · have h := cs.simple_mul_simple_pow (some ⟨1, ⟨0, by decide⟩⟩) (some ⟨2, ⟨0, by decide⟩⟩)
    rwa [e₆_two₀] at h
  · have h := cs.simple_mul_simple_pow (some ⟨1, ⟨1, by decide⟩⟩) (some ⟨2, ⟨1, by decide⟩⟩)
    rwa [e₆_two₁] at h

/-- The first three generators of the `F̃₄` subgroup have odd length, the last two even length.
Catalogue: rt-def-affine-weyl-group-type-f-4. -/
theorem affineF₄Generator_lengthParity (i : Fin 5) :
    cs.lengthParity (cs.affineF₄Generator i) =
      Multiplicative.ofAdd (if (i : ℕ) < 3 then 1 else 0) := by
  fin_cases i
  · show cs.lengthParity (cs.simple _) = _; rw [lengthParity_simple]; rfl
  · show cs.lengthParity (cs.simple _) = _; rw [lengthParity_simple]; rfl
  · show cs.lengthParity (cs.simple _) = _; rw [lengthParity_simple]; rfl
  · show cs.lengthParity (cs.simple _ * cs.simple _) = _
    rw [map_mul, lengthParity_simple, lengthParity_simple]; rfl
  · show cs.lengthParity (cs.simple _ * cs.simple _) = _
    rw [map_mul, lengthParity_simple, lengthParity_simple]; rfl

/-- The `F̃₄` subgroup is fixed pointwise by the arm-swap automorphism of `W(Ẽ₆)`.
Catalogue: rt-def-affine-weyl-group-type-f-4. -/
theorem affineF₄Subgroup_le_eqLocus :
    cs.affineF₄Subgroup ≤ (armSwapHom cs).eqLocus (MonoidHom.id W) := by
  rw [affineF₄Subgroup, Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  change armSwapHom cs (cs.affineF₄Generator i) = cs.affineF₄Generator i
  have hs : ∀ v, armSwapHom cs (cs.simple v) = cs.simple (armSwap v) := fun v ↦
    cs.lift_apply_simple _ v
  fin_cases i
  · exact hs _
  · exact hs _
  · exact hs _
  · change armSwapHom cs (_ * _) = _
    rw [map_mul, hs, hs]
    exact comm_of_two cs _ _ e₆_two₀
  · change armSwapHom cs (_ * _) = _
    rw [map_mul, hs, hs]
    exact comm_of_two cs _ _ e₆_two₁

end CoxeterSystem.AffineTypesSanity

namespace CoxeterSystem.AffineTypesSanityG

open CoxeterMatrix CoxeterSystem.AffineTypesSanity

variable {W : Type*} [Group W] (cs : CoxeterSystem affineD₄ W)

set_option backward.isDefEq.respectTransparency false in
/-- The `D̃₄` matrix is the star: `m₀ᵢ = 3` for `i ≠ 0`, `mᵢⱼ = 2` for distinct `i, j ≠ 0`.
Catalogue: rt-def-affine-weyl-group-type-g-2. -/
theorem affineD₄_apply : ∀ i j : Fin 5,
    affineD₄ i j = if i = j then 1 else if i = 0 ∨ j = 0 then 3 else 2 := by
  decide

/-- The rotation `2 → 3 → 4 → 2` of the leaves of `D̃₄`. -/
def rot : Fin 5 → Fin 5 := ![0, 1, 3, 4, 2]

set_option backward.isDefEq.respectTransparency false in
theorem affineD₄_rot : ∀ i i' : Fin 5, affineD₄ (rot i) (rot i') = affineD₄ i i' := by
  decide

/-- The automorphism of `W(D̃₄)` induced by `rot`. -/
def rotHom : W →* W :=
  cs.lift ⟨fun v ↦ cs.simple (rot v), fun i i' ↦ by
    rw [← affineD₄_rot i i']
    exact cs.simple_mul_simple_pow _ _⟩

theorem two (i j : Fin 5) (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) : affineD₄ i j = 2 := by
  rw [affineD₄_apply]
  simp [hi, hj, hij]

/-- Each generator of the `G̃₂` subgroup is an involution (`s₂, s₃, s₄` commute).
Catalogue: rt-def-affine-weyl-group-type-g-2. -/
theorem affineG₂Generator_sq (i : Fin 3) : cs.affineG₂Generator i ^ 2 = 1 := by
  fin_cases i
  · exact cs.simple_sq _
  · exact cs.simple_sq _
  · have c24 := comm_of_two cs 2 4 (two 2 4 (by decide) (by decide) (by decide))
    have c34 := comm_of_two cs 3 4 (two 3 4 (by decide) (by decide) (by decide))
    have h23 := cs.simple_mul_simple_pow 2 3
    rw [two 2 3 (by decide) (by decide) (by decide)] at h23
    change (cs.simple 2 * cs.simple 3 * cs.simple 4) ^ 2 = 1
    rw [(Commute.mul_left c24.symm c34.symm).mul_pow, h23, cs.simple_sq, one_mul]

/-- Each generator `s₁, s₀, s₂s₃s₄` of the `G̃₂` subgroup has odd length.
Catalogue: rt-def-affine-weyl-group-type-g-2. -/
theorem affineG₂Generator_lengthParity (i : Fin 3) :
    cs.lengthParity (cs.affineG₂Generator i) = Multiplicative.ofAdd 1 := by
  fin_cases i
  · show cs.lengthParity (cs.simple _) = _; rw [lengthParity_simple]
  · show cs.lengthParity (cs.simple _) = _; rw [lengthParity_simple]
  · show cs.lengthParity (cs.simple _ * cs.simple _ * cs.simple _) = _
    rw [map_mul, map_mul, lengthParity_simple, lengthParity_simple, lengthParity_simple]; rfl

/-- The `G̃₂` subgroup is fixed pointwise by the rotation automorphism of `W(D̃₄)`.
Catalogue: rt-def-affine-weyl-group-type-g-2. -/
theorem affineG₂Subgroup_le_eqLocus :
    cs.affineG₂Subgroup ≤ (rotHom cs).eqLocus (MonoidHom.id W) := by
  rw [affineG₂Subgroup, Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  change rotHom cs (cs.affineG₂Generator i) = cs.affineG₂Generator i
  have hs : ∀ v, rotHom cs (cs.simple v) = cs.simple (rot v) := fun v ↦ cs.lift_apply_simple _ v
  fin_cases i
  · exact hs _
  · exact hs _
  · change rotHom cs (_ * _ * _) = _
    rw [map_mul, map_mul, hs, hs, hs]
    change cs.simple 3 * cs.simple 4 * cs.simple 2 = cs.simple 2 * cs.simple 3 * cs.simple 4
    rw [mul_assoc, comm_of_two cs 2 4 (two 2 4 (by decide) (by decide) (by decide)), ← mul_assoc,
      comm_of_two cs 2 3 (two 2 3 (by decide) (by decide) (by decide))]

end CoxeterSystem.AffineTypesSanityG
