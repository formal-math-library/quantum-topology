import Canon.Lemmas.Crystal.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Module.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith

/-!
# Examples of abstract crystals

* `AbstractCrystal.sl2String n`: the crystal of the irreducible representation of `sl₂` of
  highest weight `n`, a string of `n + 1` elements.
* `AbstractCrystal.sl2Infinity`: the crystal `B(∞)` of `sl₂`, an infinite string.
* `AbstractCrystal.sl2Top`: the top element of the string of length one of `sl₂`, alone.
* `AbstractCrystal.discrete α h wt`: a crystal without arrows, with prescribed weights.
* `AbstractCrystal.single α h μ`: the one-element crystal `T_μ`.
* `AbstractCrystal.elementary α h i hi`: the elementary crystal `B_i`.
* `AbstractCrystal.sl3Vector`: the crystal of the vector representation of `sl₃`.
* `AbstractCrystal.cyclicPair`: a crystal with two elements and a closed path, over weight data
  whose two simple roots are opposite.
-/

namespace AbstractCrystal

/-- The simple root of `sl₂`, in the weight lattice `ℤ`. -/
def sl2Root : Unit → ℤ := fun _ => 2

/-- The pairing with the simple coroot of `sl₂`, on the weight lattice `ℤ`. -/
def sl2Coroot : Unit → ℤ →+ ℤ := fun _ => AddMonoidHom.id ℤ

/-- The crystal of the irreducible representation of `sl₂` of highest weight `n`: the elements
are `0, …, n`, the element `k` has weight `n - 2k`, and `f̃` sends `k` to `k + 1`. -/
def sl2String (n : ℕ) : AbstractCrystal sl2Root sl2Coroot (Fin (n + 1)) where
  wt k := (n : ℤ) - 2 * (k.val : ℤ)
  ε _ k := ((k.val : ℤ) : WithBot ℤ)
  φ _ k := (((n : ℤ) - (k.val : ℤ) : ℤ) : WithBot ℤ)
  e _ k := if hk : 0 < k.val then some ⟨k.val - 1, by omega⟩ else none
  f _ k := if hk : k.val < n then some ⟨k.val + 1, by omega⟩ else none
  φ_eq_ε_add _ k := by
    simp only [sl2Coroot, AddMonoidHom.id_apply]
    rw [← WithBot.coe_add, WithBot.coe_inj]
    omega
  wt_of_e _ k k' hk := by
    split_ifs at hk with h0
    rw [Option.some.injEq] at hk
    subst hk
    simp only [sl2Root]
    omega
  ε_of_e _ k k' hk := by
    split_ifs at hk with h0
    rw [Option.some.injEq] at hk
    subst hk
    rw [← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_inj]
    simp only
    omega
  φ_of_e _ k k' hk := by
    split_ifs at hk with h0
    rw [Option.some.injEq] at hk
    subst hk
    rw [← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_inj]
    simp only
    omega
  wt_of_f _ k k' hk := by
    split_ifs at hk with h0
    rw [Option.some.injEq] at hk
    subst hk
    simp only [sl2Root]
    push_cast
    omega
  ε_of_f _ k k' hk := by
    split_ifs at hk with h0
    rw [Option.some.injEq] at hk
    subst hk
    rw [← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_inj]
    simp only
    omega
  φ_of_f _ k k' hk := by
    split_ifs at hk with h0
    rw [Option.some.injEq] at hk
    subst hk
    rw [← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_inj]
    simp only
    omega
  f_eq_some_iff _ k k' := by
    constructor
    · intro hk
      split_ifs at hk with h0
      rw [Option.some.injEq] at hk
      subst hk
      rw [dif_pos (by simp)]
      simp
    · intro hk
      split_ifs at hk with h0
      rw [Option.some.injEq] at hk
      subst hk
      have hk' : k'.val - 1 < n := by omega
      rw [dif_pos hk']
      congr 1
      ext
      simp only
      omega
  e_eq_none_of_φ _ k hk := by simp at hk
  f_eq_none_of_φ _ k hk := by simp at hk

/-- The crystal `B(∞)` of `sl₂`: the elements are the natural numbers, `k` has weight `-2k`,
`ε(k) = k`, `φ(k) = -k`, and `f̃` sends `k` to `k + 1`. -/
def sl2Infinity : AbstractCrystal sl2Root sl2Coroot ℕ where
  wt k := -2 * (k : ℤ)
  ε _ k := ((k : ℤ) : WithBot ℤ)
  φ _ k := ((-(k : ℤ) : ℤ) : WithBot ℤ)
  e _ k := if 0 < k then some (k - 1) else none
  f _ k := some (k + 1)
  φ_eq_ε_add _ k := by
    simp only [sl2Coroot, AddMonoidHom.id_apply]
    rw [← WithBot.coe_add, WithBot.coe_inj]
    omega
  wt_of_e _ k k' hk := by
    split_ifs at hk with h0
    rw [Option.some.injEq] at hk
    subst hk
    simp only [sl2Root]
    omega
  ε_of_e _ k k' hk := by
    split_ifs at hk with h0
    rw [Option.some.injEq] at hk
    subst hk
    rw [← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_inj]
    omega
  φ_of_e _ k k' hk := by
    split_ifs at hk with h0
    rw [Option.some.injEq] at hk
    subst hk
    rw [← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_inj]
    omega
  wt_of_f _ k k' hk := by
    rw [Option.some.injEq] at hk
    subst hk
    simp only [sl2Root]
    push_cast
    omega
  ε_of_f _ k k' hk := by
    rw [Option.some.injEq] at hk
    subst hk
    rw [← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_inj]
    omega
  φ_of_f _ k k' hk := by
    rw [Option.some.injEq] at hk
    subst hk
    rw [← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_inj]
    omega
  f_eq_some_iff _ k k' := by
    constructor
    · intro hk
      rw [Option.some.injEq] at hk
      subst hk
      simp
    · intro hk
      split_ifs at hk with h0
      rw [Option.some.injEq] at hk
      subst hk
      congr 1
      omega
  e_eq_none_of_φ _ k hk := by simp at hk
  f_eq_none_of_φ _ k hk := by simp at hk

/-- The top element of the string of length one of `sl₂`, alone: one element of weight `1`, with
`ε = 0`, `φ = 1` and `ẽ = f̃ = 0`. -/
def sl2Top : AbstractCrystal sl2Root sl2Coroot Unit where
  wt _ := 1
  ε _ _ := 0
  φ _ _ := 1
  e _ _ := none
  f _ _ := none
  φ_eq_ε_add _ _ := by simp [sl2Coroot]
  wt_of_e _ _ _ hb := by simp at hb
  ε_of_e _ _ _ hb := by simp at hb
  φ_of_e _ _ _ hb := by simp at hb
  wt_of_f _ _ _ hb := by simp at hb
  ε_of_f _ _ _ hb := by simp at hb
  φ_of_f _ _ _ hb := by simp at hb
  f_eq_some_iff _ _ _ := by simp
  e_eq_none_of_φ _ _ _ := rfl
  f_eq_none_of_φ _ _ _ := rfl

section General

variable {I P : Type*} [AddCommGroup P]

/-- The crystal on a set `B` with prescribed weights in which every `ε_i` and `φ_i` is `-∞` and
every `ẽ_i` and `f̃_i` is zero. -/
def discrete (α : I → P) (h : I → P →+ ℤ) {B : Type*} (wt : B → P) : AbstractCrystal α h B where
  wt := wt
  ε _ _ := ⊥
  φ _ _ := ⊥
  e _ _ := none
  f _ _ := none
  φ_eq_ε_add _ _ := by simp
  wt_of_e _ _ _ hb := by simp at hb
  ε_of_e _ _ _ hb := by simp at hb
  φ_of_e _ _ _ hb := by simp at hb
  wt_of_f _ _ _ hb := by simp at hb
  ε_of_f _ _ _ hb := by simp at hb
  φ_of_f _ _ _ hb := by simp at hb
  f_eq_some_iff _ _ _ := by simp
  e_eq_none_of_φ _ _ _ := rfl
  f_eq_none_of_φ _ _ _ := rfl

/-- The crystal `T_μ`: one element, of weight `μ`, on which every `ε_i` and `φ_i` is `-∞` and
every `ẽ_i` and `f̃_i` is zero. -/
def single (α : I → P) (h : I → P →+ ℤ) (μ : P) : AbstractCrystal α h Unit :=
  discrete α h fun _ => μ

/-- The elementary crystal `B_i`, for an index `i` with `⟨h_i, α_i⟩ = 2`: the elements are the
integers, `n` stands for `b_i(n)` and has weight `n α_i`; `ε_i(n) = -n`, `φ_i(n) = n`,
`ẽ_i n = n + 1`, `f̃_i n = n - 1`, and for `j ≠ i` the maps `ε_j`, `φ_j` are `-∞` and `ẽ_j`, `f̃_j`
are zero. -/
def elementary [DecidableEq I] (α : I → P) (h : I → P →+ ℤ) (i : I) (hi : h i (α i) = 2) :
    AbstractCrystal α h ℤ where
  wt n := n • α i
  ε j n := if j = i then ((-n : ℤ) : WithBot ℤ) else ⊥
  φ j n := if j = i then ((n : ℤ) : WithBot ℤ) else ⊥
  e j n := if j = i then some (n + 1) else none
  f j n := if j = i then some (n - 1) else none
  φ_eq_ε_add j n := by
    by_cases hj : j = i
    · subst hj
      rw [if_pos rfl, if_pos rfl, map_zsmul, hi, ← WithBot.coe_add, WithBot.coe_inj, smul_eq_mul]
      omega
    · rw [if_neg hj, if_neg hj]; simp
  wt_of_e j n n' hn := by
    split_ifs at hn with hj
    rw [Option.some.injEq] at hn
    subst hn hj
    rw [add_zsmul, one_zsmul]
  ε_of_e j n n' hn := by
    split_ifs at hn with hj
    rw [Option.some.injEq] at hn
    subst hn hj
    rw [if_pos rfl, if_pos rfl, ← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_inj]
    omega
  φ_of_e j n n' hn := by
    split_ifs at hn with hj
    rw [Option.some.injEq] at hn
    subst hn hj
    rw [if_pos rfl, if_pos rfl, ← WithBot.coe_one, ← WithBot.coe_add]
  wt_of_f j n n' hn := by
    split_ifs at hn with hj
    rw [Option.some.injEq] at hn
    subst hn hj
    rw [sub_zsmul, one_zsmul, sub_eq_add_neg]
  ε_of_f j n n' hn := by
    split_ifs at hn with hj
    rw [Option.some.injEq] at hn
    subst hn hj
    rw [if_pos rfl, if_pos rfl, ← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_inj]
    omega
  φ_of_f j n n' hn := by
    split_ifs at hn with hj
    rw [Option.some.injEq] at hn
    subst hn hj
    rw [if_pos rfl, if_pos rfl, ← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_inj]
    omega
  f_eq_some_iff j n n' := by
    by_cases hj : j = i
    · rw [if_pos hj, if_pos hj, Option.some.injEq, Option.some.injEq]
      constructor <;> intro hn <;> omega
    · rw [if_neg hj, if_neg hj]; simp
  e_eq_none_of_φ j n hn := by
    by_cases hj : j = i
    · rw [if_pos hj] at hn; simp at hn
    · rw [if_neg hj]
  f_eq_none_of_φ j n hn := by
    by_cases hj : j = i
    · rw [if_pos hj] at hn; simp at hn
    · rw [if_neg hj]

end General

/-- The simple roots of `sl₃`, in the weight lattice `ℤ × ℤ` with the fundamental weights as
basis: `α_1 = (2, -1)` and `α_2 = (-1, 2)`. -/
def sl3Root : Fin 2 → ℤ × ℤ := ![(2, -1), (-1, 2)]

/-- The pairings with the simple coroots of `sl₃`: the two coordinates of `ℤ × ℤ`. -/
def sl3Coroot : Fin 2 → ℤ × ℤ →+ ℤ := ![AddMonoidHom.fst ℤ ℤ, AddMonoidHom.snd ℤ ℤ]

/-- The crystal of the vector representation of `sl₃`: three elements `0, 1, 2` of weights
`(1, 0)`, `(-1, 1)`, `(0, -1)`, with `f̃_1 0 = 1` and `f̃_2 1 = 2`. -/
def sl3Vector : AbstractCrystal sl3Root sl3Coroot (Fin 3) where
  wt := ![(1, 0), (-1, 1), (0, -1)]
  ε := ![![0, 1, 0], ![0, 0, 1]]
  φ := ![![1, 0, 0], ![0, 1, 0]]
  e := ![![none, some 0, none], ![none, none, some 1]]
  f := ![![some 1, none, none], ![none, some 2, none]]
  φ_eq_ε_add := by decide
  wt_of_e := by decide
  ε_of_e := by decide
  φ_of_e := by decide
  wt_of_f := by decide
  ε_of_f := by decide
  φ_of_f := by decide
  f_eq_some_iff := by decide
  e_eq_none_of_φ := by decide
  f_eq_none_of_φ := by decide

/-- Weight data in the lattice `ℤ` with two simple roots that are opposite to each other:
`α_0 = 2` and `α_1 = -2`. -/
def oppositeRoot : Fin 2 → ℤ := ![2, -2]

/-- The pairings for `oppositeRoot`: the identity of `ℤ` and its negative. -/
def oppositeCoroot : Fin 2 → ℤ →+ ℤ := ![AddMonoidHom.id ℤ, -AddMonoidHom.id ℤ]

/-- A crystal over `oppositeRoot` with two elements `0`, `1` of weights `1`, `-1`, where
`f̃_0 0 = 1` and `f̃_1 1 = 0`: its crystal graph is a closed path. -/
def cyclicPair : AbstractCrystal oppositeRoot oppositeCoroot (Fin 2) where
  wt := ![1, -1]
  ε := ![![0, 1], ![1, 0]]
  φ := ![![1, 0], ![0, 1]]
  e := ![![none, some 0], ![some 1, none]]
  f := ![![some 1, none], ![none, some 0]]
  φ_eq_ε_add := by decide
  wt_of_e := by decide
  ε_of_e := by decide
  φ_of_e := by decide
  wt_of_f := by decide
  ε_of_f := by decide
  φ_of_f := by decide
  f_eq_some_iff := by decide
  e_eq_none_of_φ := by decide
  f_eq_none_of_φ := by decide

/-! ### The strings of `sl₂`

The iterated operators on the finite strings `sl2String n` and on the infinite string
`sl2Infinity`, and what follows for normality, generation and highest weights. -/

/-- A word in the one-letter alphabet is a power of the letter. -/
theorem eq_replicate_unit (w : List Unit) : w = List.replicate w.length () :=
  List.eq_replicate_iff.2 ⟨rfl, fun _ _ => rfl⟩

/-- On the string of length `n`, `f̃^k` sends `j` to `j + k` if `j + k ≤ n` and to zero
otherwise. -/
theorem sl2String_fIter (n k : ℕ) (j : Fin (n + 1)) :
    (sl2String n).fIter () k j =
      if hk : j.val + k ≤ n then some ⟨j.val + k, by omega⟩ else none := by
  induction k with
  | zero => simp [Nat.le_of_lt_succ j.isLt]
  | succ k ih =>
    rw [fIter_succ, ih]
    by_cases hk : j.val + k ≤ n
    · rw [dif_pos hk, Option.bind_some]
      by_cases hk' : j.val + (k + 1) ≤ n
      · rw [dif_pos hk']
        have : j.val + k < n := by omega
        simp only [sl2String, dif_pos this]
        rfl
      · rw [dif_neg hk']
        have : ¬j.val + k < n := by omega
        simp only [sl2String, dif_neg this]
    · rw [dif_neg hk, dif_neg (by omega)]
      rfl

/-- On the string of length `n`, `ẽ^k` sends `j` to `j - k` if `k ≤ j` and to zero otherwise. -/
theorem sl2String_eIter (n k : ℕ) (j : Fin (n + 1)) :
    (sl2String n).eIter () k j =
      if hk : k ≤ j.val then some ⟨j.val - k, by omega⟩ else none := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [eIter_succ, ih]
    by_cases hk : k ≤ j.val
    · rw [dif_pos hk, Option.bind_some]
      by_cases hk' : k + 1 ≤ j.val
      · rw [dif_pos hk']
        have : 0 < j.val - k := by omega
        simp only [sl2String, dif_pos this]
        congr 1
      · rw [dif_neg hk']
        have : ¬0 < j.val - k := by omega
        simp only [sl2String, dif_neg this]
    · rw [dif_neg hk, dif_neg (by omega)]
      rfl

/-- The strings of `sl₂` are upper normal. -/
theorem sl2String_isUpperNormal (n : ℕ) : (sl2String n).IsUpperNormal := by
  refine isUpperNormal_of_exists_nat _ fun _ j => ⟨j.val, rfl, ?_, ?_⟩
  · rw [sl2String_eIter, dif_pos le_rfl]; simp
  · rw [sl2String_eIter, dif_neg (by omega)]

/-- The strings of `sl₂` are lower normal. -/
theorem sl2String_isLowerNormal (n : ℕ) : (sl2String n).IsLowerNormal := by
  refine isLowerNormal_of_exists_nat _ fun _ j => ⟨n - j.val, ?_, ?_, ?_⟩
  · show (((n : ℤ) - (j.val : ℤ) : ℤ) : WithBot ℤ) = (((n - j.val : ℕ) : ℤ) : WithBot ℤ)
    rw [WithBot.coe_inj]
    have := Nat.le_of_lt_succ j.isLt
    omega
  · rw [sl2String_fIter, dif_pos (by have := j.isLt; omega)]; simp
  · rw [sl2String_fIter, dif_neg (by have := j.isLt; omega)]

/-- The strings of `sl₂` are normal. -/
theorem sl2String_isNormal (n : ℕ) : (sl2String n).IsNormal :=
  ⟨sl2String_isUpperNormal n, sl2String_isLowerNormal n⟩

/-- In the string of length `n`, the element `j` generates the elements `k ≥ j`. -/
theorem sl2String_mem_generatedBy (n : ℕ) (j k : Fin (n + 1)) :
    k ∈ (sl2String n).generatedBy j ↔ j ≤ k := by
  rw [mem_generatedBy_iff]
  constructor
  · rintro ⟨w, hw⟩
    rw [eq_replicate_unit w, fWord_replicate, sl2String_fIter] at hw
    split_ifs at hw with hk
    rw [Option.some.injEq] at hw
    subst hw
    exact Fin.le_def.2 (Nat.le_add_right _ _)
  · intro hjk
    refine ⟨List.replicate (k.val - j.val) (), ?_⟩
    have hjk' : j.val ≤ k.val := hjk
    rw [fWord_replicate, sl2String_fIter, dif_pos (by have := k.isLt; omega)]
    congr 1
    ext
    simp only
    omega

/-- The string of length `n` is a highest weight crystal of highest weight `n`, with highest
weight element `0`. -/
theorem sl2String_isHighestWeight (n : ℕ) : (sl2String n).IsHighestWeight (n : ℤ) 0 := by
  refine ⟨by simp [sl2String], fun _ => rfl, ?_⟩
  rw [Set.eq_univ_iff_forall]
  intro k
  rw [sl2String_mem_generatedBy]
  exact Fin.zero_le k

/-- On the infinite string, `f̃^k` sends `j` to `j + k`. -/
theorem sl2Infinity_fIter (k j : ℕ) : sl2Infinity.fIter () k j = some (j + k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [fIter_succ, ih]; rfl

/-- On the infinite string, `ẽ^k` sends `j` to `j - k` if `k ≤ j` and to zero otherwise. -/
theorem sl2Infinity_eIter (k j : ℕ) :
    sl2Infinity.eIter () k j = if k ≤ j then some (j - k) else none := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [eIter_succ, ih]
    by_cases hk : k ≤ j
    · rw [if_pos hk, Option.bind_some]
      by_cases hk' : k + 1 ≤ j
      · rw [if_pos hk']
        have : 0 < j - k := by omega
        simp only [sl2Infinity, if_pos this]
        congr 1
      · rw [if_neg hk']
        have : ¬0 < j - k := by omega
        simp only [sl2Infinity, if_neg this]
    · rw [if_neg hk, if_neg (by omega)]
      rfl

/-- The infinite string is upper normal. -/
theorem sl2Infinity_isUpperNormal : sl2Infinity.IsUpperNormal := by
  refine isUpperNormal_of_exists_nat _ fun _ j => ⟨j, rfl, ?_, ?_⟩
  · rw [sl2Infinity_eIter, if_pos le_rfl]; simp
  · rw [sl2Infinity_eIter, if_neg (by omega)]

/-- The infinite string is not lower normal: `f̃` never vanishes on it. -/
theorem sl2Infinity_not_isLowerNormal : ¬sl2Infinity.IsLowerNormal := by
  intro hC
  obtain ⟨n, -, -, hn⟩ := hC.exists_nat () 0
  rw [sl2Infinity_fIter] at hn
  exact absurd hn (by simp)

/-- The infinite string is generated by `0`, which has weight `0` and is killed by `ẽ`. -/
theorem sl2Infinity_isHighestWeight : sl2Infinity.IsHighestWeight 0 0 := by
  refine ⟨rfl, fun _ => rfl, ?_⟩
  rw [Set.eq_univ_iff_forall]
  intro k
  rw [mem_generatedBy_iff]
  exact ⟨List.replicate k (), by rw [fWord_replicate, sl2Infinity_fIter, zero_add]⟩

/-- The top of the string of length one, alone, is upper normal. -/
theorem sl2Top_isUpperNormal : sl2Top.IsUpperNormal :=
  isUpperNormal_of_exists_nat _ fun _ _ => ⟨0, rfl, by simp [eIter_zero], rfl⟩

/-- The top of the string of length one, alone, is not lower normal: `φ = 1` and `f̃ = 0`. -/
theorem sl2Top_not_isLowerNormal : ¬sl2Top.IsLowerNormal :=
  fun hC => absurd ((hC.f_eq_none_iff () ()).1 rfl) (by decide)

end AbstractCrystal
