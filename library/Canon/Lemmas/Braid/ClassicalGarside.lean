/-
Values of the Garside notions for the classical structure of the braid group.
-/
import Canon.Garside.Basic
import Canon.Lemmas.Braid.GarsideValues
import Canon.Lemmas.Braid.PositiveLattice
import Canon.Lemmas.Braid.PositiveSubmonoid
import Canon.Lemmas.Braid.Summit
import Canon.Lemmas.Garside.LeftCanonicalForm
import Canon.Lemmas.Garside.NormalForm
import Canon.Lemmas.Garside.SuperSummitConj

/-!
# The left-greedy normal form of a positive braid

This file has three parts, each with its own description: the left-greedy normal form of a
positive braid (here), the values of the Garside notions for the classical structure, and their
forms in the sources with worked examples.

The submonoid of positive braids on `m + 1` strands is a Garside braid system
(`Braid.garsideSystem_positive`). This file translates its left-greedy normal form
(`Garside.Perm.GarsideSystem.existsUnique_greedy`) into the notions of `Canon.Garside.Basic`
for the braid group with the Artin generators and the Garside element:

* `Braid.coe_mem_simples_iff`: a positive braid is a simple element exactly when it is a left
  divisor of the fundamental element among positive braids;
* `Braid.positiveLength_coe`: the positive word length of a positive braid is its exponent sum;
* `Braid.existsUnique_greedy_of_mem`: a positive braid has exactly one shortest factorisation
  into simple elements in which every factor but the last is a longest possible first factor
  of the product of the factors from it onwards.
-/

open Garside.Perm

namespace Braid

/-- The exponent sum of a product of Artin generators is the number of factors. -/
theorem toAdd_exponentSum_list_prod {n : ℕ} (l : List (BraidGroup n))
    (hl : ∀ y ∈ l, y ∈ Set.range (BraidGroup.σ : Fin (n - 1) → BraidGroup n)) :
    Multiplicative.toAdd (BraidGroup.exponentSum n l.prod) = l.length := by
  induction l with
  | nil => simp
  | cons y l ih =>
    obtain ⟨i, rfl⟩ := hl y List.mem_cons_self
    rw [List.prod_cons, BraidGroup.toAdd_exponentSum_mul, BraidGroup.toAdd_exponentSum_σ,
      ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)), List.length_cons]
    push_cast
    ring

variable (m : ℕ)

/-- A positive braid is a simple element for the Artin generators and the Garside element
exactly when it is a left divisor, among positive braids, of the fundamental element. -/
theorem coe_mem_simples_iff (x : positiveSubmonoid (m + 1)) :
    (x : BraidGroup (m + 1)) ∈
        Garside.simples (Set.range (BraidGroup.σ (n := m + 1))) (garside (m + 1)) ↔
      x ∣ fundamental (posGen m) := by
  constructor
  · rintro ⟨-, h⟩
    refine ⟨⟨_, h⟩, Subtype.ext ?_⟩
    rw [Submonoid.coe_mul, fundamental_posGen, mul_inv_cancel_left]
  · rintro ⟨c, hc⟩
    refine ⟨x.2, ?_⟩
    have h1 := congrArg Subtype.val hc
    rw [fundamental_posGen, Submonoid.coe_mul] at h1
    rw [h1, inv_mul_cancel_left]
    exact c.2

/-- Every entry of a list of positive braids is a simple element exactly when every entry is a
left divisor of the fundamental element. -/
theorem forall_mem_simples_iff (l : List (positiveSubmonoid (m + 1))) :
    (∀ A ∈ l.map Subtype.val,
        A ∈ Garside.simples (Set.range (BraidGroup.σ (n := m + 1))) (garside (m + 1))) ↔
      ∀ x ∈ l, x ∣ fundamental (posGen m) := by
  constructor
  · intro h x hx
    exact (coe_mem_simples_iff m x).1 (h _ (List.mem_map_of_mem hx))
  · intro h A hA
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hA
    exact (coe_mem_simples_iff m x).2 (h x hx)

/-- The positive word length of a positive braid in the Artin generators is its exponent
sum. -/
theorem positiveLength_coe (x : positiveSubmonoid (m + 1)) :
    Garside.positiveLength (Set.range (BraidGroup.σ (n := m + 1))) (x : BraidGroup (m + 1)) =
      posLen m x := by
  have hset : {k : ℕ | ∃ l : List (BraidGroup (m + 1)), l.length = k ∧
      (∀ y ∈ l, y ∈ Set.range (BraidGroup.σ (n := m + 1))) ∧ l.prod = x} = {posLen m x} := by
    ext k
    constructor
    · rintro ⟨l, rfl, hl, hp⟩
      have h1 := toAdd_exponentSum_list_prod l hl
      rw [hp] at h1
      change l.length = posLen m x
      unfold posLen
      rw [h1, Int.toNat_natCast]
    · intro hk
      obtain ⟨w, hw⟩ := mem_positiveSubmonoid_iff_exists_list.1 x.2
      refine ⟨w.map BraidGroup.σ, ?_, ?_, hw.symm⟩
      · rw [Set.mem_singleton_iff.1 hk, List.length_map]
        unfold posLen
        rw [hw, toAdd_exponentSum_prod_map_σ, Int.toNat_natCast]
      · intro y hy
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
        exact Set.mem_range_self i
  unfold Garside.positiveLength
  rw [hset, csInf_singleton]

/-- **Left-greedy normal form of a positive braid.** A positive braid is the product of exactly
one list of simple elements (for the Artin generators and the Garside element) that has the
least possible number of entries and in which every entry but the last is at least as long as
the first entry of any list of simple elements whose product is the product of the entries from
it onwards. -/
theorem existsUnique_greedy_of_mem {P : BraidGroup (m + 1)} (hP : P ∈ positiveSubmonoid (m + 1)) :
    ∃! l : List (BraidGroup (m + 1)),
      (∀ A ∈ l,
          A ∈ Garside.simples (Set.range (BraidGroup.σ (n := m + 1))) (garside (m + 1))) ∧
        l.prod = P ∧
        (∀ l' : List (BraidGroup (m + 1)),
          (∀ A ∈ l',
              A ∈ Garside.simples (Set.range (BraidGroup.σ (n := m + 1))) (garside (m + 1))) →
            l'.prod = P → l.length ≤ l'.length) ∧
        ∀ (l₁ l₂ : List (BraidGroup (m + 1))) (A Q : BraidGroup (m + 1))
          (l' : List (BraidGroup (m + 1))),
          l = l₁ ++ A :: l₂ → l₂ ≠ [] →
            (∀ B ∈ Q :: l',
                B ∈ Garside.simples (Set.range (BraidGroup.σ (n := m + 1))) (garside (m + 1))) →
              (Q :: l').prod = (A :: l₂).prod →
                Garside.positiveLength (Set.range (BraidGroup.σ (n := m + 1))) Q ≤
                  Garside.positiveLength (Set.range (BraidGroup.σ (n := m + 1))) A := by
  obtain ⟨L, ⟨hL1, hL2, hL3, hL4⟩, hLu⟩ :=
    (garsideSystem_positive m).existsUnique_greedy (⟨P, hP⟩ : positiveSubmonoid (m + 1))
  have hprod : ∀ l : List (positiveSubmonoid (m + 1)),
      (l.map Subtype.val).prod = ((l.prod : positiveSubmonoid (m + 1)) : BraidGroup (m + 1)) :=
    fun l => (Submonoid.coe_list_prod _ l).symm
  refine ⟨L.map Subtype.val, ⟨(forall_mem_simples_iff m L).2 hL1, ?_, ?_, ?_⟩, ?_⟩
  · rw [hprod, hL2]
  · intro l' hl' hp
    lift l' to List (positiveSubmonoid (m + 1)) using fun A hA => (hl' A hA).1
    rw [List.length_map, List.length_map]
    exact hL3 l' ((forall_mem_simples_iff m l').1 hl') (Subtype.ext (by rw [← hprod, hp]))
  · intro l₁ l₂ A Q l' hsplit hne hQ hp
    obtain ⟨k₁, k, rfl, rfl, hk⟩ := List.map_eq_append_iff.1 hsplit
    obtain ⟨a, k₂, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 hk
    obtain ⟨ql, hql⟩ : ∃ ql : List (positiveSubmonoid (m + 1)),
        ql.map Subtype.val = Q :: l' := by
      lift Q :: l' to List (positiveSubmonoid (m + 1)) using fun A hA => (hQ A hA).1 with ql
      exact ⟨ql, rfl⟩
    obtain ⟨q, l'', rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 hql
    rw [positiveLength_coe, positiveLength_coe]
    refine hL4 k₁ k₂ a q l'' rfl (fun h => hne (by rw [h, List.map_nil]))
      ((forall_mem_simples_iff m (q :: l'')).1 hQ) (Subtype.ext ?_)
    rw [← hprod, ← hprod]
    exact hp
  · rintro l ⟨hl1, hl2, hl3, hl4⟩
    lift l to List (positiveSubmonoid (m + 1)) using fun A hA => (hl1 A hA).1
    congr 1
    refine hLu l ⟨(forall_mem_simples_iff m l).1 hl1, Subtype.ext (by rw [← hprod, hl2]), ?_, ?_⟩
    · intro l' hl' hp
      have h1 := hl3 (l'.map Subtype.val) ((forall_mem_simples_iff m l').2 hl')
        (by rw [hprod, hp])
      rwa [List.length_map, List.length_map] at h1
    · intro l₁ l₂ A q l' hsplit hne hq hp
      have h1 := hl4 (l₁.map Subtype.val) (l₂.map Subtype.val) A q (l'.map Subtype.val)
        (by rw [hsplit, List.map_append, List.map_cons])
        (fun h => hne (List.map_eq_nil_iff.1 h))
        ((forall_mem_simples_iff m (q :: l')).2 hq)
        (by
          have h2 := congrArg Subtype.val hp
          rw [← hprod, ← hprod] at h2
          exact h2)
      rwa [positiveLength_coe, positiveLength_coe] at h1

end Braid

/-!
## The classical Garside structure: values

For the braid group with the Artin generators and the Garside element `Δ`, this file computes
the notions of `Canon.Garside.Basic` on the simplest braids.

* Simple elements: `1`, `Δ`, the generators and the products of two distinct generators are
  simple, the square of a generator is not; a braid is simple exactly when it is positive and
  its exponent sum is the number of inversions of its permutation
  (`Braid.mem_simples_iff_invCount`); a simple element is determined by its permutation, every
  permutation occurs, and there are `n!` simple elements on `n` strands.
* Word length: the positive word length of a positive braid is its exponent sum.
* Infimum, supremum and canonical length of `Δ ^ k`, of a generator, of its inverse and of its
  square; the effect of multiplying by `Δ ^ k`.
* The super summit set of `Δ ^ k` is `{Δ ^ k}`.
* Left-weighted pairs and left-canonical forms of these braids.
-/

open Garside.Perm

namespace Braid

/-! ### Simple elements -/

section Simples

variable (m : ℕ)

/-- On `m + 1` strands a braid is a simple element exactly when it is a positive braid whose
exponent sum is the number of inversions of its permutation. -/
theorem mem_simples_iff_invCount_succ {A : BraidGroup (m + 1)} :
    A ∈ Garside.simples (Set.range (BraidGroup.σ (n := m + 1))) (garside (m + 1)) ↔
      A ∈ positiveSubmonoid (m + 1) ∧
        Multiplicative.toAdd (BraidGroup.exponentSum (m + 1) A) =
          invCount (BraidGroup.toPerm (m + 1) A) := by
  have hsys := (garsideSystem_positive m).toBraidSystem
  have key : ∀ hA : A ∈ positiveSubmonoid (m + 1),
      (A ∈ Garside.simples (Set.range (BraidGroup.σ (n := m + 1))) (garside (m + 1)) ↔
        posLen m ⟨A, hA⟩ = invCount (BraidGroup.toPerm (m + 1) A)) := by
    intro hA
    have h1 := hsys.mem_range_permBraid_iff (x := ⟨A, hA⟩)
    rw [← hsys.dvd_fundamental_iff] at h1
    exact (coe_mem_simples_iff m ⟨A, hA⟩).trans h1
  have hlen : ∀ hA : A ∈ positiveSubmonoid (m + 1),
      ((posLen m ⟨A, hA⟩ : ℕ) : ℤ) = Multiplicative.toAdd (BraidGroup.exponentSum (m + 1) A) :=
    fun hA => Int.toNat_of_nonneg (exponentSum_nonneg hA)
  constructor
  · intro hA
    refine ⟨hA.1, ?_⟩
    rw [← hlen hA.1, (key hA.1).1 hA]
  · rintro ⟨hA, h⟩
    rw [key hA]
    rw [← hlen hA] at h
    exact_mod_cast h

/-- The identity braid is a simple element. -/
theorem one_mem_simples (n : ℕ) :
    (1 : BraidGroup n) ∈ Garside.simples (Set.range (BraidGroup.σ (n := n))) (garside n) :=
  ⟨Submonoid.one_mem _, by rw [inv_one, one_mul]; exact garside_mem_positiveSubmonoid n⟩

/-- The Garside element is a simple element. -/
theorem garside_mem_simples (n : ℕ) :
    garside n ∈ Garside.simples (Set.range (BraidGroup.σ (n := n))) (garside n) :=
  ⟨garside_mem_positiveSubmonoid n, by rw [inv_mul_cancel]; exact Submonoid.one_mem _⟩

/-- Every Artin generator is a simple element. -/
theorem σ_mem_simples {n : ℕ} (i : Fin (n - 1)) :
    BraidGroup.σ i ∈ Garside.simples (Set.range (BraidGroup.σ (n := n))) (garside n) := by
  refine ⟨σ_mem_positiveSubmonoid i, ?_⟩
  obtain ⟨r, hr, h⟩ := exists_garside_eq_σ_mul i
  rw [h, inv_mul_cancel_left]
  exact hr

/-- A braid is a simple element for the Artin generators and the Garside element exactly when it
is a positive braid whose exponent sum is the number of inversions of its permutation: a
positive braid in which any two strands cross at most once. -/
theorem mem_simples_iff_invCount {n : ℕ} {A : BraidGroup n} :
    A ∈ Garside.simples (Set.range (BraidGroup.σ (n := n))) (garside n) ↔
      A ∈ positiveSubmonoid n ∧
        Multiplicative.toAdd (BraidGroup.exponentSum n A) =
          invCount (BraidGroup.toPerm n A) := by
  rcases n with _ | m
  · have hsub := BraidGroup.subsingleton_of_le_one (n := 0) (by norm_num)
    have h1 : A = 1 := Subsingleton.elim _ _
    rw [h1]
    refine ⟨fun _ => ⟨Submonoid.one_mem _, ?_⟩, fun _ => one_mem_simples 0⟩
    have h2 : BraidGroup.toPerm 0 1 = 1 := map_one _
    have h3 : BraidGroup.exponentSum 0 1 = 1 := map_one _
    rw [h2, h3, invCount_one]
    rfl
  · exact mem_simples_iff_invCount_succ m

/-- The square of an Artin generator is not a simple element: its two strands cross twice. -/
theorem σ_mul_σ_notMem_simples {n : ℕ} (i : Fin (n - 1)) :
    BraidGroup.σ i * BraidGroup.σ i ∉
      Garside.simples (Set.range (BraidGroup.σ (n := n))) (garside n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.isLt; omega⟩
  intro h
  have h1 := ((mem_simples_iff_invCount_succ m).1 h).2
  rw [BraidGroup.toAdd_exponentSum_mul, BraidGroup.toAdd_exponentSum_σ, map_mul] at h1
  have h2 : BraidGroup.toPerm (m + 1) (BraidGroup.σ (n := m + 1) i) *
      BraidGroup.toPerm (m + 1) (BraidGroup.σ (n := m + 1) i) = 1 := by
    have h3 := (garsideSystem_positive m).perm_gen i
    change BraidGroup.toPerm (m + 1) (BraidGroup.σ (n := m + 1) i) = _ at h3
    rw [h3, adjSwap_mul_self]
  rw [h2, invCount_one] at h1
  norm_num at h1

/-- There are `(m + 1)!` simple elements in the braid group on `m + 1` strands. -/
theorem ncard_simples_succ :
    (Garside.simples (Set.range (BraidGroup.σ (n := m + 1))) (garside (m + 1))).ncard =
      (m + 1).factorial := by
  have himage : Garside.simples (Set.range (BraidGroup.σ (n := m + 1))) (garside (m + 1)) =
      Subtype.val '' {x : positiveSubmonoid (m + 1) | x ∣ fundamental (posGen m)} := by
    ext A
    constructor
    · intro hA
      exact ⟨⟨A, hA.1⟩, (coe_mem_simples_iff m ⟨A, hA.1⟩).1 hA, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact (coe_mem_simples_iff m x).2 hx
  rw [himage, Set.ncard_image_of_injective _ Subtype.val_injective, ← Nat.card_coe_set_eq]
  exact (garsideSystem_positive m).toBraidSystem.card_dvd_fundamental

/-- On `m + 1` strands a simple element is determined by its permutation. -/
theorem toPerm_injOn_simples_succ :
    Set.InjOn (BraidGroup.toPerm (m + 1))
      (Garside.simples (Set.range (BraidGroup.σ (n := m + 1))) (garside (m + 1))) := by
  have hsys := (garsideSystem_positive m).toBraidSystem
  intro A hA B hB hAB
  obtain ⟨v, hv⟩ := hsys.dvd_fundamental_iff.1 ((coe_mem_simples_iff m ⟨A, hA.1⟩).1 hA)
  obtain ⟨w, hw⟩ := hsys.dvd_fundamental_iff.1 ((coe_mem_simples_iff m ⟨B, hB.1⟩).1 hB)
  have h1 : posPerm m ⟨A, hA.1⟩ = posPerm m ⟨B, hB.1⟩ := hAB
  rw [← hv, ← hw, hsys.perm_permBraid, hsys.perm_permBraid] at h1
  have h2 : (⟨A, hA.1⟩ : positiveSubmonoid (m + 1)) = ⟨B, hB.1⟩ := by rw [← hv, ← hw, h1]
  exact congrArg Subtype.val h2

/-- On `m + 1` strands every permutation is the permutation of a simple element. -/
theorem exists_mem_simples_toPerm_eq_succ (v : Equiv.Perm (Fin (m + 1))) :
    ∃ A ∈ Garside.simples (Set.range (BraidGroup.σ (n := m + 1))) (garside (m + 1)),
      BraidGroup.toPerm (m + 1) A = v := by
  have hsys := (garsideSystem_positive m).toBraidSystem
  refine ⟨(permBraid (posGen m) v : positiveSubmonoid (m + 1)),
    (coe_mem_simples_iff m _).2 (hsys.dvd_fundamental_iff.2 ⟨v, rfl⟩), ?_⟩
  exact hsys.perm_permBraid v

end Simples

/-- There are `n!` simple elements in the braid group on `n` strands. -/
theorem ncard_simples (n : ℕ) :
    (Garside.simples (Set.range (BraidGroup.σ (n := n))) (garside n)).ncard = n.factorial := by
  rcases n with _ | m
  · have hsub := BraidGroup.subsingleton_of_le_one (n := 0) (by norm_num)
    have h1 : Garside.simples (Set.range (BraidGroup.σ (n := 0))) (garside 0) = {1} := by
      ext A
      rw [Subsingleton.elim A 1]
      exact ⟨fun _ => rfl, fun _ => one_mem_simples 0⟩
    rw [h1, Set.ncard_singleton]
    rfl
  · exact ncard_simples_succ m

/-- A simple element is determined by its permutation. -/
theorem toPerm_injOn_simples (n : ℕ) :
    Set.InjOn (BraidGroup.toPerm n)
      (Garside.simples (Set.range (BraidGroup.σ (n := n))) (garside n)) := by
  rcases n with _ | m
  · have hsub := BraidGroup.subsingleton_of_le_one (n := 0) (by norm_num)
    intro A _ B _ _
    exact Subsingleton.elim _ _
  · exact toPerm_injOn_simples_succ m

/-- Every permutation is the permutation of a simple element. -/
theorem exists_mem_simples_toPerm_eq {n : ℕ} (v : Equiv.Perm (Fin n)) :
    ∃ A ∈ Garside.simples (Set.range (BraidGroup.σ (n := n))) (garside n),
      BraidGroup.toPerm n A = v := by
  rcases n with _ | m
  · exact ⟨1, one_mem_simples 0, Subsingleton.elim _ _⟩
  · exact exists_mem_simples_toPerm_eq_succ m v

variable {n : ℕ}

/-! ### Exponent sums -/

/-- A braid of negative exponent sum is not positive. -/
theorem notMem_positiveSubmonoid_of_exponentSum_neg {x : BraidGroup n}
    (hx : Multiplicative.toAdd (BraidGroup.exponentSum n x) < 0) : x ∉ positiveSubmonoid n :=
  fun h => absurd (toAdd_exponentSum_nonneg h) (not_le.2 hx)

/-- On at least two strands the exponent sum of the Garside element is positive. -/
theorem one_le_toAdd_exponentSum_garside (hn : 2 ≤ n) :
    1 ≤ Multiplicative.toAdd (BraidGroup.exponentSum n (garside n)) := by
  rw [toAdd_exponentSum_garside]
  have h3 : 1 ≤ n * (n - 1) / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have h4 : 2 * 1 ≤ n * (n - 1) := Nat.mul_le_mul hn (by omega)
    omega
  exact_mod_cast h3

/-- On at least three strands the exponent sum of the Garside element is at least three. -/
theorem three_le_toAdd_exponentSum_garside (hn : 3 ≤ n) :
    3 ≤ Multiplicative.toAdd (BraidGroup.exponentSum n (garside n)) := by
  rw [toAdd_exponentSum_garside]
  have h3 : 3 ≤ n * (n - 1) / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have h4 : 3 * 2 ≤ n * (n - 1) := Nat.mul_le_mul hn (by omega)
    omega
  exact_mod_cast h3

/-- The exponent sum of an integral power of the Garside element. -/
theorem toAdd_exponentSum_garside_zpow (n : ℕ) (k : ℤ) :
    Multiplicative.toAdd (BraidGroup.exponentSum n (garside n ^ k)) =
      k * Multiplicative.toAdd (BraidGroup.exponentSum n (garside n)) := by
  rw [map_zpow, toAdd_zpow, smul_eq_mul]

/-! ### The word length -/

/-- The positive word length of an Artin generator is `1`. -/
theorem positiveLength_σ (i : Fin (n - 1)) :
    Garside.positiveLength (Set.range (BraidGroup.σ (n := n))) (BraidGroup.σ i) = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.isLt; omega⟩
  exact (positiveLength_coe m (posGen m i)).trans ((garsideSystem_positive m).len_gen i)

/-- The positive word length of a positive braid is its exponent sum. -/
theorem natCast_positiveLength_of_mem {x : BraidGroup n} (hx : x ∈ positiveSubmonoid n) :
    (Garside.positiveLength (Set.range (BraidGroup.σ (n := n))) x : ℤ) =
      Multiplicative.toAdd (BraidGroup.exponentSum n x) := by
  obtain ⟨w, rfl⟩ := mem_positiveSubmonoid_iff_exists_list.1 hx
  have hset : {k : ℕ | ∃ l : List (BraidGroup n), l.length = k ∧
      (∀ y ∈ l, y ∈ Set.range (BraidGroup.σ (n := n))) ∧
        l.prod = (w.map BraidGroup.σ).prod} = {w.length} := by
    ext k
    constructor
    · rintro ⟨l, rfl, hl, hp⟩
      have h1 := toAdd_exponentSum_list_prod l hl
      rw [hp, toAdd_exponentSum_prod_map_σ] at h1
      exact Set.mem_singleton_iff.2 (by exact_mod_cast h1.symm)
    · intro hk
      refine ⟨w.map BraidGroup.σ, by rw [Set.mem_singleton_iff.1 hk, List.length_map], ?_, rfl⟩
      intro y hy
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
      exact Set.mem_range_self i
  unfold Garside.positiveLength
  rw [hset, csInf_singleton, toAdd_exponentSum_prod_map_σ]

/-- The positive word length of the Garside element on `n` strands is `n * (n - 1) / 2`. -/
theorem positiveLength_garside (n : ℕ) :
    Garside.positiveLength (Set.range (BraidGroup.σ (n := n))) (garside n) = n * (n - 1) / 2 := by
  have h := natCast_positiveLength_of_mem (garside_mem_positiveSubmonoid n)
  rw [toAdd_exponentSum_garside] at h
  exact_mod_cast h

/-- The positive word length of a braid that is not positive is `0`, by convention. -/
theorem positiveLength_of_notMem {x : BraidGroup n} (hx : x ∉ positiveSubmonoid n) :
    Garside.positiveLength (Set.range (BraidGroup.σ (n := n))) x = 0 := by
  have hset : {k : ℕ | ∃ l : List (BraidGroup n), l.length = k ∧
      (∀ y ∈ l, y ∈ Set.range (BraidGroup.σ (n := n))) ∧ l.prod = x} = ∅ := by
    ext k
    constructor
    · rintro ⟨l, -, hl, rfl⟩
      exact absurd (Submonoid.list_prod_mem _ fun y hy => Submonoid.subset_closure (hl y hy)) hx
    · intro hk
      exact absurd hk (Set.notMem_empty k)
  unfold Garside.positiveLength
  rw [hset, Nat.sInf_empty]

/-- The positive word length of the inverse of an Artin generator is `0`, by convention. -/
theorem positiveLength_σ_inv (i : Fin (n - 1)) :
    Garside.positiveLength (Set.range (BraidGroup.σ (n := n))) (BraidGroup.σ i)⁻¹ = 0 :=
  positiveLength_of_notMem (σ_inv_notMem_positiveSubmonoid i)

/-! ### Infimum and supremum -/

/-- The infimum of a braid is `r` when `Δ ^ r` is a prefix of it and `Δ ^ (r + 1)` is not. -/
theorem inf_eq_of_mem_of_notMem (hn : 2 ≤ n) {W : BraidGroup n} {r : ℤ}
    (h1 : (garside n ^ r)⁻¹ * W ∈ positiveSubmonoid n)
    (h2 : (garside n ^ (r + 1))⁻¹ * W ∉ positiveSubmonoid n) :
    Garside.inf (Set.range (BraidGroup.σ (n := n))) (garside n) W = r := by
  have h := summitHyp n hn
  have h3 : r ≤ Garside.inf (Set.range (BraidGroup.σ (n := n))) (garside n) W :=
    h.le_inf_iff.2 h1
  have h4 : ¬ r + 1 ≤ Garside.inf (Set.range (BraidGroup.σ (n := n))) (garside n) W :=
    fun h5 => h2 (h.le_inf_iff.1 h5)
  omega

/-- The supremum of a braid is `s` when it is a prefix of `Δ ^ s` and not of `Δ ^ (s - 1)`. -/
theorem sup_eq_of_mem_of_notMem (hn : 2 ≤ n) {W : BraidGroup n} {s : ℤ}
    (h1 : W⁻¹ * garside n ^ s ∈ positiveSubmonoid n)
    (h2 : W⁻¹ * garside n ^ (s - 1) ∉ positiveSubmonoid n) :
    Garside.sup (Set.range (BraidGroup.σ (n := n))) (garside n) W = s := by
  have h := summitHyp n hn
  have h3 : Garside.sup (Set.range (BraidGroup.σ (n := n))) (garside n) W ≤ s :=
    h.sup_le_iff.2 h1
  have h4 : ¬ Garside.sup (Set.range (BraidGroup.σ (n := n))) (garside n) W ≤ s - 1 :=
    fun h5 => h2 (h.sup_le_iff.1 h5)
  omega

/-- The infimum of `Δ ^ k` is `k`. -/
theorem inf_garside_zpow (hn : 2 ≤ n) (k : ℤ) :
    Garside.inf (Set.range (BraidGroup.σ (n := n))) (garside n) (garside n ^ k) = k := by
  refine inf_eq_of_mem_of_notMem hn (by rw [inv_mul_cancel]; exact Submonoid.one_mem _) ?_
  apply notMem_positiveSubmonoid_of_exponentSum_neg
  have h1 := one_le_toAdd_exponentSum_garside hn
  rw [BraidGroup.toAdd_exponentSum_mul, BraidGroup.toAdd_exponentSum_inv,
    toAdd_exponentSum_garside_zpow, toAdd_exponentSum_garside_zpow]
  linarith

/-- The supremum of `Δ ^ k` is `k`. -/
theorem sup_garside_zpow (hn : 2 ≤ n) (k : ℤ) :
    Garside.sup (Set.range (BraidGroup.σ (n := n))) (garside n) (garside n ^ k) = k := by
  refine sup_eq_of_mem_of_notMem hn (by rw [inv_mul_cancel]; exact Submonoid.one_mem _) ?_
  apply notMem_positiveSubmonoid_of_exponentSum_neg
  have h1 := one_le_toAdd_exponentSum_garside hn
  rw [BraidGroup.toAdd_exponentSum_mul, BraidGroup.toAdd_exponentSum_inv,
    toAdd_exponentSum_garside_zpow, toAdd_exponentSum_garside_zpow]
  linarith

/-- Multiplying on the left by `Δ ^ k` raises the infimum by `k`. -/
theorem inf_garside_zpow_mul (hn : 2 ≤ n) (k : ℤ) (W : BraidGroup n) :
    Garside.inf (Set.range (BraidGroup.σ (n := n))) (garside n) (garside n ^ k * W) =
      k + Garside.inf (Set.range (BraidGroup.σ (n := n))) (garside n) W := by
  have h := summitHyp n hn
  have key : ∀ r : ℤ, (garside n ^ r)⁻¹ * (garside n ^ k * W) = (garside n ^ (r - k))⁻¹ * W := by
    intro r
    have h0 : (garside n ^ r)⁻¹ * garside n ^ k = (garside n ^ (r - k))⁻¹ := by
      rw [← zpow_neg, ← zpow_add, ← zpow_neg]
      congr 1
      ring
    rw [← mul_assoc, h0]
  have h1 : Garside.inf (Set.range (BraidGroup.σ (n := n))) (garside n) (garside n ^ k * W) - k ≤
      Garside.inf (Set.range (BraidGroup.σ (n := n))) (garside n) W := by
    rw [h.le_inf_iff, ← key]
    exact h.inf_mem _
  have h2 : k + Garside.inf (Set.range (BraidGroup.σ (n := n))) (garside n) W ≤
      Garside.inf (Set.range (BraidGroup.σ (n := n))) (garside n) (garside n ^ k * W) := by
    rw [h.le_inf_iff, key, add_sub_cancel_left]
    exact h.inf_mem _
  omega

/-- On at least three strands the infimum of an Artin generator is `0`. -/
theorem inf_σ (hn : 3 ≤ n) (i : Fin (n - 1)) :
    Garside.inf (Set.range (BraidGroup.σ (n := n))) (garside n) (BraidGroup.σ i) = 0 := by
  refine inf_eq_of_mem_of_notMem (by omega) ?_ ?_
  · rw [zpow_zero, inv_one, one_mul]
    exact σ_mem_positiveSubmonoid i
  · apply notMem_positiveSubmonoid_of_exponentSum_neg
    have h1 := three_le_toAdd_exponentSum_garside hn
    rw [BraidGroup.toAdd_exponentSum_mul, BraidGroup.toAdd_exponentSum_inv,
      toAdd_exponentSum_garside_zpow, BraidGroup.toAdd_exponentSum_σ]
    linarith

/-- The supremum of an Artin generator is `1`. -/
theorem sup_σ (hn : 2 ≤ n) (i : Fin (n - 1)) :
    Garside.sup (Set.range (BraidGroup.σ (n := n))) (garside n) (BraidGroup.σ i) = 1 := by
  refine sup_eq_of_mem_of_notMem hn ?_ ?_
  · rw [zpow_one]
    obtain ⟨r, hr, h⟩ := exists_garside_eq_σ_mul i
    rw [h, inv_mul_cancel_left]
    exact hr
  · rw [sub_self, zpow_zero, mul_one]
    exact σ_inv_notMem_positiveSubmonoid i

/-- The infimum of the inverse of an Artin generator is `-1`. -/
theorem inf_σ_inv (hn : 2 ≤ n) (i : Fin (n - 1)) :
    Garside.inf (Set.range (BraidGroup.σ (n := n))) (garside n) (BraidGroup.σ i)⁻¹ = -1 := by
  refine inf_eq_of_mem_of_notMem hn ?_ ?_
  · rw [zpow_neg, zpow_one, inv_inv]
    obtain ⟨l, hl, h⟩ := exists_garside_eq_mul_σ i
    rw [h, mul_inv_cancel_right]
    exact hl
  · rw [neg_add_cancel, zpow_zero, inv_one, one_mul]
    exact σ_inv_notMem_positiveSubmonoid i

/-- On at least three strands the supremum of the inverse of an Artin generator is `0`. -/
theorem sup_σ_inv (hn : 3 ≤ n) (i : Fin (n - 1)) :
    Garside.sup (Set.range (BraidGroup.σ (n := n))) (garside n) (BraidGroup.σ i)⁻¹ = 0 := by
  refine sup_eq_of_mem_of_notMem (by omega) ?_ ?_
  · rw [zpow_zero, mul_one, inv_inv]
    exact σ_mem_positiveSubmonoid i
  · apply notMem_positiveSubmonoid_of_exponentSum_neg
    have h1 := three_le_toAdd_exponentSum_garside hn
    rw [BraidGroup.toAdd_exponentSum_mul, BraidGroup.toAdd_exponentSum_inv,
      BraidGroup.toAdd_exponentSum_inv, toAdd_exponentSum_garside_zpow,
      BraidGroup.toAdd_exponentSum_σ]
    linarith

/-- On at least three strands the infimum of the square of an Artin generator is `0`. -/
theorem inf_σ_mul_σ (hn : 3 ≤ n) (i : Fin (n - 1)) :
    Garside.inf (Set.range (BraidGroup.σ (n := n))) (garside n)
      (BraidGroup.σ i * BraidGroup.σ i) = 0 := by
  refine inf_eq_of_mem_of_notMem (by omega) ?_ ?_
  · rw [zpow_zero, inv_one, one_mul]
    exact Submonoid.mul_mem _ (σ_mem_positiveSubmonoid i) (σ_mem_positiveSubmonoid i)
  · apply notMem_positiveSubmonoid_of_exponentSum_neg
    have h1 := three_le_toAdd_exponentSum_garside hn
    rw [BraidGroup.toAdd_exponentSum_mul, BraidGroup.toAdd_exponentSum_inv,
      toAdd_exponentSum_garside_zpow, BraidGroup.toAdd_exponentSum_mul,
      BraidGroup.toAdd_exponentSum_σ]
    linarith

/-- The supremum of the square of an Artin generator is `2`. -/
theorem sup_σ_mul_σ (hn : 2 ≤ n) (i : Fin (n - 1)) :
    Garside.sup (Set.range (BraidGroup.σ (n := n))) (garside n)
      (BraidGroup.σ i * BraidGroup.σ i) = 2 := by
  have h := summitHyp n hn
  refine sup_eq_of_mem_of_notMem hn ?_ ?_
  · obtain ⟨r, hr, hΔ⟩ := exists_garside_eq_σ_mul i
    have h1 : (BraidGroup.σ i * BraidGroup.σ i)⁻¹ * garside n ^ (2 : ℤ) =
        r * ((garside n)⁻¹ * r * garside n) := by
      have h2 : r = (BraidGroup.σ i)⁻¹ * garside n := by rw [hΔ, inv_mul_cancel_left]
      rw [h2, zpow_two]
      group
    rw [h1]
    exact Submonoid.mul_mem _ hr (h.conj_mem hr)
  · intro h1
    refine σ_mul_σ_notMem_simples i
      ⟨Submonoid.mul_mem _ (σ_mem_positiveSubmonoid i) (σ_mem_positiveSubmonoid i), ?_⟩
    have h2 : (2 : ℤ) - 1 = 1 := by norm_num
    rw [h2, zpow_one] at h1
    exact h1

/-! ### Canonical length -/

/-- The canonical length of `Δ ^ k` is `0`. -/
theorem canonicalLength_garside_zpow (hn : 2 ≤ n) (k : ℤ) :
    Garside.canonicalLength (Set.range (BraidGroup.σ (n := n))) (garside n) (garside n ^ k) =
      0 := by
  have h := (summitHyp n hn).canonicalLength_eq (garside n ^ k)
  rw [inf_garside_zpow hn, sup_garside_zpow hn, sub_self] at h
  exact_mod_cast h

/-- On at least three strands the canonical length of an Artin generator is `1`. -/
theorem canonicalLength_σ (hn : 3 ≤ n) (i : Fin (n - 1)) :
    Garside.canonicalLength (Set.range (BraidGroup.σ (n := n))) (garside n) (BraidGroup.σ i) =
      1 := by
  have h := (summitHyp n (by omega)).canonicalLength_eq (BraidGroup.σ i)
  rw [inf_σ hn, sup_σ (by omega), sub_zero] at h
  exact_mod_cast h

/-- On at least three strands the canonical length of the square of an Artin generator is
`2`. -/
theorem canonicalLength_σ_mul_σ (hn : 3 ≤ n) (i : Fin (n - 1)) :
    Garside.canonicalLength (Set.range (BraidGroup.σ (n := n))) (garside n)
      (BraidGroup.σ i * BraidGroup.σ i) = 2 := by
  have h := (summitHyp n (by omega)).canonicalLength_eq (BraidGroup.σ i * BraidGroup.σ i)
  rw [inf_σ_mul_σ hn, sup_σ_mul_σ (by omega), sub_zero] at h
  exact_mod_cast h

/-! ### Super summit sets -/

/-- The super summit set of `Δ ^ k` consists of `Δ ^ k` alone. -/
theorem superSummitSet_garside_zpow (hn : 2 ≤ n) (k : ℤ) :
    Garside.superSummitSet (Set.range (BraidGroup.σ (n := n))) (garside n) (garside n ^ k) =
      {garside n ^ k} := by
  have h := summitHyp n hn
  have hΔ := one_le_toAdd_exponentSum_garside hn
  have hconj : ∀ V : BraidGroup n, IsConj (garside n ^ k) V →
      Multiplicative.toAdd (BraidGroup.exponentSum n V) =
        k * Multiplicative.toAdd (BraidGroup.exponentSum n (garside n)) := by
    intro V hV
    rw [← toAdd_exponentSum_garside_zpow]
    exact h.len_eq_of_isConj hV
  ext V
  constructor
  · rintro ⟨hV, hinf, -⟩
    have h1 := hinf (garside n ^ k) (IsConj.refl _)
    rw [inf_garside_zpow hn, h.le_inf_iff] at h1
    have h2 : Multiplicative.toAdd
        (BraidGroup.exponentSum n ((garside n ^ k)⁻¹ * V)) = 0 := by
      rw [BraidGroup.toAdd_exponentSum_mul, BraidGroup.toAdd_exponentSum_inv, hconj V hV,
        toAdd_exponentSum_garside_zpow]
      ring
    have h3 := eq_one_of_mem_of_exponentSum_eq_one h1 (Multiplicative.toAdd.injective h2)
    exact Set.mem_singleton_iff.2 (inv_mul_eq_one.1 h3).symm
  · intro hV
    rw [Set.mem_singleton_iff.1 hV]
    refine ⟨IsConj.refl _, fun V' hV' => ?_, fun V' hV' => ?_⟩
    · rw [inf_garside_zpow hn]
      have h1 := toAdd_exponentSum_nonneg (h.inf_mem V')
      rw [BraidGroup.toAdd_exponentSum_mul, BraidGroup.toAdd_exponentSum_inv, hconj V' hV',
        toAdd_exponentSum_garside_zpow] at h1
      by_contra hlt
      nlinarith
    · rw [sup_garside_zpow hn]
      have h1 := toAdd_exponentSum_nonneg (h.sup_mem V')
      rw [BraidGroup.toAdd_exponentSum_mul, BraidGroup.toAdd_exponentSum_inv, hconj V' hV',
        toAdd_exponentSum_garside_zpow] at h1
      by_contra hlt
      nlinarith

/-! ### Left-weighted pairs and left-canonical forms -/

/-- The pair formed by an Artin generator taken twice is left-weighted. -/
theorem isLeftWeighted_σ_σ (i : Fin (n - 1)) :
    Garside.IsLeftWeighted (Set.range (BraidGroup.σ (n := n))) (garside n) (BraidGroup.σ i)
      (BraidGroup.σ i) := by
  refine ((summitHyp n (by have := i.isLt; omega)).isLeftWeighted_iff_forall_positiveLength_le
    (σ_mem_simples i) (σ_mem_simples i)).2 ?_
  intro A' B' hA' hB' heq
  rw [positiveLength_σ]
  have h1 := natCast_positiveLength_of_mem hA'.1
  have h2 := toAdd_exponentSum_nonneg hB'.1
  have h3 := congrArg (fun x => Multiplicative.toAdd (BraidGroup.exponentSum n x)) heq
  simp only [BraidGroup.toAdd_exponentSum_mul, BraidGroup.toAdd_exponentSum_σ] at h3
  by_contra hlt
  have h4 : Multiplicative.toAdd (BraidGroup.exponentSum n B') = 0 := by omega
  have h5 : B' = 1 := eq_one_of_mem_of_exponentSum_eq_one hB'.1 (Multiplicative.toAdd.injective h4)
  rw [h5, mul_one] at heq
  rw [heq] at hA'
  exact σ_mul_σ_notMem_simples i hA'

/-- The product of two distinct Artin generators is a simple element, on `m + 1` strands. -/
theorem σ_mul_σ_mem_simples_succ (m : ℕ) {i j : Fin m} (hij : i ≠ j) :
    BraidGroup.σ (n := m + 1) i * BraidGroup.σ (n := m + 1) j ∈
      Garside.simples (Set.range (BraidGroup.σ (n := m + 1))) (garside (m + 1)) := by
  rw [mem_simples_iff_invCount]
  refine ⟨Submonoid.mul_mem _ (σ_mem_positiveSubmonoid (n := m + 1) i)
    (σ_mem_positiveSubmonoid (n := m + 1) j), ?_⟩
  have hi : BraidGroup.toPerm (m + 1) (BraidGroup.σ (n := m + 1) i) = adjSwap i :=
    (garsideSystem_positive m).perm_gen i
  have hj : BraidGroup.toPerm (m + 1) (BraidGroup.σ (n := m + 1) j) = adjSwap j :=
    (garsideSystem_positive m).perm_gen j
  have h1 : invCount (adjSwap i * adjSwap j) = invCount (adjSwap i) + 1 := by
    apply invCount_mul_adjSwap_of_lt
    rw [Fin.lt_def, adjSwap_val, adjSwap_val]
    have hne : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    simp only [Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega
  rw [BraidGroup.toAdd_exponentSum_mul, BraidGroup.toAdd_exponentSum_σ (n := m + 1),
    BraidGroup.toAdd_exponentSum_σ (n := m + 1), map_mul, hi, hj, h1, invCount_adjSwap]
  norm_num

/-- The product of two distinct Artin generators is a simple element: its strands cross at
most once. -/
theorem σ_mul_σ_mem_simples {i j : Fin (n - 1)} (hij : i ≠ j) :
    BraidGroup.σ i * BraidGroup.σ j ∈
      Garside.simples (Set.range (BraidGroup.σ (n := n))) (garside n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.isLt; omega⟩
  exact σ_mul_σ_mem_simples_succ m hij

/-- A pair of distinct Artin generators is not left-weighted: their product is a simple
element, longer than the first generator. -/
theorem not_isLeftWeighted_σ_σ {i j : Fin (n - 1)} (hij : i ≠ j) :
    ¬ Garside.IsLeftWeighted (Set.range (BraidGroup.σ (n := n))) (garside n) (BraidGroup.σ i)
      (BraidGroup.σ j) := by
  intro h
  have h1 := ((summitHyp n (by have := i.isLt; omega)).isLeftWeighted_iff_forall_positiveLength_le
    h.1 h.2.1).1 h (BraidGroup.σ i * BraidGroup.σ j) 1 (σ_mul_σ_mem_simples hij)
    (one_mem_simples n) (mul_one _)
  rw [positiveLength_σ] at h1
  have h2 := natCast_positiveLength_of_mem
    (Submonoid.mul_mem _ (σ_mem_positiveSubmonoid i) (σ_mem_positiveSubmonoid j))
  rw [BraidGroup.toAdd_exponentSum_mul, BraidGroup.toAdd_exponentSum_σ,
    BraidGroup.toAdd_exponentSum_σ] at h2
  omega

/-- On at least three strands an Artin generator is not the Garside element. -/
theorem σ_ne_garside (hn : 3 ≤ n) (i : Fin (n - 1)) : BraidGroup.σ i ≠ garside n := by
  intro h
  have h1 := three_le_toAdd_exponentSum_garside hn
  rw [← h, BraidGroup.toAdd_exponentSum_σ] at h1
  norm_num at h1

/-- The left-canonical form of `Δ ^ k` has no factors. -/
theorem isLeftCanonicalForm_garside_zpow (n : ℕ) (k : ℤ) :
    Garside.IsLeftCanonicalForm (Set.range (BraidGroup.σ (n := n))) (garside n) (garside n ^ k)
      k [] :=
  ⟨fun A hA => absurd hA List.not_mem_nil, List.IsChain.nil, by rw [List.prod_nil, mul_one]⟩

/-- On at least three strands an Artin generator is its own left-canonical form. -/
theorem isLeftCanonicalForm_σ (hn : 3 ≤ n) (i : Fin (n - 1)) :
    Garside.IsLeftCanonicalForm (Set.range (BraidGroup.σ (n := n))) (garside n) (BraidGroup.σ i)
      0 [BraidGroup.σ i] := by
  refine ⟨fun A hA => ?_, List.isChain_singleton _, by simp⟩
  rw [List.mem_singleton.1 hA]
  exact ⟨σ_mem_simples i, BraidGroup.σ_ne_one i, σ_ne_garside hn i⟩

/-- On at least three strands the square of an Artin generator has the left-canonical form
with the two factors equal to the generator. -/
theorem isLeftCanonicalForm_σ_mul_σ (hn : 3 ≤ n) (i : Fin (n - 1)) :
    Garside.IsLeftCanonicalForm (Set.range (BraidGroup.σ (n := n))) (garside n)
      (BraidGroup.σ i * BraidGroup.σ i) 0 [BraidGroup.σ i, BraidGroup.σ i] := by
  refine ⟨fun A hA => ?_, ?_, by simp⟩
  · have hA' : A = BraidGroup.σ i := by simpa using hA
    rw [hA']
    exact ⟨σ_mem_simples i, BraidGroup.σ_ne_one i, σ_ne_garside hn i⟩
  · exact List.isChain_cons_cons.2 ⟨isLeftWeighted_σ_σ i, List.isChain_singleton _⟩

end Braid

/-!
## The classical Garside structure: forms of the sources and examples

For the braid group with the Artin generators and the Garside element `Δ`:

* the simple elements are also the positive right divisors of `Δ`
  (`Braid.mem_simples_iff_mul_inv_mem`);
* the infimum is the greatest `r` with `W = Δ ^ r * Z`, the supremum the least `s` with
  `Δ ^ s = W * Z`, for positive `Z` (`Braid.isGreatest_inf`, `Braid.isLeast_sup`); the supremum
  is the opposite of the infimum of the inverse;
* on three strands there are six simple elements (`Braid.simples_three`);
* a pair of simple elements is left-weighted when the left descents of the second permutation
  are right descents of the first (`Braid.isLeftWeighted_of_perm`);
* the left-canonical form of the braid `σ₁σ₃σ₂²σ₁σ₃²σ₂σ₃σ₂` on four strands, the worked example
  of Birman and Brendle (`Braid.isLeftCanonicalForm_four_example`).
-/

open Garside.Perm

namespace Braid

variable {n : ℕ}

/-! ### Simple elements as right divisors -/

/-- The simple elements are also the positive right divisors of the Garside element: a braid
is simple exactly when it is positive and `Δ = B * A` for a positive braid `B`. -/
theorem mem_simples_iff_mul_inv_mem {A : BraidGroup n} :
    A ∈ Garside.simples (Set.range (BraidGroup.σ (n := n))) (garside n) ↔
      A ∈ positiveSubmonoid n ∧ garside n * A⁻¹ ∈ positiveSubmonoid n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hsub := BraidGroup.subsingleton_of_le_one (n := 0) (by norm_num)
    have h1 : A = 1 := Subsingleton.elim _ _
    have h2 : garside 0 * A⁻¹ = 1 := Subsingleton.elim _ _
    rw [h2, h1]
    exact ⟨fun h => ⟨h.1, Submonoid.one_mem _⟩, fun _ => one_mem_simples 0⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hsys := (garsideSystem_positive m).toBraidSystem
    constructor
    · intro hA
      refine ⟨hA.1, ?_⟩
      obtain ⟨c, hc⟩ := hsys.dvd_fundamental_iff_exists_mul_eq.1
        ((coe_mem_simples_iff m ⟨A, hA.1⟩).1 hA)
      have h2 := congrArg Subtype.val hc
      rw [Submonoid.coe_mul, fundamental_posGen] at h2
      rw [← h2, mul_inv_cancel_right]
      exact c.2
    · rintro ⟨hA, hA'⟩
      refine (coe_mem_simples_iff m ⟨A, hA⟩).2
        (hsys.dvd_fundamental_iff_exists_mul_eq.2 ⟨⟨_, hA'⟩, Subtype.ext ?_⟩)
      rw [Submonoid.coe_mul, fundamental_posGen, inv_mul_cancel_right]

/-! ### Infimum and supremum in the form of the sources -/

/-- The infimum of `W` is the greatest integer `r` such that `W = Δ ^ r * Z` for a positive
braid `Z`. -/
theorem isGreatest_inf (hn : 2 ≤ n) (W : BraidGroup n) :
    IsGreatest {r : ℤ | ∃ Z ∈ positiveSubmonoid n, W = garside n ^ r * Z}
      (Garside.inf (Set.range (BraidGroup.σ : _ → BraidGroup n)) (garside n) W) := by
  have h := summitHyp n hn
  refine ⟨⟨_, h.inf_mem W, by rw [mul_inv_cancel_left]⟩, ?_⟩
  rintro r ⟨Z, hZ, rfl⟩
  rw [h.le_inf_iff, inv_mul_cancel_left]
  exact hZ

/-- The supremum of `W` is the least integer `s` such that `Δ ^ s = W * Z` for a positive
braid `Z`. -/
theorem isLeast_sup (hn : 2 ≤ n) (W : BraidGroup n) :
    IsLeast {s : ℤ | ∃ Z ∈ positiveSubmonoid n, garside n ^ s = W * Z}
      (Garside.sup (Set.range (BraidGroup.σ (n := n))) (garside n) W) := by
  have h := summitHyp n hn
  refine ⟨⟨_, h.sup_mem W, by rw [mul_inv_cancel_left]⟩, ?_⟩
  rintro s ⟨Z, hZ, hs⟩
  rw [h.sup_le_iff, hs, inv_mul_cancel_left]
  exact hZ

/-- The supremum of a braid is the opposite of the infimum of its inverse. -/
theorem sup_eq_neg_inf_inv (hn : 2 ≤ n) (W : BraidGroup n) :
    Garside.sup (Set.range (BraidGroup.σ (n := n))) (garside n) W =
      -Garside.inf (Set.range (BraidGroup.σ (n := n))) (garside n) W⁻¹ := by
  have h := summitHyp n hn
  have key : ∀ s : ℤ, Garside.sup (Set.range (BraidGroup.σ (n := n))) (garside n) W ≤ s ↔
      -s ≤ Garside.inf (Set.range (BraidGroup.σ (n := n))) (garside n) W⁻¹ := by
    intro s
    rw [h.sup_le_iff, h.le_inf_iff, zpow_neg, inv_inv]
    constructor
    · intro hm
      have h1 := h.zpow_conj_mem s hm
      rwa [mul_assoc, mul_assoc, mul_inv_cancel, mul_one] at h1
    · intro hm
      have h1 := h.zpow_conj_mem (-s) hm
      rwa [zpow_neg, inv_inv, ← mul_assoc, inv_mul_cancel, one_mul] at h1
  have h1 := (key _).1 le_rfl
  have h2 := (key (-Garside.inf (Set.range (BraidGroup.σ (n := n))) (garside n) W⁻¹)).2
    (by rw [neg_neg])
  omega

/-! ### Three strands -/

/-- Every permutation of three points is one of the six products of the two adjacent
transpositions. -/
theorem perm_three_cases (v : Equiv.Perm (Fin 3)) :
    v = 1 ∨ v = Equiv.swap 0 1 ∨ v = Equiv.swap 1 2 ∨ v = Equiv.swap 0 1 * Equiv.swap 1 2 ∨
      v = Equiv.swap 1 2 * Equiv.swap 0 1 ∨ v = Fin.revPerm := by
  revert v
  decide

/-- On three strands there are six simple elements: `1`, the two generators, their two
products and the Garside element. -/
theorem simples_three :
    Garside.simples (Set.range (BraidGroup.σ (n := 3))) (garside 3) =
      {1, BraidGroup.σ 0, BraidGroup.σ 1, BraidGroup.σ 0 * BraidGroup.σ 1,
        BraidGroup.σ 1 * BraidGroup.σ 0, garside 3} := by
  have h0 : BraidGroup.toPerm 3 (BraidGroup.σ 0) = Equiv.swap 0 1 :=
    BraidGroup.toPerm_σ_eq_swap _
  have h1 : BraidGroup.toPerm 3 (BraidGroup.σ 1) = Equiv.swap 1 2 :=
    BraidGroup.toPerm_σ_eq_swap _
  have h01 : (0 : Fin (3 - 1)) ≠ 1 := by decide
  ext A
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hA
    have hinj := toPerm_injOn_simples 3
    rcases perm_three_cases (BraidGroup.toPerm 3 A) with h | h | h | h | h | h
    · exact Or.inl (hinj hA (one_mem_simples 3) (by rw [h, map_one]))
    · exact Or.inr (Or.inl (hinj hA (σ_mem_simples _) (by rw [h, h0])))
    · exact Or.inr (Or.inr (Or.inl (hinj hA (σ_mem_simples _) (by rw [h, h1]))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        (hinj hA (σ_mul_σ_mem_simples h01) (by rw [h, map_mul, h0, h1])))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (hinj hA (σ_mul_σ_mem_simples h01.symm) (by rw [h, map_mul, h0, h1]))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (hinj hA (garside_mem_simples 3) (by rw [h, toPerm_garside]))))))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact one_mem_simples 3
    · exact σ_mem_simples _
    · exact σ_mem_simples _
    · exact σ_mul_σ_mem_simples h01
    · exact σ_mul_σ_mem_simples h01.symm
    · exact garside_mem_simples 3

/-! ### Positive braids of exponent sum one -/

/-- A positive braid of exponent sum `1` is an Artin generator. -/
theorem mem_range_σ_of_exponentSum_eq_one {x : BraidGroup n} (hx : x ∈ positiveSubmonoid n)
    (h : Multiplicative.toAdd (BraidGroup.exponentSum n x) = 1) :
    x ∈ Set.range (BraidGroup.σ (n := n)) := by
  obtain ⟨w, rfl⟩ := mem_positiveSubmonoid_iff_exists_list.1 hx
  rw [toAdd_exponentSum_prod_map_σ] at h
  have hw : w.length = 1 := by exact_mod_cast h
  obtain ⟨j, rfl⟩ := List.length_eq_one_iff.1 hw
  exact ⟨j, by simp⟩

/-! ### A criterion for left-weighted pairs -/

/-- The criterion of ElRifai and Morton: a pair of simple elements is left-weighted as soon as
every left descent of the permutation of the second factor is a right descent of the
permutation of the first. -/
theorem isLeftWeighted_of_perm (m : ℕ) {A B : BraidGroup (m + 1)}
    (hA : A ∈ Garside.simples (Set.range (BraidGroup.σ (n := m + 1))) (garside (m + 1)))
    (hB : B ∈ Garside.simples (Set.range (BraidGroup.σ (n := m + 1))) (garside (m + 1)))
    (hperm : ∀ j : Fin m,
      (BraidGroup.toPerm (m + 1) B)⁻¹ j.succ < (BraidGroup.toPerm (m + 1) B)⁻¹ j.castSucc →
        BraidGroup.toPerm (m + 1) A j.succ < BraidGroup.toPerm (m + 1) A j.castSucc) :
    Garside.IsLeftWeighted (Set.range (BraidGroup.σ (n := m + 1))) (garside (m + 1)) A B := by
  have hsys := garsideSystem_positive m
  have hgcd := hsys.isGcd_mul_of_perm (a := ⟨A, hA.1⟩) (b := ⟨B, hB.1⟩)
    ((coe_mem_simples_iff m _).1 hA) ((coe_mem_simples_iff m _).1 hB) hperm
  refine ⟨hA, hB, fun A' hA' hdiv => ?_⟩
  have h1 : (⟨A', hA'.1⟩ : positiveSubmonoid (m + 1)) ∣ ⟨A, hA.1⟩ :=
    hgcd.2.2 _ ⟨⟨A'⁻¹ * (A * B), hdiv⟩, Subtype.ext (mul_inv_cancel_left A' (A * B)).symm⟩
      ((coe_mem_simples_iff m _).1 hA')
  obtain ⟨D, hD⟩ := h1
  have e : A = A' * D := congrArg Subtype.val hD
  have e' : A'⁻¹ * A = D := by rw [e, inv_mul_cancel_left]
  rw [e']
  exact D.2

/-! ### The worked example on four strands -/

/-- In a monoid with elements `a`, `b`, `c` such that `a`, `b` and `b`, `c` satisfy the braid
relation, the word `a c b b a c c b c b` equals `(a c b a) (b a c b) b b`. -/
theorem mul_eq_of_braid_relations {M : Type*} [Monoid M] (a b c : M)
    (hab : a * b * a = b * a * b) (hbc : b * c * b = c * b * c) :
    a * c * b * b * a * c * c * b * c * b = a * c * b * a * (b * a * c * b) * b * b := by
  have h1 : ∀ x : M, c * (b * (c * x)) = b * (c * (b * x)) := fun x => by
    rw [← mul_assoc, ← mul_assoc, ← hbc, mul_assoc, mul_assoc]
  have h2 : ∀ x : M, b * (a * (b * x)) = a * (b * (a * x)) := fun x => by
    rw [← mul_assoc, ← mul_assoc, ← hab, mul_assoc, mul_assoc]
  simp only [mul_assoc]
  rw [h1 b, h1 (b * b), h2 (c * (b * (b * b)))]

/-- The permutations of the three Artin generators on four strands. -/
theorem toPerm_four_σ :
    BraidGroup.toPerm 4 (BraidGroup.σ 0) = Equiv.swap 0 1 ∧
      BraidGroup.toPerm 4 (BraidGroup.σ 1) = Equiv.swap 1 2 ∧
      BraidGroup.toPerm 4 (BraidGroup.σ 2) = Equiv.swap 2 3 :=
  ⟨BraidGroup.toPerm_σ_eq_swap _, BraidGroup.toPerm_σ_eq_swap _, BraidGroup.toPerm_σ_eq_swap _⟩

/-- The permutation of the braid `σ 0 * σ 2 * σ 1 * σ 0` on four strands. -/
theorem toPerm_four_first :
    BraidGroup.toPerm 4 (BraidGroup.σ 0 * BraidGroup.σ 2 * BraidGroup.σ 1 * BraidGroup.σ 0) =
      Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 1 2 * Equiv.swap 0 1 := by
  obtain ⟨h0, h1, h2⟩ := toPerm_four_σ
  rw [map_mul, map_mul, map_mul, h0, h1, h2]

/-- The permutation of the braid `σ 1 * σ 0 * σ 2 * σ 1` on four strands. -/
theorem toPerm_four_second :
    BraidGroup.toPerm 4 (BraidGroup.σ 1 * BraidGroup.σ 0 * BraidGroup.σ 2 * BraidGroup.σ 1) =
      Equiv.swap 1 2 * Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 1 2 := by
  obtain ⟨h0, h1, h2⟩ := toPerm_four_σ
  rw [map_mul, map_mul, map_mul, h0, h1, h2]

/-- On four strands the braid `σ 0 * σ 2 * σ 1 * σ 0` is a simple element. -/
theorem four_first_mem_simples :
    BraidGroup.σ 0 * BraidGroup.σ 2 * BraidGroup.σ 1 * BraidGroup.σ 0 ∈
      Garside.simples (Set.range (BraidGroup.σ (n := 4))) (garside 4) := by
  refine mem_simples_iff_invCount.2 ⟨?_, ?_⟩
  · exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _
      (σ_mem_positiveSubmonoid _) (σ_mem_positiveSubmonoid _)) (σ_mem_positiveSubmonoid _))
      (σ_mem_positiveSubmonoid _)
  · have hv : invCount (Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 1 2 * Equiv.swap 0 1 :
        Equiv.Perm (Fin 4)) = 4 := by decide
    rw [toPerm_four_first, hv]
    simp only [BraidGroup.toAdd_exponentSum_mul, BraidGroup.toAdd_exponentSum_σ]
    norm_num

/-- On four strands the braid `σ 1 * σ 0 * σ 2 * σ 1` is a simple element. -/
theorem four_second_mem_simples :
    BraidGroup.σ 1 * BraidGroup.σ 0 * BraidGroup.σ 2 * BraidGroup.σ 1 ∈
      Garside.simples (Set.range (BraidGroup.σ (n := 4))) (garside 4) := by
  refine mem_simples_iff_invCount.2 ⟨?_, ?_⟩
  · exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _
      (σ_mem_positiveSubmonoid _) (σ_mem_positiveSubmonoid _)) (σ_mem_positiveSubmonoid _))
      (σ_mem_positiveSubmonoid _)
  · have hv : invCount (Equiv.swap 1 2 * Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 1 2 :
        Equiv.Perm (Fin 4)) = 4 := by decide
    rw [toPerm_four_second, hv]
    simp only [BraidGroup.toAdd_exponentSum_mul, BraidGroup.toAdd_exponentSum_σ]
    norm_num

/-- On four strands the pair `(σ 0 * σ 2 * σ 1 * σ 0, σ 1 * σ 0 * σ 2 * σ 1)` is
left-weighted. -/
theorem four_first_second_isLeftWeighted :
    Garside.IsLeftWeighted (Set.range (BraidGroup.σ (n := 4))) (garside 4)
      (BraidGroup.σ 0 * BraidGroup.σ 2 * BraidGroup.σ 1 * BraidGroup.σ 0)
      (BraidGroup.σ 1 * BraidGroup.σ 0 * BraidGroup.σ 2 * BraidGroup.σ 1) := by
  refine isLeftWeighted_of_perm 3 four_first_mem_simples four_second_mem_simples ?_
  have h1 := toPerm_four_first
  have h2 := toPerm_four_second
  intro j
  rw [h1, h2]
  revert j
  decide

/-- On four strands the pair `(σ 1 * σ 0 * σ 2 * σ 1, σ 1)` is left-weighted. -/
theorem four_second_σ_isLeftWeighted :
    Garside.IsLeftWeighted (Set.range (BraidGroup.σ (n := 4))) (garside 4)
      (BraidGroup.σ 1 * BraidGroup.σ 0 * BraidGroup.σ 2 * BraidGroup.σ 1) (BraidGroup.σ 1) := by
  refine isLeftWeighted_of_perm 3 four_second_mem_simples (σ_mem_simples _) ?_
  have h1 := toPerm_four_second
  have h2 := toPerm_four_σ.2.1
  intro j
  rw [h1, h2]
  revert j
  decide

/-- The worked example of Birman and Brendle on four strands: the braid
`σ₁σ₃σ₂²σ₁σ₃²σ₂σ₃σ₂` (generators numbered from `1`) is the product
`(σ₁σ₃σ₂σ₁)(σ₂σ₁σ₃σ₂)(σ₂)(σ₂)`. -/
theorem four_example_eq :
    (BraidGroup.σ 0 * BraidGroup.σ 2 * BraidGroup.σ 1 * BraidGroup.σ 1 * BraidGroup.σ 0 *
        BraidGroup.σ 2 * BraidGroup.σ 2 * BraidGroup.σ 1 * BraidGroup.σ 2 * BraidGroup.σ 1 :
        BraidGroup 4) =
      BraidGroup.σ 0 * BraidGroup.σ 2 * BraidGroup.σ 1 * BraidGroup.σ 0 *
        (BraidGroup.σ 1 * BraidGroup.σ 0 * BraidGroup.σ 2 * BraidGroup.σ 1) * BraidGroup.σ 1 *
        BraidGroup.σ 1 :=
  mul_eq_of_braid_relations _ _ _ (BraidGroup.σ_braid (by decide))
    (BraidGroup.σ_braid (by decide))

/-- The worked example of Birman and Brendle on four strands: the left-canonical form of the
braid `σ₁σ₃σ₂²σ₁σ₃²σ₂σ₃σ₂` (generators numbered from `1`) has the four factors `σ₁σ₃σ₂σ₁`,
`σ₂σ₁σ₃σ₂`, `σ₂`, `σ₂` and no power of `Δ`. -/
theorem isLeftCanonicalForm_four_example :
    Garside.IsLeftCanonicalForm (Set.range (BraidGroup.σ (n := 4))) (garside 4)
      (BraidGroup.σ 0 * BraidGroup.σ 2 * BraidGroup.σ 1 * BraidGroup.σ 1 * BraidGroup.σ 0 *
        BraidGroup.σ 2 * BraidGroup.σ 2 * BraidGroup.σ 1 * BraidGroup.σ 2 * BraidGroup.σ 1) 0
      [BraidGroup.σ 0 * BraidGroup.σ 2 * BraidGroup.σ 1 * BraidGroup.σ 0,
        BraidGroup.σ 1 * BraidGroup.σ 0 * BraidGroup.σ 2 * BraidGroup.σ 1, BraidGroup.σ 1,
        BraidGroup.σ 1] := by
  have hne : ∀ A : BraidGroup 4, Multiplicative.toAdd (BraidGroup.exponentSum 4 A) = 4 →
      A ≠ 1 ∧ A ≠ garside 4 := by
    intro A hA
    constructor
    · rintro rfl
      rw [map_one, toAdd_one] at hA
      norm_num at hA
    · rintro rfl
      rw [toAdd_exponentSum_garside] at hA
      norm_num at hA
  have he : ∀ a b c d : Fin (4 - 1), Multiplicative.toAdd (BraidGroup.exponentSum 4
      (BraidGroup.σ a * BraidGroup.σ b * BraidGroup.σ c * BraidGroup.σ d)) = 4 := by
    intro a b c d
    simp only [BraidGroup.toAdd_exponentSum_mul, BraidGroup.toAdd_exponentSum_σ]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro A hA
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hA
    rcases hA with rfl | rfl | rfl
    · exact ⟨four_first_mem_simples, hne _ (he _ _ _ _)⟩
    · exact ⟨four_second_mem_simples, hne _ (he _ _ _ _)⟩
    · exact ⟨σ_mem_simples _, BraidGroup.σ_ne_one _, σ_ne_garside (by norm_num) _⟩
  · exact List.isChain_cons_cons.2 ⟨four_first_second_isLeftWeighted,
      List.isChain_cons_cons.2 ⟨four_second_σ_isLeftWeighted,
        List.isChain_cons_cons.2 ⟨isLeftWeighted_σ_σ _, List.isChain_singleton _⟩⟩⟩
  · rw [zpow_zero, one_mul, four_example_eq]
    simp only [List.prod_cons, List.prod_nil, mul_one, mul_assoc]

/-- The canonical length of the worked example on four strands is `4`. -/
theorem canonicalLength_four_example :
    Garside.canonicalLength (Set.range (BraidGroup.σ (n := 4))) (garside 4)
      (BraidGroup.σ 0 * BraidGroup.σ 2 * BraidGroup.σ 1 * BraidGroup.σ 1 * BraidGroup.σ 0 *
        BraidGroup.σ 2 * BraidGroup.σ 2 * BraidGroup.σ 1 * BraidGroup.σ 2 * BraidGroup.σ 1) =
      4 :=
  (summitHyp 4 (by norm_num)).canonicalLength_eq_of_isLeftCanonicalForm
    isLeftCanonicalForm_four_example

/-- The infimum of the worked example on four strands is `0`. -/
theorem inf_four_example :
    Garside.inf (Set.range (BraidGroup.σ (n := 4))) (garside 4)
      (BraidGroup.σ 0 * BraidGroup.σ 2 * BraidGroup.σ 1 * BraidGroup.σ 1 * BraidGroup.σ 0 *
        BraidGroup.σ 2 * BraidGroup.σ 2 * BraidGroup.σ 1 * BraidGroup.σ 2 * BraidGroup.σ 1) =
      0 :=
  (summitHyp 4 (by norm_num)).inf_eq_of_isLeftCanonicalForm isLeftCanonicalForm_four_example

/-- The supremum of the worked example on four strands is `4`. -/
theorem sup_four_example :
    Garside.sup (Set.range (BraidGroup.σ (n := 4))) (garside 4)
      (BraidGroup.σ 0 * BraidGroup.σ 2 * BraidGroup.σ 1 * BraidGroup.σ 1 * BraidGroup.σ 0 *
        BraidGroup.σ 2 * BraidGroup.σ 2 * BraidGroup.σ 1 * BraidGroup.σ 2 * BraidGroup.σ 1) =
      4 := by
  have h := (summitHyp 4 (by norm_num)).sup_eq_of_isLeftCanonicalForm
    isLeftCanonicalForm_four_example
  rw [h]
  norm_num

end Braid
