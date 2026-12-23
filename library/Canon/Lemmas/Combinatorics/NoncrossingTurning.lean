/-
Pairs of noncrossing partitions against chains, from tables.
-/
import Canon.Lemmas.Combinatorics.NoncrossingSubspace
import Canon.Lemmas.Combinatorics.NoncrossingTurning.Labelling
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.BinaryRec

/-!
# Turning pairs against chains

Let a table pass the tests. Two partitions with no intersection or sum among the subspaces of
partitions have a mask of product sets containing everything comparable to both that meets the
mask of every chain, so some product set contains both the common comparables and the chain.

## Main results

* `NoncrossingPartition.Turning.exists_product_of_valid`: the common product set.
-/

open Set Finset

namespace NoncrossingPartition.Turning

section Bits

theorem testBit_foldr_lor (ys : List ℕ) (y : ℕ) :
    (ys.foldr (fun y acc => Nat.lor (2 ^ y) acc) 0).testBit y = true ↔ y ∈ ys := by
  induction ys with
  | nil => simp
  | cons a ys ih =>
    rw [List.foldr_cons]
    change (2 ^ a ||| _).testBit y = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow, List.mem_cons,
      decide_eq_true_iff]
    exact or_congr eq_comm Iff.rfl

theorem testBit_maskBy {α : Type*} (q : α → Bool) (l : List α) (k : ℕ) :
    (maskBy q l).testBit k = true ↔ ∃ h : k < l.length, q l[k] = true := by
  induction l generalizing k with
  | nil => simp [maskBy]
  | cons a l ih =>
    have e : maskBy q (a :: l) = Nat.bit (q a) (maskBy q l) := by
      rw [Nat.bit_val]
      cases hq : q a <;> simp [maskBy, hq]
    rw [e]
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.testBit_bit_succ, ih]
      simp

theorem testBit_slot_of_le {w P i f : ℕ} (hf : w ≤ f) : (slot w P i).testBit f = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le
    (lt_of_le_of_lt Nat.and_le_right (Nat.sub_lt (Nat.two_pow_pos w) one_pos))
    (Nat.pow_le_pow_right two_pos hf))

variable {m : ℕ}

/-- The vector of a set of points. -/
def vector (m f : ℕ) : Fin m → ZMod 2 := fun y => if f.testBit y then 1 else 0

theorem exists_vector_eq (g : Fin m → ZMod 2) : ∃ f < 2 ^ m, vector m f = g := by
  refine ⟨Nat.ofBits fun y => decide (g y = 1), Nat.ofBits_lt_two_pow _, funext fun y => ?_⟩
  simp only [vector, Nat.testBit_ofBits_lt _ _ y.2, Fin.eta, decide_eq_true_eq]
  have : ∀ t : ZMod 2, (if t = 1 then 1 else 0) = t := by decide
  exact this (g y)

/-- Evenness is vanishing of the sum. -/
theorem parity_eq_false_iff (g : ℕ) :
    parity m g = false ↔ ∑ y : Fin m, (if g.testBit y then (1 : ZMod 2) else 0) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun y => if g.testBit y then (1 : ZMod 2) else 0),
    Finset.sum_boole,
    CharP.cast_eq_zero_iff (ZMod 2) 2, Nat.dvd_iff_mod_eq_zero, parity,
    ← List.toFinset_card_of_nodup (List.nodup_range.filter _), List.toFinset_filter,
    List.toFinset_range, ← Bool.not_eq_true, Nat.beq_eq]
  omega

/-- The tests of the other blocks are membership in the subspace. -/
theorem otherMasks_iff {l : List ℕ} {p : NoncrossingPartition (m + 1)} (h : Represents l p)
    (f : ℕ) : (∀ B ∈ otherMasks m l, parity m (Nat.land f B) = false) ↔
      vector m f ∈ blockSubspace (ZMod 2) p := by
  classical
  have hlast : ∀ x : Fin (m + 1), p.1 x (Fin.last m) ↔ lab l x = lab l m := fun x =>
    (h.iff x (Fin.last m)).symm
  have hsum : ∀ x : Fin (m + 1),
      ∑ y, (if p.1 (Fin.castSucc y) x then vector m f y else 0) =
        ∑ y : Fin m, (if (Nat.land f (blockMask m l x)).testBit y then (1 : ZMod 2) else 0) :=
    fun x => Finset.sum_congr rfl fun y _ => by
      have hb : (blockMask m l x).testBit y = true ↔ p.1 (Fin.castSucc y) x := by
        rw [blockMask, testBit_foldr_lor, List.mem_filter, List.mem_range, Nat.beq_eq,
          ← h.iff (Fin.castSucc y) x]
        simp
      change _ = if (f &&& _).testBit y = true then _ else _
      simp only [vector, Nat.testBit_and, Bool.and_eq_true, hb]
      by_cases h₁ : f.testBit y <;> by_cases h₂ : p.1 (Fin.castSucc y) x <;> simp [h₁, h₂]
  rw [mem_blockSubspace]
  simp only [otherMasks, List.forall_mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true,
    Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq]
  refine ⟨fun hB x hx => ?_, fun hB x ⟨hxm, hx, hne⟩ => ?_⟩
  · rw [hlast] at hx
    have hlt : (x : ℕ) < m := (Fin.lt_last_iff_ne_last.2 fun e => hx (e ▸ rfl) : x < Fin.last m)
    have hr := (h.lab_le x).trans_lt hlt
    have := hB (lab l x) ⟨hr, h.lab_lab x, hx⟩
    rw [Bool.not_eq_true, parity_eq_false_iff] at this
    rw [hsum, ← this]
    congr! 4 with y
    simp only [blockMask, h.lab_lab x]
  · rw [Bool.not_eq_true, parity_eq_false_iff]
    exact (hsum ⟨x, by omega⟩).symm.trans
      (hB ⟨x, by omega⟩ fun e => hne (hx.symm.trans ((hlast _).1 e)))

end Bits

variable (T : Table)

/-- The table passes all tests. -/
structure Table.Valid : Prop where
  length : (sortedLabellings (T.points + 1)).length = T.count
  odd : T.checkOdd = true
  row : ((sortedLabellings (T.points + 1)).zipIdx.all fun p => T.checkRow p.1 p.2) = true
  relation : ((List.range T.count).all fun j => (List.range T.count).all fun i =>
    T.checkRelation (T.covers.getD j []) j i) = true
  pair : ((List.range T.count).all fun j => (List.range j).all fun i => T.checkPair i j) = true
  states : ((List.range T.count).all fun j =>
    T.checkStates (T.states.getD j []) (T.covers.getD j []) j) = true
  good : T.checkGood = true

/-- The partition with a number. -/
def IsIndex (i : ℕ) (p : NoncrossingPartition (T.points + 1)) : Prop :=
  i < T.count ∧ Represents ((sortedLabellings (T.points + 1)).getD i []) p

variable {T} (hT : T.Valid)
include hT

theorem checkRow_of_lt {i : ℕ} (hi : i < T.count) :
    T.checkRow ((sortedLabellings (T.points + 1)).getD i []) i = true := by
  have hi' : i < (sortedLabellings (T.points + 1)).length := hT.length ▸ hi
  exact (List.all_eq_true.1 hT.row (((sortedLabellings (T.points + 1)).getD i []), i)
    (List.mem_zipIdx_iff_getElem?.2 (by simp [List.getD, hi'])))

theorem exists_index (p : NoncrossingPartition (T.points + 1)) : ∃ i, IsIndex T i p := by
  obtain ⟨l, hl, h⟩ := exists_represents p
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hl
  exact ⟨i, hT.length ▸ hi, by rwa [List.getD_eq_getElem _ _ hi]⟩

theorem exists_partition {i : ℕ} (hi : i < T.count) : ∃ p, IsIndex T i p := by
  have h := checkRow_of_lt hT hi
  simp only [Table.checkRow, Bool.and_eq_true] at h
  exact (exists_of_isLabelling h.1.1.1).imp fun p hp => ⟨hi, hp⟩

variable {i j : ℕ} {p q : NoncrossingPartition (T.points + 1)}

theorem rk_eq (h : IsIndex T i p) : T.rk i = p.rank := by
  have h' := checkRow_of_lt hT h.1
  simp only [Table.checkRow, Bool.and_eq_true, Nat.beq_eq] at h'
  rw [h'.1.1.2, rankOf_eq h.2]

theorem testBit_sub (h : IsIndex T i p) {f : ℕ} (hf : f < 2 ^ T.points) :
    (T.sub i).testBit f = true ↔ vector T.points f ∈ blockSubspace (ZMod 2) p := by
  have hlt : ∀ B, Nat.land f B < 2 ^ T.points := fun B => lt_of_le_of_lt Nat.and_le_left hf
  have hodd : ∀ g < 2 ^ T.points, T.oddSets.testBit g = parity T.points g := fun g hg =>
    decide_eq_true_iff.1 (List.all_eq_true.1 hT.odd g (List.mem_range.2 hg))
  have h' := checkRow_of_lt hT h.1
  simp only [Table.checkRow, Bool.and_eq_true] at h'
  have e : (T.sub i).testBit f = _ :=
    decide_eq_true_iff.1 (List.all_eq_true.1 h'.1.2 f (List.mem_range.2 hf))
  rw [e, ← otherMasks_iff h.2, List.all_eq_true]
  simp only [Bool.not_eq_true', hodd _ (hlt _)]

theorem inProduct_of_testBit (h : IsIndex T i p) {o : ℕ × ℕ × ℕ} (ho : o ∈ T.products)
    (hbit : o.2.2.testBit i = false) {x y : Fin (T.points + 1)} (hx : x.val = o.1)
    (hy : y.val = o.2.1) : (∀ z, p.1 x z → z = x) ∨ p.1 x y := by
  have h' := checkRow_of_lt hT h.1
  simp only [Table.checkRow, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at h'
  have := h'.2 o ho
  rw [hbit, ← hx, ← hy] at this
  exact inProduct_spec h.2 (this.resolve_right Bool.false_ne_true)

theorem leCode_iff (hp : IsIndex T i p) (hq : IsIndex T j q) : T.leCode i j = true ↔ p ≤ q := by
  rw [← blockSubspace_le_iff (ZMod 2), Table.leCode, Nat.beq_eq]
  refine ⟨fun h g hg => ?_, fun h => Nat.eq_of_testBit_eq fun f => ?_⟩
  · obtain ⟨f, hf, rfl⟩ := exists_vector_eq g
    have hi := (testBit_sub hT hp hf).2 hg
    rw [← h] at hi
    change (T.sub i &&& T.sub j).testBit f = true at hi
    rw [Nat.testBit_and, Bool.and_eq_true] at hi
    exact (testBit_sub hT hq hf).1 hi.2
  · change (T.sub i &&& T.sub j).testBit f = _
    rw [Nat.testBit_and]
    by_cases hf : f < 2 ^ T.points
    · by_cases hi : (T.sub i).testBit f
      · rw [hi, (testBit_sub hT hq hf).2 (h ((testBit_sub hT hp hf).1 hi))]
        rfl
      · rw [Bool.not_eq_true _ |>.mp hi]
        rfl
    · rw [Table.sub, testBit_slot_of_le (not_lt.1 hf)]
      rfl

theorem checkRelation_of_leCode (hi : i < T.count) (hj : j < T.count) (h : T.leCode i j = true) :
    i ≤ j ∧ (T.comp i).testBit j = true ∧ (T.comp j).testBit i = true ∧
      (i = j ∨ i ∈ T.covers.getD j [] ∨
        ∃ k, i < k ∧ k < j ∧ T.leCode i k = true ∧ T.leCode k j = true) := by
  have := List.all_eq_true.1 (List.all_eq_true.1 hT.relation j (List.mem_range.2 hj)) i
    (List.mem_range.2 hi)
  simp only [Table.checkRelation, h, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq, List.any_eq_true, Nat.blt, Nat.succ_le_iff] at this
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := this
  refine ⟨h₁, h₂, h₃, ?_⟩
  rcases h₄ with (h₄ | ⟨c, hc, rfl⟩) | ⟨⟨⟨a, b⟩, c⟩, d⟩
  · exact .inl h₄
  · exact .inr (.inl hc)
  · exact .inr (.inr ⟨_, a, b, c, d⟩)

omit hT in
theorem leCode_trans {k : ℕ} (h : T.leCode i j = true) (h' : T.leCode j k = true) :
    T.leCode i k = true := by
  simp only [Table.leCode, Nat.beq_eq] at h h' ⊢
  change T.sub i &&& T.sub k = T.sub i
  change T.sub i &&& T.sub j = T.sub i at h
  change T.sub j &&& T.sub k = T.sub j at h'
  calc T.sub i &&& T.sub k = (T.sub i &&& T.sub j) &&& T.sub k := by rw [h]
    _ = T.sub i &&& (T.sub j &&& T.sub k) := Nat.and_assoc ..
    _ = T.sub i := by rw [h', h]

/-- Below a number is a number covered by it. -/
theorem exists_cover (hj : j < T.count) (h : T.leCode i j = true) (hi : i < T.count)
    (hne : i ≠ j) : ∃ c ∈ T.covers.getD j [], T.leCode i c = true := by
  induction hd : j - i using Nat.strong_induction_on generalizing i with
  | _ d ih =>
    obtain ⟨hij, -, -, e | hc | ⟨k, hik, hkj, h₁, h₂⟩⟩ :=
      checkRelation_of_leCode hT hi hj h
    · exact absurd e hne
    · exact ⟨i, hc, by simp [Table.leCode]⟩
    · obtain ⟨c, hc, hkc⟩ := ih (j - k) (by omega) h₂ (by omega) (by omega) rfl
      exact ⟨c, hc, leCode_trans h₁ hkc⟩

/-- A chain below a number has a state inside its masks. -/
theorem exists_state (hj : j < T.count) (E : Finset ℕ) (hE : ∀ z ∈ E, z < T.count)
    (hchain : ∀ z ∈ E, ∀ y ∈ E, T.leCode z y = true ∨ T.leCode y z = true)
    (hbelow : ∀ z ∈ E, T.leCode z j = true) :
    ∃ s ∈ T.states.getD j [], ∀ k, s.testBit k = true →
      ∀ z ∈ E, (T.maskAt z).testBit k = true := by
  induction j using Nat.strong_induction_on generalizing E with
  | _ j ih =>
    have hst := List.all_eq_true.1 hT.states j (List.mem_range.2 hj)
    simp only [Table.checkStates, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      List.all_eq_true, Nat.beq_eq, List.any_eq_true, Nat.blt, Nat.ble_eq, Nat.succ_le_iff] at hst
    obtain ⟨⟨⟨hne, hsub⟩, -⟩, hcov⟩ := hst
    have hmask : ∀ s ∈ T.states.getD j [], ∀ k, s.testBit k = true →
        (T.maskAt j).testBit k = true := fun s hs k hk => by
      rw [← hsub s hs] at hk
      change (s &&& T.maskAt j).testBit k = true at hk
      rw [Nat.testBit_and, Bool.and_eq_true] at hk
      exact hk.2
    rcases (E.erase j).eq_empty_or_nonempty with hemp | hE'
    · obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ hne
      refine ⟨s, hs, fun k hk z hz => ?_⟩
      obtain rfl : z = j := by
        by_contra hzj
        exact absurd (Finset.mem_erase.2 ⟨hzj, hz⟩) (by simp [hemp])
      exact hmask s hs k hk
    · obtain ⟨hyj, hy⟩ := Finset.mem_erase.1 ((E.erase j).max'_mem hE')
      set y := (E.erase j).max' hE'
      obtain ⟨c, hc, hyc⟩ := exists_cover hT hj (hbelow y hy) (hE y hy) hyj
      obtain ⟨hcj, hstep⟩ := hcov c hc
      obtain ⟨s, hs, hs'⟩ := ih c hcj (hcj.trans hj) (E.erase j)
        (fun z hz => hE z (Finset.mem_of_mem_erase hz))
        (fun z hz w hw => hchain z (Finset.mem_of_mem_erase hz) w (Finset.mem_of_mem_erase hw))
        fun z hz => by
          rcases hchain z (Finset.mem_of_mem_erase hz) y hy with h | h
          · exact leCode_trans h hyc
          · have := (checkRelation_of_leCode hT (hE y hy) (hE z (Finset.mem_of_mem_erase hz)) h).1
            rwa [le_antisymm ((E.erase j).le_max' z hz) this]
      obtain ⟨s', hs'mem, hss⟩ := hstep s hs
      refine ⟨s', hs'mem, fun k hk z hz => ?_⟩
      rw [← hss] at hk
      change (s' &&& (s &&& T.maskAt j)).testBit k = true at hk
      rw [Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true] at hk
      rcases eq_or_ne z j with rfl | hzj
      · exact hk.2.2
      · exact hs' k hk.2.1 z (Finset.mem_erase.2 ⟨hzj, hz⟩)

/-- **The common product set.** -/
theorem exists_product_of_valid {u u' : NoncrossingPartition (T.points + 1)}
    {D : Set (NoncrossingPartition (T.points + 1))} (hD : IsChain (· ≤ ·) D)
    (hfail : ¬ ∃ z z', blockSubspace (ZMod 2) z = blockSubspace (ZMod 2) u ⊓
        blockSubspace (ZMod 2) u' ∧
      blockSubspace (ZMod 2) z' = blockSubspace (ZMod 2) u ⊔ blockSubspace (ZMod 2) u') :
    ∃ o ∈ T.products, ∀ z, z ∈ D ∨ (u ≤ z ∨ z ≤ u) ∧ (u' ≤ z ∨ z ≤ u') →
      ∀ x y : Fin (T.points + 1), x.val = o.1 → y.val = o.2.1 →
        (∀ w, z.1 x w → w = x) ∨ z.1 x y := by
  classical
  obtain ⟨i, hi⟩ := exists_index hT u
  obtain ⟨j, hj⟩ := exists_index hT u'
  wlog hij : i ≤ j generalizing u u' i j
  · obtain ⟨o, ho, h⟩ := this (u := u') (u' := u)
      (by rwa [inf_comm, sup_comm]) j hj i hi (le_of_not_ge hij)
    exact ⟨o, ho, fun z hz => h z (hz.imp_right And.symm)⟩
  rcases hij.eq_or_lt with rfl | hlt
  · obtain rfl := hi.2.unique hj.2
    exact absurd ⟨u, u, inf_idem _ |>.symm, sup_idem _ |>.symm⟩ hfail
  have hpair := List.all_eq_true.1 (List.all_eq_true.1 hT.pair j (List.mem_range.2 hj.1)) i
    (List.mem_range.2 hlt)
  simp only [Table.checkPair, Table.checkPairWith, Bool.or_eq_true, Bool.and_eq_true,
    Nat.beq_eq, Nat.blt, Nat.ble_eq, Nat.succ_le_iff] at hpair
  rcases hpair with ⟨⟨⟨⟨⟨hz, hz'⟩, hsub⟩, hl⟩, hl'⟩, hrk⟩ | hgood
  · obtain ⟨q, hq⟩ := exists_partition hT hz
    obtain ⟨q', hq'⟩ := exists_partition hT hz'
    have hinf : blockSubspace (ZMod 2) q =
        blockSubspace (ZMod 2) u ⊓ blockSubspace (ZMod 2) u' := by
      ext g
      obtain ⟨f, hf, rfl⟩ := exists_vector_eq g
      rw [Submodule.mem_inf, ← testBit_sub hT hq hf, ← testBit_sub hT hi hf,
        ← testBit_sub hT hj hf, ← Bool.and_eq_true, ← Nat.testBit_and, hsub]
      rfl
    refine absurd ⟨q, q', hinf, (Submodule.eq_of_le_of_finrank_eq (sup_le
      ((blockSubspace_le_iff _).2 ((leCode_iff hT hi hq').1 hl))
      ((blockSubspace_le_iff _).2 ((leCode_iff hT hj hq').1 hl'))) ?_).symm⟩ hfail
    have e := Submodule.finrank_sup_add_finrank_inf_eq (blockSubspace (ZMod 2) u)
      (blockSubspace (ZMod 2) u')
    rw [← hinf, finrank_blockSubspace, finrank_blockSubspace, finrank_blockSubspace] at e
    rw [finrank_blockSubspace]
    rw [rk_eq hT hi, rk_eq hT hj, rk_eq hT hq, rk_eq hT hq'] at hrk
    change q'.rank + q.rank = u.rank + u'.rank at hrk
    omega
  · set c := Nat.land (T.comp i) (T.comp j)
    have hg := hT.good
    simp only [Table.checkGood, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
      ← Bool.not_eq_true, Nat.beq_eq] at hg
    rw [hg.2, testBit_foldr_lor] at hgood
    set E := (Finset.range T.count).filter fun t => ∃ p ∈ D, IsIndex T t p
    have htop : ∀ t, t < T.count → T.leCode t (T.count - 1) = true := fun t ht => by
      have hst := List.all_eq_true.1 hT.states t (List.mem_range.2 ht)
      simp only [Table.checkStates, Bool.and_eq_true] at hst
      exact hst.1.2
    have := hj.1
    obtain ⟨s, hs, hsE⟩ := exists_state hT (j := T.count - 1) (by omega) E
      (fun z hz => Finset.mem_range.1 (Finset.mem_filter.1 hz).1)
      (fun z hz y hy => by
        obtain ⟨-, p, hp, hzp⟩ := Finset.mem_filter.1 hz
        obtain ⟨-, q, hq, hyq⟩ := Finset.mem_filter.1 hy
        exact (hD.total hp hq).imp (leCode_iff hT hzp hyq).2 (leCode_iff hT hyq hzp).2)
      fun z hz => htop z (Finset.mem_range.1 (Finset.mem_filter.1 hz).1)
    obtain ⟨k, hk⟩ : ∃ k, (T.pairMask c &&& s).testBit k = true :=
      by
        by_contra hk
        push Not at hk
        exact hg.1 _ hgood _ hs (Nat.eq_of_testBit_eq fun b => by
          rw [Nat.zero_testBit]; exact Bool.not_eq_true _ |>.mp (hk b))
    rw [Nat.testBit_and, Bool.and_eq_true, Table.pairMask, testBit_maskBy] at hk
    obtain ⟨⟨hkl, hout⟩, hks⟩ := hk
    refine ⟨T.products[k], List.getElem_mem _, fun z hz x y hx hy => ?_⟩
    obtain ⟨t, ht⟩ := exists_index hT z
    refine inProduct_of_testBit hT ht (List.getElem_mem _) ?_ hx hy
    rcases hz with hz | ⟨h₁, h₂⟩
    · have := hsE k hks t (Finset.mem_filter.2 ⟨Finset.mem_range.2 ht.1, z, hz, ht⟩)
      rw [Table.maskAt, testBit_maskBy] at this
      simpa using this.2
    · have hbit : ∀ {v a}, IsIndex T a v → (v ≤ z ∨ z ≤ v) →
          (T.comp a).testBit t = true :=
        fun {v a} ha h => h.elim
          (fun h => (checkRelation_of_leCode hT ha.1 ht.1 ((leCode_iff hT ha ht).2 h)).2.1)
          fun h => (checkRelation_of_leCode hT ht.1 ha.1 ((leCode_iff hT ht ha).2 h)).2.2.1
      simp only [Nat.beq_eq] at hout
      by_contra hne
      have hct : c.testBit t = true := by
        change (T.comp i &&& T.comp j).testBit t = true
        rw [Nat.testBit_and, hbit hi h₁, hbit hj h₂]
        rfl
      have := congrArg (fun v : ℕ => v.testBit t) hout
      change (_ &&& c).testBit t = _ at this
      rw [Nat.testBit_and, Bool.not_eq_false _ |>.mp hne, hct] at this
      simp at this

end NoncrossingPartition.Turning
