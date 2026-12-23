/-
The c-vectors of the seeds of a lattice with a skew-symmetric form.
-/
import Canon.Cluster.CoordinateSequence

/-!
# c-vectors of seeds in a lattice

A seed in a lattice with a rational skew-symmetric form `ω` is a family `e` of vectors with
multipliers `d`.  Its exchange matrix has the entries `ω (e x) (e y) * d y`, and the mutation at
`k` changes the sign of `e k` and adds a multiple of `e k` to each other vector.  The exchange
matrix of the mutated seed is the mutated exchange matrix.  For a seed with principal coefficients
the entries of the c-vectors `Cluster.cVectors` are values of the form on the mutated seed.

## Main results

* `Cluster.pairing_mutate`: the exchange matrix of a mutated seed.
* `Cluster.cVectors_eq_pairing`: the c-vectors are read off the mutated seed with principal
  coefficients.
-/

namespace Cluster

variable {J N : Type*} [DecidableEq J] [AddCommGroup N] {ω : N →+ N →+ ℚ} {D : J → ℚ}

/-- The exchange matrix of the seed that is mutated at `k` is the mutated exchange matrix. -/
theorem pairing_mutate (hω : ∀ a b, ω b a = -ω a b) (hD : ∀ x, 0 < D x) (e : J → N) {k : J}
    (hk : ∀ x, ∃ m : ℤ, ω (e x) (e k) * D k = m) (x y : J) :
    ω (if x = k then -e x else e x + max 0 ⌊ω (e x) (e k) * D k⌋ • e k)
        (if y = k then -e y else e y + max 0 ⌊ω (e y) (e k) * D k⌋ • e k) * D y =
      CoordinateSeed.mutateExchange (fun a b => ω (e a) (e b) * D b) k x y := by
  have h0 : ω (e k) (e k) = 0 := by linarith [hω (e k) (e k)]
  have hmul (n : ℤ) (a b : N) : ω (n • a) b = n * ω a b := by
    rw [map_zsmul, AddMonoidHom.coe_smul, Pi.smul_apply, zsmul_eq_mul]
  have hmul' (n : ℤ) (a b : N) : ω a (n • b) = n * ω a b := by rw [map_zsmul, zsmul_eq_mul]
  unfold CoordinateSeed.mutateExchange
  obtain ⟨a, ha⟩ := hk x
  obtain ⟨b, hb⟩ := hk y
  rw [ha, hb, Int.floor_intCast, Int.floor_intCast]
  by_cases hx : x = k
  · subst hx
    rw [if_pos rfl, if_pos (Or.inl rfl)]
    split_ifs with hy
    · subst hy
      simp [h0]
    · simp [hmul', h0]
  · rw [if_neg hx]
    by_cases hy : y = k
    · subst hy
      rw [if_pos rfl, if_pos (Or.inr rfl), map_neg, map_add, AddMonoidHom.add_apply, hmul, h0]
      ring
    · rw [if_neg hy, if_neg (by tauto)]
      have hDk := hD k
      have hDy := hD y
      have hky : ω (e k) (e y) = -(b / D k) := by
        rw [hω (e y) (e k), ← hb]
        field_simp
      have hxk : ω (e x) (e k) = a / D k := by
        rw [← ha]
        field_simp
      have hiff : 0 < (a : ℚ) * (-(b / D k) * D y) ↔ (a : ℚ) * b < 0 := by
        have : (a : ℚ) * (-(b / D k) * D y) = -(a * b) * (D y / D k) := by field_simp
        rw [this, mul_pos_iff_of_pos_right (div_pos hDy hDk), neg_pos]
      simp only [map_add, AddMonoidHom.add_apply, hmul, hmul', h0, mul_zero, add_zero, hxk, hky,
        div_mul_cancel₀ _ hDk.ne', hiff]
      push_cast
      rcases le_total (a : ℚ) 0 with h | h <;> rcases le_total (b : ℚ) 0 with h' | h'
      · rw [max_eq_left h, max_eq_left h', if_neg (mul_nonneg_of_nonpos_of_nonpos h h').not_gt]
        ring
      · have hab := mul_nonpos_of_nonpos_of_nonneg h h'
        rw [max_eq_left h, max_eq_right h', abs_of_nonpos h]
        split_ifs with hc
        · ring
        · have : (b : ℚ) * (a / D k) = 0 := by
            rw [← mul_div_assoc, mul_comm, le_antisymm hab (not_lt.1 hc), zero_div]
          rw [this]
          ring
      · have hab := mul_nonpos_of_nonneg_of_nonpos h h'
        rw [max_eq_right h, max_eq_left h', abs_of_nonneg h]
        split_ifs with hc
        · ring
        · have : (a : ℚ) * -(b / D k) = 0 := by
            rw [mul_neg, ← mul_div_assoc, le_antisymm hab (not_lt.1 hc), zero_div, neg_zero]
          rw [this]
          ring
      · rw [max_eq_right h, max_eq_right h', if_neg (mul_nonneg h h').not_gt]
        ring

/-- The exchange matrix after a sequence of mutations of a seed at unfrozen vertices, and its
integrality. -/
theorem pairing_foldl (hω : ∀ a b, ω b a = -ω a b) (hD : ∀ x, 0 < D x) {U : Set J} :
    ∀ (ks : List J) (_ : ∀ k ∈ ks, k ∈ U) (e : J → N)
      (_ : ∀ k ∈ U, ∀ x, (∃ m : ℤ, ω (e x) (e k) * D k = m) ∧ ∃ m : ℤ, ω (e k) (e x) * D x = m)
      (s : J → N) (_ : ks.foldl (fun e k x => if x = k then -e x
        else e x + max 0 ⌊ω (e x) (e k) * D k⌋ • e k) e = s),
      (∀ x y, ω (s x) (s y) * D y = mutatedExchange (fun a b => ω (e a) (e b) * D b) ks x y) ∧
        ∀ k ∈ U, ∀ x, ∃ m : ℤ, ω (s k) (s x) * D x = m
  | [], _, e, he, s, hs => by
    obtain rfl : e = s := hs
    exact ⟨fun x y => rfl, fun k hk x => (he k hk x).2⟩
  | k :: ks, hks, e, he, s, hs => by
    have hk : k ∈ U := hks k List.mem_cons_self
    have key := pairing_mutate hω hD e fun x => (he k hk x).1
    have hint (a b c : ℚ) (ha : ∃ m : ℤ, a = m) (hb : ∃ m : ℤ, b = m) (hc : ∃ m : ℤ, c = m)
        (p q : Prop) [Decidable p] [Decidable q] :
        ∃ m : ℤ, (if p then -a else if q then a + |b| * c else a) = m := by
      obtain ⟨a, rfl⟩ := ha
      obtain ⟨b, rfl⟩ := hb
      obtain ⟨c, rfl⟩ := hc
      split_ifs
      exacts [⟨-a, by push_cast; rfl⟩, ⟨a + |b| * c, by push_cast; rfl⟩, ⟨a, rfl⟩]
    have h := pairing_foldl hω hD ks (fun l hl => hks l (List.mem_cons_of_mem k hl)) _
      (fun l hl x => ⟨?_, ?_⟩) s hs
    · refine ⟨fun x y => (h.1 x y).trans ?_, h.2⟩
      exact congrArg (fun M => ks.foldl CoordinateSeed.mutateExchange M x y)
        (funext fun a => funext fun b => key a b)
    · rw [key]
      exact hint _ _ _ (he l hl x).1 (he k hk x).1 (he l hl k).1 _ _
    · rw [key]
      exact hint _ _ _ (he l hl x).2 (he k hk l).1 (he k hk x).2 _ _

/-- **The c-vectors are read off the mutated seed with principal coefficients.**  Let `e` be a seed
with principal coefficients and with the multipliers `d`: the vectors `e (.inl i)` have the exchange
matrix `ε`, and `ω (e (.inl i)) (e (.inr j)) * d j` is `1` for `i = j` and `0` otherwise.  Let `s` be
the seed to which the mutations `ks` carry it.  Then the c-vector of `i` has the entries
`ω (s (.inl i)) (s (.inr j)) * d j`. -/
theorem cVectors_eq_pairing {I : Type*} [DecidableEq I] (hω : ∀ a b, ω b a = -ω a b) {d : I → ℚ}
    (hd : ∀ i, 0 < d i) {ε : I → I → ℤ} {e : I ⊕ I → N}
    (hε : ∀ i j, ω (e (.inl i)) (e (.inl j)) * d j = ε i j)
    (hp : ∀ i j, ω (e (.inl i)) (e (.inr j)) * d j = if i = j then 1 else 0)
    (h0 : ∀ i j, ω (e (.inr i)) (e (.inr j)) = 0) (ks : List I) (s : I ⊕ I → N)
    (hs : ks.foldl (fun e k x => if x = .inl k then -e x
      else e x + max 0 ⌊ω (e x) (e (.inl k)) * d k⌋ • e (.inl k)) e = s) (i j : I) :
    (cVectors (fun a b => (ε a b : ℚ)) ks i j : ℚ) = ω (s (.inl i)) (s (.inr j)) * d j := by
  have hD : ∀ x, 0 < Sum.elim d d x := by rintro (i | i) <;> exact hd i
  have hM : (fun a b => ω (e a) (e b) * Sum.elim d d b) =
      principalExtension fun a b => (ε a b : ℚ) := by
    funext a b
    rcases a with a | a <;> rcases b with b | b
    · exact hε a b
    · exact hp a b
    · have h := hp b a
      simp only [principalExtension, Sum.elim_inl, hω (e (.inl b))]
      split_ifs with hab
      · subst hab
        rw [neg_mul, h, if_pos rfl]
      · rw [if_neg (Ne.symm hab), mul_eq_zero_iff_right (hd a).ne'] at h
        rw [h, neg_zero, zero_mul]
    · simp [h0, principalExtension]
  have hint (a : I) (b : I ⊕ I) : (∃ m : ℤ, ω (e b) (e (.inl a)) * d a = m) ∧
      ∃ m : ℤ, ω (e (.inl a)) (e b) * Sum.elim d d b = m := by
    have h1 := congrFun (congrFun hM b) (.inl a)
    have h2 := congrFun (congrFun hM (.inl a)) b
    rcases b with b | b
    · exact ⟨⟨_, h1⟩, _, h2⟩
    · refine ⟨⟨if b = a then -1 else 0, h1.trans ?_⟩, if a = b then 1 else 0, h2.trans ?_⟩ <;>
        simp [principalExtension]
  have h := pairing_foldl hω hD (U := Set.range Sum.inl) (ks.map Sum.inl)
    (fun k hk => by simpa using (List.mem_map.1 hk).imp fun a h => h.2) e
    (by rintro _ ⟨a, rfl⟩ x; exact hint a x) s (by rw [List.foldl_map]; exact hs)
  obtain ⟨m, hm⟩ := h.2 (.inl i) ⟨i, rfl⟩ (.inr j)
  rw [Sum.elim_inr] at hm
  rw [cVectors, ← hM, ← h.1, Sum.elim_inr, hm, Int.floor_intCast]

end Cluster
