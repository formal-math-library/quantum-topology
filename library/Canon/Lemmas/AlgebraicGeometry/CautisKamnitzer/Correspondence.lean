/-
The correspondence of a cap between two varieties of Cautis and Kamnitzer, on points.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Bundle

/-!
# The correspondence of a cap

Fix `j ≤ n` with `n + 2 ≤ N`.  The chains `L` of length `n + 2` with `L (j+2) = z⁻¹ (L j)` are
those with `z L (j+2) ⊆ L j`.  Sending such a chain to the chain `M` of length `n` with `M k = L k`
for `k ≤ j` and `M k = z L (k+2)` for `k ≥ j`, together with its part of length `j + 1`, identifies
them with the fibre product of the chains of length `n` and those of length `j + 1` over those of
length `j`.

## Main results

* `CautisKamnitzer.Chain.map_shift_member_le_iff`: the two forms of the condition.
* `CautisKamnitzer.Chain.capEquiv`: the identification with the fibre product.
* `CautisKamnitzer.Chain.capEquiv_map`: it commutes with base change.
* `CautisKamnitzer.Chain.eq_dropPair_iff`: the correspondence inside the product.
-/

noncomputable section

namespace CautisKamnitzer

open Submodule

namespace Chain

variable {A B : Type} [CommRing A] [CommRing B] {N n j : ℕ}

/-- The member of index `k` of a chain, the last one for all larger `k`. -/
def member (L : Chain A N n) (k : ℕ) : Submodule A (Fin 2 × Fin N → A) :=
  L.space ⟨min k n, Nat.lt_succ_of_le (min_le_right k n)⟩

/-- A member within range is the corresponding field of the chain. -/
theorem member_eq_space (L : Chain A N n) {k : ℕ} (hk : k < n + 1) :
    L.member k = L.space ⟨k, hk⟩ :=
  congrArg L.space (Fin.ext (min_eq_left (Nat.le_of_lt_succ hk)))

/-- Members commute with base change. -/
theorem member_map (f : A →+* B) (L : Chain A N n) (k : ℕ) :
    (L.map f).member k = coordMap f (L.member k) :=
  rfl

/-- The member of index zero is zero. -/
theorem member_zero (L : Chain A N n) : L.member 0 = ⊥ := by
  rw [L.member_eq_space (Nat.succ_pos n)]
  exact L.space_zero

/-- Chains with equal members up to their length are equal. -/
theorem ext_member {L L' : Chain A N n} (h : ∀ k ≤ n, L.member k = L'.member k) : L = L' :=
  Chain.ext (funext fun i => by
    simpa only [member_eq_space _ i.2] using h i (Nat.le_of_lt_succ i.2))

/-- The members increase. -/
theorem member_mono (L : Chain A N n) : Monotone L.member := fun _ _ h =>
  Fin.monotone_iff_le_succ.2 L.le_succ (Fin.mk_le_mk.2 (min_le_min_right n h))

/-- `z` lowers the index of a member by one. -/
theorem map_shift_member (L : Chain A N n) {k : ℕ} (hk : k < n) :
    (L.member (k + 1)).map (shift A N) ≤ L.member k := by
  rw [L.member_eq_space (Nat.succ_lt_succ hk), L.member_eq_space (hk.trans n.lt_succ_self)]
  exact L.map_shift_le ⟨k, hk⟩

/-- The quotients by the members are projective. -/
theorem projective_member (L : Chain A N n) (k : ℕ) :
    Module.Projective A ((Fin 2 × Fin N → A) ⧸ L.member k) :=
  L.projective_quotient _

/-- The quotient by the member of index `k` has rank `2N - k`. -/
theorem rankAtStalk_member (L : Chain A N n) {k : ℕ} (hk : k ≤ n) (q : PrimeSpectrum A) :
    Module.rankAtStalk ((Fin 2 × Fin N → A) ⧸ L.member k) q + k = 2 * N := by
  have := L.rankAtStalk_quotient ⟨min k n, Nat.lt_succ_of_le (min_le_right k n)⟩ q
  rwa [show ((⟨min k n, Nat.lt_succ_of_le (min_le_right k n)⟩ : Fin (n + 1)) : ℕ) = k from
    min_eq_left hk] at this

/-- Members of index less than `N` lie in the image of `z`. -/
theorem member_le_range_shift (L : Chain A N n) {k : ℕ} (hk : k ≤ n) (hN : k < N) :
    L.member k ≤ LinearMap.range (shift A N) := fun v hv =>
  (mem_range_shift_iff (show 0 < N by omega)).2 fun b =>
    mem_ker_shift_pow.1
      (L.space_le_ker_shift_pow ⟨k, Nat.lt_succ_of_le hk⟩
        (L.member_eq_space (Nat.lt_succ_of_le hk) ▸ hv))
      b _ (show k ≤ N - 1 by omega)

/-- The first `j` steps of a chain. -/
def take (L : Chain A N n) (h : j ≤ n) : Chain A N j where
  space i := L.space (Fin.castLE (Nat.succ_le_succ h) i)
  space_zero := L.space_zero
  le_succ _ := L.le_succ (Fin.castLE h _)
  map_shift_le _ := L.map_shift_le (Fin.castLE h _)
  finite_quotient _ := L.finite_quotient _
  projective_quotient _ := L.projective_quotient _
  rankAtStalk_quotient i q := L.rankAtStalk_quotient (Fin.castLE (Nat.succ_le_succ h) i) q

/-- The members of the first steps of a chain. -/
theorem member_take (L : Chain A N n) (h : j ≤ n) {k : ℕ} (hk : k ≤ j) :
    (L.take h).member k = L.member k := by
  rw [member_eq_space _ (Nat.lt_succ_of_le hk), member_eq_space _ (Nat.lt_succ_of_le (hk.trans h))]
  rfl

/-- The members of the truncation. -/
theorem member_truncate (L : Chain A N (n + 1)) {k : ℕ} (hk : k ≤ n) :
    L.truncate.member k = L.member k := by
  rw [member_eq_space _ (Nat.lt_succ_of_le hk),
    member_eq_space _ (Nat.lt_succ_of_le (hk.trans n.le_succ))]
  rfl

/-- The condition `L (j+2) = z⁻¹ (L j)` says that `z` maps `L (j+2)` into `L j`. -/
theorem map_shift_member_le_iff (L : Chain A N (n + 2)) (hj : j ≤ n) (hN : n + 2 ≤ N) :
    (L.member (j + 2)).map (shift A N) ≤ L.member j ↔
      L.member (j + 2) = (L.member j).comap (shift A N) := by
  refine ⟨fun h => ?_, fun h => h ▸ map_comap_le _ _⟩
  have hle := map_le_iff_le_comap.1 h
  have := L.projective_member j
  have := L.projective_member (j + 2)
  obtain ⟨-, hp, hr⟩ := quotient_comap_shift (show 0 < N by omega)
    (L.member_le_range_shift (k := j) (by omega) (by omega))
  have hinj : Function.Injective (factor hle) :=
    Module.injective_of_surjective_of_rankAtStalk_eq _ (factor_surjective hle) fun q => by
      have h1 := hr q
      have h2 := L.rankAtStalk_member (k := j) (by omega) q
      have h3 := L.rankAtStalk_member (k := j + 2) (by omega) q
      omega
  refine le_antisymm hle fun v hv => ?_
  rw [← Quotient.mk_eq_zero]
  refine hinj ?_
  rw [map_zero, ← mkQ_apply, factor_mk, mkQ_apply, Quotient.mk_eq_zero]
  exact hv

section DropPair

variable (L : Chain A N (n + 2)) (hj : j ≤ n) (hN : n + 2 ≤ N)
  (hL : L.member (j + 2) = (L.member j).comap (shift A N))

include hj hN hL

/-- `z` maps `L (j+2)` onto `L j`. -/
theorem map_shift_member_add_two : (L.member (j + 2)).map (shift A N) = L.member j := by
  rw [hL, map_comap_eq_self (L.member_le_range_shift (by omega) (by omega))]

omit hj hN in
/-- From the index `j + 2` on, the members are preimages of their images. -/
theorem comap_map_shift_member {k : ℕ} (hk : j ≤ k) :
    ((L.member (k + 2)).map (shift A N)).comap (shift A N) = L.member (k + 2) := by
  refine comap_map_eq_self fun v hv => L.member_mono (show j + 2 ≤ k + 2 by omega) ?_
  rw [hL, mem_comap, LinearMap.mem_ker.1 hv]
  exact zero_mem _

/-- The chain `L 1, …, L j, z L (j+3), …, z L (n+2)` of length `n` of a chain of length `n + 2` with
`L (j+2) = z⁻¹ (L j)`. -/
def dropPair : Chain A N n where
  space i := if (i : ℕ) ≤ j then L.member i else (L.member (i + 2)).map (shift A N)
  space_zero := by
    rw [Fin.val_zero, if_pos (Nat.zero_le j), member_zero]
  le_succ i := by
    simp only [Fin.val_succ, Fin.val_castSucc]
    split_ifs with h1 h2
    · exact L.member_mono (Nat.le_succ _)
    · rw [show (i : ℕ) = j by omega]
      calc L.member j = (L.member (j + 2)).map (shift A N) :=
            (map_shift_member_add_two L hj hN hL).symm
        _ ≤ _ := map_mono (L.member_mono (Nat.le_succ _))
    · omega
    · exact map_mono (L.member_mono (Nat.le_succ _))
  map_shift_le i := by
    simp only [Fin.val_succ, Fin.val_castSucc]
    split_ifs with h1 h2
    · exact L.map_shift_member (by omega)
    · omega
    · rw [show (i : ℕ) = j by omega]
      exact (map_mono (L.map_shift_member (show j + 2 < n + 2 by omega))).trans
        (map_shift_member_add_two L hj hN hL).le
    · exact map_mono (L.map_shift_member (by omega))
  finite_quotient i := inferInstance
  projective_quotient i := by
    by_cases h : (i : ℕ) ≤ j <;> [rw [if_pos h]; rw [if_neg h]]
    · exact L.projective_member _
    · obtain ⟨e⟩ := nonempty_quotient_equiv_comap_shift (show 0 < N by omega)
        (S := (L.member (i + 2)).map (shift A N)) (LinearMap.map_le_range)
      rw [comap_map_shift_member L hL (by omega)] at e
      have := L.projective_member (i + 2)
      exact Module.Projective.of_equiv e.symm
  rankAtStalk_quotient i q := by
    by_cases h : (i : ℕ) ≤ j <;> [rw [if_pos h]; rw [if_neg h]]
    · exact L.rankAtStalk_member (by omega) q
    · have hS : (L.member (i + 2)).map (shift A N) ≤ LinearMap.range (shift A N) :=
        LinearMap.map_le_range
      obtain ⟨e⟩ := nonempty_quotient_equiv_comap_shift (show 0 < N by omega) hS
      rw [comap_map_shift_member L hL (by omega)] at e
      have := L.projective_member (i + 2)
      have := Module.Projective.of_equiv e.symm
      obtain ⟨-, -, hr⟩ := quotient_comap_shift (show 0 < N by omega) hS
      have h1 := hr q
      rw [comap_map_shift_member L hL (by omega)] at h1
      have h2 := L.rankAtStalk_member (k := i + 2) (by omega) q
      omega

/-- The first members after dropping the pair. -/
theorem member_dropPair_of_le {k : ℕ} (hk : k ≤ j) :
    (dropPair L hj hN hL).member k = L.member k := by
  rw [member_eq_space _ (show k < n + 1 by omega)]
  exact if_pos hk

/-- The later members after dropping the pair. -/
theorem member_dropPair_of_ge {k : ℕ} (hk : j ≤ k) (hkn : k ≤ n) :
    (dropPair L hj hN hL).member k = (L.member (k + 2)).map (shift A N) := by
  rw [member_eq_space _ (show k < n + 1 by omega)]
  show (if k ≤ j then L.member k else _) = _
  split_ifs with h
  · obtain rfl : k = j := le_antisymm h hk
    exact (map_shift_member_add_two L hj hN hL).symm
  · rfl

/-- Dropping the pair keeps the first `j` steps. -/
theorem take_dropPair : (dropPair L hj hN hL).take hj = (L.take (show j + 1 ≤ n + 2 by omega)).truncate :=
  ext_member fun k hk => by
    rw [member_take _ hj hk, member_truncate _ hk, member_take _ _ (by omega),
      member_dropPair_of_le L hj hN hL hk]

/-- Dropping the pair commutes with base change. -/
theorem dropPair_map (f : A →+* B)
    (h : (L.map f).member (j + 2) = ((L.map f).member j).comap (shift B N)) :
    dropPair (L.map f) hj hN h = (dropPair L hj hN hL).map f :=
  ext_member fun k hk => by
    rcases le_total k j with hkj | hkj
    · rw [member_map, member_dropPair_of_le L hj hN hL hkj,
        member_dropPair_of_le _ hj hN h hkj, member_map]
    · rw [member_map, member_dropPair_of_ge L hj hN hL hkj hk,
        member_dropPair_of_ge _ hj hN h hkj hk, member_map, coordMap_map_shift]

/-- The chains `M` and `L` with `M k = L k` for `k ≤ j` and `M k = z L (k+2)` for `k ≥ j` are
those with `M` obtained from `L` by dropping the pair. -/
theorem eq_dropPair_iff (M : Chain A N n) :
    M = dropPair L hj hN hL ↔ (∀ k ≤ j, M.member k = L.member k) ∧
      ∀ k, j ≤ k → k ≤ n → M.member k = (L.member (k + 2)).map (shift A N) := by
  refine ⟨fun h => h ▸ ⟨fun k => member_dropPair_of_le L hj hN hL,
    fun k => member_dropPair_of_ge L hj hN hL⟩, fun h => ext_member fun k hk => ?_⟩
  rcases le_total k j with hkj | hkj
  · rw [member_dropPair_of_le L hj hN hL hkj, h.1 k hkj]
  · rw [member_dropPair_of_ge L hj hN hL hkj hk, h.2 k hkj hk]

end DropPair

/-- Base change keeps the condition `L (j+2) = z⁻¹ (L j)`. -/
theorem member_map_eq_comap (L : Chain A N (n + 2)) (hj : j ≤ n) (hN : n + 2 ≤ N)
    (hL : L.member (j + 2) = (L.member j).comap (shift A N)) (f : A →+* B) :
    (L.map f).member (j + 2) = ((L.map f).member j).comap (shift B N) := by
  rw [member_map, member_map, hL,
    coordMap_comap_shift f (L.member_le_range_shift (by omega) (by omega))]

section InsertPair

variable (M : Chain A N n) (L₁ : Chain A N (j + 1)) (hj : j ≤ n) (hN : n + 2 ≤ N)
  (h : L₁.truncate = M.take hj)

include hj hN h

omit hN in
/-- The two chains agree up to `j`. -/
theorem member_eq_of_truncate_eq {k : ℕ} (hk : k ≤ j) : L₁.member k = M.member k := by
  rw [← member_truncate L₁ hk, h, member_take _ hj hk]

/-- The chain `M 1, …, M j, P, z⁻¹ (M j), …, z⁻¹ (M n)` of length `n + 2`, where `P` is the last
member of a chain of length `j + 1` over the first `j` steps of `M`. -/
def insertPair : Chain A N (n + 2) where
  space i := if (i : ℕ) ≤ j then M.member i else if (i : ℕ) = j + 1 then L₁.member (j + 1)
    else (M.member (i - 2)).comap (shift A N)
  space_zero := by
    rw [Fin.val_zero, if_pos (Nat.zero_le j), member_zero]
  le_succ i := by
    have hP : L₁.member (j + 1) ≤ (M.member j).comap (shift A N) := by
      rw [← member_eq_of_truncate_eq M L₁ hj h le_rfl]
      exact map_le_iff_le_comap.1 (L₁.map_shift_member j.lt_succ_self)
    simp only [Fin.val_succ, Fin.val_castSucc]
    split_ifs with h1 h2 h3 h4
    all_goals first | omega | skip
    · exact M.member_mono (Nat.le_succ _)
    · rw [show (i : ℕ) = j by omega, ← member_eq_of_truncate_eq M L₁ hj h le_rfl]
      exact L₁.member_mono (Nat.le_succ _)
    · rw [show (i : ℕ) + 1 - 2 = j by omega]
      exact hP
    · exact comap_mono (M.member_mono (by omega))
  map_shift_le i := by
    simp only [Fin.val_succ, Fin.val_castSucc]
    split_ifs with h1 h2 h3 h4
    all_goals first | omega | skip
    · exact M.map_shift_member (by omega)
    · rw [show (i : ℕ) = j by omega, ← member_eq_of_truncate_eq M L₁ hj h le_rfl]
      exact L₁.map_shift_member j.lt_succ_self
    · rw [show (i : ℕ) + 1 - 2 = j by omega]
      refine (map_comap_le _ _).trans ?_
      rw [← member_eq_of_truncate_eq M L₁ hj h le_rfl]
      exact L₁.member_mono (Nat.le_succ _)
    · refine (map_comap_le _ _).trans (map_le_iff_le_comap.1 ?_)
      have := M.map_shift_member (show (i : ℕ) - 2 < n by omega)
      rwa [show (i : ℕ) - 2 + 1 = i + 1 - 2 by omega] at this
  finite_quotient i := inferInstance
  projective_quotient i := by
    rcases le_or_gt (i : ℕ) j with h1 | h1
    on_goal 2 => rcases eq_or_ne (i : ℕ) (j + 1) with h2 | h2
    · rw [if_pos h1]
      exact M.projective_member _
    · rw [if_neg (not_le.2 h1), if_pos h2]
      exact L₁.projective_member _
    · rw [if_neg (not_le.2 h1), if_neg h2]
      have := M.projective_member ((i : ℕ) - 2)
      exact (quotient_comap_shift (show 0 < N by omega)
        (M.member_le_range_shift (by omega) (by omega))).2.1
  rankAtStalk_quotient i q := by
    rcases le_or_gt (i : ℕ) j with h1 | h1
    on_goal 2 => rcases eq_or_ne (i : ℕ) (j + 1) with h2 | h2
    · rw [if_pos h1]
      exact M.rankAtStalk_member (by omega) q
    · rw [if_neg (not_le.2 h1), if_pos h2, h2]
      exact L₁.rankAtStalk_member le_rfl q
    · rw [if_neg (not_le.2 h1), if_neg h2]
      have := M.projective_member ((i : ℕ) - 2)
      have e1 := (quotient_comap_shift (show 0 < N by omega)
        (M.member_le_range_shift (k := (i : ℕ) - 2) (by omega) (by omega))).2.2 q
      have e2 := M.rankAtStalk_member (k := (i : ℕ) - 2) (by omega) q
      omega

/-- The first members after inserting a pair. -/
theorem member_insertPair_of_le {k : ℕ} (hk : k ≤ j) :
    (insertPair M L₁ hj hN h).member k = M.member k := by
  rw [member_eq_space _ (show k < n + 2 + 1 by omega)]
  exact if_pos hk

/-- The inserted member. -/
theorem member_insertPair_succ :
    (insertPair M L₁ hj hN h).member (j + 1) = L₁.member (j + 1) := by
  rw [member_eq_space _ (show j + 1 < n + 2 + 1 by omega)]
  exact (if_neg (by simp)).trans (if_pos rfl)

/-- The members above the inserted pair. -/
theorem member_insertPair_add_two {k : ℕ} (hk : j ≤ k) (hkn : k ≤ n) :
    (insertPair M L₁ hj hN h).member (k + 2) = (M.member k).comap (shift A N) := by
  rw [member_eq_space _ (show k + 2 < n + 2 + 1 by omega)]
  refine (if_neg (show ¬ k + 2 ≤ j by omega)).trans ((if_neg (show ¬ k + 2 = j + 1 by omega)).trans ?_)
  simp

/-- Inserting a pair lands in the correspondence. -/
theorem insertPair_mem :
    (insertPair M L₁ hj hN h).member (j + 2) =
      ((insertPair M L₁ hj hN h).member j).comap (shift A N) := by
  rw [member_insertPair_add_two M L₁ hj hN h le_rfl hj, member_insertPair_of_le M L₁ hj hN h le_rfl]

end InsertPair

/-- **The correspondence of a cap.**  The chains of length `n + 2` with `L (j+2) = z⁻¹ (L j)` are
the pairs of a chain of length `n` and one of length `j + 1` which agree up to the step `j`. -/
def capEquiv (A : Type) [CommRing A] (hj : j ≤ n) (hN : n + 2 ≤ N) :
    {L : Chain A N (n + 2) // L.member (j + 2) = (L.member j).comap (shift A N)} ≃
      {x : Chain A N n × Chain A N (j + 1) // x.2.truncate = x.1.take hj} where
  toFun L := ⟨(dropPair L.1 hj hN L.2, L.1.take (by omega)),
    (take_dropPair L.1 hj hN L.2).symm⟩
  invFun x := ⟨insertPair x.1.1 x.1.2 hj hN x.2, insertPair_mem x.1.1 x.1.2 hj hN x.2⟩
  left_inv := fun ⟨L, hL⟩ => Subtype.ext (ext_member fun k hk => by
    have h := (take_dropPair L hj hN hL).symm
    dsimp only
    rcases Nat.lt_or_ge k (j + 1) with hkj | hkj
    · rw [member_insertPair_of_le _ _ hj hN h (Nat.le_of_lt_succ hkj),
        member_dropPair_of_le L hj hN hL (Nat.le_of_lt_succ hkj)]
    rcases hkj.eq_or_lt with rfl | hkj
    · rw [member_insertPair_succ _ _ hj hN h, member_take _ _ le_rfl]
    · obtain ⟨l, rfl⟩ : ∃ l, k = l + 2 := ⟨k - 2, by omega⟩
      rw [member_insertPair_add_two _ _ hj hN h (by omega) (by omega),
        member_dropPair_of_ge L hj hN hL (by omega) (by omega),
        comap_map_shift_member L hL (by omega)])
  right_inv := fun ⟨⟨M, L₁⟩, h⟩ => Subtype.ext (Prod.ext
    (ext_member fun k hk => by
      have hL := insertPair_mem M L₁ hj hN h
      dsimp only
      rcases le_total k j with hkj | hkj
      · rw [member_dropPair_of_le _ hj hN hL hkj, member_insertPair_of_le M L₁ hj hN h hkj]
      · rw [member_dropPair_of_ge _ hj hN hL hkj hk,
          member_insertPair_add_two M L₁ hj hN h hkj hk,
          map_comap_eq_self (M.member_le_range_shift hk (by omega))])
    (ext_member fun k hk => by
      rw [member_take _ _ hk]
      rcases hk.eq_or_lt with rfl | hk'
      · exact member_insertPair_succ M L₁ hj hN h
      · rw [member_insertPair_of_le M L₁ hj hN h (Nat.le_of_lt_succ hk'),
          member_eq_of_truncate_eq M L₁ hj h (Nat.le_of_lt_succ hk')]))

/-- The identification commutes with base change. -/
theorem capEquiv_map (hj : j ≤ n) (hN : n + 2 ≤ N) (f : A →+* B)
    (L : {L : Chain A N (n + 2) // L.member (j + 2) = (L.member j).comap (shift A N)}) :
    ((capEquiv B hj hN) ⟨L.1.map f, member_map_eq_comap L.1 hj hN L.2 f⟩).1 =
      (((capEquiv A hj hN L).1.1).map f, ((capEquiv A hj hN L).1.2).map f) :=
  Prod.ext (dropPair_map L.1 hj hN L.2 f (member_map_eq_comap L.1 hj hN L.2 f)) rfl

end Chain

end CautisKamnitzer
