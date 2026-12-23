/-
The algebra of the elementary moves of points on a torus, closed or once-punctured.
-/
import Canon.Lemmas.Garside.PermBraid
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Algebra.Group.Fin.Basic

/-!
# Elementary moves of points on a torus

Points of the torus, seen in the unit square, are numbered from the left. Three kinds of moves are
recorded in a group `G`: `T i` exchanges the points `i`, `i + 1` with the higher one going left, `P`
takes the leftmost point over the left side so that it becomes the rightmost, and `H j` takes the
point `j` down over the bottom side. `MoveRel hole` lists the relations among them. If `hole`
holds, the corner of the square is removed; otherwise a point that passes it may cross the two
sides in either order, which is one more relation.

The product `moveWord T P H π J k = permBraid T π * hProd H J * P ^ k` records a small motion in
which the order of the points changes by `π`, the points in `J` cross the bottom and `k` points
cross the left side. `MoveRel.moveWord_mul` says how two such products compose: it is the
algebraic part of the cocycle from which representations of the braid group of the torus are built.
-/

open Garside.Perm

namespace PuncturedTorusBraid

variable {G : Type*} [Group G] {m : ℕ}

/-- The relations among the elementary moves of `m + 1` points of the torus, which is punctured if
`hole` holds. -/
structure MoveRel (hole : Prop) (T : Fin m → G) (P : G) (H : Fin (m + 1) → G) : Prop where
  /-- The exchanges satisfy the braid relations. -/
  braid : BraidRel T
  /-- The rotation shifts the exchanges. -/
  rot_T : ∀ i j : Fin m, (i : ℕ) + 1 = j → P * T i = T j * P
  /-- Two rotations carry the last exchange to the first. -/
  rot_rot_T : ∀ i j : Fin m, (i : ℕ) + 1 = m → (j : ℕ) = 0 → P * P * T i = T j * P * P
  /-- The rotation shifts the crossings of the bottom. -/
  rot_H : ∀ i : Fin m, P * H i.castSucc = H i.succ * P
  /-- The crossings of the bottom commute. -/
  H_comm : ∀ i j, Commute (H i) (H j)
  /-- An exchange commutes with the crossings of the other points. -/
  H_T : ∀ (j : Fin (m + 1)) (i : Fin m), j ≠ i.castSucc → j ≠ i.succ → Commute (H j) (T i)
  /-- A point may be exchanged before or after it crosses the bottom. -/
  H_succ : ∀ i : Fin m, H i.succ * T i = (T i)⁻¹ * H i.castSucc
  /-- On the closed torus a point may cross the left side before or after it crosses the bottom. -/
  rot_H_last : ¬ hole → P * H (Fin.last m) = H 0 * P

/-- The shift of the places `j ↦ j + k` modulo the number of points. -/
def shift (k : ℕ) : Equiv.Perm (Fin (m + 1)) :=
  Equiv.addRight (Fin.ofNat (m + 1) k)

/-- The value of the shift of the places. -/
theorem shift_val (k : ℕ) (a : Fin (m + 1)) :
    ((shift k a : Fin (m + 1)) : ℕ) = ((a : ℕ) + k) % (m + 1) := by
  simp [shift, Fin.val_add]

/-- A shift by at most the number of points subtracts that number from the places that overflow. -/
theorem shift_val_eq {k : ℕ} (hk : k ≤ m + 1) (a : Fin (m + 1)) :
    ((shift k a : Fin (m + 1)) : ℕ) =
      if (a : ℕ) + k < m + 1 then (a : ℕ) + k else (a : ℕ) + k - (m + 1) := by
  rw [shift_val]
  have := a.isLt
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega)]
    exact Nat.mod_eq_of_lt (by omega)

/-- An adjacent transposition is its own inverse map. -/
@[simp] theorem adjSwap_symm (i : Fin m) : (adjSwap i).symm = adjSwap i :=
  Equiv.symm_swap _ _

variable {hole : Prop} {T : Fin m → G} {P : G} {H : Fin (m + 1) → G}

/-- A left descent of a permutation can be split off its lift. -/
theorem permBraid_eq_mul_of_descent (hT : BraidRel T) {v : Equiv.Perm (Fin (m + 1))} {i : Fin m}
    (h : v⁻¹ i.succ < v⁻¹ i.castSucc) : permBraid T v = T i * permBraid T (adjSwap i * v) := by
  have h1 := invCount_adjSwap_mul_of_gt h
  conv_lhs => rw [← adjSwap_mul_cancel_left i v]
  rw [permBraid_mul hT, permBraid_adjSwap hT]
  rw [adjSwap_mul_cancel_left, invCount_adjSwap]
  omega

/-- A generator is absorbed by the lift of a permutation without a right descent there. -/
theorem permBraid_mul_of_lt (hT : BraidRel T) {v : Equiv.Perm (Fin (m + 1))} {i : Fin m}
    (h : v i.castSucc < v i.succ) : permBraid T v * T i = permBraid T (v * adjSwap i) := by
  rw [← permBraid_adjSwap hT i, ← permBraid_mul hT]
  rw [invCount_mul_adjSwap_of_lt h, invCount_adjSwap]

/-- The inverse of a generator is absorbed by the lift of a permutation with a right descent
there. -/
theorem permBraid_mul_inv_of_gt (hT : BraidRel T) {v : Equiv.Perm (Fin (m + 1))} {i : Fin m}
    (h : v i.succ < v i.castSucc) : permBraid T v * (T i)⁻¹ = permBraid T (v * adjSwap i) := by
  have h' : (v * adjSwap i) i.castSucc < (v * adjSwap i) i.succ := by simpa using h
  rw [mul_inv_eq_iff_eq_mul, permBraid_mul_of_lt hT h', mul_assoc, adjSwap_mul_self, mul_one]

namespace MoveRel

variable (hM : MoveRel hole T P H)
include hM

/-- The product of the crossings of the bottom by a set of points. -/
noncomputable def hProd (J : Finset (Fin (m + 1))) : G :=
  J.noncommProd H fun i _ j _ _ => hM.H_comm i j

/-- The crossings of the empty set. -/
@[simp] theorem hProd_empty : hM.hProd ∅ = 1 :=
  Finset.noncommProd_empty _ _

/-- The crossings of one point. -/
@[simp] theorem hProd_singleton (j : Fin (m + 1)) : hM.hProd {j} = H j :=
  Finset.noncommProd_singleton _ _

/-- The crossings of a set with one more point. -/
theorem hProd_insert {j : Fin (m + 1)} {J : Finset (Fin (m + 1))} (hj : j ∉ J) :
    hM.hProd (insert j J) = H j * hM.hProd J :=
  Finset.noncommProd_insert_of_notMem _ _ _ _ hj

/-- The crossings of two disjoint sets. -/
theorem hProd_union {J J' : Finset (Fin (m + 1))} (h : Disjoint J J') :
    hM.hProd (J ∪ J') = hM.hProd J * hM.hProd J' :=
  Finset.noncommProd_union_of_disjoint h _ _

/-- An exchange commutes with the crossings of a set that avoids both of its points. -/
theorem commute_T_hProd {i : Fin m} {J : Finset (Fin (m + 1))} (h1 : i.castSucc ∉ J)
    (h2 : i.succ ∉ J) : Commute (T i) (hM.hProd J) :=
  Finset.noncommProd_commute _ _ _ _ fun _ hj =>
    (hM.H_T _ _ (fun h => h1 (h ▸ hj)) (fun h => h2 (h ▸ hj))).symm

/-- An exchange passes the crossings of a set that contains only the right one of its points. -/
theorem hProd_mul_T {i : Fin m} {J : Finset (Fin (m + 1))} (h1 : i.castSucc ∉ J)
    (h2 : i.succ ∈ J) :
    hM.hProd J * T i = (T i)⁻¹ * hM.hProd (J.map (adjSwap i).toEmbedding) := by
  have hJ : J.map (adjSwap i).toEmbedding = insert i.castSucc (J.erase i.succ) := by
    ext a
    simp only [Finset.mem_map_equiv, adjSwap_symm, Finset.mem_insert,
      Finset.mem_erase]
    rcases eq_or_ne a i.castSucc with rfl | ha
    · simp [h2]
    rcases eq_or_ne a i.succ with rfl | ha'
    · simp [h1, ha]
    simp [ha, ha', adjSwap_apply_of_ne (fun h => ha (Fin.ext h))
      (fun h => ha' (Fin.ext (by simp [h])))]
  have hc := hM.commute_T_hProd (i := i) (J := J.erase i.succ) (by simp [h1]) (by simp)
  rw [hJ, hM.hProd_insert (by simp [h1]), ← mul_assoc, ← hM.H_succ]
  conv_lhs => rw [← Finset.insert_erase h2, hM.hProd_insert (by simp)]
  rw [mul_assoc, mul_assoc, hc.eq]

/-- Two lifts with crossings between them. If every pair of places that `v` reverses either
avoids `J` and is in its order in `π`, or has only its right place in `J` and is reversed in `π`,
then the crossings move to the end and the lifts combine. -/
theorem permBraid_mul_hProd_mul (π v : Equiv.Perm (Fin (m + 1))) (J : Finset (Fin (m + 1)))
    (h : ∀ a b, a < b → v⁻¹ b < v⁻¹ a →
      (a ∉ J ∧ b ∉ J ∧ π a < π b) ∨ (a ∉ J ∧ b ∈ J ∧ π b < π a)) :
    permBraid T π * hM.hProd J * permBraid T v =
      permBraid T (π * v) * hM.hProd (J.map v⁻¹.toEmbedding) := by
  induction hn : invCount v using Nat.strong_induction_on generalizing π v J with
  | _ n ih =>
    by_cases hv : v = 1
    · subst hv
      have : (1 : Equiv.Perm (Fin (m + 1)))⁻¹.toEmbedding = Function.Embedding.refl _ := by
        ext; simp
      rw [permBraid_one hM.braid, mul_one, mul_one, this, Finset.map_refl]
    obtain ⟨i, hi⟩ := exists_descent_of_ne_one (v := v⁻¹) (by simpa using hv)
    have hcount := invCount_adjSwap_mul_of_gt hi
    have hmem : ∀ a, a ∈ J.map (adjSwap i).toEmbedding ↔ adjSwap i a ∈ J := fun a => by
      rw [Finset.mem_map_equiv, adjSwap_symm]
    have hrec : ∀ a b, a < b → (adjSwap i * v)⁻¹ b < (adjSwap i * v)⁻¹ a →
        (adjSwap i a ∉ J ∧ adjSwap i b ∉ J ∧ π (adjSwap i a) < π (adjSwap i b)) ∨
          (adjSwap i a ∉ J ∧ adjSwap i b ∈ J ∧ π (adjSwap i b) < π (adjSwap i a)) := by
      intro a b hab hlt
      simp only [mul_inv_rev, adjSwap_inv, Equiv.Perm.coe_mul, Function.comp_apply] at hlt
      refine h _ _ (adjSwap_lt_adjSwap hab ?_) hlt
      rintro ⟨rfl, rfl⟩
      rw [adjSwap_succ, adjSwap_castSucc] at hlt
      exact lt_asymm hi hlt
    have key := ih (invCount (adjSwap i * v)) (by omega) (π * adjSwap i) (adjSwap i * v)
      (J.map (adjSwap i).toEmbedding) (fun a b hab hlt => by
        simp only [hmem, Equiv.Perm.coe_mul, Function.comp_apply]
        exact hrec a b hab hlt) rfl
    have hmap : (J.map (adjSwap i).toEmbedding).map (adjSwap i * v)⁻¹.toEmbedding =
        J.map v⁻¹.toEmbedding := by
      rw [Finset.map_map]
      congr 1
      ext a
      simp
    rw [show π * adjSwap i * (adjSwap i * v) = π * v by rw [mul_assoc, adjSwap_mul_cancel_left],
      hmap] at key
    rw [← key, permBraid_eq_mul_of_descent hM.braid hi]
    rcases h _ _ (Fin.castSucc_lt_succ (i := i)) hi with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · have hJ : J.map (adjSwap i).toEmbedding = J := by
        ext a
        rw [hmem]
        rcases eq_or_ne a i.castSucc with rfl | ha
        · simp [h1, h2]
        rcases eq_or_ne a i.succ with rfl | ha'
        · simp [h1, h2]
        rw [adjSwap_apply_of_ne (fun h => ha (Fin.ext h))
          (fun h => ha' (Fin.ext (by simp [h])))]
      rw [hJ, ← permBraid_mul_of_lt hM.braid h3, mul_assoc _ (T i) (hM.hProd J),
        (hM.commute_T_hProd h1 h2).eq]
      simp only [mul_assoc]
    · rw [← permBraid_mul_inv_of_gt hM.braid h3, mul_assoc _ (T i)⁻¹, ← hM.hProd_mul_T h1 h2]
      simp only [mul_assoc]

/-- A power of the rotation shifts an exchange that it does not tear apart. -/
theorem rot_pow_mul_T : ∀ {k : ℕ} {i : Fin m}, k ≤ m + 1 → (i : ℕ) + k + 1 ≠ m + 1 →
    ∃ j : Fin m, (j : ℕ) = (if (i : ℕ) + k + 1 < m + 1 then (i : ℕ) + k
      else (i : ℕ) + k - (m + 1)) ∧ P ^ k * T i = T j * P ^ k
  | 0, i, _, _ => ⟨i, by simp, by simp⟩
  | 1, i, _, h => ⟨⟨i + 1, by omega⟩, by simp; omega,
      by simpa using hM.rot_T i ⟨i + 1, by omega⟩ rfl⟩
  | k + 2, i, hk, h => by
    by_cases hlast : (i : ℕ) + 1 = m
    · have h0 : 0 < m := by omega
      obtain ⟨j, hj, hj'⟩ := rot_pow_mul_T (k := k) (i := ⟨0, h0⟩) (by omega)
        (by simp only; omega)
      refine ⟨j, ?_, ?_⟩
      · rw [hj]; simp only; split_ifs <;> omega
      · have e := hM.rot_rot_T i ⟨0, h0⟩ hlast rfl
        calc P ^ (k + 2) * T i = P ^ k * (P * P * T i) := by
              rw [pow_add, pow_two, mul_assoc]
          _ = P ^ k * T ⟨0, h0⟩ * (P * P) := by rw [e]; simp only [mul_assoc]
          _ = T j * P ^ (k + 2) := by rw [hj', pow_add, pow_two, mul_assoc]
    · have hi : (i : ℕ) + 1 < m := by omega
      obtain ⟨j, hj, hj'⟩ := rot_pow_mul_T (k := k + 1) (i := ⟨i + 1, hi⟩) (by omega)
        (by simp only; omega)
      refine ⟨j, ?_, ?_⟩
      · rw [hj]; simp only; split_ifs <;> omega
      · rw [pow_succ, mul_assoc, hM.rot_T i ⟨i + 1, hi⟩ rfl, ← mul_assoc, hj', mul_assoc]

/-- A power of the rotation shifts the lift of a permutation that it does not tear apart. -/
theorem rot_pow_mul_permBraid {k : ℕ} (hk : k ≤ m + 1) (v : Equiv.Perm (Fin (m + 1)))
    (hv : ∀ a : Fin (m + 1), (a : ℕ) + k < m + 1 ↔ (v a : ℕ) + k < m + 1) :
    P ^ k * permBraid T v = permBraid T (shift k * v * (shift k)⁻¹) * P ^ k := by
  induction hn : invCount v using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    by_cases hv1 : v = 1
    · subst hv1
      simp [permBraid_one hM.braid]
    obtain ⟨i, hi⟩ := exists_descent_of_ne_one (v := v⁻¹) (by simpa using hv1)
    have hcount := invCount_adjSwap_mul_of_gt hi
    have hinv : ∀ a : Fin (m + 1),
        (a : ℕ) + k < m + 1 ↔ ((v⁻¹ a : Fin (m + 1)) : ℕ) + k < m + 1 := fun a => by
      simpa using (hv (v⁻¹ a)).symm
    have hi' : (i : ℕ) + k + 1 ≠ m + 1 := by
      intro heq
      have h1 := hinv i.castSucc
      have h2 := hinv i.succ
      have h3 : ((v⁻¹ i.succ : Fin (m + 1)) : ℕ) < v⁻¹ i.castSucc := hi
      simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
      omega
    obtain ⟨j, hj, hj'⟩ := hM.rot_pow_mul_T hk hi'
    have hc : shift k i.castSucc = j.castSucc ∧ shift k i.succ = j.succ := by
      constructor <;> ext <;>
        simp only [shift_val_eq hk, Fin.val_castSucc, Fin.val_succ, hj] <;>
        split_ifs <;> omega
    have hswap : adjSwap j = shift k * adjSwap i * (shift k)⁻¹ := by
      rw [adjSwap, adjSwap, ← hc.1, ← hc.2, Equiv.swap_apply_apply]
    have hrec := ih (invCount (adjSwap i * v)) (by omega) (adjSwap i * v) (fun a => by
      rw [hv a]
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, adjSwap_val]
      split_ifs <;> omega) rfl
    rw [permBraid_eq_mul_of_descent hM.braid hi, ← mul_assoc, hj', mul_assoc, hrec, ← mul_assoc]
    congr 1
    rw [show shift k * (adjSwap i * v) * (shift k)⁻¹ =
      adjSwap j * (shift k * v * (shift k)⁻¹) by rw [hswap]; group]
    refine (permBraid_eq_mul_of_descent hM.braid ?_).symm
    simp only [mul_inv_rev, Equiv.Perm.coe_mul, Function.comp_apply, ← hc.1, ← hc.2,
      Equiv.Perm.inv_def, Equiv.symm_apply_apply, Equiv.symm_symm]
    have h1 := hinv i.castSucc
    have h2 := hinv i.succ
    rw [Fin.lt_def, shift_val_eq hk, shift_val_eq hk]
    simp only [Equiv.Perm.inv_def, Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hi h1 h2
    split_ifs <;> omega

/-- A power of the rotation shifts a crossing; on the punctured torus this holds as long as the
point stays to the right. -/
theorem rot_pow_mul_H : ∀ {k : ℕ} {j : Fin (m + 1)}, (hole → (j : ℕ) + k < m + 1) →
    P ^ k * H j = H (shift k j) * P ^ k
  | 0, j, _ => by simp [shift]
  | k + 1, j, h => by
    have hs : shift k (shift 1 j) = shift (k + 1) j := by
      ext
      simp only [shift_val, Nat.mod_add_mod]
      congr 1
      omega
    have e : P * H j = H (shift 1 j) * P := by
      induction j using Fin.lastCases with
      | last =>
        rw [show shift 1 (Fin.last m) = 0 from Fin.ext (by simp [shift_val])]
        exact hM.rot_H_last fun hp => absurd (h hp) (by simp)
      | cast i =>
        rw [show shift 1 i.castSucc = i.succ from Fin.ext (by
          simp [shift_val, Nat.mod_eq_of_lt (Nat.succ_lt_succ i.isLt)])]
        exact hM.rot_H i
    rw [pow_succ, mul_assoc, e, ← mul_assoc, rot_pow_mul_H fun hp => ?_, hs, mul_assoc]
    have := h hp
    rw [shift_val, Nat.mod_eq_of_lt (by omega)]
    omega

/-- A power of the rotation shifts the crossings of a set; on the punctured torus this holds as
long as the set stays to the right. -/
theorem rot_pow_mul_hProd {k : ℕ} {J : Finset (Fin (m + 1))}
    (h : hole → ∀ j ∈ J, (j : ℕ) + k < m + 1) :
    P ^ k * hM.hProd J = hM.hProd (J.map (shift k).toEmbedding) * P ^ k := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.map_insert, hM.hProd_insert ha,
      hM.hProd_insert (by simpa using ha), ← mul_assoc,
      hM.rot_pow_mul_H fun hp => h hp a (Finset.mem_insert_self a s), mul_assoc,
      ih fun hp j hj => h hp j (Finset.mem_insert_of_mem hj), ← mul_assoc]
    rfl

/-- The product recorded by a small motion: the order of the points changes by `π`, the points in
`J` cross the bottom and `k` points cross the left side. -/
noncomputable def moveWord (π : Equiv.Perm (Fin (m + 1))) (J : Finset (Fin (m + 1))) (k : ℕ) :
    G :=
  permBraid T π * hM.hProd J * P ^ k

/-- The motion in which nothing changes. -/
@[simp] theorem moveWord_one : hM.moveWord 1 ∅ 0 = 1 := by
  simp [moveWord, permBraid_one hM.braid]

/-- Composition of two small motions. -/
theorem moveWord_mul {π π' v : Equiv.Perm (Fin (m + 1))} {J J' : Finset (Fin (m + 1))} {k k' : ℕ}
    (hk : k ≤ m + 1) (hv : v = shift k * π' * (shift k)⁻¹)
    (hblock : ∀ a : Fin (m + 1), (a : ℕ) + k < m + 1 ↔ (π' a : ℕ) + k < m + 1)
    (hinv : ∀ a b, a < b → v⁻¹ b < v⁻¹ a →
      (a ∉ J ∧ b ∉ J ∧ π a < π b) ∨ (a ∉ J ∧ b ∈ J ∧ π b < π a))
    (hJ' : hole → ∀ j ∈ J', (j : ℕ) + k < m + 1)
    (hdisj : Disjoint (J.map v⁻¹.toEmbedding) (J'.map (shift k).toEmbedding)) :
    hM.moveWord π J k * hM.moveWord π' J' k' =
      hM.moveWord (π * v) (J.map v⁻¹.toEmbedding ∪ J'.map (shift k).toEmbedding) (k + k') := by
  simp only [moveWord, hM.hProd_union hdisj, ← mul_assoc (permBraid T (π * v))]
  rw [← hM.permBraid_mul_hProd_mul π v J hinv]
  calc permBraid T π * hM.hProd J * P ^ k * (permBraid T π' * hM.hProd J' * P ^ k')
      = permBraid T π * hM.hProd J * (P ^ k * permBraid T π') * hM.hProd J' * P ^ k' := by
        simp only [mul_assoc]
    _ = permBraid T π * hM.hProd J * permBraid T v * (P ^ k * hM.hProd J') * P ^ k' := by
        rw [hM.rot_pow_mul_permBraid hk π' hblock, ← hv]; simp only [mul_assoc]
    _ = _ := by rw [hM.rot_pow_mul_hProd hJ', pow_add]; simp only [mul_assoc]

end MoveRel

end PuncturedTorusBraid
