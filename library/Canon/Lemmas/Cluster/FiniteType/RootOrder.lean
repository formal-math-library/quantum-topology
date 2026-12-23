import Canon.Lemmas.Cluster.FiniteType.RootLattice
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat

/-!
# An ordering of the positive roots along a Coxeter element

For an ordering of the indices, reflecting repeatedly in the first one and moving it to the end
turns every positive root negative after finitely many steps. The step at which this happens
orders the positive roots so that the Euler form is non-negative forwards and non-positive
backwards along the order. For a quiver of finite type this is the directedness of its category of
representations; here it is proved by reflections alone.

## Main declarations

* `Cluster.PosCartan.euler_refl_rotate`: a reflection in the first index moves it to the end.
* `Cluster.PosCartan.exists_isRootKey`: the ordering exists.
-/

namespace Cluster

namespace PosCartan

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (M : PosCartan ι)

/-- The Euler form only depends on the order that the ranks define. -/
theorem euler_congr {r r' : ι → ℕ} (h : ∀ i j, r i < r j ↔ r' i < r' j) (x y : ι → ℤ) :
    M.euler r x y = M.euler r' x y := by
  simp only [euler, eulerMatrix, h]

/-- The reflection in the first index `i` of an ordering carries its Euler form to that of the
ordering with `i` moved to the end. -/
theorem euler_refl_rotate {r r' : ι → ℕ} {i : ι} (hfirst : ∀ j, j ≠ i → r i < r j)
    (hlast : ∀ j, j ≠ i → r' j < r' i)
    (hrest : ∀ p q, p ≠ i → q ≠ i → (r' p < r' q ↔ r p < r q)) (x y : ι → ℤ) :
    M.euler r' (M.refl i x) (M.refl i y) = M.euler r x y := by
  have hdiff : ∀ p q, M.eulerMatrix r p q - M.eulerMatrix r' p q =
      (if q = i then M.d i * M.A i p else 0) - (if p = i then M.d i * M.A i q else 0) := by
    intro p q
    by_cases hpq : p = q
    · subst hpq; simp [eulerMatrix]
    · by_cases hq : q = i
      · subst hq
        simp [eulerMatrix, hpq, hfirst p hpq, (hlast p hpq).not_gt, M.symm p q]
      · by_cases hp : p = i
        · subst hp
          simp [eulerMatrix, hpq, hq, hlast q hq, (hfirst q hq).not_gt]
        · simp [eulerMatrix, hpq, hp, hq, hrest q p hq hp]
  have hd : M.euler r x y - M.euler r' x y =
      y i * (M.d i * M.coroot i x) - x i * (M.d i * M.coroot i y) := by
    calc M.euler r x y - M.euler r' x y
        = ∑ p, ∑ q, x p * ((if q = i then M.d i * M.A i p else 0) -
            (if p = i then M.d i * M.A i q else 0)) * y q := by
          simp only [euler, ← sum_sub_distrib, ← hdiff]
          exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
      _ = _ := by
          simp [coroot, mul_sub, sub_mul, sum_sub_distrib, mul_sum]
          congr 1 <;> exact sum_congr rfl fun _ _ => by ring
  have hcol : M.euler r' x (simpleRoot ι i) = x i * M.d i := by
    simp only [euler, simpleRoot, Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq',
      mem_univ, if_true]
    rw [sum_eq_single i (fun p _ hp => by simp [eulerMatrix, hp, (hlast p hp).not_gt])
      (fun h => absurd (mem_univ i) h)]
    simp [eulerMatrix]
  have hrow : M.euler r' (simpleRoot ι i) y = M.d i * (M.coroot i y - y i) := by
    simp only [euler, simpleRoot, Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_irrel,
      sum_const_zero, sum_ite_eq', mem_univ, if_true, mul_sub, coroot, LinearMap.coe_mk,
      AddHom.coe_mk, mul_sum]
    rw [eq_sub_iff_add_eq', ← sum_erase_add _ _ (mem_univ i),
      ← sum_erase_add univ (fun q => M.d i * (M.A i q * y q)) (mem_univ i)]
    rw [sum_congr rfl fun q hq => show M.eulerMatrix r' i q * y q = M.d i * (M.A i q * y q) by
      simp [eulerMatrix, (ne_of_mem_erase hq).symm, hlast q (ne_of_mem_erase hq), mul_assoc]]
    simp [eulerMatrix, M.diag]
    ring
  have hdiag : M.euler r' (simpleRoot ι i) (simpleRoot ι i) = M.d i := by
    simp only [euler, simpleRoot, Pi.single_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
      mul_zero, sum_ite_eq', mem_univ, if_true]
    simp [eulerMatrix]
  have hs : ∀ z, M.refl i z = z + (-M.coroot i z) • simpleRoot ι i := fun z => by
    rw [refl_apply]; module
  rw [hs x, hs y, euler_add_smul, add_smul_euler, add_smul_euler, hcol, hrow, hdiag]
  linear_combination -hd

/-- Against the first simple root of an ordering the Euler form reads off a coordinate. -/
theorem euler_first_left {r : ι → ℕ} {i : ι} (hfirst : ∀ j, j ≠ i → r i < r j) (y : ι → ℤ) :
    M.euler r (simpleRoot ι i) y = M.d i * y i := by
  simp only [euler, simpleRoot, Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_irrel,
    sum_const_zero, sum_ite_eq', mem_univ, if_true]
  rw [sum_eq_single i (fun q _ hq => by simp [eulerMatrix, hq.symm, (hfirst q hq).not_gt])
    (fun h => absurd (mem_univ i) h)]
  simp [eulerMatrix]

/-- With the first simple root on the right the Euler form reads off minus a coordinate of the
reflected vector. -/
theorem euler_first_right {r : ι → ℕ} {i : ι} (hr : r.Injective)
    (hfirst : ∀ j, j ≠ i → r i < r j) (y : ι → ℤ) :
    M.euler r y (simpleRoot ι i) = -(M.d i * M.refl i y i) := by
  have h := M.euler_add_euler hr (simpleRoot ι i) y
  rw [M.euler_first_left hfirst, form_simpleRoot] at h
  simp [refl_apply, simpleRoot] at h ⊢
  linarith

/-- The rank of an index in an ordering: the number of indices before it. -/
def position (r : ι → ℕ) (i : ι) : ℕ :=
  #{j | r j < r i}

omit [DecidableEq ι] in
/-- The positions are below the number of indices. -/
theorem position_lt (r : ι → ℕ) (i : ι) : position r i < Fintype.card ι :=
  card_lt_univ_of_notMem (x := i) (by simp)

omit [DecidableEq ι] in
/-- The positions keep the order of the ranks. -/
theorem position_lt_position {r : ι → ℕ} {i j : ι} : position r i < position r j ↔ r i < r j := by
  have key : ∀ a b, r a ≤ r b → position r a ≤ position r b := fun a b hab =>
    card_le_card fun p hp => by simp only [mem_filter, mem_univ, true_and] at hp ⊢; omega
  refine ⟨fun h => not_le.1 fun h' => (key j i h').not_gt h, fun h => ?_⟩
  refine card_lt_card ⟨fun p hp => ?_, fun hsub => ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hp ⊢; omega
  · simpa using hsub (by simp [h] : i ∈ ({p | r p < r j} : Finset ι))

variable (r : ι → ℕ)

/-- The rank of an index after `N` steps of moving the first index to the end. -/
def rotatedRank (N : ℕ) (i : ι) : ℕ :=
  (((position r i : ℤ) - N) % (Fintype.card ι : ℤ)).toNat

variable {r}

omit [DecidableEq ι] in
/-- The first index after any number of steps. -/
theorem exists_rotatedRank_eq_zero [Nonempty ι] (hr : r.Injective) (N : ℕ) :
    ∃ i, position r i = N % Fintype.card ι ∧ rotatedRank r N i = 0 := by
  have hn : 0 < Fintype.card ι := Fintype.card_pos
  have hinj : Function.Injective fun i => (⟨position r i, position_lt r i⟩ : Fin (Fintype.card ι)) :=
    fun i j h => hr <| by
      rw [Fin.mk.injEq] at h
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h' | h' <;> have := position_lt_position.2 h' <;> omega
  have hbij := (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by simp⟩
  obtain ⟨i, hi⟩ := hbij.2 ⟨N % Fintype.card ι, Nat.mod_lt _ hn⟩
  have hi' : position r i = N % Fintype.card ι := Fin.mk.inj_iff.1 hi
  refine ⟨i, hi', ?_⟩
  rw [rotatedRank, hi', Int.natCast_mod, Int.emod_sub_emod, sub_self]
  simp

omit [DecidableEq ι] in
/-- The rotated ranks are injective. -/
theorem rotatedRank_injective (hr : r.Injective) (N : ℕ) : (rotatedRank r N).Injective := by
  intro i j h
  have : Nonempty ι := ⟨i⟩
  have hn : (0 : ℤ) < (Fintype.card ι : ℤ) := by exact_mod_cast Fintype.card_pos
  have h' : ((position r i : ℤ) - N) % Fintype.card ι = ((position r j : ℤ) - N) % Fintype.card ι := by
    have h1 := Int.emod_nonneg ((position r i : ℤ) - N) hn.ne'
    have h2 := Int.emod_nonneg ((position r j : ℤ) - N) hn.ne'
    simp only [rotatedRank] at h
    omega
  rw [Int.emod_sub_cancel_right, Int.emod_eq_of_lt (by omega) (by exact_mod_cast position_lt r i),
    Int.emod_eq_of_lt (by omega) (by exact_mod_cast position_lt r j)] at h'
  refine hr ?_
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h'' | h'' <;> have := position_lt_position.2 h'' <;> omega

omit [DecidableEq ι] in
/-- One step of the rotation sends the first index to the end and lowers the other ranks. -/
theorem rotatedRank_succ (N : ℕ) (i : ι) :
    rotatedRank r (N + 1) i =
      if rotatedRank r N i = 0 then Fintype.card ι - 1 else rotatedRank r N i - 1 := by
  have : Nonempty ι := ⟨i⟩
  have hn : (0 : ℤ) < (Fintype.card ι : ℤ) := by exact_mod_cast Fintype.card_pos
  set a := (position r i : ℤ) - N with ha
  have h1 := Int.emod_nonneg a hn.ne'
  have h2 := Int.emod_lt_of_pos a hn
  have h3 : (position r i : ℤ) - (N + 1 : ℕ) = a - 1 := by push_cast; omega
  simp only [rotatedRank, ← ha, h3]
  rw [← Int.emod_sub_emod]
  split_ifs with h
  · rw [show a % (Fintype.card ι : ℤ) - 1 = ((Fintype.card ι : ℤ) - 1) + (-1) * Fintype.card ι by
      omega, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  · rw [Int.emod_eq_of_lt (by omega) (by omega)]
    omega

variable (r)

open Classical in
/-- The product of the first `N` reflections of the rotation, the last one on the left. -/
noncomputable def passMap : ℕ → (ι → ℤ) ≃ₗ[ℤ] (ι → ℤ)
  | 0 => LinearEquiv.refl ℤ _
  | N + 1 =>
    if h : ∃ i, rotatedRank r N i = 0 then (passMap N).trans (M.refl h.choose) else passMap N

variable {r}

/-- One step of the pass is the reflection in the current first index. -/
theorem passMap_succ (hr : r.Injective) {N : ℕ} {i : ι} (hi : rotatedRank r N i = 0) (x : ι → ℤ) :
    M.passMap r (N + 1) x = M.refl i (M.passMap r N x) := by
  have h : ∃ j, rotatedRank r N j = 0 := ⟨i, hi⟩
  have : h.choose = i := rotatedRank_injective hr N (h.choose_spec.trans hi.symm)
  simp [passMap, dif_pos h, this]

/-- The current Euler form is the first one carried along the pass. -/
theorem euler_passMap [Nonempty ι] (hr : r.Injective) (N : ℕ) (x y : ι → ℤ) :
    M.euler (rotatedRank r N) (M.passMap r N x) (M.passMap r N y) = M.euler r x y := by
  induction N with
  | zero =>
    refine M.euler_congr (fun i j => ?_) x y
    have hpos : ∀ p, rotatedRank r 0 p = position r p := fun p => by
      rw [rotatedRank, Nat.cast_zero, sub_zero,
        Int.emod_eq_of_lt (by omega) (by exact_mod_cast position_lt r p)]
      omega
    rw [hpos, hpos, position_lt_position]
  | succ N ih =>
    obtain ⟨i, -, hi⟩ := exists_rotatedRank_eq_zero hr N
    rw [M.passMap_succ hr hi, M.passMap_succ hr hi, ← ih]
    have hne : ∀ j, j ≠ i → rotatedRank r N j ≠ 0 := fun j hj h =>
      hj (rotatedRank_injective hr N (h.trans hi.symm))
    refine M.euler_refl_rotate (fun j hj => ?_) (fun j hj => ?_) (fun p q hp hq => ?_) _ _
    · have := hne j hj; omega
    · have h2 : rotatedRank r N j < Fintype.card ι := by
        have hn : (0 : ℤ) < (Fintype.card ι : ℤ) := by exact_mod_cast Fintype.card_pos
        have := Int.emod_lt_of_pos ((position r j : ℤ) - N) hn
        simp only [rotatedRank]
        omega
      rw [rotatedRank_succ, rotatedRank_succ, if_neg (hne j hj), if_pos hi]
      have := hne j hj
      omega
    · rw [rotatedRank_succ, rotatedRank_succ, if_neg (hne p hp), if_neg (hne q hq)]
      have := hne p hp
      have := hne q hq
      omega

/-- During the first pass a coordinate changes only at the step of its index. -/
theorem passMap_apply [Nonempty ι] (hr : r.Injective) (x : ι → ℤ) {N : ℕ}
    (hN : N ≤ Fintype.card ι) (j : ι) (hj : N ≤ position r j) : M.passMap r N x j = x j := by
  induction N with
  | zero => rfl
  | succ N ih =>
    obtain ⟨i, hi', hi⟩ := exists_rotatedRank_eq_zero hr N
    rw [Nat.mod_eq_of_lt (by omega)] at hi'
    rw [M.passMap_succ hr hi, M.refl_apply_of_ne (fun h => by subst h; omega),
      ih (by omega) (by omega)]

/-- After its step a coordinate keeps its value until the end of the first pass. -/
theorem passMap_apply_of_lt [Nonempty ι] (hr : r.Injective) (x : ι → ℤ) {N K : ℕ}
    (hNK : N + K ≤ Fintype.card ι) (j : ι) (hj : position r j < N) :
    M.passMap r (N + K) x j = M.passMap r N x j := by
  induction K with
  | zero => rfl
  | succ K ih =>
    obtain ⟨i, hi', hi⟩ := exists_rotatedRank_eq_zero hr (N + K)
    rw [Nat.mod_eq_of_lt (by omega)] at hi'
    rw [← Nat.add_assoc, M.passMap_succ hr hi, M.refl_apply_of_ne (fun h => by subst h; omega),
      ih (by omega)]

/-- A Coxeter element fixes no non-zero vector. -/
theorem eq_zero_of_passMap_eq [Nonempty ι] (hr : r.Injective) {x : ι → ℤ}
    (hx : M.passMap r (Fintype.card ι) x = x) : x = 0 := by
  have hall : ∀ N, N ≤ Fintype.card ι → M.passMap r N x = x := fun N hN => funext fun j => by
    by_cases hj : N ≤ position r j
    · exact M.passMap_apply hr x hN j hj
    · obtain ⟨K, hK⟩ := Nat.le.dest hN
      rw [← M.passMap_apply_of_lt hr x hK.le j (by omega), hK, hx]
  refine M.eq_zero_of_coroot fun i => ?_
  obtain ⟨j, hj', hj⟩ := exists_rotatedRank_eq_zero hr (position r i)
  rw [Nat.mod_eq_of_lt (position_lt r i)] at hj'
  have hij : j = i := hr <| by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h <;> have := position_lt_position.2 h <;> omega
  subst hij
  have h1 := hall (position r j + 1) (position_lt r j)
  rw [M.passMap_succ hr hj, hall _ (position_lt r j).le, refl_apply] at h1
  have h2 := congrFun h1 j
  simp [simpleRoot] at h2
  omega

/-- A complete pass may be done first. -/
theorem passMap_card_add [Nonempty ι] (hr : r.Injective) (N : ℕ) (x : ι → ℤ) :
    M.passMap r (Fintype.card ι + N) x = M.passMap r N (M.passMap r (Fintype.card ι) x) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    obtain ⟨i, -, hi⟩ := exists_rotatedRank_eq_zero hr N
    have hi' : rotatedRank r (Fintype.card ι + N) i = 0 := by
      rw [rotatedRank] at hi ⊢
      rw [show (position r i : ℤ) - (Fintype.card ι + N : ℕ) =
        ((position r i : ℤ) - N) + (-1) * Fintype.card ι by push_cast; ring,
        Int.add_mul_emod_self_right, hi]
    rw [← Nat.add_assoc, M.passMap_succ hr hi', M.passMap_succ hr hi, ih]

/-- A root stays a root along the pass. -/
theorem IsRoot.passMap {M : PosCartan ι} [Nonempty ι] (hr : r.Injective) {x : ι → ℤ}
    (h : M.IsRoot x) (N : ℕ) : M.IsRoot (M.passMap r N x) := by
  induction N with
  | zero => exact h
  | succ N ih =>
    obtain ⟨i, -, hi⟩ := exists_rotatedRank_eq_zero hr N
    rw [M.passMap_succ hr hi]
    exact ih.refl i

/-- Every root is non-positive at some step of the pass. -/
theorem IsRoot.exists_not_isPosVec {M : PosCartan ι} [Nonempty ι] (hr : r.Injective) {x : ι → ℤ}
    (h : M.IsRoot x) : ∃ N, ¬ IsPosVec (M.passMap r N x) := by
  by_contra hc
  push Not at hc
  set G := M.passMap r (Fintype.card ι)
  set orb : ℕ → ι → ℤ := fun m => M.passMap r (Fintype.card ι * m) x
  have horb : ∀ m, orb (m + 1) = G (orb m) := by
    have hcomm : ∀ m z, M.passMap r (Fintype.card ι * m) (G z) =
        G (M.passMap r (Fintype.card ι * m) z) := by
      intro m
      induction m with
      | zero => intro z; simp [G, PosCartan.passMap]
      | succ m ih =>
        intro z
        rw [Nat.mul_succ, Nat.add_comm, M.passMap_card_add hr, M.passMap_card_add hr, ih]
    intro m
    simp only [orb]
    rw [Nat.mul_succ, Nat.add_comm, M.passMap_card_add hr]
    exact hcomm m x
  have hfin : (Set.range orb).Finite := M.finite_setOf_isRoot.subset <| by
    rintro _ ⟨m, rfl⟩
    exact h.passMap hr _
  obtain ⟨a, b, hab, hne⟩ : ∃ a b, a < b ∧ orb a = orb b := by
    by_contra hcon
    push Not at hcon
    exact Set.infinite_range_of_injective (fun a b e => by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h' | h'
      · exact hcon a b h' e
      · exact hcon b a h' e.symm) hfin
  set w := ∑ m ∈ Finset.Ico a b, orb m with hw
  have hfix : G w = w := by
    rw [hw, map_sum]
    simp only [← horb]
    have h1 := sum_Ico_succ_top hab.le orb
    have h2 := sum_eq_sum_Ico_succ_bot (show a < b + 1 by omega) orb
    rw [sum_Ico_add' orb a b 1]
    rw [h2, hne, add_comm] at h1
    exact add_right_cancel h1
  have hzero := M.eq_zero_of_passMap_eq hr hfix
  refine (hc (Fintype.card ι * a)).2 (funext fun i => le_antisymm ?_ ((hc _).1 i))
  have hsingle := single_le_sum (f := fun m => orb m i) (fun m _ => (hc _).1 i)
    (mem_Ico.2 ⟨le_rfl, hab⟩)
  rw [← Finset.sum_apply, ← hw, hzero] at hsingle
  exact hsingle

/-- A key orders the positive roots so that the Euler form is non-negative forwards and
non-positive backwards. -/
def IsRootKey (r : ι → ℕ) (key : (ι → ℤ) → ℕ) : Prop :=
  ∀ a b, M.IsRoot a → IsPosVec a → M.IsRoot b → IsPosVec b →
    (key a = key b → a = b) ∧ (key a < key b → 0 ≤ M.euler r a b ∧ M.euler r b a ≤ 0)

/-- The positive roots of an ordering have a key. -/
theorem exists_isRootKey (hr : r.Injective) : ∃ key, M.IsRootKey r key := by
  classical
  refine ⟨fun x => if h : ∃ N, ¬ IsPosVec (M.passMap r N x) then Nat.find h else 0, ?_⟩
  intro a b ha hpa hb hpb
  have : Nonempty ι := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    exact hpa.2 (funext fun i => isEmptyElim i)
  have ea := ha.exists_not_isPosVec hr
  have eb := hb.exists_not_isPosVec hr
  simp only [dif_pos ea, dif_pos eb]
  have hlast : ∀ x, M.IsRoot x → IsPosVec x → ∀ h : ∃ N, ¬ IsPosVec (M.passMap r N x),
      ∃ N i, Nat.find h = N + 1 ∧ rotatedRank r N i = 0 ∧
        M.passMap r N x = simpleRoot ι i := by
    intro x hx hpx h
    have h0 : Nat.find h ≠ 0 := fun e => by
      have := Nat.find_spec h
      rw [e] at this
      exact this hpx
    obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero h0
    obtain ⟨i, -, hi⟩ := exists_rotatedRank_eq_zero hr N
    refine ⟨N, i, hN, hi, ?_⟩
    by_contra hne
    have hpos : IsPosVec (M.passMap r N x) := not_not.1 (Nat.find_min h (by omega))
    have := Nat.find_spec h
    rw [hN, M.passMap_succ hr hi] at this
    exact this ((hx.passMap hr N).isPosVec_refl hpos hne)
  obtain ⟨N, i, hNa, hi, hai⟩ := hlast a ha hpa ea
  refine ⟨fun e => ?_, fun hlt => ?_⟩
  · obtain ⟨N', i', hNb, hi', hbi⟩ := hlast b hb hpb eb
    obtain rfl : N = N' := by omega
    obtain rfl : i = i' := rotatedRank_injective hr N (hi.trans hi'.symm)
    exact (M.passMap r N).injective (hai.trans hbi.symm)
  · have hfirst : ∀ j, j ≠ i → rotatedRank r N i < rotatedRank r N j := fun j hj => by
      have : rotatedRank r N j ≠ 0 := fun h => hj (rotatedRank_injective hr N (h.trans hi.symm))
      omega
    have hbN : IsPosVec (M.passMap r N b) := not_not.1 (Nat.find_min eb (by omega))
    have hbN' : IsPosVec (M.passMap r (N + 1) b) := not_not.1 (Nat.find_min eb (by omega))
    rw [M.passMap_succ hr hi] at hbN'
    rw [← M.euler_passMap hr N a b, ← M.euler_passMap hr N b a, hai, M.euler_first_left hfirst,
      M.euler_first_right (rotatedRank_injective hr N) hfirst]
    have hd := M.d_pos i
    exact ⟨mul_nonneg hd.le (hbN.1 i), neg_nonpos.2 (mul_nonneg hd.le (hbN'.1 i))⟩

end PosCartan

end Cluster
