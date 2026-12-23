import Canon.GroupTheory.Coxeter.Basic
import Canon.Lemmas.Coxeter.TitsConjecture.BipartiteBraid
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Folding a small type Coxeter graph onto an arbitrary one

For a Coxeter matrix `M` on `S` and a natural number `N`, `CoxeterMatrix.foldGraph M N` is the
small type graph on `S × Fin N` in which `(s, i)` and `(t, j)` are joined when `s ≠ t`,
`M s t ≠ 2`, and `i`, `j` are consecutive inside one of the blocks of length `M s t - 1`
(length `2` when there is no relation). If every block length divides `N`, a family on
`S × Fin N` with the braid relations of this graph yields, by taking products over `Fin N`, a
family on `S` with the braid relations of `M` (Crisp–Paris, following Brieskorn–Saito).

* `CoxeterMatrix.foldGraph`: the graph.
* `CoxeterMatrix.exists_foldWidth_dvd`: an admissible `N` exists.
* `CoxeterMatrix.foldGraph_exists_adj`: every vertex over `s` has a neighbour over each `t`
  with `M s t ≠ 2`.
* `CoxeterMatrix.braidRelationsHold_foldProd`: the folding.
-/

open CoxeterSystem

namespace CoxeterSystem

/-- Mapping an alternating word gives the alternating word of the images. -/
theorem map_alternatingWord {B C : Type*} (f : B → C) (k : ℕ) : ∀ a b : B,
    (alternatingWord a b k).map f = alternatingWord (f a) (f b) k := by
  induction k with
  | zero => intro a b; simp [alternatingWord]
  | succ k ih => intro a b; simp [alternatingWord_succ, ih]

variable {G : Type*} [Monoid G]

/-- An element that commutes with both letters commutes with an alternating product of them. -/
theorem commute_alternatingWord_prod {x : G} (k : ℕ) : ∀ {a b : G}, Commute x a → Commute x b →
    Commute x (alternatingWord a b k).prod := by
  induction k with
  | zero => intro a b _ _; simp [alternatingWord]
  | succ k ih =>
    intro a b ha hb
    rw [alternatingWord_succ, List.concat_eq_append, List.prod_append, List.prod_singleton]
    exact (ih hb ha).mul_right hb

/-- The alternating product of `a * a'` and `b * b'` factors when `a'`, `b'` commute with `a`
and `b`. -/
theorem alternatingWord_prod_mul (k : ℕ) : ∀ {a b a' b' : G}, Commute a' a → Commute a' b →
    Commute b' a → Commute b' b →
    (alternatingWord (a * a') (b * b') k).prod =
      (alternatingWord a b k).prod * (alternatingWord a' b' k).prod := by
  induction k with
  | zero => intros; simp [alternatingWord]
  | succ k ih =>
    intro a b a' b' haa hab hba hbb
    have h : Commute b (alternatingWord b' a' k).prod :=
      commute_alternatingWord_prod k hbb.symm hab.symm
    simp only [alternatingWord_succ, List.concat_eq_append, List.prod_append,
      List.prod_singleton]
    rw [ih hbb hba hab haa, mul_assoc, ← mul_assoc _ b b', ← h.eq]
    simp only [mul_assoc]

/-- If pairs `(a p, b p)` satisfy the braid relation of length `k` and different pairs commute,
then the products of the `a p` and of the `b p` satisfy it. -/
theorem alternatingWord_prod_listProd {ι : Type*} (a b : ι → G) (k : ℕ) (l : List ι)
    (hrel : ∀ p ∈ l, (alternatingWord (a p) (b p) k).prod = (alternatingWord (b p) (a p) k).prod)
    (hcomm : l.Pairwise fun p q =>
      Commute (a q) (a p) ∧ Commute (a q) (b p) ∧ Commute (b q) (a p) ∧ Commute (b q) (b p)) :
    (alternatingWord (l.map a).prod (l.map b).prod k).prod =
      (alternatingWord (l.map b).prod (l.map a).prod k).prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨hp, hl⟩ := List.pairwise_cons.1 hcomm
    have key : ∀ f : ι → G, ∀ x : G, (∀ q ∈ l, Commute (f q) x) → Commute (l.map f).prod x :=
      fun f x hx => Commute.list_prod_left _ _ fun y hy => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
        exact hx q hq
    simp only [List.map_cons, List.prod_cons]
    rw [alternatingWord_prod_mul k (key a _ fun q hq => (hp q hq).1)
        (key a _ fun q hq => (hp q hq).2.1) (key b _ fun q hq => (hp q hq).2.2.1)
        (key b _ fun q hq => (hp q hq).2.2.2),
      alternatingWord_prod_mul k (key b _ fun q hq => (hp q hq).2.2.2)
        (key b _ fun q hq => (hp q hq).2.2.1) (key a _ fun q hq => (hp q hq).2.1)
        (key a _ fun q hq => (hp q hq).1),
      hrel p List.mem_cons_self, ih (fun q hq => hrel q (List.mem_cons_of_mem _ hq)) hl]

end CoxeterSystem

namespace Garside.Perm

variable {G : Type*} [Monoid G]

/-- The product of pairwise commuting elements indexed by a list of consecutive blocks of length
`d`, split by parity inside each block, is the product over all indices. -/
theorem prod_blocks_parityLayer (g : ℕ → G) (hg : ∀ i j, Commute (g i) (g j)) (d k e : ℕ) :
    ((List.range k).flatMap fun b =>
      [((parityLayer d e).map fun i : Fin d => g (b * d + (i : ℕ))).prod,
        ((parityLayer d (e + 1)).map fun i : Fin d => g (b * d + (i : ℕ))).prod]).prod =
      ((List.range (k * d)).map g).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.prod_append, ih, Nat.succ_mul, List.range_add,
      List.map_append, List.prod_append, List.flatMap_singleton, List.prod_cons,
      List.prod_singleton, List.map_map, ← List.prod_append, ← List.map_append]
    congr 1
    rw [← List.map_coe_finRange_eq_range (n := d), List.map_map]
    have h : parityLayer d (e + 1) =
        (List.finRange d).filter fun i : Fin d => !decide (((i : ℕ) + e) % 2 = 0) := by
      refine List.filter_congr fun i _ => ?_
      rw [← decide_not, decide_eq_decide]
      omega
    rw [h]
    refine List.Perm.prod_eq' ((List.filter_append_perm
      (fun i : Fin d => decide (((i : ℕ) + e) % 2 = 0)) (List.finRange d)).map _) ?_
    exact List.pairwise_of_forall_mem_list fun x hx y hy => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 hy
      exact hg _ _

/-- Two sequences in which the only non-commuting pairs are consecutive inside blocks of length
`d`, where they satisfy the braid relation, have products over `k` blocks that satisfy the braid
relation of length `d + 1`. -/
theorem alternatingWord_prod_blocks (g h : ℕ → G) (d k : ℕ)
    (hgg : ∀ i j, Commute (g i) (g j)) (hhh : ∀ i j, Commute (h i) (h j))
    (hgh : ∀ i j, ¬ (i / d = j / d ∧ (i + 1 = j ∨ j + 1 = i)) → Commute (g i) (h j))
    (hbr : ∀ i j, i < k * d → j < k * d → i / d = j / d → (i + 1 = j ∨ j + 1 = i) →
      g i * h j * g i = h j * g i * h j) :
    (alternatingWord ((List.range (k * d)).map g).prod ((List.range (k * d)).map h).prod
        (d + 1)).prod =
      (alternatingWord ((List.range (k * d)).map h).prod ((List.range (k * d)).map g).prod
        (d + 1)).prod := by
  let idx : List (ℕ × ℕ) := (List.range k).flatMap fun b => [(b, 0), (b, 1)]
  let P : ℕ × ℕ → G := fun p => ((parityLayer d p.2).map fun i : Fin d => g (p.1 * d + (i : ℕ))).prod
  let Q : ℕ × ℕ → G := fun p => ((parityLayer d (p.2 + 1)).map fun i : Fin d => h (p.1 * d + (i : ℕ))).prod
  have hP : ((List.range (k * d)).map g).prod = (idx.map P).prod := by
    rw [← prod_blocks_parityLayer g hgg d k 0, List.map_flatMap]
    rfl
  have hQ : ((List.range (k * d)).map h).prod = (idx.map Q).prod := by
    rw [← prod_blocks_parityLayer h hhh d k 1, List.map_flatMap]
    rfl
  rw [hP, hQ]
  have hdiv : ∀ (b : ℕ) (i : Fin d), (b * d + i) / d = b := fun b i => by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ i.pos, Nat.div_eq_of_lt i.2, Nat.zero_add]
  have hidx : ∀ p ∈ idx, p.1 < k ∧ p.2 < 2 := fun p hp => by
    obtain ⟨b, hb, hp⟩ := List.mem_flatMap.1 hp
    have := List.mem_range.1 hb
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨this, by omega⟩
    · rw [List.mem_singleton.1 hp]; exact ⟨this, by omega⟩
  apply alternatingWord_prod_listProd
  · intro p hp
    obtain ⟨hb, -⟩ := hidx p hp
    let x : Fin d → G := fun i =>
      if ((i : ℕ) + p.2) % 2 = 0 then g (p.1 * d + i) else h (p.1 * d + i)
    have hPx : P p = ((parityLayer d p.2).map x).prod := by
      refine congrArg List.prod (List.map_congr_left fun i hi => ?_)
      exact (if_pos (mem_parityLayer.1 hi)).symm
    have hQx : Q p = ((parityLayer d (p.2 + 1)).map x).prod := by
      refine congrArg List.prod (List.map_congr_left fun i hi => ?_)
      refine (if_neg ?_).symm
      have := mem_parityLayer.1 hi
      omega
    rw [hPx, hQx]
    refine alternatingWord_prod_parityLayer x (fun i j hij => ?_) (fun i j hij => ?_) p.2
    · simp only [x]
      split_ifs
      · exact hgg _ _
      · exact hgh _ _ (by omega)
      · exact (hgh _ _ (by omega)).symm
      · exact hhh _ _
    · have hlt : ∀ i : Fin d, p.1 * d + i < k * d := fun i =>
        lt_of_lt_of_le (Nat.add_lt_add_left i.2 _)
          (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right d hb)
      have hd := (hdiv p.1 i).trans (hdiv p.1 j).symm
      simp only [x]
      split_ifs
      · exfalso; omega
      · exact hbr _ _ (hlt i) (hlt j) hd (Or.inl (by omega))
      · exact (hbr _ _ (hlt j) (hlt i) hd.symm (Or.inr (by omega))).symm
      · exfalso; omega
  · have hnd : idx.Pairwise (· ≠ ·) := by
      refine List.pairwise_flatMap.2 ⟨fun b _ => by simp, List.pairwise_lt_range.imp ?_⟩
      intro b b' hbb' x hx y hy
      simp at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp <;> omega
    refine hnd.imp_of_mem fun {p q} hp hq hne => ?_
    have hp2 := (hidx p hp).2
    have hq2 := (hidx q hq).2
    have key : ∀ p q : ℕ × ℕ, p ≠ q → p.2 < 2 → q.2 < 2 → Commute (P p) (Q q) := by
      intro p q hne hp2 hq2
      refine Commute.list_prod_left _ _ fun y hy => Commute.list_prod_right _ _ fun z hz => ?_
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hz
      rw [mem_parityLayer] at hi hj
      refine hgh _ _ fun ⟨hdd, hadj⟩ => ?_
      rw [hdiv, hdiv] at hdd
      refine hne (Prod.ext hdd ?_)
      rw [hdd] at hadj
      omega
    refine ⟨?_, key q p hne.symm hq2 hp2, (key p q hne hp2 hq2).symm, ?_⟩ <;>
      refine Commute.list_prod_left _ _ fun y hy => Commute.list_prod_right _ _ fun z hz => ?_ <;>
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy <;>
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hz
    · exact hgg _ _
    · exact hhh _ _

end Garside.Perm

namespace CoxeterMatrix

variable {S : Type*} (M : CoxeterMatrix S)

/-- The block length used for a pair `s`, `t`: one less than `M s t`, and `2` when there is no
relation between the two generators. -/
def foldWidth (s t : S) : ℕ := if M s t = 0 then 2 else M s t - 1

/-- The block length is symmetric. -/
theorem foldWidth_comm (s t : S) : M.foldWidth s t = M.foldWidth t s := by
  rw [foldWidth, foldWidth, M.symmetric t s]

/-- For two indices whose entry is not `2` the block length is at least `2`. -/
theorem two_le_foldWidth {s t : S} (hst : s ≠ t) (h : M s t ≠ 2) : 2 ≤ M.foldWidth s t := by
  have := M.off_diagonal s t hst
  unfold foldWidth
  split_ifs <;> omega

/-- The small type graph on `S × Fin N` that folds onto the Coxeter matrix `M`: `(s, i)` and
`(t, j)` are adjacent when `s ≠ t`, `M s t ≠ 2` and `i`, `j` are consecutive in one block. -/
def foldGraph (N : ℕ) : SimpleGraph (S × Fin N) where
  Adj u v := u.1 ≠ v.1 ∧ M u.1 v.1 ≠ 2 ∧
    (u.2 : ℕ) / M.foldWidth u.1 v.1 = (v.2 : ℕ) / M.foldWidth u.1 v.1 ∧
    ((u.2 : ℕ) + 1 = v.2 ∨ (v.2 : ℕ) + 1 = u.2)
  symm := ⟨fun u v h => ⟨h.1.symm, by rw [M.symmetric]; exact h.2.1,
    by rw [M.foldWidth_comm]; exact h.2.2.1.symm, h.2.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- There is a positive number divisible by all block lengths. -/
theorem exists_foldWidth_dvd [Finite S] :
    ∃ N : ℕ, 0 < N ∧ ∀ s t, s ≠ t → M s t ≠ 2 → M.foldWidth s t ∣ N := by
  classical
  cases nonempty_fintype S
  refine ⟨∏ p : S × S, max 1 (M.foldWidth p.1 p.2), Finset.prod_pos fun p _ => by omega,
    fun s t hst h => ?_⟩
  have := M.two_le_foldWidth hst h
  calc M.foldWidth s t = max 1 (M.foldWidth s t) := by omega
    _ ∣ _ := Finset.dvd_prod_of_mem (fun p : S × S => max 1 (M.foldWidth p.1 p.2))
      (Finset.mem_univ (s, t))

/-- If all block lengths divide `N`, every vertex over `s` has a neighbour over each `t ≠ s`
with `M s t ≠ 2`. -/
theorem foldGraph_exists_adj {N : ℕ} {s t : S} (hst : s ≠ t) (h : M s t ≠ 2)
    (hN : M.foldWidth s t ∣ N) (i : Fin N) : ∃ j : Fin N, (M.foldGraph N).Adj (s, i) (t, j) := by
  have hd := M.two_le_foldWidth hst h
  have hi := i.2
  have hdm := Nat.div_add_mod (i : ℕ) (M.foldWidth s t)
  have hr := Nat.mod_lt (i : ℕ) (show M.foldWidth s t > 0 by omega)
  obtain ⟨k, hk⟩ := hN
  have hq : (i : ℕ) / M.foldWidth s t < k := by
    rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm, ← hk]; exact hi
  have hqk : M.foldWidth s t * ((i : ℕ) / M.foldWidth s t) + M.foldWidth s t ≤ N := by
    rw [← Nat.mul_succ]; exact (Nat.mul_le_mul_left _ hq).trans hk.symm.le
  by_cases hlast : (i : ℕ) % M.foldWidth s t + 1 < M.foldWidth s t
  · refine ⟨⟨(i : ℕ) + 1, by omega⟩, hst, h, ?_, Or.inl rfl⟩
    exact (Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; simp only; omega)
      (by rw [Nat.succ_mul, Nat.mul_comm]; simp only; omega)).symm
  · refine ⟨⟨(i : ℕ) - 1, by omega⟩, hst, h, ?_, Or.inr (by simp only; omega)⟩
    exact (Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; simp only; omega)
      (by rw [Nat.succ_mul, Nat.mul_comm]; simp only; omega)).symm

/-- The product over `Fin N` of a family extended by `1` to the naturals. -/
theorem prod_range_extend_one {G : Type*} [Monoid G] {N : ℕ} (x : Fin N → G) :
    ((List.range N).map fun i => if h : i < N then x ⟨i, h⟩ else 1).prod =
      (List.ofFn x).prod := by
  rw [← List.map_coe_finRange_eq_range, List.map_map, List.ofFn_eq_map]
  congr 2
  funext i
  simp

/-- **Folding.** If a family on `S × Fin N` satisfies the braid relations of the folding graph
and all block lengths divide `N`, then the products over `Fin N` satisfy the braid relations
of `M`. -/
theorem braidRelationsHold_foldProd {G : Type*} [Monoid G] {N : ℕ} (σ : S × Fin N → G)
    (hN : ∀ s t, s ≠ t → M s t ≠ 2 → M.foldWidth s t ∣ N)
    (hcomm : ∀ u v, ¬ (M.foldGraph N).Adj u v → Commute (σ u) (σ v))
    (hbraid : ∀ u v, (M.foldGraph N).Adj u v → σ u * σ v * σ u = σ v * σ u * σ v) :
    M.BraidRelationsHold fun s => (List.ofFn fun i => σ (s, i)).prod := by
  intro s t
  rw [CoxeterSystem.braidWord, CoxeterSystem.braidWord, M.symmetric t s, map_alternatingWord,
    map_alternatingWord]
  by_cases hst : s = t
  · rw [hst]
  by_cases h0 : M s t = 0
  · simp [h0, alternatingWord]
  by_cases h2 : M s t = 2
  · have hc : Commute (List.ofFn fun i => σ (s, i)).prod (List.ofFn fun i => σ (t, i)).prod := by
      refine Commute.list_prod_left _ _ fun y hy => Commute.list_prod_right _ _ fun z hz => ?_
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hz
      exact hcomm _ _ fun hadj => hadj.2.1 h2
    simp [h2, alternatingWord, hc.eq]
  obtain ⟨k, hk⟩ := hN s t hst h2
  have hd : M.foldWidth s t + 1 = M s t := by
    have := M.off_diagonal s t hst
    rw [foldWidth, if_neg h0]
    omega
  let x : S → ℕ → G := fun r i => if h : i < N then σ (r, ⟨i, h⟩) else 1
  have hsame : ∀ r i j, Commute (x r i) (x r j) := fun r i j => by
    simp only [x]
    split_ifs
    · exact hcomm _ _ fun hadj => hadj.1 rfl
    all_goals simp
  have hgh : ∀ i j, ¬ (i / M.foldWidth s t = j / M.foldWidth s t ∧ (i + 1 = j ∨ j + 1 = i)) →
      Commute (x s i) (x t j) := fun i j hij => by
    simp only [x]
    split_ifs
    · exact hcomm _ _ fun hadj => hij hadj.2.2
    all_goals simp
  have key := Garside.Perm.alternatingWord_prod_blocks (x s) (x t) (M.foldWidth s t) k
    (hsame s) (hsame t) hgh fun i j hi hj hij hadj => by
      have hi' : i < N := by rw [hk, Nat.mul_comm]; exact hi
      have hj' : j < N := by rw [hk, Nat.mul_comm]; exact hj
      simp only [x, dif_pos hi', dif_pos hj']
      exact hbraid _ _ ⟨hst, h2, hij, hadj⟩
  rw [Nat.mul_comm k, ← hk, hd, prod_range_extend_one fun i => σ (s, i),
    prod_range_extend_one fun i => σ (t, i)] at key
  exact key

end CoxeterMatrix
