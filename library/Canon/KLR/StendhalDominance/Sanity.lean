/-
Tests for the dominance preorder on Stendhal triples.
-/
import Canon.KLR.StendhalDominance
import Mathlib.Algebra.Group.Submonoid.Finsupp
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Tests for the dominance preorder on Stendhal triples

* The defining inequality with the order of the weight lattice spelled out: the two sums of
  simple roots differ by a combination of simple roots with natural numbers as coefficients.
* On the root lattice, where the simple roots are linearly independent, the preorder counts
  labels: for every red strand and every label, the first triple has at most as many black
  strands with this label on the left of the red strand as the second.
* A triple gets higher when black strands move to the left of red strands; a single step of
  `KLR.StendhalTriple.Step` is such a move.
* The preorder does not see a permutation of black strands that crosses no red strand, so it
  is not a partial order.
* The root function of a triple, with the sum of the simple roots of each black block as
  values: its partial sums are the sums on the left of the red strands, so the preorder is the
  dominance order on root functions, and all its values add up to the weight of the black
  strands.
* Examples with one red strand: a black strand on the right of the red strand is strictly below
  the same strand on its left; two triples that are not comparable.
-/

namespace KLR.StendhalDominance.Sanity

open KLRAlgebra (Seq lo hi)
open KLR.StendhalTriple

universe u v

variable {I : Type u} {X : Type v} [AddCommGroup X] {l : ℕ} {lam : Fin l → I → ℕ}

/-! ### The defining inequality -/

/-- **The source's wording.** The triple `(i, κ)` is below `(i', κ')` exactly when, for every
red strand `m`, the sum of the `α (i' a)` over the black strands `a` on the left of `m` in the
second triple is the sum of the `α (i a)` over the black strands on the left of `m` in the first
triple plus a combination of simple roots with natural numbers as coefficients. -/
theorem le_iff_exists_finsupp (α : I → X) (s t : Σ ν : Multiset I, StendhalTriple lam ν) :
    (dominancePreorder α lam).le s t ↔
      ∀ m : Fin l, ∃ c : I →₀ ℕ,
        ∑ a with a.castSucc < t.2.kappa m, α (t.2.seq a) =
          ∑ a with a.castSucc < s.2.kappa m, α (s.2.seq a) + c.sum fun i n => n • α i := by
  refine forall_congr' fun m => ?_
  rw [AddSubmonoid.mem_closure_range_iff]
  exact exists_congr fun c => sub_eq_iff_eq_add'

/-- The simple roots of the root lattice, the free abelian group on the labels: a member of
the additive submonoid that they generate has no negative coordinate, and conversely. -/
theorem mem_closure_single_iff (x : I →₀ ℤ) :
    x ∈ AddSubmonoid.closure (Set.range fun i : I => Finsupp.single i (1 : ℤ)) ↔
      ∀ j, 0 ≤ x j := by
  classical
  constructor
  · intro hx
    induction hx using AddSubmonoid.closure_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      intro j
      rw [Finsupp.single_apply]
      split_ifs <;> norm_num
    | zero => intro j; simp
    | add y z _ _ hy hz => intro j; rw [Finsupp.add_apply]; exact add_nonneg (hy j) (hz j)
  · intro h
    have hx : x = ∑ j ∈ x.support, (x j).toNat • Finsupp.single j (1 : ℤ) := by
      conv_lhs => rw [← Finsupp.sum_single x]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finsupp.smul_single, nsmul_eq_mul, mul_one, Int.toNat_of_nonneg (h j)]
    rw [hx]
    exact sum_mem fun j _ => nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self j)) _

/-- **The root lattice.** When the simple roots are the basis vectors of the free abelian
group on the labels, a triple is below another exactly when, for every red strand `m` and every
label `j`, it has at most as many black strands with the label `j` on the left of `m`. -/
theorem le_iff_card_le [DecidableEq I] (s t : Σ ν : Multiset I, StendhalTriple lam ν) :
    (dominancePreorder (fun i : I => Finsupp.single i (1 : ℤ)) lam).le s t ↔
      ∀ (m : Fin l) (j : I),
        (Finset.univ.filter fun a => a.castSucc < s.2.kappa m ∧ s.2.seq a = j).card ≤
          (Finset.univ.filter fun a => a.castSucc < t.2.kappa m ∧ t.2.seq a = j).card := by
  have key : ∀ (u : Σ ν : Multiset I, StendhalTriple lam ν) (m : Fin l) (j : I),
      (u.2.leftRootSum (fun i : I => Finsupp.single i (1 : ℤ)) m) j =
        (Finset.univ.filter fun a => a.castSucc < u.2.kappa m ∧ u.2.seq a = j).card := by
    intro u m j
    unfold leftRootSum
    have hf : (Finset.univ.filter fun a => a.castSucc < u.2.kappa m ∧ u.2.seq a = j) =
        (Finset.univ.filter fun a => a.castSucc < u.2.kappa m).filter fun a => u.2.seq a = j :=
      (Finset.filter_filter _ _ _).symm
    rw [Finsupp.finsetSum_apply, hf, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finsupp.single_apply]
    split_ifs <;> simp
  refine forall_congr' fun m => ?_
  rw [mem_closure_single_iff]
  refine forall_congr' fun j => ?_
  rw [Finsupp.sub_apply, key, key, sub_nonneg, Nat.cast_le]

/-! ### Moving black strands to the left -/

/-- **Black strands move left.** For the same sequence of labels, a triple gets higher when
each red strand gets more black strands on its left. -/
theorem le_of_seq_eq_of_kappa_le (α : I → X) {ν : Multiset I} (s t : StendhalTriple lam ν)
    (hseq : s.seq = t.seq) (hκ : ∀ m, s.kappa m ≤ t.kappa m) :
    (dominancePreorder α lam).le ⟨ν, s⟩ ⟨ν, t⟩ := by
  intro m
  have hsub : (Finset.univ.filter fun a : Fin (Multiset.card ν) => a.castSucc < s.kappa m) ⊆
      Finset.univ.filter fun a : Fin (Multiset.card ν) => a.castSucc < t.kappa m := by
    intro a ha
    rw [Finset.mem_filter] at ha ⊢
    exact ⟨ha.1, lt_of_lt_of_le ha.2 (hκ m)⟩
  show t.leftRootSum α m - s.leftRootSum α m ∈ _
  unfold leftRootSum
  rw [hseq, ← Finset.sum_sdiff hsub, add_sub_cancel_right]
  exact sum_mem fun a _ => AddSubmonoid.subset_closure (Set.mem_range_self _)

/-- A step, in which the first black strand on the right of a red strand moves to its left,
leads to a higher triple. -/
theorem le_of_step (α : I → X) {ν : Multiset I} {s t : StendhalTriple lam ν} {m : Fin l}
    (h : s.Step m t) : (dominancePreorder α lam).le ⟨ν, s⟩ ⟨ν, t⟩ := by
  refine le_of_seq_eq_of_kappa_le α s t h.1.symm fun m' => ?_
  by_cases hm : m' = m
  · subst hm
    rw [Fin.le_def, h.2.1]
    exact Nat.le_succ _
  · rw [h.2.2 m' hm]

/-! ### Permutations of black strands -/

/-- **Black strands in one block.** Exchanging two neighbouring black strands with no red
strand between them gives a triple that is both above and below the given one. -/
theorem swap_le_and_le_swap (α : I → X) {ν : Multiset I} (s : StendhalTriple lam ν)
    (a : Fin (Multiset.card ν - 1)) (h : s.Adjacent a) :
    (dominancePreorder α lam).le ⟨ν, s.swap a⟩ ⟨ν, s⟩ ∧
      (dominancePreorder α lam).le ⟨ν, s⟩ ⟨ν, s.swap a⟩ := by
  have key : ∀ m, (s.swap a).leftRootSum α m = s.leftRootSum α m := by
    intro m
    unfold leftRootSum
    refine Finset.sum_equiv (Equiv.swap (lo a) (hi a)) (fun b => ?_) (fun b _ => rfl)
    have hm := h m
    have hlo : ((lo a : Fin (Multiset.card ν)) : ℕ) = a := rfl
    have hhi : ((hi a : Fin (Multiset.card ν)) : ℕ) = a + 1 := rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.val_castSucc]
    rw [hhi] at hm
    show (b : ℕ) < (s.kappa m : ℕ) ↔ ((Equiv.swap (lo a) (hi a) b : Fin _) : ℕ) < (s.kappa m : ℕ)
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1, hlo, hhi]; omega
    · rw [h2, hlo, hhi]; omega
    · rfl
  constructor <;> intro m <;>
    [(show s.leftRootSum α m - (s.swap a).leftRootSum α m ∈ _);
     (show (s.swap a).leftRootSum α m - s.leftRootSum α m ∈ _)] <;>
    · rw [key, sub_self]
      exact zero_mem _

/-! ### Root functions -/

/-- The number of black strands on the left of the red strand `k` in the numbering of the
source, where the red strands are `1, …, ℓ`, extended by `κ(0) = 0` and `κ(k) = n`, the number
of black strands, for `k > ℓ`. -/
def kappaExt {ν : Multiset I} (s : StendhalTriple lam ν) (k : ℕ) : ℕ :=
  if k = 0 then 0 else if h : k - 1 < l then s.kappa ⟨k - 1, h⟩ else Multiset.card ν

/-- The root function of a triple: its value at `k`, for `0 ≤ k ≤ ℓ`, is the sum of the simple
roots of the black block `k`, the black strands `a` with `κ(k) ≤ a < κ(k + 1)`, counted from
`0`; these are the strands `κ(k) < j ≤ κ(k + 1)` counted from `1`. -/
def rootFunction (α : I → X) {ν : Multiset I} (s : StendhalTriple lam ν) (k : ℕ) : X :=
  ∑ a : Fin (Multiset.card ν) with kappaExt s k ≤ a.val ∧ a.val < kappaExt s (k + 1),
    α (s.seq a)

/-- The extended positions of the red strands increase weakly. -/
theorem kappaExt_mono {ν : Multiset I} (s : StendhalTriple lam ν) (k : ℕ) :
    kappaExt s k ≤ kappaExt s (k + 1) := by
  unfold kappaExt
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [if_neg (by omega), if_neg (by omega)]
    by_cases h1 : k + 1 - 1 < l
    · rw [dif_pos h1, dif_pos (by omega)]
      exact Fin.le_def.1 (s.kappa.monotone (Fin.mk_le_mk.2 (by omega)))
    · rw [dif_neg h1]
      split_ifs with h2
      · exact Nat.lt_succ_iff.1 (s.kappa ⟨k - 1, h2⟩).isLt
      · exact le_rfl

/-- The sum of the first `j` values of the root function is the sum of the simple roots of the
black strands on the left of the red strand `j` of the source's numbering. -/
theorem sum_range_rootFunction (α : I → X) {ν : Multiset I} (s : StendhalTriple lam ν) (j : ℕ) :
    ∑ k ∈ Finset.range j, rootFunction α s k =
      ∑ a : Fin (Multiset.card ν) with a.val < kappaExt s j, α (s.seq a) := by
  induction j with
  | zero => simp [kappaExt]
  | succ j ih =>
    rw [Finset.sum_range_succ, ih, rootFunction, Finset.sum_filter, Finset.sum_filter,
      Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hmono := kappaExt_mono s j
    by_cases h1 : a.val < kappaExt s j
    · rw [if_pos h1, if_neg (by omega), if_pos (by omega), add_zero]
    · by_cases h2 : a.val < kappaExt s (j + 1)
      · rw [if_neg h1, if_pos ⟨by omega, h2⟩, if_pos h2, zero_add]
      · rw [if_neg h1, if_neg (by omega), if_neg h2, zero_add]

/-- **Partial sums of the root function.** For the red strand `m`, counted from `0`, the sum
of the values of the root function on the black blocks `0, …, m` is the sum of the simple roots
of the black strands on the left of `m`. -/
theorem sum_range_rootFunction_eq_leftRootSum (α : I → X) {ν : Multiset I}
    (s : StendhalTriple lam ν) (m : Fin l) :
    ∑ k ∈ Finset.range (m + 1), rootFunction α s k = s.leftRootSum α m := by
  rw [sum_range_rootFunction]
  have h : kappaExt s (m + 1) = (s.kappa m : ℕ) := by
    unfold kappaExt
    rw [if_neg (by omega), dif_pos (by simp)]
    rfl
  rw [h]
  rfl

/-- **The dominance order on root functions.** A triple is below another exactly when, for each
red strand `m`, the partial sum of its root function over the black blocks `0, …, m` is below
that of the other triple in the order of the weight lattice. -/
theorem le_iff_rootFunction (α : I → X) (s t : Σ ν : Multiset I, StendhalTriple lam ν) :
    (dominancePreorder α lam).le s t ↔
      ∀ m : Fin l,
        ∑ k ∈ Finset.range (m + 1), rootFunction α t.2 k -
            ∑ k ∈ Finset.range (m + 1), rootFunction α s.2 k ∈
          AddSubmonoid.closure (Set.range α) := by
  refine forall_congr' fun m => ?_
  rw [sum_range_rootFunction_eq_leftRootSum, sum_range_rootFunction_eq_leftRootSum]

/-- All the values of the root function together add up to the sum of the simple roots of all
black strands, the weight `∑ α (i a)` of the multiset of labels. -/
theorem sum_range_rootFunction_succ (α : I → X) {ν : Multiset I} (s : StendhalTriple lam ν) :
    ∑ k ∈ Finset.range (l + 1), rootFunction α s k = (ν.map α).sum := by
  rw [sum_range_rootFunction]
  have h : kappaExt s (l + 1) = Multiset.card ν := by
    unfold kappaExt
    rw [if_neg (by omega), dif_neg (by omega)]
  rw [h, Finset.filter_true_of_mem fun a _ => a.isLt]
  conv_rhs => rw [← s.seq.2, Multiset.map_map]
  rfl

/-! ### Examples with one red strand -/

section OneRed

variable (lam : Fin 1 → Fin 2 → ℕ)

/-- One black strand with the label `0`, on the right of the red strand. -/
def blackRight : Σ ν : Multiset (Fin 2), StendhalTriple lam ν :=
  ⟨{0}, ⟨⟨![0], rfl⟩, ⟨fun _ => 0, monotone_const⟩⟩⟩

/-- One black strand with the label `0`, on the left of the red strand. -/
def blackLeft : Σ ν : Multiset (Fin 2), StendhalTriple lam ν :=
  ⟨{0}, ⟨⟨![0], rfl⟩, ⟨fun _ => 1, monotone_const⟩⟩⟩

/-- Black strands with the labels `0`, `1`, the red strand between them. -/
def zeroRedOne : Σ ν : Multiset (Fin 2), StendhalTriple lam ν :=
  ⟨{0, 1}, ⟨⟨![0, 1], rfl⟩, ⟨fun _ => 1, monotone_const⟩⟩⟩

/-- Black strands with the labels `1`, `0`, the red strand between them. -/
def oneRedZero : Σ ν : Multiset (Fin 2), StendhalTriple lam ν :=
  ⟨{0, 1}, ⟨⟨![1, 0], by decide⟩, ⟨fun _ => 1, monotone_const⟩⟩⟩

/-- Black strands with the labels `0`, `1`, both on the left of the red strand. -/
def zeroOneRed : Σ ν : Multiset (Fin 2), StendhalTriple lam ν :=
  ⟨{0, 1}, ⟨⟨![0, 1], rfl⟩, ⟨fun _ => 2, monotone_const⟩⟩⟩

/-- Black strands with the labels `1`, `0`, both on the left of the red strand. -/
def oneZeroRed : Σ ν : Multiset (Fin 2), StendhalTriple lam ν :=
  ⟨{0, 1}, ⟨⟨![1, 0], by decide⟩, ⟨fun _ => 2, monotone_const⟩⟩⟩

/-- On the root lattice, the black strand on the right of the red strand is strictly below the
black strand on its left: the sums are `0` and `α₀`. -/
theorem blackRight_lt_blackLeft :
    (dominancePreorder (fun i : Fin 2 => Finsupp.single i (1 : ℤ)) lam).lt
      (blackRight lam) (blackLeft lam) := by
  exact ⟨(le_iff_card_le _ _).2 (of_decide_eq_true rfl),
    fun h => absurd ((le_iff_card_le _ _).1 h) (of_decide_eq_true rfl)⟩

/-- On the root lattice the triples `(0 | 1)` and `(1 | 0)` are not comparable: the sums are
the simple roots `α₀` and `α₁`. -/
theorem not_le_and_not_le :
    ¬ (dominancePreorder (fun i : Fin 2 => Finsupp.single i (1 : ℤ)) lam).le
        (zeroRedOne lam) (oneRedZero lam) ∧
      ¬ (dominancePreorder (fun i : Fin 2 => Finsupp.single i (1 : ℤ)) lam).le
        (oneRedZero lam) (zeroRedOne lam) :=
  ⟨fun h => absurd ((le_iff_card_le _ _).1 h) (of_decide_eq_true rfl),
    fun h => absurd ((le_iff_card_le _ _).1 h) (of_decide_eq_true rfl)⟩

/-- The preorder is not a partial order: on the root lattice the different triples `(0 1 |)`
and `(1 0 |)` are each below the other, the sums being `α₀ + α₁` both times. -/
theorem le_and_le_and_ne :
    (dominancePreorder (fun i : Fin 2 => Finsupp.single i (1 : ℤ)) lam).le
        (zeroOneRed lam) (oneZeroRed lam) ∧
      (dominancePreorder (fun i : Fin 2 => Finsupp.single i (1 : ℤ)) lam).le
        (oneZeroRed lam) (zeroOneRed lam) ∧ zeroOneRed lam ≠ oneZeroRed lam := by
  refine ⟨(le_iff_card_le _ _).2 (of_decide_eq_true rfl),
    (le_iff_card_le _ _).2 (of_decide_eq_true rfl), fun h => ?_⟩
  have h2 := eq_of_heq (Sigma.mk.inj h).2
  have h3 : (![0, 1] : Fin 2 → Fin 2) 0 = (![1, 0] : Fin 2 → Fin 2) 0 :=
    congrFun (congrArg Subtype.val (congrArg StendhalTriple.seq h2)) ⟨0, Nat.zero_lt_two⟩
  exact absurd h3 (by decide)

/-- With different numbers of black strands: on the root lattice the triple `(0 |)` is strictly
below `(0 1 |)`, and it is not comparable with `(1 | 0)`. -/
theorem blackLeft_lt_zeroOneRed_and_not_le :
    (dominancePreorder (fun i : Fin 2 => Finsupp.single i (1 : ℤ)) lam).lt
        (blackLeft lam) (zeroOneRed lam) ∧
      ¬ (dominancePreorder (fun i : Fin 2 => Finsupp.single i (1 : ℤ)) lam).le
        (blackLeft lam) (oneRedZero lam) ∧
      ¬ (dominancePreorder (fun i : Fin 2 => Finsupp.single i (1 : ℤ)) lam).le
        (oneRedZero lam) (blackLeft lam) :=
  ⟨⟨(le_iff_card_le _ _).2 (of_decide_eq_true rfl),
      fun h => absurd ((le_iff_card_le _ _).1 h) (of_decide_eq_true rfl)⟩,
    fun h => absurd ((le_iff_card_le _ _).1 h) (of_decide_eq_true rfl),
    fun h => absurd ((le_iff_card_le _ _).1 h) (of_decide_eq_true rfl)⟩

end OneRed

end KLR.StendhalDominance.Sanity
