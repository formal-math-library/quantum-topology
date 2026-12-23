import Canon.Cluster.ExchangeMatrix
import Canon.Lemmas.Cluster.FiniteType.RootOrder
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Data.Set.Finite.Lattice

/-!
# Frames of roots and their mutation

The columns of the C-matrices of a cluster pattern of finite type, read in the root lattice with
the Euler form of an acyclic orientation, form a *frame*: they are roots, two of them of the same
sign pair non-positively both ways, a positive one pairs to zero with a negative one on the
right, and their skew products give the exchange matrix. Mutation of the columns keeps these
properties, and at a positive column it increases a bounded weight.

## Main declarations

* `Cluster.columnMutation`: the mutation of the columns.
* `Cluster.PosCartan.Frame`: frames.
* `Cluster.PosCartan.Frame.mutation`: the mutation of a frame is a frame.
* `Cluster.PosCartan.frame_simpleRoot`: the initial frame.
* `Cluster.PosCartan.exists_weight`: the weight that increases at positive columns.
-/

namespace Cluster

open Finset

variable {ι : Type*}

open Classical in
/-- The sign of a column: `1` when it is positive and `-1` otherwise. -/
noncomputable def columnSign (v : ι → ℤ) : ℤ :=
  if IsPosVec v then 1 else -1

/-- The mutation of a family of columns at `k`: the column `k` changes its sign and a column `j`
gets added the multiple `[ε B k j]₊` of it, `ε` being the sign of the column `k`. -/
noncomputable def columnMutation [DecidableEq ι] (B : Matrix ι ι ℤ) (k : ι) (C : ι → ι → ℤ) :
    ι → ι → ℤ := fun j =>
  if j = k then -C k else C j + max (columnSign (C k) * B k j) 0 • C k

/-- The mutated column is the opposite one. -/
theorem columnMutation_self [DecidableEq ι] (B : Matrix ι ι ℤ) (k : ι) (C : ι → ι → ℤ) :
    columnMutation B k C k = -C k :=
  if_pos rfl

/-- The other columns after a mutation at a positive column. -/
theorem columnMutation_of_pos [DecidableEq ι] (B : Matrix ι ι ℤ) {k j : ι} (C : ι → ι → ℤ)
    (hk : IsPosVec (C k)) (h : j ≠ k) :
    columnMutation B k C j = C j + max (B k j) 0 • C k := by
  simp [columnMutation, h, columnSign, hk]

/-- The exchange term of matrix mutation, written with positive parts. -/
theorem exchangeTerm_eq (a b : ℤ) :
    (|a| * b + a * |b|) / 2 = a * max b 0 + max (-a) 0 * b := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
    simp [abs_of_nonneg, abs_of_nonpos, ha, hb]
  · rw [← two_mul, Int.mul_ediv_cancel_left _ two_ne_zero]
  · rw [← two_mul, Int.mul_ediv_cancel_left _ two_ne_zero]

namespace PosCartan

variable [Fintype ι] [DecidableEq ι] (M : PosCartan ι)

/-- A family of columns with an exchange matrix is a frame for the ordering `r` when the columns
are linearly independent roots, two of the same sign pair non-positively, a positive one pairs to
zero with a negative one on the right, and the skew products give the exchange matrix. -/
structure Frame (r : ι → ℕ) (B : Matrix ι ι ℤ) (C : ι → ι → ℤ) : Prop where
  /-- The columns are roots. -/
  root : ∀ j, M.IsRoot (C j)
  /-- The skew products give the exchange matrix. -/
  exchange : ∀ i j,
    M.form (C i) (C i) * B i j = 2 * (M.euler r (C i) (C j) - M.euler r (C j) (C i))
  /-- Two columns of the same sign pair non-positively. -/
  same : ∀ i j, i ≠ j → (IsPosVec (C i) ↔ IsPosVec (C j)) → M.euler r (C i) (C j) ≤ 0
  /-- A positive column pairs to zero with a negative one on the right. -/
  opposite : ∀ i j, IsPosVec (C i) → IsNegVec (C j) → M.euler r (C i) (C j) = 0
  /-- The columns are linearly independent. -/
  indep : Function.Injective fun z : ι → ℤ => ∑ j, z j • C j

variable {M} {r : ι → ℕ} {B : Matrix ι ι ℤ} {C : ι → ι → ℤ}

/-- A column is negative when it is not positive. -/
theorem Frame.neg_of_not_pos (h : M.Frame r B C) {j : ι} (hj : ¬ IsPosVec (C j)) :
    IsNegVec (C j) :=
  (h.root j).isPosVec_or_isNegVec.resolve_left hj

/-- Two columns are neither equal nor opposite. -/
theorem Frame.ne_and_ne_neg (h : M.Frame r B C) {i j : ι} (hij : i ≠ j) (c : ℤ) :
    C i + c • C j ≠ C j ∧ C i + c • C j ≠ -C j := by
  have key : ∀ c : ℤ, C i + c • C j ≠ 0 := fun c e => by
    have h0 : (fun z : ι → ℤ => ∑ p, z p • C p) (Pi.single i 1 + Pi.single j c) =
        (fun z : ι → ℤ => ∑ p, z p • C p) 0 := by
      simp only [Pi.add_apply, add_smul, sum_add_distrib, Pi.single_apply, ite_smul, zero_smul,
        sum_ite_eq', mem_univ, if_true, one_smul, Pi.zero_apply, sum_const_zero]
      exact e
    simpa [hij, hij.symm] using congrFun (h.indep h0) i
  refine ⟨fun e => key (c - 1) ?_, fun e => key (c + 1) ?_⟩
  · rw [sub_smul, one_smul, ← add_sub_assoc, e, sub_self]
  · rw [add_smul, one_smul, ← add_assoc, e, neg_add_cancel]

/-- The exchange matrix of a frame is determined by its columns. -/
theorem Frame.matrix_unique {B' : Matrix ι ι ℤ} (h : M.Frame r B C) (h' : M.Frame r B' C) :
    B = B' := by
  ext i j
  exact mul_left_cancel₀ (h.root i).1.ne' ((h.exchange i j).trans (h'.exchange i j).symm)

/-- The exchange matrix of a frame is skew-symmetrized by the squares of the columns. -/
theorem Frame.exchange_skew (h : M.Frame r B C) (i j : ι) :
    M.form (C i) (C i) * B i j = -(M.form (C j) (C j) * B j i) := by
  rw [h.exchange, h.exchange]; ring

/-- A frame may be relabelled. -/
theorem Frame.perm (h : M.Frame r B C) (σ : Equiv.Perm ι) :
    M.Frame r (B.submatrix σ σ) (C ∘ σ) where
  root j := h.root (σ j)
  exchange i j := h.exchange (σ i) (σ j)
  same i j hij hs := h.same (σ i) (σ j) (σ.injective.ne hij) hs
  opposite i j := h.opposite (σ i) (σ j)
  indep z z' e := by
    have key : ∀ z : ι → ℤ, ∑ j, z j • (C ∘ σ) j = ∑ j, (z ∘ σ.symm) j • C j := fun z =>
      Fintype.sum_equiv σ _ _ fun j => by simp
    simp only [key] at e
    funext j
    simpa using congrFun (h.indep e) (σ j)

section Key

variable {key : (ι → ℤ) → ℕ} (hkey : M.IsRootKey r key) {a b : ι → ℤ} (ha : M.IsRoot a)
  (hpa : IsPosVec a) (hb : M.IsRoot b) (hpb : IsPosVec b)
include hkey ha hpa hb hpb

/-- A negative value of the Euler form goes backwards along a key. -/
theorem IsRootKey.lt_of_neg (hr : r.Injective) (h : M.euler r a b < 0) : key b < key a := by
  rcases lt_trichotomy (key a) (key b) with h' | h' | h'
  · exact absurd ((hkey a b ha hpa hb hpb).2 h').1 h.not_ge
  · obtain rfl := (hkey a b ha hpa hb hpb).1 h'
    linarith [M.two_mul_euler_self hr a, ha.1]
  · exact h'

/-- A positive value of the Euler form at two roots goes forwards along a key. -/
theorem IsRootKey.lt_of_pos (h : 0 < M.euler r a b) (hne : a ≠ b) : key a < key b := by
  rcases lt_trichotomy (key a) (key b) with h' | h' | h'
  · exact h'
  · exact absurd ((hkey a b ha hpa hb hpb).1 h') hne
  · exact absurd ((hkey b a hb hpb ha hpa).2 h').2 h.not_ge

end Key

section Mutation

variable {key : (ι → ℤ) → ℕ} {k : ι}

/-- How a positive column `k` moves another column `j`: either not at all, and then the Euler
form at `(j, k)` vanishes for a positive `j` and is non-negative for a negative one, or by the
positive multiple that the Euler form at `(j, k)` gives, and then it vanishes at `(k, j)`. -/
theorem Frame.move_cases (h : M.Frame r B C) (hr : r.Injective) (hkey : M.IsRootKey r key)
    (hk : IsPosVec (C k)) {j : ι} (hj : j ≠ k) :
    (max (B k j) 0 = 0 ∧ 0 ≤ M.euler r (C j) (C k) ∧
        (IsPosVec (C j) → M.euler r (C j) (C k) = 0)) ∨
      (0 < max (B k j) 0 ∧ M.euler r (C k) (C j) = 0 ∧
        2 * M.euler r (C j) (C k) = -(max (B k j) 0 * M.form (C k) (C k))) := by
  have hex := h.exchange k j
  have hF := (h.root k).1
  by_cases hpj : IsPosVec (C j)
  · have h1 := h.same k j hj.symm (iff_of_true hk hpj)
    have h2 := h.same j k hj (iff_of_true hpj hk)
    have h3 : M.euler r (C k) (C j) = 0 ∨ M.euler r (C j) (C k) = 0 := by
      by_contra hc
      push Not at hc
      have h4 := hkey.lt_of_neg (h.root k) hk (h.root j) hpj hr (by omega)
      have h5 := hkey.lt_of_neg (h.root j) hpj (h.root k) hk hr (by omega)
      omega
    rcases h3 with h3 | h3
    · rcases h2.lt_or_eq with h4 | h4
      · right
        have h5 : 0 < B k j := by nlinarith
        rw [max_eq_left h5.le]
        exact ⟨h5, h3, by linarith⟩
      · left
        have h5 : B k j = 0 := by nlinarith
        exact ⟨by simp [h5], h4.ge, fun _ => h4⟩
    · left
      have h5 : B k j ≤ 0 := by nlinarith
      exact ⟨max_eq_right h5, h3.ge, fun _ => h3⟩
  · have h1 := h.opposite k j hk (h.neg_of_not_pos hpj)
    rcases lt_or_ge (M.euler r (C j) (C k)) 0 with h4 | h4
    · right
      have h5 : 0 < B k j := by nlinarith
      rw [max_eq_left h5.le]
      exact ⟨h5, h1, by linarith⟩
    · left
      have h5 : B k j ≤ 0 := by nlinarith
      exact ⟨max_eq_right h5, h4, fun hp => absurd hp hpj⟩

/-- The moved column is a root with the same square, obtained by a reflection. -/
theorem Frame.root_moved (h : M.Frame r B C) (hr : r.Injective) (hkey : M.IsRootKey r key)
    (hk : IsPosVec (C k)) {j : ι} (hj : j ≠ k) :
    M.IsRoot (C j + max (B k j) 0 • C k) ∧
      M.form (C j + max (B k j) 0 • C k) (C j + max (B k j) 0 • C k) = M.form (C j) (C j) := by
  rcases h.move_cases hr hkey hk hj with ⟨hw, -, -⟩ | ⟨-, h1, h2⟩
  · simp [hw, h.root j]
  · have hc : M.reflCoeff (C k) (C j) = -max (B k j) 0 := by
      refine mul_right_cancel₀ (h.root k).1.ne' ?_
      rw [(h.root k).reflCoeff_mul, ← M.euler_add_euler hr, h1]
      linarith
    have he : C j + max (B k j) 0 • C k = M.reflect (C k) (C j) := by
      rw [PosCartan.reflect, hc, neg_neg]
    rw [he]
    exact ⟨(h.root k).reflect (h.root j), (h.root k).form_reflect _⟩

/-- The Euler form at two moved columns. -/
theorem euler_moved (x y z : ι → ℤ) (w v : ℤ) :
    M.euler r (x + w • z) (y + v • z) =
      M.euler r x y + v * M.euler r x z + w * (M.euler r z y + v * M.euler r z z) := by
  rw [add_smul_euler, euler_add_smul, euler_add_smul]

/-- A moved column and the opposite of the column moving it. -/
theorem euler_moved_neg (x z : ι → ℤ) (w : ℤ) :
    M.euler r (x + w • z) (-z) = -(M.euler r x z + w * M.euler r z z) ∧
      M.euler r (-z) (x + w • z) = -(M.euler r z x + w * M.euler r z z) := by
  rw [euler_neg, neg_euler, add_smul_euler, euler_add_smul]
  exact ⟨rfl, rfl⟩

variable (h : M.Frame r B C) (hr : r.Injective) (hkey : M.IsRootKey r key)
  (hk : IsPosVec (C k))
include h hr hkey hk

/-- The key facts about a moved negative column `-m`: `m` comes before the moving column, its
image stays before it while negative and is after it once positive. -/
theorem Frame.key_moved {j : ι} (hj : j ≠ k) (hw : 0 < max (B k j) 0)
    (hn : IsNegVec (C j)) :
    key (-C j) < key (C k) ∧
      (IsNegVec (C j + max (B k j) 0 • C k) →
        key (-(C j + max (B k j) 0 • C k)) < key (C k)) ∧
      (IsPosVec (C j + max (B k j) 0 • C k) →
        key (C k) < key (C j + max (B k j) 0 • C k)) := by
  rcases h.move_cases hr hkey hk hj with ⟨e, -, -⟩ | ⟨-, h1, h2⟩
  · omega
  obtain ⟨hroot, -⟩ := h.root_moved hr hkey hk hj
  have hF := (h.root k).1
  have hq := M.two_mul_euler_self hr (C k)
  have hwF := mul_pos hw hF
  set w := max (B k j) 0
  have hne := h.ne_and_ne_neg hj (0 : ℤ)
  refine ⟨?_, fun hn' => ?_, fun hp' => ?_⟩
  · refine hkey.lt_of_pos (h.root j).neg hn (h.root k) hk ?_ fun e => hne.2 ?_
    · rw [neg_euler]; linarith
    · simp [← e]
  · refine hkey.lt_of_neg (h.root k) hk hroot.neg hn' hr ?_
    rw [euler_neg, euler_add_smul, h1]
    nlinarith
  · refine hkey.lt_of_pos (h.root k) hk hroot hp' ?_ (h.ne_and_ne_neg hj w).1.symm
    rw [euler_add_smul, h1]
    nlinarith

/-- A moved and an unmoved column of the same new sign pair non-positively in both orders. -/
theorem Frame.same_moved_fixed {i j : ι} (hi : i ≠ k) (hj : j ≠ k) (hij : i ≠ j)
    (hw : 0 < max (B k i) 0) (hv : max (B k j) 0 = 0)
    (hs : IsPosVec (C i + max (B k i) 0 • C k) ↔ IsPosVec (C j)) :
    M.euler r (C i + max (B k i) 0 • C k) (C j) ≤ 0 ∧
      M.euler r (C j) (C i + max (B k i) 0 • C k) ≤ 0 := by
  obtain ⟨hroot, -⟩ := h.root_moved hr hkey hk hi
  rcases h.move_cases hr hkey hk hi with ⟨e, -, -⟩ | ⟨-, h1, h2⟩
  · omega
  rcases h.move_cases hr hkey hk hj with ⟨-, h3, h4⟩ | ⟨e, -, -⟩
  swap
  · omega
  set w := max (B k i) 0
  rw [add_smul_euler, euler_add_smul]
  by_cases hpj : IsPosVec (C j)
  · have hp' := hs.2 hpj
    have hkj := h.same k j hj.symm (iff_of_true hk hpj)
    rw [h4 hpj, mul_zero, add_zero]
    by_cases hpi : IsPosVec (C i)
    · exact ⟨by nlinarith [h.same i j hij (iff_of_true hpi hpj)],
        h.same j i hij.symm (iff_of_true hpj hpi)⟩
    · have hni := h.neg_of_not_pos hpi
      refine ⟨?_, (h.opposite j i hpj hni).le⟩
      by_contra hc
      obtain ⟨k1, -, k3⟩ := h.key_moved hr hkey hk hi hw hni
      have hne : C i + w • C k ≠ C j := fun e => by
        have := M.two_mul_euler_self hr (C j)
        have hh : M.euler r (C j) (C i + w • C k) = 0 := by
          rw [euler_add_smul, h4 hpj, h.opposite j i hpj hni]; ring
        rw [e] at hh
        linarith [(h.root j).1]
      have k4 := hkey.lt_of_pos hroot hp' (h.root j) hpj
        (by rw [add_smul_euler]; omega) hne
      have h5 : M.euler r (-C i) (C j) < 0 := by
        rw [neg_euler]
        have := mul_nonpos_of_nonneg_of_nonpos hw.le hkj
        omega
      have k5 := hkey.lt_of_neg (h.root i).neg hni (h.root j) hpj hr h5
      have k6 : key (C k) < key (C i + w • C k) := k3 hp'
      omega
  · have hn' : ¬ IsPosVec (C i + w • C k) := fun hp => hpj (hs.1 hp)
    have hpi : ¬ IsPosVec (C i) := fun hp => hn' (hp.add_smul hk hw.le)
    have hni := h.neg_of_not_pos hpi
    have hnj := h.neg_of_not_pos hpj
    have hold := h.same i j hij (iff_of_false hpi hpj)
    refine ⟨by rw [h.opposite k j hk hnj]; omega, ?_⟩
    by_contra hc
    obtain ⟨-, k2, -⟩ := h.key_moved hr hkey hk hi hw hni
    have hneg' := (hroot).isPosVec_or_isNegVec.resolve_left hn'
    have h5 : 0 < M.euler r (C j) (C i + w • C k) := by rw [euler_add_smul]; omega
    have hne : -C j ≠ -(C i + w • C k) := fun e => by
      have := M.two_mul_euler_self hr (C j)
      have hh : M.euler r (C j) (C i + w • C k) = M.euler r (C j) (C j) := by
        rw [← neg_inj.1 e]
      have hh2 : M.euler r (C i + w • C k) (C j) = M.euler r (C j) (C j) := by
        rw [← neg_inj.1 e]
      rw [add_smul_euler, h.opposite k j hk hnj] at hh2
      linarith [(h.root j).1]
    have k3 := hkey.lt_of_pos (h.root j).neg hnj hroot.neg hneg'
      (by rwa [neg_euler, euler_neg, neg_neg]) hne
    have h6 : M.euler r (-C j) (C k) < 0 := by
      rw [neg_euler]
      rcases eq_or_lt_of_le h3 with e | e
      · rw [← e, mul_zero, add_zero] at hc
        exact absurd (h.same j i hij.symm (iff_of_false hpj hpi)) hc
      · omega
    have k4 := hkey.lt_of_neg (h.root j).neg hnj (h.root k) hk hr h6
    have k5 : key (-(C i + w • C k)) < key (C k) := k2 hneg'
    omega

/-- Two moved columns pair non-positively before the move. -/
theorem Frame.same_moved_moved {i j : ι} (hi : i ≠ k) (hj : j ≠ k) (hij : i ≠ j)
    (hw : 0 < max (B k i) 0) (hv : 0 < max (B k j) 0) :
    M.euler r (C i) (C j) ≤ 0 := by
  rcases h.move_cases hr hkey hk hj with ⟨e, -, -⟩ | ⟨-, h3, h4⟩
  · omega
  by_cases hpi : IsPosVec (C i) <;> by_cases hpj : IsPosVec (C j)
  · exact h.same i j hij (iff_of_true hpi hpj)
  · exact (h.opposite i j hpi (h.neg_of_not_pos hpj)).le
  · have hni := h.neg_of_not_pos hpi
    by_contra hc
    obtain ⟨k1, -, -⟩ := h.key_moved hr hkey hk hi hw hni
    have k2 := hkey.lt_of_neg (h.root i).neg hni (h.root j) hpj hr (by rw [neg_euler]; omega)
    have k3 := hkey.lt_of_neg (h.root j) hpj (h.root k) hk hr
      (by nlinarith [(h.root k).1])
    omega
  · exact h.same i j hij (iff_of_false hpi hpj)

/-- A column that becomes or stays positive pairs to zero on the left with one that stays
negative. -/
theorem Frame.opposite_moved {i j : ι} (hi : i ≠ k) (hj : j ≠ k)
    (hp : IsPosVec (C i + max (B k i) 0 • C k))
    (hn : IsNegVec (C j + max (B k j) 0 • C k)) :
    M.euler r (C i + max (B k i) 0 • C k) (C j + max (B k j) 0 • C k) = 0 := by
  obtain ⟨hri, -⟩ := h.root_moved hr hkey hk hi
  obtain ⟨hrj, -⟩ := h.root_moved hr hkey hk hj
  have hq := M.two_mul_euler_self hr (C k)
  set w := max (B k i) 0 with hwdef
  set v := max (B k j) 0 with hvdef
  have hv0 : 0 ≤ v := le_max_right _ _
  have hnj : IsNegVec (C j) := by
    refine h.neg_of_not_pos fun hpj => ?_
    exact (hpj.add_smul hk hv0).not_isNegVec hn
  have hkj := h.opposite k j hk hnj
  rw [euler_moved, hkj]
  rcases h.move_cases hr hkey hk hi with ⟨hw, h1, h1'⟩ | ⟨hw, h1, h2⟩
  · rw [← hwdef] at hw
    rw [hw, zero_smul, add_zero] at hp
    rw [hw, h.opposite i j hp hnj, h1' hp]
    ring
  · rw [← hwdef] at hw h2
    have hzero : v * M.euler r (C i) (C k) + w * (0 + v * M.euler r (C k) (C k)) = 0 := by
      refine mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_
      linear_combination v * h2 + (w * v) * hq
    rw [add_assoc, hzero, add_zero]
    by_cases hpi : IsPosVec (C i)
    · exact h.opposite i j hpi hnj
    have hni := h.neg_of_not_pos hpi
    have hij : i ≠ j := fun e => by
      subst e
      exact hp.not_isNegVec hn
    refine le_antisymm (h.same i j hij (iff_of_false hpi fun hh => hh.not_isNegVec hnj))
      (le_of_not_gt fun hlt => ?_)
    obtain ⟨k1, -, k3'⟩ := h.key_moved hr hkey hk hi hw hni
    have k3 : key (C k) < key (C i + w • C k) := k3' hp
    have k6 : key (-(C j + v • C k)) < key (C k) := by
      rcases h.move_cases hr hkey hk hj with ⟨hv, -, -⟩ | ⟨hv, -, -⟩
      · rw [← hvdef] at hv
        rw [hv, zero_smul, add_zero]
        exact (hkey.lt_of_neg (h.root i).neg hni (h.root j).neg hnj hr
          (by rwa [neg_euler, euler_neg, neg_neg])).trans k1
      · obtain ⟨-, j2, -⟩ := h.key_moved hr hkey hk hj hv hnj
        exact j2 hn
    have k4 : key (C i + w • C k) < key (-(C j + v • C k)) := by
      refine hkey.lt_of_pos hri hp hrj.neg hn ?_ fun e => ?_
      · rw [euler_neg, euler_moved, hkj, add_assoc, hzero]; omega
      · rw [e] at k3
        omega
    omega

/-- The mutation of a frame at a positive column is a frame. -/
theorem Frame.mutation_of_pos :
    M.Frame r (matrixMutation id B k) (columnMutation B k C) := by
  have hself := columnMutation_self B k C
  have hne : ∀ j, j ≠ k → columnMutation B k C j = C j + max (B k j) 0 • C k := fun j hj =>
    columnMutation_of_pos B C hk hj
  have hnegk : IsNegVec (-C k) := isNegVec_neg.2 hk
  have hF := (h.root k).1
  have hq := M.two_mul_euler_self hr (C k)
  constructor
  case root =>
    intro j
    rcases eq_or_ne j k with rfl | hj
    · rw [hself]; exact (h.root j).neg
    · rw [hne j hj]; exact (h.root_moved hr hkey hk hj).1
  case exchange =>
    intro i j
    simp only [matrixMutation, Matrix.of_apply, id_eq]
    by_cases hc : i = k ∨ j = k
    · rw [if_pos hc]
      rcases eq_or_ne i k with rfl | hi
      · rw [hself, form_neg_neg]
        rcases eq_or_ne j i with rfl | hj
        · rw [hself]
          have := h.exchange j j
          simp only [sub_self, mul_zero, mul_eq_zero] at this
          rcases this with h0 | h0
          · omega
          · rw [h0]; ring
        · rw [hne j hj, (euler_moved_neg _ _ _).1, (euler_moved_neg _ _ _).2]
          linear_combination -(h.exchange i j)
      · obtain rfl : j = k := hc.resolve_left hi
        rw [hne i hi, hself, (h.root_moved hr hkey hk hi).2, (euler_moved_neg _ _ _).1,
          (euler_moved_neg _ _ _).2]
        linear_combination -(h.exchange i j)
    · rw [if_neg hc]
      rw [not_or] at hc
      rw [hne i hc.1, hne j hc.2, (h.root_moved hr hkey hk hc.1).2, exchangeTerm_eq, euler_moved,
        euler_moved]
      have hmax : M.form (C i) (C i) * max (-B i k) 0 = M.form (C k) (C k) * max (B k i) 0 := by
        rw [mul_max_of_nonneg _ _ (h.root i).1.le, mul_max_of_nonneg _ _ hF.le, mul_zero,
          mul_zero, mul_neg, h.exchange_skew i k, neg_neg]
      linear_combination h.exchange i j + max (B k j) 0 * h.exchange i k +
        max (B k i) 0 * h.exchange k j + B k j * hmax
  case same =>
    intro i j hij hs
    rcases eq_or_ne i k with rfl | hi
    · rw [hself, hne j hij.symm] at hs ⊢
      have hnj : ¬ IsPosVec (C j + max (B i j) 0 • C i) := fun hp =>
        (hs.2 hp).not_isNegVec hnegk
      have hnj' : IsNegVec (C j) := h.neg_of_not_pos fun hp =>
        hnj (hp.add_smul hk (le_max_right _ _))
      rw [(euler_moved_neg _ _ _).2, h.opposite i j hk hnj']
      have := mul_nonneg (le_max_right (B i j) 0) (show (0 : ℤ) ≤ M.euler r (C i) (C i) by omega)
      omega
    · rcases eq_or_ne j k with rfl | hj
      · rw [hself, hne i hi] at hs ⊢
        rw [(euler_moved_neg _ _ _).1]
        rcases h.move_cases hr hkey hk hi with ⟨hw, h1, -⟩ | ⟨-, -, h2⟩
        · rw [hw]; omega
        · exact (le_of_eq (mul_left_cancel₀ (two_ne_zero (α := ℤ))
            (by linear_combination -h2 - max (B j i) 0 * hq) : _ = (0 : ℤ)))
      rw [hne i hi, hne j hj] at hs ⊢
      rcases h.move_cases hr hkey hk hi with ⟨hw, h1, -⟩ | ⟨hw, h1, h2⟩ <;>
        rcases h.move_cases hr hkey hk hj with ⟨hv, h3, -⟩ | ⟨hv, h3, h4⟩
      · rw [hw, hv, zero_smul, add_zero, add_zero] at hs ⊢
        exact h.same i j hij hs
      · rw [hw, zero_smul, add_zero] at hs ⊢
        exact (h.same_moved_fixed hr hkey hk hj hi hij.symm hv hw hs.symm).2
      · rw [hv, zero_smul, add_zero] at hs ⊢
        exact (h.same_moved_fixed hr hkey hk hi hj hij hw hv hs).1
      · have := h.same_moved_moved hr hkey hk hi hj hij hw hv
        have h0 : max (B k j) 0 * M.euler r (C i) (C k) +
            max (B k i) 0 * (0 + max (B k j) 0 * M.euler r (C k) (C k)) = 0 :=
          mul_left_cancel₀ (two_ne_zero (α := ℤ))
            (by linear_combination max (B k j) 0 * h2 + max (B k i) 0 * max (B k j) 0 * hq)
        rw [euler_moved, h3]
        omega
  case opposite =>
    intro i j hp hn
    rcases eq_or_ne i k with rfl | hi
    · rw [hself] at hp
      exact absurd hnegk hp.not_isNegVec
    · rcases eq_or_ne j k with rfl | hj
      · rw [hself, hne i hi] at *
        rw [(euler_moved_neg _ _ _).1]
        rcases h.move_cases hr hkey hk hi with ⟨hw, -, h1⟩ | ⟨-, -, h2⟩
        · rw [hw, zero_smul, add_zero] at hp
          rw [hw, h1 hp]
          ring
        · exact mul_left_cancel₀ (two_ne_zero (α := ℤ))
            (by linear_combination -h2 - max (B j i) 0 * hq)
      · rw [hne i hi] at hp ⊢
        rw [hne j hj] at hn ⊢
        exact h.opposite_moved hr hkey hk hi hj hp hn
  case indep =>
    have key : ∀ z : ι → ℤ, ∑ j, z j • columnMutation B k C j =
        ∑ j, (if j = k then -z k + ∑ p ∈ univ.erase k, z p * max (B k p) 0 else z j) • C j := by
      intro z
      rw [← add_sum_erase _ _ (mem_univ k), ← add_sum_erase _ _ (mem_univ k), if_pos rfl, hself,
        add_smul, sum_smul, neg_smul, smul_neg, add_assoc, ← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun j hj => ?_
      rw [if_neg (ne_of_mem_erase hj), hne j (ne_of_mem_erase hj), smul_add, smul_smul]
      abel
    intro z z' e
    simp only [key] at e
    have h0 := congrFun (h.indep e)
    have hoff : ∀ j, j ≠ k → z j = z' j := fun j hj => by simpa [hj] using h0 j
    funext j
    rcases eq_or_ne j k with rfl | hj
    · have h1 := h0 j
      simp only [if_true] at h1
      rw [sum_congr rfl fun p hp => by rw [hoff p (ne_of_mem_erase hp)]] at h1
      omega
    · exact hoff j hj

end Mutation

/-- The opposite columns form a frame of the opposite matrix for the reversed ordering. -/
theorem Frame.reverse (h : M.Frame r B C) {r' : ι → ℕ} (hr' : ∀ i j, r' i < r' j ↔ r j < r i) :
    M.Frame r' (-B) (fun j => -C j) := by
  have hU : ∀ x y, M.euler r' x y = M.euler r y x := fun x y => by
    simp only [euler]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rcases eq_or_ne i j with rfl | hij
    · simp only [eulerMatrix, if_true]; ring
    · simp only [eulerMatrix, if_neg hij, if_neg hij.symm, hr']
      split_ifs
      · linear_combination (y i * x j) * M.symm j i
      · ring
  have hsign : ∀ j, IsPosVec (-C j) ↔ ¬ IsPosVec (C j) := fun j =>
    ⟨fun hp hp' => hp'.not_isNegVec hp, fun hn => h.neg_of_not_pos hn⟩
  constructor
  · exact fun j => (h.root j).neg
  · intro i j
    rw [hU, hU, form_neg_neg]
    simp only [neg_euler, euler_neg, neg_neg, Matrix.neg_apply]
    linear_combination -(h.exchange i j)
  · intro i j hij hs
    rw [hU]
    simp only [neg_euler, euler_neg, neg_neg]
    rw [hsign, hsign, not_iff_not] at hs
    exact h.same j i hij.symm hs.symm
  · intro i j hp hn
    rw [hU]
    simp only [neg_euler, euler_neg, neg_neg]
    exact h.opposite j i (isNegVec_neg.1 hn) hp
  · intro z z' e
    refine h.indep ?_
    simpa [smul_neg, sum_neg_distrib] using e

/-- The mutation of a frame at any column is a frame. -/
theorem Frame.mutation (h : M.Frame r B C) (hr : r.Injective) (k : ι) :
    M.Frame r (matrixMutation id B k) (columnMutation B k C) := by
  by_cases hk : IsPosVec (C k)
  · obtain ⟨key, hkey⟩ := M.exists_isRootKey hr
    exact h.mutation_of_pos hr hkey hk
  have hle : ∀ i, r i ≤ univ.sup r := fun i => le_sup (mem_univ i)
  have hrev : ∀ i j, univ.sup r - r i < univ.sup r - r j ↔ r j < r i := fun i j => by
    have := hle i; have := hle j; omega
  have hr' : Function.Injective fun i => univ.sup r - r i := fun i j e => hr (by
    have := hle i; have := hle j; simp only at e; omega)
  obtain ⟨key, hkey⟩ := M.exists_isRootKey hr'
  have h2 := ((h.reverse hrev).mutation_of_pos hr' hkey (k := k) (h.neg_of_not_pos hk)).reverse
    (r' := r) fun i j => (hrev j i).symm
  have hB : -matrixMutation id (-B) k = matrixMutation id B k := by
    ext i j
    simp only [matrixMutation, Matrix.neg_apply, Matrix.of_apply, id_eq]
    split_ifs
    · simp
    · rw [show |-B i k| * -B k j + -B i k * |-B k j| = -(|B i k| * B k j + B i k * |B k j|) by
        rw [abs_neg, abs_neg]; ring, exchangeTerm_eq]
      have hex : 2 * (B i k * max (B k j) 0 + max (-B i k) 0 * B k j) =
          |B i k| * B k j + B i k * |B k j| := by
        rcases le_total 0 (B i k) with ha | ha <;> rcases le_total 0 (B k j) with hb | hb <;>
          simp [abs_of_nonneg, abs_of_nonpos, ha, hb] <;> ring
      rw [← hex, ← mul_neg, Int.mul_ediv_cancel_left _ two_ne_zero]
      ring
  have hC : (fun j => -columnMutation (-B) k (fun p => -C p) j) = columnMutation B k C := by
    funext j
    rcases eq_or_ne j k with rfl | hj
    · rw [columnMutation_self, columnMutation_self, neg_neg]
    · rw [columnMutation_of_pos (-B) (fun p => -C p) (h.neg_of_not_pos hk) hj]
      simp [columnMutation, hj, columnSign, hk]
      abel
  rwa [hB, hC] at h2

/-- The simple roots form a frame of a matrix whose negative entries go down in the ordering. -/
theorem frame_simpleRoot (M : PosCartan ι) {r : ι → ℕ} (hr : r.Injective) {B : Matrix ι ι ℤ}
    (hskew : ∀ i j, M.d i * B i j = -(M.d j * B j i))
    (hA : ∀ i j, i ≠ j → M.A i j = -|B i j|) (horder : ∀ i j, B i j < 0 → r j < r i) :
    M.Frame r B (simpleRoot ι) := by
  have hU : ∀ i j, M.euler r (simpleRoot ι i) (simpleRoot ι j) = M.eulerMatrix r i j :=
    fun i j => by simp [euler, simpleRoot, Pi.single_apply, ite_mul, mul_ite]
  refine ⟨M.isRoot_simpleRoot, fun i j => ?_, fun i j hij _ => ?_, fun i j _ hn => ?_, ?_⟩
  · rw [form_simpleRoot_self, hU, hU]
    have hdi := M.d_pos i
    have hdj := M.d_pos j
    have hsk := hskew i j
    rcases eq_or_ne i j with rfl | hij
    · have : B i i = 0 := by nlinarith
      simp [this]
    · rcases (hr.ne hij).lt_or_gt with hlt | hlt
      · have h1 : 0 ≤ B i j := not_lt.1 fun h => (horder i j h).not_gt hlt
        rw [eulerMatrix, eulerMatrix, if_neg hij, if_neg hlt.not_gt, if_neg hij.symm, if_pos hlt,
          ← M.symm, hA i j hij, abs_of_nonneg h1]
        ring
      · have h1 : B i j ≤ 0 := by
          by_contra hc
          have : B j i < 0 := by nlinarith
          exact (horder j i this).not_gt hlt
        rw [eulerMatrix, eulerMatrix, if_neg hij, if_pos hlt, if_neg hij.symm, if_neg hlt.not_gt,
          hA i j hij, abs_of_nonpos h1]
        ring
  · rw [hU, eulerMatrix, if_neg hij]
    split_ifs
    · exact mul_nonpos_of_nonneg_of_nonpos (M.d_pos i).le (M.offDiag i j hij)
    · exact le_rfl
  · exact absurd hn (isPosVec_simpleRoot j).not_isNegVec
  · intro z z' e
    funext p
    have hp := congrFun e p
    simpa [simpleRoot, Pi.single_apply, Finset.sum_apply] using hp

variable (M) (r)

/-- Some bounded weight of the columns increases under each mutation of a frame at a positive
column. -/
theorem exists_weight (hr : r.Injective) :
    ∃ (μ : (ι → ι → ℤ) → ℕ) (N : ℕ), (∀ B C, M.Frame r B C → μ C ≤ N) ∧
      ∀ B C k, M.Frame r B C → IsPosVec (C k) → μ C < μ (columnMutation B k C) := by
  classical
  obtain ⟨key, hkey⟩ := M.exists_isRootKey hr
  set S := M.finite_setOf_isRoot.toFinset
  set K := S.sup key + 1
  let idx : (ι → ℤ) → ℕ := fun v => if IsPosVec v then key v else K + key (-v)
  have hK : ∀ v, M.IsRoot v → key v < K := fun v hv =>
    Nat.lt_succ_of_le (le_sup (by simpa [S] using hv))
  have hidx : ∀ v, M.IsRoot v → idx v < 2 * K := fun v hv => by
    have := hK v hv
    have := hK (-v) hv.neg
    simp only [idx]
    split_ifs <;> omega
  have hinj : ∀ v w, M.IsRoot v → M.IsRoot w → idx v = idx w → v = w := by
    intro v w hv hw e
    have h1 := hK v hv
    have h2 := hK w hw
    simp only [idx] at e
    split_ifs at e with hp hq hq
    · exact (hkey v w hv hp hw hq).1 e
    · omega
    · omega
    · exact neg_injective ((hkey _ _ hv.neg (hv.isPosVec_or_isNegVec.resolve_left hp) hw.neg
        (hw.isPosVec_or_isNegVec.resolve_left hq)).1 (by omega))
  have hsum : ∀ B C (T : Finset ι) (E : ℕ), M.Frame r B C → (∀ j ∈ T, idx (C j) < E) →
      ∑ j ∈ T, 2 ^ idx (C j) < 2 ^ E := by
    intro B C T E h hT
    have hinjOn : Set.InjOn (fun j => idx (C j)) T := fun a _ b _ e => by
      by_contra hab
      have := hinj _ _ (h.root a) (h.root b) e
      exact (h.ne_and_ne_neg hab 0).1 (by simp [this])
    rw [← sum_image (f := fun x => 2 ^ x) hinjOn]
    refine lt_of_le_of_lt (sum_le_sum_of_subset (t := range E) ?_) ?_
    · intro x hx
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
      exact mem_range.2 (hT j hj)
    · exact Nat.geomSum_lt le_rfl (fun x hx => mem_range.1 hx)
  refine ⟨fun C => ∑ j, 2 ^ idx (C j), 2 ^ (2 * K),
    fun B C h => (hsum B C univ _ h fun j _ => hidx _ (h.root j)).le, fun B C k h hk => ?_⟩
  have hne : ∀ j, j ≠ k → columnMutation B k C j = C j + max (B k j) 0 • C k := fun j hj =>
    columnMutation_of_pos B C hk hj
  set T : Finset ι := univ.filter fun j => j = k ∨ 0 < max (B k j) 0
  show ∑ j, 2 ^ idx (C j) < ∑ j, 2 ^ idx (columnMutation B k C j)
  rw [← sum_filter_add_sum_filter_not univ (fun j => j = k ∨ 0 < max (B k j) 0),
    ← sum_filter_add_sum_filter_not univ (fun j => j = k ∨ 0 < max (B k j) 0)
      (fun j => 2 ^ idx (columnMutation B k C j))]
  refine add_lt_add_of_lt_of_le ?_ (le_of_eq <| sum_congr rfl fun j hj => ?_)
  · have hnk : ¬ IsPosVec (-C k) := fun h' => hk.not_isNegVec h'
    have hidxk : idx (-C k) = K + key (C k) := by
      simp [idx, hnk]
    refine lt_of_lt_of_le (hsum B C T (K + key (C k)) h fun j hj => ?_) ?_
    · have := hK _ (h.root j)
      simp only [idx]
      split_ifs with hp
      · omega
      · have hj' := (mem_filter.1 hj).2
        rcases eq_or_ne j k with rfl | hjk
        · exact absurd hk hp
        · have := (h.key_moved hr hkey hk hjk (hj'.resolve_left hjk) (h.neg_of_not_pos hp)).1
          omega
    · rw [← hidxk, ← columnMutation_self B k C]
      exact single_le_sum (f := fun j => 2 ^ idx (columnMutation B k C j))
        (fun _ _ => Nat.zero_le _) (mem_filter.2 ⟨mem_univ _, Or.inl rfl⟩)
  · obtain ⟨h1, h2⟩ := not_or.1 (mem_filter.1 hj).2
    rw [hne j h1, le_antisymm (not_lt.1 h2) (le_max_right _ _), zero_smul, add_zero]

/-- There are finitely many frames. -/
theorem finite_setOf_frame :
    {p : Matrix ι ι ℤ × (ι → ι → ℤ) | M.Frame r p.1 p.2}.Finite := by
  refine Set.Finite.of_finite_image (f := Prod.snd) ?_ ?_
  · refine (Set.Finite.pi' fun _ : ι => M.finite_setOf_isRoot).subset ?_
    rintro _ ⟨p, hp, rfl⟩ j
    exact hp.root j
  · rintro ⟨B₁, C₁⟩ h₁ ⟨B₂, C₂⟩ h₂ (rfl : C₁ = C₂)
    exact Prod.ext (h₁.matrix_unique h₂) rfl

end PosCartan

end Cluster
