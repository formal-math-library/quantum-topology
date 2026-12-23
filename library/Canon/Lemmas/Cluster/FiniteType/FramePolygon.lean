import Canon.Lemmas.Cluster.FiniteType.ColumnFrame
import Mathlib.Data.List.Basic
import Mathlib.Tactic.IntervalCases

/-!
# The polygon of two positive columns of a frame

From a frame with two positive columns `k` and `l` there are two words in `k` and `l` along which
every mutation is at a positive column. When `0 < B k l` the long one starts with `k` and has
length `3`, `4` or `6` as `-B k l * B l k` is `1`, `2` or `3`, and the short one is `l, k`; when
`B k l = 0` the mutations commute. The ends of the two words agree as soon as their exchange
matrices do, after exchanging `k` and `l` in the first case.

## Main declarations

* `Cluster.PosCartan.Frame.polygon_commute`: the square.
* `Cluster.PosCartan.Frame.polygon_upWord`: the other polygons.
* `Cluster.PosCartan.Frame.polygon_columns`: their two ends have the same columns.
-/

namespace Cluster

variable {ι : Type*} [DecidableEq ι]

/-- The mutation of a matrix together with a family of columns. -/
noncomputable def frameStep (p : Matrix ι ι ℤ × (ι → ι → ℤ)) (k : ι) :
    Matrix ι ι ℤ × (ι → ι → ℤ) :=
  (matrixMutation id p.1 k, columnMutation p.1 k p.2)

/-- Along the word every mutation is at a positive column. -/
def UpWord : List ι → Matrix ι ι ℤ × (ι → ι → ℤ) → Prop
  | [], _ => True
  | k :: w, p => IsPosVec (p.2 k) ∧ UpWord w (frameStep p k)

/-- The word of the given length that alternates between `k` and `l`, starting with `k`. -/
def polygonWord (k l : ι) : ℕ → List ι
  | 0 => []
  | n + 1 => k :: polygonWord l k n

/-- The length of the long side of the polygon of two positive columns `k` and `l`. -/
def polygonLength (B : Matrix ι ι ℤ) (k l : ι) : ℕ :=
  if -(B k l * B l k) = 1 then 3 else if -(B k l * B l k) = 2 then 4 else 6

/-- The relabelling between the two ends of the polygon. -/
def polygonPerm (B : Matrix ι ι ℤ) (k l : ι) : Equiv.Perm ι :=
  if -(B k l * B l k) = 1 then Equiv.swap k l else 1

namespace PosCartan

open Finset

variable [Fintype ι] {M : PosCartan ι} {r : ι → ℕ}

/-- A frame reached from the frame `p₀` by mutations at `k` and `l`: the columns `k` and `l` have
the coordinates `(α, β)` and `(γ, δ)` on those of `p₀`, the other columns differ from those of
`p₀` by combinations of these two and keep their squares, and `b`, `c` are the two entries. -/
structure PairState (M : PosCartan ι) (r : ι → ℕ) (p₀ p : Matrix ι ι ℤ × (ι → ι → ℤ)) (k l : ι)
    (α β γ δ b c : ℤ) : Prop where
  /-- The state is a frame. -/
  frame : M.Frame r p.1 p.2
  /-- The first column. -/
  fst : p.2 k = α • p₀.2 k + β • p₀.2 l
  /-- The second column. -/
  snd : p.2 l = γ • p₀.2 k + δ • p₀.2 l
  /-- The entry at `(k, l)`. -/
  kl : p.1 k l = b
  /-- The entry at `(l, k)`. -/
  lk : p.1 l k = c
  /-- The other columns. -/
  others : ∀ j, j ≠ k → j ≠ l → ∃ s t : ℤ, p.2 j = p₀.2 j + s • p₀.2 k + t • p₀.2 l
  /-- The squares of the other columns. -/
  squares : ∀ j, j ≠ k → j ≠ l → M.form (p.2 j) (p.2 j) = M.form (p₀.2 j) (p₀.2 j)

variable {p₀ p p' : Matrix ι ι ℤ × (ι → ι → ℤ)} {k l : ι} {α β γ δ b c : ℤ}

/-- The two labels may be exchanged. -/
theorem PairState.symm (h : PairState M r p₀ p k l α β γ δ b c) :
    PairState M r p₀ p l k δ γ β α c b where
  frame := h.frame
  fst := by rw [h.snd, add_comm]
  snd := by rw [h.fst, add_comm]
  kl := h.lk
  lk := h.kl
  others j hl hk := by
    obtain ⟨s, t, e⟩ := h.others j hk hl
    exact ⟨t, s, by rw [e]; abel⟩
  squares j hl hk := h.squares j hk hl

/-- The initial state. -/
theorem Frame.pairState (h : M.Frame r p.1 p.2) (k l : ι) :
    PairState M r p p k l 1 0 0 1 (p.1 k l) (p.1 l k) where
  frame := h
  fst := by simp
  snd := by simp
  kl := rfl
  lk := rfl
  others j _ _ := ⟨0, 0, by simp⟩
  squares _ _ _ := rfl

/-- A mutation at the first label, at a non-negative combination of the first two columns. -/
theorem PairState.step (h : PairState M r p₀ p k l α β γ δ b c) (hr : r.Injective) (hkl : k ≠ l)
    (hk : IsPosVec (p₀.2 k)) (hl : IsPosVec (p₀.2 l)) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    IsPosVec (p.2 k) ∧ PairState M r p₀ (frameStep p k) k l (-α) (-β) (γ + max b 0 * α)
      (δ + max b 0 * β) (-b) (-c) := by
  have hpos : IsPosVec (p.2 k) := by
    refine ⟨fun i => ?_, (h.frame.root k).ne_zero⟩
    rw [h.fst, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    exact add_nonneg (mul_nonneg hα (hk.1 i)) (mul_nonneg hβ (hl.1 i))
  have hne : ∀ j, j ≠ k → (frameStep p k).2 j = p.2 j + max (p.1 k j) 0 • p.2 k := fun j hj =>
    columnMutation_of_pos p.1 p.2 hpos hj
  refine ⟨hpos, h.frame.mutation hr k, ?_, ?_, ?_, ?_, fun j hjk hjl => ?_, fun j hjk hjl => ?_⟩
  · show columnMutation p.1 k p.2 k = _
    rw [columnMutation_self, h.fst, neg_smul, neg_smul, neg_add]
  · rw [hne l hkl.symm, h.kl, h.snd, h.fst, smul_add, smul_smul, smul_smul, add_smul, add_smul]
    abel
  · simp [frameStep, matrixMutation, h.kl]
  · simp [frameStep, matrixMutation, h.lk]
  · obtain ⟨s, t, e⟩ := h.others j hjk hjl
    refine ⟨s + max (p.1 k j) 0 * α, t + max (p.1 k j) 0 * β, ?_⟩
    rw [hne j hjk, e, h.fst, smul_add, smul_smul, smul_smul, add_smul, add_smul]
    abel
  · obtain ⟨key, hkey⟩ := M.exists_isRootKey hr
    rw [hne j hjk, (h.frame.root_moved hr hkey hpos hjk).2, h.squares j hjk hjl]

/-- The relabelling that exchanges the two labels. -/
theorem PairState.swap (h : PairState M r p₀ p k l α β γ δ b c) :
    PairState M r p₀ (p.1.submatrix (Equiv.swap k l) (Equiv.swap k l), p.2 ∘ Equiv.swap k l) k l
      γ δ α β c b where
  frame := h.frame.perm _
  fst := by simp [h.snd]
  snd := by simp [h.fst]
  kl := by simp [h.lk]
  lk := by simp [h.kl]
  others j hk hl := by simpa [Equiv.swap_apply_of_ne_of_ne hk hl] using h.others j hk hl
  squares j hk hl := by simpa [Equiv.swap_apply_of_ne_of_ne hk hl] using h.squares j hk hl

/-- Two states with the same two columns and the same matrix are equal, the first entry being
non-zero. -/
theorem PairState.eq (h : PairState M r p₀ p k l (-1) 0 0 (-1) b c) {b' c' : ℤ}
    (h' : PairState M r p₀ p' k l (-1) 0 0 (-1) b' c') (h₀ : M.Frame r p₀.1 p₀.2)
    (hb : p₀.1 k l ≠ 0) (hB : p.1 = p'.1) : p = p' := by
  refine Prod.ext hB (funext fun j => ?_)
  rcases eq_or_ne j k with rfl | hjk
  · rw [h.fst, h'.fst]
  rcases eq_or_ne j l with rfl | hjl
  · rw [h.snd, h'.snd]
  obtain ⟨s, t, e⟩ := h.others j hjk hjl
  obtain ⟨s', t', e'⟩ := h'.others j hjk hjl
  have hω : M.euler r (p₀.2 k) (p₀.2 l) - M.euler r (p₀.2 l) (p₀.2 k) ≠ 0 := fun h0 => by
    have := h₀.exchange k l
    rw [h0, mul_zero, mul_eq_zero] at this
    exact this.elim (h₀.root k).1.ne' hb
  have h1 := h.frame.exchange j k
  have h2 := h'.frame.exchange j k
  have h3 := h.frame.exchange j l
  have h4 := h'.frame.exchange j l
  rw [hB, h.squares j hjk hjl, e, h.fst] at h1
  rw [h'.squares j hjk hjl, e', h'.fst] at h2
  rw [hB, h.squares j hjk hjl, e, h.snd] at h3
  rw [h'.squares j hjk hjl, e', h'.snd] at h4
  simp only [neg_smul, one_smul, zero_smul, zero_add, add_zero, neg_euler, euler_neg,
    euler_add_smul, add_smul_euler] at h1 h2 h3 h4
  have ht : (t - t') * (M.euler r (p₀.2 k) (p₀.2 l) - M.euler r (p₀.2 l) (p₀.2 k)) = 0 := by
    refine mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_
    linear_combination h2 - h1
  have hs : (s - s') * (M.euler r (p₀.2 k) (p₀.2 l) - M.euler r (p₀.2 l) (p₀.2 k)) = 0 := by
    refine mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_
    linear_combination h3 - h4
  rw [e, e', sub_eq_zero.1 ((mul_eq_zero.1 hs).resolve_right hω),
    sub_eq_zero.1 ((mul_eq_zero.1 ht).resolve_right hω)]

/-- The product of the two entries at a pair of positive columns is at least `-3`. -/
theorem Frame.entries_bound {B : Matrix ι ι ℤ} {C : ι → ι → ℤ} (h : M.Frame r B C)
    (hr : r.Injective) {k l : ι} (hkl : k ≠ l) (hk : IsPosVec (C k)) (hl : IsPosVec (C l))
    (hb : 0 < B k l) : 0 < -B l k ∧ -(B k l * B l k) ≤ 3 := by
  obtain ⟨key, hkey⟩ := M.exists_isRootKey hr
  have hskew := h.exchange_skew k l
  have hFk := (h.root k).1
  have hFl := (h.root l).1
  have hc : B l k < 0 := by nlinarith
  refine ⟨by omega, ?_⟩
  rcases h.move_cases hr hkey hk hkl.symm with ⟨h0, -, -⟩ | ⟨-, h1, h2⟩
  · omega
  rw [max_eq_left hb.le] at h2
  have hne : (0 : ι → ℤ) + B k l • C k + (2 : ℤ) • C l ≠ 0 := by
    have h0 : IsPosVec ((2 : ℤ) • C l) := ⟨fun i => mul_nonneg two_pos.le (hl.1 i),
      smul_ne_zero two_ne_zero hl.2⟩
    rw [zero_add, add_comm]
    exact (h0.add_smul hk hb.le).2
  have hpos := M.form_self_pos hne
  have hzero : ∀ x, M.form 0 x = 0 := fun x => by simp [PosCartan.form]
  simp only [form_add_smul, add_smul_form, hzero, M.form_comm _ (0 : ι → ℤ)] at hpos
  rw [M.form_comm (C l) (C k), ← M.euler_add_euler hr (C k) (C l), h1, zero_add] at hpos
  by_contra hc4
  rw [not_le] at hc4
  nlinarith [mul_nonneg hFl.le (show 0 ≤ -(B k l * B l k) - 4 by omega)]

section Polygon

variable {B : Matrix ι ι ℤ} {C : ι → ι → ℤ} (h : M.Frame r B C) (hr : r.Injective) (hkl : k ≠ l)
  (hk : IsPosVec (C k)) (hl : IsPosVec (C l))
include h hr hkl hk hl

/-- The short side of a polygon. -/
theorem Frame.pairState_short (hb : 0 ≤ B k l) (hc : B l k ≤ 0) :
    UpWord [l, k] (B, C) ∧
      PairState M r (B, C) (frameStep (frameStep (B, C) l) k) k l (-1) 0 0 (-1) (B k l)
        (B l k) := by
  obtain ⟨p1, s1⟩ := (h.pairState k l (p := (B, C))).symm.step hr hkl.symm hl hk zero_le_one le_rfl
  simp only [max_eq_right hc, zero_mul, add_zero, neg_zero] at s1
  obtain ⟨p2, s2⟩ := s1.symm.step hr hkl hk hl zero_le_one le_rfl
  rw [max_eq_right (neg_nonpos.2 hb)] at s2
  refine ⟨⟨p1, p2, trivial⟩, ?_⟩
  simpa using s2

/-- The long side of a polygon. -/
theorem Frame.pairState_long (hb : 0 < B k l) :
    UpWord (polygonWord k l (polygonLength B k l)) (B, C) ∧
      ∃ b c, PairState M r (B, C)
        (((polygonWord k l (polygonLength B k l)).foldl frameStep (B, C)).1.submatrix
            (polygonPerm B k l) (polygonPerm B k l),
          ((polygonWord k l (polygonLength B k l)).foldl frameStep (B, C)).2 ∘ polygonPerm B k l)
        k l (-1) 0 0 (-1) b c := by
  obtain ⟨hc, hprod⟩ := h.entries_bound hr hkl hk hl hb
  have hinit := h.pairState k l (p := (B, C))
  obtain ⟨p1, s1⟩ := hinit.step hr hkl hk hl zero_le_one le_rfl
  obtain ⟨p2, s2⟩ : IsPosVec ((frameStep (B, C) k).2 l) ∧ PairState M r (B, C)
      (frameStep (frameStep (B, C) k) l) k l (-1 + -B l k * B k l) (-B l k) (-B k l) (-1)
      (B k l) (B l k) := by
    obtain ⟨p, s⟩ := s1.symm.step hr hkl.symm hl hk (by omega) (by omega)
    rw [max_eq_left hb.le, max_eq_left hc.le] at s
    exact ⟨p, by simpa using s.symm⟩
  rcases (by
    have h1 : B k l ≤ 3 := by nlinarith
    have h2 : -B l k ≤ 3 := by nlinarith
    have h3 : -3 ≤ B l k := by omega
    have h4 : B l k ≤ -1 := by omega
    generalize B k l = u at *
    generalize B l k = v at *
    interval_cases u <;> interval_cases v <;> omega :
    (B k l = 1 ∧ B l k = -1) ∨ (B k l = 1 ∧ B l k = -2) ∨ (B k l = 2 ∧ B l k = -1) ∨
      (B k l = 1 ∧ B l k = -3) ∨ (B k l = 3 ∧ B l k = -1)) with
    ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩
  · simp only [e, e'] at s2
    norm_num at s2
    obtain ⟨p3, s3⟩ := s2.step hr hkl hk hl (by norm_num) (by norm_num)
    norm_num at s3
    simp only [polygonLength, polygonPerm, e, e']
    norm_num
    exact ⟨⟨p1, p2, p3, trivial⟩, _, _, s3.swap⟩
  · simp only [e, e'] at s2
    norm_num at s2
    obtain ⟨p3, s3⟩ := s2.step hr hkl hk hl (by norm_num) (by norm_num)
    norm_num at s3
    obtain ⟨p4, t4⟩ := s3.symm.step hr hkl.symm hl hk (by norm_num) (by norm_num)
    have s4 := t4.symm
    norm_num at s4
    simp only [polygonLength, polygonPerm, e, e']
    norm_num
    exact ⟨⟨p1, p2, p3, p4, trivial⟩, _, _, by simpa [polygonWord] using s4⟩
  · simp only [e, e'] at s2
    norm_num at s2
    obtain ⟨p3, s3⟩ := s2.step hr hkl hk hl (by norm_num) (by norm_num)
    norm_num at s3
    obtain ⟨p4, t4⟩ := s3.symm.step hr hkl.symm hl hk (by norm_num) (by norm_num)
    have s4 := t4.symm
    norm_num at s4
    simp only [polygonLength, polygonPerm, e, e']
    norm_num
    exact ⟨⟨p1, p2, p3, p4, trivial⟩, _, _, by simpa [polygonWord] using s4⟩
  · simp only [e, e'] at s2
    norm_num at s2
    obtain ⟨p3, s3⟩ := s2.step hr hkl hk hl (by norm_num) (by norm_num)
    norm_num at s3
    obtain ⟨p4, t4⟩ := s3.symm.step hr hkl.symm hl hk (by norm_num) (by norm_num)
    have s4 := t4.symm
    norm_num at s4
    obtain ⟨p5, s5⟩ := s4.step hr hkl hk hl (by norm_num) (by norm_num)
    norm_num at s5
    obtain ⟨p6, t6⟩ := s5.symm.step hr hkl.symm hl hk (by norm_num) (by norm_num)
    have s6 := t6.symm
    norm_num at s6
    simp only [polygonLength, polygonPerm, e, e']
    norm_num
    exact ⟨⟨p1, p2, p3, p4, p5, p6, trivial⟩, _, _, by simpa [polygonWord] using s6⟩
  · simp only [e, e'] at s2
    norm_num at s2
    obtain ⟨p3, s3⟩ := s2.step hr hkl hk hl (by norm_num) (by norm_num)
    norm_num at s3
    obtain ⟨p4, t4⟩ := s3.symm.step hr hkl.symm hl hk (by norm_num) (by norm_num)
    have s4 := t4.symm
    norm_num at s4
    obtain ⟨p5, s5⟩ := s4.step hr hkl hk hl (by norm_num) (by norm_num)
    norm_num at s5
    obtain ⟨p6, t6⟩ := s5.symm.step hr hkl.symm hl hk (by norm_num) (by norm_num)
    have s6 := t6.symm
    norm_num at s6
    simp only [polygonLength, polygonPerm, e, e']
    norm_num
    exact ⟨⟨p1, p2, p3, p4, p5, p6, trivial⟩, _, _, by simpa [polygonWord] using s6⟩

/-- Both sides of a polygon consist of mutations at positive columns. -/
theorem Frame.polygon_upWord (hb : 0 < B k l) :
    UpWord (polygonWord k l (polygonLength B k l)) (B, C) ∧ UpWord [l, k] (B, C) :=
  ⟨(h.pairState_long hr hkl hk hl hb).1,
    (h.pairState_short hr hkl hk hl hb.le (by have := (h.entries_bound hr hkl hk hl hb).1; omega)).1⟩

/-- The two ends of a polygon have the same columns, up to the relabelling, when their matrices
agree up to it. -/
theorem Frame.polygon_columns (hb : 0 < B k l)
    (hB : ((polygonWord k l (polygonLength B k l)).foldl frameStep (B, C)).1.submatrix
        (polygonPerm B k l) (polygonPerm B k l) = ([l, k].foldl frameStep (B, C)).1) :
    ((polygonWord k l (polygonLength B k l)).foldl frameStep (B, C)).2 ∘ polygonPerm B k l =
      ([l, k].foldl frameStep (B, C)).2 := by
  obtain ⟨-, b, c, hlong⟩ := h.pairState_long hr hkl hk hl hb
  have hshort := (h.pairState_short hr hkl hk hl hb.le
    (by have := (h.entries_bound hr hkl hk hl hb).1; omega)).2
  exact congrArg Prod.snd (hlong.eq hshort h hb.ne' hB)

omit hr in
/-- Mutations at two positive columns with no entry between them commute. -/
theorem Frame.polygon_commute (hb : B k l = 0) :
    UpWord [k, l] (B, C) ∧ UpWord [l, k] (B, C) ∧
      [k, l].foldl frameStep (B, C) = [l, k].foldl frameStep (B, C) := by
  have hc : B l k = 0 := by
    have := h.exchange_skew k l
    rw [hb, mul_zero, eq_comm, neg_eq_zero, mul_eq_zero] at this
    exact this.resolve_left (h.root l).1.ne'
  have hself : ∀ i, B i i = 0 := fun i => by
    have := h.exchange i i
    rw [sub_self, mul_zero, mul_eq_zero] at this
    exact this.resolve_left (h.root i).1.ne'
  have e1 : ∀ {a b : ι}, B a b = 0 → B b a = 0 → a ≠ b →
      ∀ j, matrixMutation id B a b j = B b j ∧ matrixMutation id B a j b = B j b := by
    intro a b h1 h2 hab j
    rcases eq_or_ne j a with rfl | hj
    · simp [matrixMutation, h1, h2]
    · simp [matrixMutation, hab.symm, hj, h1, h2]
  have hcol : ∀ {a b : ι}, a ≠ b → B a b = 0 → B b a = 0 → IsPosVec (C a) → IsPosVec (C b) →
      IsPosVec ((frameStep (B, C) a).2 b) ∧
        ∀ j, (frameStep (frameStep (B, C) a) b).2 j =
          if j = b then -C b else if j = a then -C a
          else C j + max (B a j) 0 • C a + max (B b j) 0 • C b := by
    intro a b hab h1 h2 ha hb'
    have hstep : (frameStep (B, C) a).2 b = C b := by
      show columnMutation B a C b = _
      rw [columnMutation_of_pos B C ha hab.symm, h1, max_self, zero_smul, add_zero]
    refine ⟨hstep ▸ hb', fun j => ?_⟩
    have hp : IsPosVec ((frameStep (B, C) a).2 b) := hstep ▸ hb'
    show columnMutation (frameStep (B, C) a).1 b (frameStep (B, C) a).2 j = _
    by_cases hjb : j = b
    · rw [hjb, columnMutation_self, hstep, if_pos rfl]
    · rw [columnMutation_of_pos _ _ hp hjb, hstep, if_neg hjb]
      simp only [frameStep, (e1 h1 h2 hab j).1]
      by_cases hja : j = a
      · subst hja; simp [columnMutation_self, h2]
      · simp [columnMutation_of_pos B C ha hja, hja]
  obtain ⟨u1, v1⟩ := hcol hkl hb hc hk hl
  obtain ⟨u2, v2⟩ := hcol hkl.symm hc hb hl hk
  refine ⟨⟨hk, u1, trivial⟩, ⟨hl, u2, trivial⟩, Prod.ext ?_ (funext fun j => ?_)⟩
  · show matrixMutation id (matrixMutation id B k) l = matrixMutation id (matrixMutation id B l) k
    have exp : ∀ {a b : ι}, a ≠ b → B a b = 0 → B b a = 0 → ∀ i j,
        matrixMutation id (matrixMutation id B a) b i j =
          if i = b then -B b j else if j = b then -B i b else if i = a then -B a j
          else if j = a then -B i a
          else B i j + (|B i a| * B a j + B i a * |B a j|) / 2 +
            (|B i b| * B b j + B i b * |B b j|) / 2 := by
      intro a b hab h1 h2 i j
      conv_lhs => rw [matrixMutation]
      simp only [Matrix.of_apply, id_eq]
      rw [(e1 h1 h2 hab i).2, (e1 h1 h2 hab j).1]
      by_cases c1 : i = b
      · subst c1; rw [if_pos (Or.inl rfl), if_pos rfl, (e1 h1 h2 hab j).1]
      by_cases c2 : j = b
      · subst c2; rw [if_pos (Or.inr rfl), if_neg c1, if_pos rfl, (e1 h1 h2 hab i).2]
      rw [if_neg (not_or.2 ⟨c1, c2⟩), if_neg c1, if_neg c2]
      by_cases c3 : i = a
      · subst c3; simp [matrixMutation, h1]
      by_cases c4 : j = a
      · subst c4; simp [matrixMutation, h2, c3]
      simp [matrixMutation, c3, c4]
    ext i j
    rw [exp hkl hb hc, exp hkl.symm hc hb]
    have hkk := hself k
    have hll := hself l
    split_ifs <;> first | rfl | (abel1) | (subst_vars; simp_all)
  · show (frameStep (frameStep (B, C) k) l).2 j = (frameStep (frameStep (B, C) l) k).2 j
    rw [v1, v2]
    rcases eq_or_ne j k with rfl | hjk
    · simp [hkl]
    rcases eq_or_ne j l with rfl | hjl
    · simp [hjk]
    · simp only [if_neg hjk, if_neg hjl]
      abel

end Polygon

end PosCartan

end Cluster
