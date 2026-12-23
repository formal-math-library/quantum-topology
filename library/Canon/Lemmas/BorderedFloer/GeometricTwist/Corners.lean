/-
The corners and the unions of faces of the code of a twisted diagram.
-/
import Canon.Lemmas.BorderedFloer.GeometricTwist.Code

/-!
# The corners of a twisted code

A corner of the twisted code is a renamed old corner or lies in one of the cells `0, …, n` of the
thin strip between the loop and its copy.  The cells below `n` are faces, the first a triangle
with a corner at the extra point, the others squares; the cell `n` belongs to the face that comes
from the old face of the corner `2` at the extra point.  Hence a union of faces of the twisted
code is given by a union of faces of the old one and a set of cells below `n`.

## Main definitions

* `BorderedFloer.GeometricTwist.TwistSite.kind`: the old corner or the cell of a new corner.
* `BorderedFloer.GeometricTwist.TwistSite.cornerImage`: the new name of an old corner.
* `BorderedFloer.GeometricTwist.TwistSite.twistSet`: the union of faces of given data.
* `BorderedFloer.GeometricTwist.TwistSite.twistBase`: the corners in the region of the base point.

## Main results

* `BorderedFloer.GeometricTwist.TwistSite.faceNext_mem_twistSet`: it is a union of faces.
* `BorderedFloer.GeometricTwist.TwistSite.eq_twistSet`: every union of faces is one of them.
-/

noncomputable section

namespace BorderedFloer.GeometricTwist

open Function HeegaardFloer

variable {m g : ℕ}

namespace TwistSite

variable {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin g ⊕ Fin 2}
  {P : Finset (Fin m × ZMod 4)} {n : ℕ} (s : TwistSite p₀ edge low P n)

/-- The old corner a new corner comes from, or the number of its cell in the strip. -/
def kind (d : Fin (m + n) × ZMod 4) : (Fin m × ZMod 4) ⊕ ℕ :=
  Fin.addCases
    (fun p =>
      if (p, d.2) = (p₀, 2) then Sum.inr 0
      else if (p, d.2) = (p₀, 3) then Sum.inr n
      else if 1 ≤ s.pos p ∧ d.2 = s.dir (s.pos p) then Sum.inr (s.pos p)
      else if 1 ≤ s.pos p ∧ d.2 = s.dir (s.pos p) + 1 then Sum.inr (s.pos p - 1)
      else Sum.inl (p, d.2))
    (fun i =>
      if d.2 = s.dir (i.val + 1) + 2 then Sum.inr i.val
      else if d.2 = s.dir (i.val + 1) + 3 then Sum.inr (i.val + 1)
      else Sum.inl (s.pt (i.val + 1), d.2))
    d.1

theorem kind_old (p : Fin m) (j : ZMod 4) :
    s.kind (old n p, j) =
      if (p, j) = (p₀, 2) then Sum.inr 0
      else if (p, j) = (p₀, 3) then Sum.inr n
      else if 1 ≤ s.pos p ∧ j = s.dir (s.pos p) then Sum.inr (s.pos p)
      else if 1 ≤ s.pos p ∧ j = s.dir (s.pos p) + 1 then Sum.inr (s.pos p - 1)
      else Sum.inl (p, j) := by
  simp [kind, old]

theorem kind_copy {k : ℕ} (h : 1 ≤ k) (h' : k ≤ n) (j : ZMod 4) :
    s.kind (s.copy k, j) =
      if j = s.dir k + 2 then Sum.inr (k - 1)
      else if j = s.dir k + 3 then Sum.inr k
      else Sum.inl (s.pt k, j) := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  simp only [kind, s.addCases_copy _ _ h h']
  rfl

/-- The new name of an old corner; the corner `2` at the extra point is named `3`, and the old
corner `3` by the next corner of its face. -/
def cornerImage (d : Fin m × ZMod 4) : Fin (m + n) × ZMod 4 :=
  if d = (p₀, 2) then (old n p₀, 3)
  else if d = (p₀, 3) then (s.copy n, s.fwd n)
  else if 1 ≤ s.pos d.1 ∧ (d.2 = s.dir (s.pos d.1) ∨ d.2 = s.dir (s.pos d.1) + 1) then
    (s.copy (s.pos d.1), d.2)
  else (old n d.1, d.2)

theorem pt_ne_extra {k : ℕ} (h : 1 ≤ k) (h' : k ≤ n) (i j : ZMod 4) :
    ((s.pt k, i) : Fin m × ZMod 4) ≠ (p₀, j) :=
  fun e => s.pt_ne h h' (congrArg Prod.fst e)

theorem cornerImage_two : s.cornerImage (p₀, 2) = (old n p₀, 3) := by
  simp [cornerImage]

theorem cornerImage_three : s.cornerImage (p₀, 3) = (s.copy n, s.fwd n) := by
  simp [cornerImage, show (3 : ZMod 4) ≠ 2 from by decide]

theorem cornerImage_dir {k : ℕ} (h' : k ≤ n) :
    s.cornerImage (s.pt k, s.dir k) = (s.copy k, s.fwd k) := by
  rcases Nat.eq_zero_or_pos k with rfl | h
  · rw [s.pt_zero, s.dir_zero, s.cornerImage_two, s.copy_zero, s.fwd_zero]
  · rw [cornerImage, if_neg (s.pt_ne_extra h h' _ _), if_neg (s.pt_ne_extra h h' _ _),
      s.pos_pt h h', if_pos ⟨h, .inl rfl⟩, s.fwd_of_pos h]

theorem cornerImage_left {k : ℕ} (h : 1 ≤ k) (h' : k ≤ n) :
    s.cornerImage (s.pt k, s.dir k + 1) = (s.copy k, s.dir k + 1) := by
  rw [cornerImage, if_neg (s.pt_ne_extra h h' _ _), if_neg (s.pt_ne_extra h h' _ _),
    s.pos_pt h h', if_pos ⟨h, .inr rfl⟩]

theorem cornerImage_of_ne {d : Fin m × ZMod 4} (h2 : d ≠ (p₀, 2)) (h3 : d ≠ (p₀, 3))
    (h : ∀ k, 1 ≤ k → k ≤ n → d ≠ (s.pt k, s.dir k) ∧ d ≠ (s.pt k, s.dir k + 1)) :
    s.cornerImage d = (old n d.1, d.2) := by
  rw [cornerImage, if_neg h2, if_neg h3, if_neg]
  rintro ⟨h1, e⟩
  rcases s.pos_eq_zero_or d.1 with h' | ⟨-, h', e'⟩
  · omega
  · rcases e with e | e
    · exact (h _ h1 h').1 (Prod.ext e'.symm e)
    · exact (h _ h1 h').2 (Prod.ext e'.symm e)

/-- A renamed corner other than `2` and `3` at the extra point comes from its old corner. -/
theorem kind_cornerImage {d : Fin m × ZMod 4} (h2 : d ≠ (p₀, 2)) (h3 : d ≠ (p₀, 3)) :
    s.kind (s.cornerImage d) = Sum.inl d := by
  obtain ⟨p, j⟩ := d
  by_cases hp : 1 ≤ s.pos p ∧ (j = s.dir (s.pos p) ∨ j = s.dir (s.pos p) + 1)
  · rcases s.pos_eq_zero_or p with h | ⟨h, h', e⟩
    · omega
    rw [cornerImage, if_neg h2, if_neg h3, if_pos hp, s.kind_copy h h', e]
    rcases hp.2 with rfl | rfl
    · rw [if_neg (self_ne_add _ (by decide)), if_neg (self_ne_add _ (by decide))]
    · rw [if_neg (add_ne_add_of_ne _ (by decide)), if_neg (add_ne_add_of_ne _ (by decide))]
  · rw [cornerImage, if_neg h2, if_neg h3, if_neg hp, s.kind_old, if_neg h2, if_neg h3,
      if_neg fun e => hp ⟨e.1, .inl e.2⟩, if_neg fun e => hp ⟨e.1, .inr e.2⟩]

theorem kind_dir {k : ℕ} (h' : k ≤ n) :
    s.kind (old n (s.pt k), s.dir k) = Sum.inr k := by
  rcases Nat.eq_zero_or_pos k with rfl | h
  · rw [s.pt_zero, s.dir_zero, s.kind_old, if_pos rfl]
  · rw [s.kind_old, if_neg (s.pt_ne_extra h h' _ _), if_neg (s.pt_ne_extra h h' _ _),
      s.pos_pt h h', if_pos ⟨h, rfl⟩]

theorem kind_left {k : ℕ} (h' : k ≤ n) :
    s.kind (old n (s.pt (k + 1)), s.dir (k + 1) + 1) = Sum.inr k := by
  rcases h'.eq_or_lt with rfl | h
  · rw [s.pt_succ_last, s.dir_succ_last, s.kind_old, if_neg, if_pos]
    · simp; decide
    · simp; decide
  · rw [s.kind_old, if_neg (s.pt_ne_extra (by omega) h _ _),
      if_neg (s.pt_ne_extra (by omega) h _ _), s.pos_pt (by omega) h,
      if_neg fun e => self_ne_add _ (by decide) e.2.symm, if_pos ⟨by omega, rfl⟩]
    simp

theorem kind_copy_two {k : ℕ} (h : k < n) :
    s.kind (s.copy (k + 1), s.dir (k + 1) + 2) = Sum.inr k := by
  rw [s.kind_copy (by omega) h, if_pos rfl]
  simp

theorem kind_fwd {k : ℕ} (h' : k ≤ n) :
    s.kind (s.copy k, s.fwd k - 1) = Sum.inr k := by
  rcases Nat.eq_zero_or_pos k with rfl | h
  · rw [s.copy_zero, s.fwd_zero, s.kind_old, if_pos (by simp; decide)]
  · rw [s.kind_copy h h', s.fwd_of_pos h]
    have : s.dir k - 1 = s.dir k + 3 := by rw [sub_eq_add_neg]; rfl
    rw [this, if_neg (add_ne_add_of_ne _ (by decide)), if_pos rfl]

/-- A corner comes from its old corner or is a corner of its cell. -/
theorem kind_cases (d : Fin (m + n) × ZMod 4) :
    (∃ e, s.kind d = Sum.inl e ∧ s.cornerImage e = d) ∨
      ∃ k, k ≤ n ∧ s.kind d = Sum.inr k ∧
        (d = (old n (s.pt k), s.dir k) ∨ d = (old n (s.pt (k + 1)), s.dir (k + 1) + 1) ∨
          (k < n ∧ d = (s.copy (k + 1), s.dir (k + 1) + 2)) ∨ d = (s.copy k, s.fwd k - 1)) := by
  obtain ⟨q, j⟩ := d
  rcases s.eq_old_or_copy q with ⟨p, rfl⟩ | ⟨k, h, h', rfl⟩
  · by_cases h2 : (p, j) = (p₀, 2)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ h2
      exact .inr ⟨0, Nat.zero_le n, by rw [s.kind_old, if_pos rfl],
        .inl (by rw [s.pt_zero, s.dir_zero])⟩
    by_cases h3 : (p, j) = (p₀, 3)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ h3
      exact .inr ⟨n, le_rfl, by rw [s.kind_old, if_neg h2, if_pos rfl],
        .inr (.inl (by rw [s.pt_succ_last, s.dir_succ_last]; rfl))⟩
    rcases s.pos_eq_zero_or p with ⟨h0, hne⟩ | ⟨h, h', e⟩
    · refine .inl ⟨(p, j), ?_, s.cornerImage_of_ne h2 h3 fun k h h' =>
        ⟨fun e => hne k h h' (congrArg Prod.fst e).symm,
          fun e => hne k h h' (congrArg Prod.fst e).symm⟩⟩
      rw [s.kind_old, if_neg h2, if_neg h3, if_neg (by omega), if_neg (by omega)]
    · obtain ⟨i, hi⟩ : ∃ i, s.pos p = i + 1 := ⟨s.pos p - 1, by omega⟩
      rw [hi] at h h' e
      subst e
      by_cases hj : j = s.dir (i + 1)
      · subst hj
        exact .inr ⟨i + 1, h', s.kind_dir h', .inl rfl⟩
      by_cases hj' : j = s.dir (i + 1) + 1
      · subst hj'
        exact .inr ⟨i, by omega, s.kind_left (by omega), .inr (.inl rfl)⟩
      refine .inl ⟨(s.pt (i + 1), j), ?_, s.cornerImage_of_ne h2 h3 fun k hk hk' =>
        ⟨fun e => hj ?_, fun e => hj' ?_⟩⟩
      · rw [s.kind_old, if_neg h2, if_neg h3, hi, if_neg (fun e => hj e.2),
          if_neg (fun e => hj' e.2)]
      all_goals
        obtain ⟨e1, e2⟩ := Prod.mk.injEq .. ▸ e
        obtain rfl : i + 1 = k := s.pt_injOn (Set.mem_Iic.2 h') (Set.mem_Iic.2 hk') e1
        exact e2
  · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    rcases eq_add_cases (s.dir (i + 1)) j with rfl | rfl | rfl | rfl
    · refine .inl ⟨(s.pt (i + 1), s.dir (i + 1)), ?_, by rw [s.cornerImage_dir h', s.fwd_of_pos h]⟩
      rw [s.kind_copy h h', if_neg (self_ne_add _ (by decide)),
        if_neg (self_ne_add _ (by decide))]
    · refine .inl ⟨(s.pt (i + 1), s.dir (i + 1) + 1), ?_, s.cornerImage_left h h'⟩
      rw [s.kind_copy h h', if_neg (add_ne_add_of_ne _ (by decide)),
        if_neg (add_ne_add_of_ne _ (by decide))]
    · exact .inr ⟨i, by omega, s.kind_copy_two h', .inr (.inr (.inl ⟨h', rfl⟩))⟩
    · have e : s.fwd (i + 1) - 1 = s.dir (i + 1) + 3 := by
        rw [s.fwd_of_pos h, sub_eq_add_neg]; rfl
      exact .inr ⟨i + 1, h', by rw [← e, s.kind_fwd h'], .inr (.inr (.inr (by rw [e])))⟩

/-! ### Steps along the new faces -/

theorem faceNext_left {k : ℕ} (h : k < n) :
    faceNext s.twistEdge (old n (s.pt (k + 1)), s.dir (k + 1) + 1) =
      (s.copy (k + 1), s.dir (k + 1) + 2) := by
  rw [faceNext, s.twistEdge_pt (by omega) h, add_sub_assoc]
  rfl

theorem faceNext_fwd_sub {k : ℕ} (h : 1 ≤ k) (h' : k ≤ n) :
    faceNext s.twistEdge (s.copy k, s.fwd k - 1) = (old n (s.pt k), s.dir k) := by
  rw [faceNext, show s.fwd k - 1 = s.dir k + 3 by rw [s.fwd_of_pos h, sub_eq_add_neg]; rfl,
    s.twistEdge_copy_three h h', add_sub_cancel_right]

theorem faceNext_copy_two {k : ℕ} (h : k < n) :
    faceNext s.twistEdge (s.copy (k + 1), s.dir (k + 1) + 2) = (s.copy k, s.fwd k - 1) := by
  rw [faceNext, s.twistEdge_copy_two h]

theorem faceNext_fwd {k : ℕ} (h : k < n) :
    faceNext s.twistEdge (s.copy k, s.fwd k) = (s.copy (k + 1), s.dir (k + 1) + 1) := by
  rw [faceNext, s.twistEdge_fwd h, add_sub_assoc]
  rfl

theorem endImage_dir {k : ℕ} (h' : k ≤ n) :
    s.endImage (s.pt k, s.dir k) = (old n (s.pt k), s.dir k) := by
  refine s.endImage_of_ne ?_ fun i hi hi' e => ?_
  · rcases Nat.eq_zero_or_pos k with rfl | h
    · rw [s.pt_zero, s.dir_zero]; simp; decide
    · exact s.pt_ne_extra h h' _ _
  · obtain ⟨e1, e2⟩ := Prod.mk.injEq .. ▸ e
    obtain rfl : k = i := s.pt_injOn (Set.mem_Iic.2 h') (Set.mem_Iic.2 hi') e1
    exact self_ne_add _ (by decide) e2

theorem endImage_back {k : ℕ} (h' : k ≤ n) :
    s.endImage (s.pt (k + 1), s.dir (k + 1) + 2) = (old n (s.pt (k + 1)), s.dir (k + 1) + 2) := by
  refine s.endImage_of_ne ?_ fun i hi hi' e => ?_
  · rcases h'.eq_or_lt with rfl | h
    · rw [s.pt_succ_last, s.dir_succ_last]; simp; decide
    · exact s.pt_ne_extra (by omega) h _ _
  · obtain ⟨e1, e2⟩ := Prod.mk.injEq .. ▸ e
    rcases h'.eq_or_lt with rfl | h
    · exact s.pt_ne hi hi' (e1.symm.trans s.pt_succ_last)
    · obtain rfl : k + 1 = i := s.pt_injOn (Set.mem_Iic.2 h) (Set.mem_Iic.2 hi') e1
      exact add_ne_add_of_ne _ (by decide) e2

theorem faceNext_dir {k : ℕ} (h' : k ≤ n) :
    faceNext s.twistEdge (old n (s.pt k), s.dir k) =
      (old n (s.pt (k + 1)), s.dir (k + 1) + 1) := by
  rw [faceNext, ← s.endImage_dir h', s.twistEdge_endImage, s.edge_pt k h', s.endImage_back h',
    add_sub_assoc]
  rfl

/-- The next old corner of a forward end is that on the left of the next crossing. -/
theorem faceNext_old_dir {k : ℕ} (h' : k ≤ n) :
    faceNext edge (s.pt k, s.dir k) = (s.pt (k + 1), s.dir (k + 1) + 1) := by
  rw [faceNext, s.edge_pt k h', add_sub_assoc]
  rfl

theorem faceNext_old_last : faceNext edge (s.pt n, s.dir n) = (p₀, 3) := by
  rw [s.faceNext_old_dir le_rfl, s.pt_succ_last, s.dir_succ_last]
  rfl

/-- An old corner other than a forward one is named like the end it starts. -/
theorem endImage_eq_cornerImage {d : Fin m × ZMod 4}
    (hd : ∀ k ≤ n, d ≠ (s.pt k, s.dir k)) : s.endImage d = s.cornerImage d := by
  have h2 : d ≠ (p₀, 2) := by
    have := hd 0 (Nat.zero_le n)
    rwa [s.pt_zero, s.dir_zero] at this
  rcases s.endImage_cases d with rfl | ⟨k, h, h', rfl⟩ | ⟨he, h3, hl⟩
  · rw [s.endImage_three, s.cornerImage_three]
  · rw [s.endImage_left h h', s.cornerImage_left h h']
  · rw [he, s.cornerImage_of_ne h2 h3 fun k hk hk' => ⟨hd k hk', hl k hk hk'⟩]

/-- The next new corner of a renamed corner that is not a forward one is the renamed next corner,
or, when that is the old corner `2` at the extra point, the first corner of the last cell. -/
theorem faceNext_cornerImage {d : Fin m × ZMod 4} (hd : ∀ k ≤ n, d ≠ (s.pt k, s.dir k)) :
    faceNext s.twistEdge (s.cornerImage d) = s.cornerImage (faceNext edge d) ∨
      faceNext edge d = (p₀, 2) ∧
        faceNext s.twistEdge (s.cornerImage d) = (s.copy n, s.fwd n - 1) := by
  rw [← s.endImage_eq_cornerImage hd, faceNext, s.twistEdge_endImage]
  rcases s.endImage_cases (edge d) with he | ⟨k, hk, hk', he⟩ | ⟨he', h3, hl⟩
  · refine .inr ⟨?_, by rw [he, s.endImage_three]⟩
    rw [faceNext, he]
    rfl
  · left
    rw [faceNext, he, s.endImage_left hk hk']
    simp only [add_sub_cancel_right]
    rw [s.cornerImage_dir hk', s.fwd_of_pos hk]
  left
  have hback : ∀ k ≤ n, edge d ≠ (s.pt (k + 1), s.dir (k + 1) + 2) := fun k hk e => by
    have := congrArg edge e
    rw [s.edge_edge, ← s.edge_pt k hk, s.edge_edge] at this
    exact hd k hk this
  rw [he']
  refine (s.cornerImage_of_ne (d := faceNext edge d) ?_ ?_ fun k hk hk' => ⟨?_, ?_⟩).symm <;>
    intro hc <;> obtain ⟨e1, e2⟩ := Prod.mk.injEq .. ▸ hc
  · exact h3 (Prod.ext e1 (by rw [← sub_add_cancel (edge d).2 1, e2]; rfl))
  · refine hback n le_rfl (Prod.ext (e1.trans s.pt_succ_last.symm) ?_)
    rw [← sub_add_cancel (edge d).2 1, e2, s.dir_succ_last]
    rfl
  · exact hl k hk hk' (Prod.ext e1 (by rw [← sub_add_cancel (edge d).2 1, e2]))
  · refine hback (k - 1) (by omega) ?_
    rw [Nat.sub_add_cancel hk]
    exact Prod.ext e1 (by rw [← sub_add_cancel (edge d).2 1, e2, add_assoc]; rfl)

/-! ### Unions of faces -/

/-- Membership in the union of faces of `S` and of the cells in `K`. -/
def InTwistSet (_s : TwistSite p₀ edge low P n) (S : Finset (Fin m × ZMod 4)) (K : Finset ℕ) :
    (Fin m × ZMod 4) ⊕ ℕ → Prop
  | Sum.inl e => e ∈ S
  | Sum.inr k => if k < n then k ∈ K else (p₀, 2) ∈ S

open Classical in
/-- The union of the new faces of the old faces in `S` and of the cells in `K`. -/
def twistSet (S : Finset (Fin m × ZMod 4)) (K : Finset ℕ) : Finset (Fin (m + n) × ZMod 4) :=
  Finset.univ.filter fun d => s.InTwistSet S K (s.kind d)

/-- The corners in the region of the base point. -/
def twistBase : Finset (Fin (m + n) × ZMod 4) :=
  s.twistSet P ∅

theorem mem_twistSet {S : Finset (Fin m × ZMod 4)} {K : Finset ℕ}
    {d : Fin (m + n) × ZMod 4} : d ∈ s.twistSet S K ↔ s.InTwistSet S K (s.kind d) := by
  simp [twistSet]

theorem mem_twistSet_of_kind_eq_inl {S : Finset (Fin m × ZMod 4)} {K : Finset ℕ}
    {d : Fin (m + n) × ZMod 4} {e : Fin m × ZMod 4} (h : s.kind d = Sum.inl e) :
    d ∈ s.twistSet S K ↔ e ∈ S := by
  rw [mem_twistSet, h]
  rfl

theorem mem_twistSet_of_kind_eq_inr {S : Finset (Fin m × ZMod 4)} {K : Finset ℕ}
    {d : Fin (m + n) × ZMod 4} {k : ℕ} (h : s.kind d = Sum.inr k) :
    d ∈ s.twistSet S K ↔ if k < n then k ∈ K else (p₀, 2) ∈ S := by
  rw [mem_twistSet, h]
  rfl

theorem kind_three : s.kind (old n p₀, 3) = Sum.inr n := by
  have h := s.kind_left (le_refl n)
  rwa [s.pt_succ_last, s.dir_succ_last, show (2 : ZMod 4) + 1 = 3 from rfl] at h

/-- A renamed corner of a union of faces is in the new union exactly when the corner is in the
old one. -/
theorem cornerImage_mem_twistSet {S : Finset (Fin m × ZMod 4)}
    (hS : ∀ d, faceNext edge d ∈ S ↔ d ∈ S) {K : Finset ℕ} (d : Fin m × ZMod 4) :
    s.cornerImage d ∈ s.twistSet S K ↔ d ∈ S := by
  have h2 : s.cornerImage (p₀, 2) ∈ s.twistSet S K ↔ (p₀, 2) ∈ S := by
    rw [s.cornerImage_two, s.mem_twistSet_of_kind_eq_inr s.kind_three, if_neg (lt_irrefl n)]
  by_cases e2 : d = (p₀, 2)
  · exact e2 ▸ h2
  by_cases e3 : d = (p₀, 3)
  · rw [e3, ← s.faceNext_old_last, hS, s.faceNext_old_last, s.cornerImage_three,
      ← s.cornerImage_dir le_rfl]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [s.pt_zero, s.dir_zero]; exact h2
    · exact s.mem_twistSet_of_kind_eq_inl
        (s.kind_cornerImage (s.pt_ne_extra hn le_rfl _ _) (s.pt_ne_extra hn le_rfl _ _))
  · exact s.mem_twistSet_of_kind_eq_inl (s.kind_cornerImage e2 e3)

/-- **The union of faces of given data is a union of faces.** -/
theorem faceNext_mem_twistSet {S : Finset (Fin m × ZMod 4)}
    (hS : ∀ d, faceNext edge d ∈ S ↔ d ∈ S) (K : Finset ℕ) (d : Fin (m + n) × ZMod 4) :
    faceNext s.twistEdge d ∈ s.twistSet S K ↔ d ∈ s.twistSet S K := by
  have himg := s.cornerImage_mem_twistSet hS (K := K)
  rcases s.end_cases d with ⟨e, rfl⟩ | ⟨k, h, h', rfl⟩ | ⟨k, h, h', rfl⟩ | ⟨k, h, rfl⟩ |
    ⟨k, h, rfl⟩
  · by_cases hf : ∃ k ≤ n, e = (s.pt k, s.dir k)
    · obtain ⟨k, hk, rfl⟩ := hf
      rw [s.endImage_dir hk, s.faceNext_dir hk, s.mem_twistSet_of_kind_eq_inr (s.kind_left hk),
        s.mem_twistSet_of_kind_eq_inr (s.kind_dir hk)]
    push Not at hf
    rw [s.endImage_eq_cornerImage hf]
    rcases s.faceNext_cornerImage hf with e' | ⟨e₂, e'⟩
    · rw [e', himg, himg, hS]
    · rw [e', s.mem_twistSet_of_kind_eq_inr (s.kind_fwd le_rfl), if_neg (lt_irrefl n), himg,
        ← e₂, hS]
  · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    rw [s.faceNext_left h', s.mem_twistSet_of_kind_eq_inr (s.kind_copy_two h'),
      s.mem_twistSet_of_kind_eq_inr (s.kind_left (by omega))]
  · rw [show s.dir k + 3 = s.fwd k - 1 by rw [s.fwd_of_pos h, sub_eq_add_neg]; rfl,
      s.faceNext_fwd_sub h h', s.mem_twistSet_of_kind_eq_inr (s.kind_dir h'),
      s.mem_twistSet_of_kind_eq_inr (s.kind_fwd h')]
  · rw [s.faceNext_copy_two h, s.mem_twistSet_of_kind_eq_inr (s.kind_fwd h.le),
      s.mem_twistSet_of_kind_eq_inr (s.kind_copy_two h)]
  · rw [s.faceNext_fwd h, ← s.cornerImage_left (by omega) h, himg, ← s.cornerImage_dir h.le,
      himg, ← s.faceNext_old_dir h.le, hS]

/-- The base region of the new code is a union of faces. -/
theorem faceNext_mem_twistBase (d : Fin (m + n) × ZMod 4) :
    faceNext s.twistEdge d ∈ s.twistBase ↔ d ∈ s.twistBase :=
  s.faceNext_mem_twistSet s.faceNext_mem_iff ∅ d

/-- The old corners whose new names are in a set of new corners. -/
def restrictSet (T : Finset (Fin (m + n) × ZMod 4)) : Finset (Fin m × ZMod 4) :=
  Finset.univ.filter fun d => s.cornerImage d ∈ T

/-- The cells met by a set of new corners. -/
def cellsOf (T : Finset (Fin (m + n) × ZMod 4)) : Finset ℕ :=
  (Finset.range n).filter fun k => (s.copy (k + 1), s.dir (k + 1) + 2) ∈ T

section Inverse

variable {T : Finset (Fin (m + n) × ZMod 4)}
  (hT : ∀ d, faceNext s.twistEdge d ∈ T ↔ d ∈ T)

include hT

/-- A cell below `n` is in a union of faces as a whole. -/
theorem cell_mem_iff {k : ℕ} (h : k < n) :
    ((old n (s.pt k), s.dir k) ∈ T ↔ (s.copy (k + 1), s.dir (k + 1) + 2) ∈ T) ∧
      ((old n (s.pt (k + 1)), s.dir (k + 1) + 1) ∈ T ↔
        (s.copy (k + 1), s.dir (k + 1) + 2) ∈ T) ∧
      ((s.copy k, s.fwd k - 1) ∈ T ↔ (s.copy (k + 1), s.dir (k + 1) + 2) ∈ T) := by
  have h1 := hT (old n (s.pt (k + 1)), s.dir (k + 1) + 1)
  rw [s.faceNext_left h] at h1
  have h2 := hT (old n (s.pt k), s.dir k)
  rw [s.faceNext_dir h.le] at h2
  have h3 := hT (s.copy (k + 1), s.dir (k + 1) + 2)
  rw [s.faceNext_copy_two h] at h3
  exact ⟨h2.symm.trans h1.symm, h1.symm, h3⟩

/-- The last cell is in a union of faces with the new corner `3` at the extra point. -/
theorem last_mem_iff :
    ((old n (s.pt n), s.dir n) ∈ T ↔ (old n p₀, 3) ∈ T) ∧
      ((s.copy n, s.fwd n - 1) ∈ T ↔ (old n p₀, 3) ∈ T) := by
  have h2 := hT (old n (s.pt n), s.dir n)
  rw [s.faceNext_dir le_rfl, s.pt_succ_last, s.dir_succ_last,
    show (2 : ZMod 4) + 1 = 3 from rfl] at h2
  refine ⟨h2.symm, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [s.copy_zero, s.fwd_zero, show (3 : ZMod 4) - 1 = 2 from rfl]
    rw [s.pt_zero, s.dir_zero] at h2
    exact h2.symm
  · have h3 := hT (s.copy n, s.fwd n - 1)
    rw [s.faceNext_fwd_sub hn le_rfl] at h3
    exact h3.symm.trans h2.symm

/-- **Every union of new faces comes from old faces and cells.** -/
theorem eq_twistSet : T = s.twistSet (s.restrictSet T) (s.cellsOf T) := by
  ext d
  rcases s.kind_cases d with ⟨e, he, rfl⟩ | ⟨k, hk, he, hd⟩
  · simp [s.mem_twistSet_of_kind_eq_inl he, restrictSet]
  rw [s.mem_twistSet_of_kind_eq_inr he]
  rcases hk.eq_or_lt with rfl | hk
  · obtain ⟨h1, h2⟩ := s.last_mem_iff hT
    simp only [lt_irrefl, if_false, restrictSet, Finset.mem_filter, Finset.mem_univ, true_and,
      s.cornerImage_two]
    rcases hd with rfl | rfl | ⟨h, -⟩ | rfl
    · exact h1
    · rw [s.pt_succ_last, s.dir_succ_last]; rfl
    · exact absurd h (lt_irrefl _)
    · exact h2
  · obtain ⟨h1, h2, h3⟩ := s.cell_mem_iff hT hk
    simp only [hk, if_true, cellsOf, Finset.mem_filter, Finset.mem_range, true_and]
    rcases hd with rfl | rfl | ⟨-, rfl⟩ | rfl
    exacts [h1, h2, Iff.rfl, h3]

/-- The old corners named in a union of new faces form a union of old faces. -/
theorem faceNext_mem_restrictSet (d : Fin m × ZMod 4) :
    faceNext edge d ∈ s.restrictSet T ↔ d ∈ s.restrictSet T := by
  simp only [restrictSet, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hf : ∃ k ≤ n, d = (s.pt k, s.dir k)
  · obtain ⟨k, hk, rfl⟩ := hf
    rcases hk.eq_or_lt with rfl | hk'
    · rw [s.faceNext_old_last, s.cornerImage_three, s.cornerImage_dir le_rfl]
    · rw [s.faceNext_old_dir hk, s.cornerImage_left (by omega) hk', s.cornerImage_dir hk,
        ← s.faceNext_fwd hk', hT]
  push Not at hf
  rcases s.faceNext_cornerImage hf with e' | ⟨e₂, e'⟩
  · rw [← e', hT]
  · rw [← hT (s.cornerImage d), e', e₂, s.cornerImage_two]
    exact (s.last_mem_iff hT).2.symm

end Inverse

/-- A set of old faces is found again in the union of its new faces. -/
theorem restrictSet_twistSet {S : Finset (Fin m × ZMod 4)}
    (hS : ∀ d, faceNext edge d ∈ S ↔ d ∈ S) (K : Finset ℕ) :
    s.restrictSet (s.twistSet S K) = S := by
  ext d
  simp [restrictSet, s.cornerImage_mem_twistSet hS]

/-- The cells are found again in the union. -/
theorem cellsOf_twistSet (S : Finset (Fin m × ZMod 4)) {K : Finset ℕ}
    (hK : K ⊆ Finset.range n) : s.cellsOf (s.twistSet S K) = K := by
  ext k
  simp only [cellsOf, Finset.mem_filter, Finset.mem_range]
  refine ⟨fun ⟨h, h'⟩ => ?_, fun h => ⟨Finset.mem_range.1 (hK h), ?_⟩⟩
  · rwa [s.mem_twistSet_of_kind_eq_inr (s.kind_copy_two h), if_pos h] at h'
  · rw [s.mem_twistSet_of_kind_eq_inr (s.kind_copy_two (Finset.mem_range.1 (hK h))),
      if_pos (Finset.mem_range.1 (hK h))]
    exact h

/-- A union of new faces avoids the base region exactly when its old faces do. -/
theorem disjoint_twistBase_iff {S : Finset (Fin m × ZMod 4)}
    (hS : ∀ d, faceNext edge d ∈ S ↔ d ∈ S) (K : Finset ℕ) :
    Disjoint (s.twistSet S K) s.twistBase ↔ Disjoint S P := by
  refine ⟨fun h => Finset.disjoint_left.2 fun d hd hd' => Finset.disjoint_left.1 h
    ((s.cornerImage_mem_twistSet hS d).2 hd)
    ((s.cornerImage_mem_twistSet s.faceNext_mem_iff d).2 hd'),
    fun h => Finset.disjoint_left.2 fun d hd hd' => ?_⟩
  rw [twistBase, s.mem_twistSet] at hd'
  rw [s.mem_twistSet] at hd
  revert hd hd'
  cases s.kind d with
  | inl e => exact fun he he' => Finset.disjoint_left.1 h he he'
  | inr k =>
    intro he he'
    by_cases hk : k < n
    · simp [InTwistSet, hk] at he'
    · simp only [InTwistSet, if_neg hk] at he he'
      exact Finset.disjoint_left.1 h he he'

end TwistSite

end BorderedFloer.GeometricTwist
