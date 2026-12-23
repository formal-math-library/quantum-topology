/-
The code of a bordered diagram twisted along the loop of the vertical axis.
-/
import Canon.BorderedFloer.BorderedDiagram
import Canon.Lemmas.HeegaardFloer.MirrorCode

/-!
# The code of a twisted diagram

Let the crossings of the loop `l 0` of a bordered code be `pt 1, …, pt n`, in forward order from
the extra point `pt 0 = p₀ = pt (n + 1)`, with `dir k` the forward end at `pt k`.  Twisting
replaces `l 1` by its sum with a copy of `l 0` on the left of it, that is on the side of the
corners `2` and `3` of `p₀`.  The new code has one more crossing `copy k` for each `pt k`, next to
it along the circle through it: the old end `dir k + 1` of `pt k` now leaves `copy k`, which has
the same names for the parallel ends.  The new loop leaves `p₀` along its end `3`, runs along the
copies and continues as the old loop did from that end.

## Main definitions

* `BorderedFloer.GeometricTwist.TwistSite`: the crossings on the loop of the vertical axis.
* `BorderedFloer.GeometricTwist.TwistSite.copy`: the new crossings.
* `BorderedFloer.GeometricTwist.TwistSite.twistEdge`, `twistLow`, `twistUp`: the new code.

## Main results

* `BorderedFloer.GeometricTwist.TwistSite.twistEdge_twistEdge`: the new arcs are an involution.
-/

noncomputable section

namespace BorderedFloer.GeometricTwist

open Function HeegaardFloer

variable {m g : ℕ}

/-- The crossings of the loop of the vertical axis in a bordered code, in forward order from the
extra point, with the forward end at each. -/
structure TwistSite (p₀ : Fin m) (edge : Fin m × ZMod 4 → Fin m × ZMod 4)
    (low : Fin m → Fin g ⊕ Fin 2) (P : Finset (Fin m × ZMod 4)) (n : ℕ) where
  /-- The crossings, from the extra point back to it. -/
  pt : ℕ → Fin m
  /-- The forward end at each. -/
  dir : ℕ → ZMod 4
  pt_zero : pt 0 = p₀
  pt_succ_last : pt (n + 1) = p₀
  dir_zero : dir 0 = 2
  dir_succ_last : dir (n + 1) = 2
  dir_eq : ∀ k ≤ n, dir k = 0 ∨ dir k = 2
  pt_injOn : Set.InjOn pt (Set.Iic n)
  edge_edge : ∀ d, edge (edge d) = d
  edge_pt : ∀ k ≤ n, edge (pt k, dir k) = (pt (k + 1), dir (k + 1) + 2)
  low_eq_zero_iff : ∀ p, p ≠ p₀ → (low p = Sum.inr 0 ↔ ∃ k, 1 ≤ k ∧ k ≤ n ∧ pt k = p)
  faceNext_mem_iff : ∀ d, faceNext edge d ∈ P ↔ d ∈ P
  zero_mem : (p₀, 0) ∈ P

/-- An old crossing among the crossings of the new code. -/
def old (n : ℕ) (p : Fin m) : Fin (m + n) :=
  Fin.castAdd n p

theorem old_injective (n : ℕ) : Injective (old n : Fin m → Fin (m + n)) :=
  Fin.castAdd_injective m n

@[simp] theorem old_inj {n : ℕ} {p q : Fin m} : old n p = old n q ↔ p = q :=
  (old_injective n).eq_iff

namespace TwistSite

variable {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin g ⊕ Fin 2}
  {P : Finset (Fin m × ZMod 4)} {n : ℕ} (s : TwistSite p₀ edge low P n)

/-! ### Positions on the loop -/

/-- The place of a crossing on the loop, zero off the loop and at the extra point. -/
def pos (p : Fin m) : ℕ :=
  ((Finset.Icc 1 n).filter fun k => s.pt k = p).sup id

theorem pt_ne {k : ℕ} (h : 1 ≤ k) (h' : k ≤ n) : s.pt k ≠ p₀ := fun e => by
  have := s.pt_injOn (Set.mem_Iic.2 h') (Set.mem_Iic.2 (Nat.zero_le n)) (e.trans s.pt_zero.symm)
  omega

theorem pos_pt {k : ℕ} (h : 1 ≤ k) (h' : k ≤ n) : s.pos (s.pt k) = k := by
  have : ((Finset.Icc 1 n).filter fun j => s.pt j = s.pt k) = {k} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    exact ⟨fun hj => s.pt_injOn (Set.mem_Iic.2 hj.1.2) (Set.mem_Iic.2 h') hj.2,
      fun e => by subst e; exact ⟨⟨h, h'⟩, rfl⟩⟩
  simp [pos, this]

theorem pos_eq_zero_or (p : Fin m) :
    (s.pos p = 0 ∧ ∀ k, 1 ≤ k → k ≤ n → s.pt k ≠ p) ∨
      (1 ≤ s.pos p ∧ s.pos p ≤ n ∧ s.pt (s.pos p) = p) := by
  by_cases h : ∃ k, 1 ≤ k ∧ k ≤ n ∧ s.pt k = p
  · obtain ⟨k, h1, h2, rfl⟩ := h
    exact .inr (by rw [s.pos_pt h1 h2]; exact ⟨h1, h2, rfl⟩)
  · push Not at h
    refine .inl ⟨?_, h⟩
    have : ((Finset.Icc 1 n).filter fun k => s.pt k = p) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun k hk =>
        h k (Finset.mem_Icc.1 hk).1 (Finset.mem_Icc.1 hk).2
    simp [pos, this]

@[simp] theorem pos_self : s.pos p₀ = 0 := by
  rcases s.pos_eq_zero_or p₀ with h | ⟨h1, h2, h3⟩
  · exact h.1
  · exact absurd h3 (s.pt_ne h1 h2)

/-- The places on the loop are those of the crossings with that lower curve. -/
theorem low_eq_zero_iff_pos {p : Fin m} (hp : p ≠ p₀) : low p = Sum.inr 0 ↔ 1 ≤ s.pos p := by
  rw [s.low_eq_zero_iff p hp]
  refine ⟨fun ⟨k, h1, h2, e⟩ => e ▸ (s.pos_pt h1 h2).symm ▸ h1, fun h => ?_⟩
  rcases s.pos_eq_zero_or p with h' | h'
  · omega
  · exact ⟨_, h'⟩

/-! ### The new crossings -/

/-- The new crossing next to the `k`th crossing of the loop, the extra point at `0`. -/
def copy (_s : TwistSite p₀ edge low P n) (k : ℕ) : Fin (m + n) :=
  if h : 1 ≤ k ∧ k ≤ n then Fin.natAdd m ⟨k - 1, by omega⟩ else old n p₀

@[simp] theorem copy_zero : s.copy 0 = old n p₀ := by
  simp [copy]

theorem copy_eq_natAdd {k : ℕ} (h : 1 ≤ k) (h' : k ≤ n) :
    s.copy k = Fin.natAdd m ⟨k - 1, by omega⟩ :=
  dif_pos ⟨h, h'⟩

theorem coe_copy {k : ℕ} (h : 1 ≤ k) (h' : k ≤ n) : (s.copy k : ℕ) = m + (k - 1) := by
  simp [copy, h, h']

theorem copy_ne_old {k : ℕ} (h : 1 ≤ k) (h' : k ≤ n) (p : Fin m) : s.copy k ≠ old n p := by
  intro e
  have := congrArg Fin.val e
  rw [s.coe_copy h h'] at this
  simp [old] at this
  omega

theorem copy_injOn : Set.InjOn s.copy (Set.Icc 1 n) := by
  intro a ha b hb e
  have := congrArg Fin.val e
  rw [s.coe_copy ha.1 ha.2, s.coe_copy hb.1 hb.2] at this
  have := ha.1
  have := hb.1
  omega

/-- Every crossing of the new code is an old one or a copy. -/
theorem eq_old_or_copy (q : Fin (m + n)) :
    (∃ p, q = old n p) ∨ ∃ k, 1 ≤ k ∧ k ≤ n ∧ q = s.copy k := by
  refine Fin.addCases (fun p => ?_) (fun i => ?_) q
  · exact .inl ⟨p, rfl⟩
  · refine .inr ⟨i.val + 1, by omega, i.isLt, Fin.ext ?_⟩
    rw [s.coe_copy (by omega) i.isLt]
    simp

/-- The crossing of the old code beside a crossing of the new one. -/
def base (q : Fin (m + n)) : Fin m :=
  Fin.addCases id (fun i => s.pt (i.val + 1)) q

@[simp] theorem base_old (p : Fin m) : s.base (old n p) = p := by
  simp [base, old]

theorem base_copy {k : ℕ} (h : 1 ≤ k) (h' : k ≤ n) : s.base (s.copy k) = s.pt k := by
  rw [base, s.copy_eq_natAdd h h', Fin.addCases_right]
  exact congrArg s.pt (Nat.sub_add_cancel h)

/-- A function on the crossings of the new code from one on the old ones and one on the copies. -/
theorem addCases_copy {α : Type*} (f : Fin m → α) (f' : Fin n → α) {k : ℕ} (h : 1 ≤ k)
    (h' : k ≤ n) :
    Fin.addCases f f' (s.copy k) = f' ⟨k - 1, by omega⟩ := by
  rw [s.copy_eq_natAdd h h', Fin.addCases_right]

/-- The lower curves of the new code: the copies lie on the new loop. -/
def twistLow (_s : TwistSite p₀ edge low P n) : Fin (m + n) → Fin g ⊕ Fin 2 :=
  Fin.addCases low fun _ => Sum.inr 1

/-- The upper curves of the new code. -/
def twistUp (up : Fin m → Fin (g + 1)) (q : Fin (m + n)) : Fin (g + 1) :=
  up (s.base q)

@[simp] theorem twistLow_old (p : Fin m) : s.twistLow (old n p) = low p := by
  simp [twistLow, old]

theorem twistLow_copy {k : ℕ} (h : 1 ≤ k) (h' : k ≤ n) : s.twistLow (s.copy k) = Sum.inr 1 := by
  rw [twistLow, s.addCases_copy _ _ h h']

/-! ### The new arcs -/

/-- The forward end of the new loop at `copy k`, which at the extra point is `3`. -/
def fwd (k : ℕ) : ZMod 4 :=
  if k = 0 then 3 else s.dir k

@[simp] theorem fwd_zero : s.fwd 0 = 3 := rfl

theorem fwd_of_pos {k : ℕ} (h : 1 ≤ k) : s.fwd k = s.dir k := by
  simp [fwd, Nat.one_le_iff_ne_zero.1 h]

/-- The new name of an old end. -/
def endImage (d : Fin m × ZMod 4) : Fin (m + n) × ZMod 4 :=
  if d = (p₀, 3) then (s.copy n, s.fwd n)
  else if 1 ≤ s.pos d.1 ∧ d.2 = s.dir (s.pos d.1) + 1 then (s.copy (s.pos d.1), d.2)
  else (old n d.1, d.2)

/-- The arcs of the new code. -/
def twistEdge (d : Fin (m + n) × ZMod 4) : Fin (m + n) × ZMod 4 :=
  Fin.addCases
    (fun p =>
      if 1 ≤ s.pos p ∧ d.2 = s.dir (s.pos p) + 1 then (s.copy (s.pos p), d.2 + 2)
      else if (p, d.2) = (p₀, 3) ∧ 1 ≤ n then (s.copy 1, s.dir 1 + 2)
      else s.endImage (edge (p, d.2)))
    (fun i =>
      if d.2 = s.dir (i.val + 1) + 3 then (old n (s.pt (i.val + 1)), s.dir (i.val + 1) + 1)
      else if d.2 = s.dir (i.val + 1) + 2 then (s.copy i.val, s.fwd i.val)
      else if d.2 = s.dir (i.val + 1) ∧ i.val + 1 < n then
        (s.copy (i.val + 2), s.dir (i.val + 2) + 2)
      else if d.2 = s.dir (i.val + 1) then s.endImage (edge (p₀, 3))
      else s.endImage (edge (s.pt (i.val + 1), d.2)))
    d.1

theorem twistEdge_old (p : Fin m) (j : ZMod 4) :
    s.twistEdge (old n p, j) =
      if 1 ≤ s.pos p ∧ j = s.dir (s.pos p) + 1 then (s.copy (s.pos p), j + 2)
      else if (p, j) = (p₀, 3) ∧ 1 ≤ n then (s.copy 1, s.dir 1 + 2)
      else s.endImage (edge (p, j)) := by
  simp [twistEdge, old]

theorem twistEdge_copy {k : ℕ} (h : 1 ≤ k) (h' : k ≤ n) (j : ZMod 4) :
    s.twistEdge (s.copy k, j) =
      if j = s.dir k + 3 then (old n (s.pt k), s.dir k + 1)
      else if j = s.dir k + 2 then (s.copy (k - 1), s.fwd (k - 1))
      else if j = s.dir k ∧ k < n then (s.copy (k + 1), s.dir (k + 1) + 2)
      else if j = s.dir k then s.endImage (edge (p₀, 3))
      else s.endImage (edge (s.pt k, j)) := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  simp only [twistEdge, s.addCases_copy _ _ h h']
  rfl

/-- The two offsets of a crossing differ. -/
theorem add_ne_add_of_ne (a : ZMod 4) {i j : ZMod 4} (h : i ≠ j) : a + i ≠ a + j := by
  simpa using h

/-- An offset moves the direction. -/
theorem self_ne_add (a : ZMod 4) {j : ZMod 4} (h : j ≠ 0) : a ≠ a + j := by
  simpa using h

/-- The names of the ends are decided by their offsets. -/
theorem eq_add_cases (a j : ZMod 4) : j = a ∨ j = a + 1 ∨ j = a + 2 ∨ j = a + 3 := by
  revert a j
  decide

theorem endImage_three : s.endImage (p₀, 3) = (s.copy n, s.fwd n) := by
  simp [endImage]

theorem endImage_left {k : ℕ} (h : 1 ≤ k) (h' : k ≤ n) :
    s.endImage (s.pt k, s.dir k + 1) = (s.copy k, s.dir k + 1) := by
  simp [endImage, s.pos_pt h h', h, s.pt_ne h h']

theorem endImage_of_ne {d : Fin m × ZMod 4} (h3 : d ≠ (p₀, 3))
    (h : ∀ k, 1 ≤ k → k ≤ n → d ≠ (s.pt k, s.dir k + 1)) :
    s.endImage d = (old n d.1, d.2) := by
  rw [endImage, if_neg h3, if_neg]
  rintro ⟨h1, h2⟩
  rcases s.pos_eq_zero_or d.1 with h' | ⟨-, h', e⟩
  · omega
  · exact h _ h1 h' (Prod.ext e.symm h2)

/-- Each old end is one of three kinds. -/
theorem endImage_cases (d : Fin m × ZMod 4) :
    d = (p₀, 3) ∨ (∃ k, 1 ≤ k ∧ k ≤ n ∧ d = (s.pt k, s.dir k + 1)) ∨
      s.endImage d = (old n d.1, d.2) ∧ d ≠ (p₀, 3) ∧
        ∀ k, 1 ≤ k → k ≤ n → d ≠ (s.pt k, s.dir k + 1) := by
  by_cases h3 : d = (p₀, 3)
  · exact .inl h3
  by_cases h : ∀ k, 1 ≤ k → k ≤ n → d ≠ (s.pt k, s.dir k + 1)
  · exact .inr (.inr ⟨s.endImage_of_ne h3 h, h3, h⟩)
  · push Not at h
    exact .inr (.inl h)

/-- The arc of a renamed end is the renamed arc. -/
theorem twistEdge_endImage (d : Fin m × ZMod 4) :
    s.twistEdge (s.endImage d) = s.endImage (edge d) := by
  rcases s.endImage_cases d with rfl | ⟨k, h, h', rfl⟩ | ⟨e, h3, hl⟩
  · rw [s.endImage_three]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [s.copy_zero, s.fwd_zero, s.twistEdge_old]
      simp
    · rw [s.fwd_of_pos hn, s.twistEdge_copy hn le_rfl, if_neg (self_ne_add _ (by decide)),
        if_neg (self_ne_add _ (by decide)), if_neg (fun e => lt_irrefl n e.2), if_pos rfl]
  · rw [s.endImage_left h h', s.twistEdge_copy h h', if_neg (add_ne_add_of_ne _ (by decide)),
      if_neg (add_ne_add_of_ne _ (by decide)),
      if_neg (fun e => self_ne_add (s.dir k) (by decide) e.1.symm),
      if_neg (self_ne_add _ (by decide)).symm]
  · rw [e, s.twistEdge_old, if_neg, if_neg]
    · exact fun hh => h3 hh.1
    · rintro ⟨h1, h2⟩
      rcases s.pos_eq_zero_or d.1 with h' | ⟨-, h', e'⟩
      · omega
      · exact hl _ h1 h' (Prod.ext e'.symm h2)

/-- The short arc from an old crossing to its copy. -/
theorem twistEdge_pt {k : ℕ} (h : 1 ≤ k) (h' : k ≤ n) :
    s.twistEdge (old n (s.pt k), s.dir k + 1) = (s.copy k, s.dir k + 3) := by
  rw [s.twistEdge_old, s.pos_pt h h', if_pos ⟨h, rfl⟩, add_assoc]
  rfl

/-- The short arc from a copy to the old crossing. -/
theorem twistEdge_copy_three {k : ℕ} (h : 1 ≤ k) (h' : k ≤ n) :
    s.twistEdge (s.copy k, s.dir k + 3) = (old n (s.pt k), s.dir k + 1) := by
  rw [s.twistEdge_copy h h', if_pos rfl]

/-- The arcs of the copy, backwards. -/
theorem twistEdge_copy_two {k : ℕ} (h : k < n) :
    s.twistEdge (s.copy (k + 1), s.dir (k + 1) + 2) = (s.copy k, s.fwd k) := by
  rw [s.twistEdge_copy (by omega) h, if_neg (add_ne_add_of_ne _ (by decide)), if_pos rfl]
  rfl

/-- The arcs of the copy, forwards. -/
theorem twistEdge_fwd {k : ℕ} (h : k < n) :
    s.twistEdge (s.copy k, s.fwd k) = (s.copy (k + 1), s.dir (k + 1) + 2) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [s.copy_zero, s.fwd_zero, s.twistEdge_old, s.pos_self, if_neg (by omega),
      if_pos ⟨rfl, h⟩]
  · rw [s.fwd_of_pos hk, s.twistEdge_copy hk h.le, if_neg (self_ne_add _ (by decide)),
      if_neg (self_ne_add _ (by decide)), if_pos ⟨rfl, h⟩]

/-- Each end of the new code is a renamed end or lies on one of the short arcs or on the copy. -/
theorem end_cases (d : Fin (m + n) × ZMod 4) :
    (∃ e, d = s.endImage e) ∨
      (∃ k, 1 ≤ k ∧ k ≤ n ∧ d = (old n (s.pt k), s.dir k + 1)) ∨
      (∃ k, 1 ≤ k ∧ k ≤ n ∧ d = (s.copy k, s.dir k + 3)) ∨
      (∃ k, k < n ∧ d = (s.copy (k + 1), s.dir (k + 1) + 2)) ∨
      ∃ k, k < n ∧ d = (s.copy k, s.fwd k) := by
  obtain ⟨q, j⟩ := d
  rcases s.eq_old_or_copy q with ⟨p, rfl⟩ | ⟨k, h, h', rfl⟩
  · rcases s.endImage_cases (p, j) with e | ⟨k, h, h', e⟩ | ⟨e, -⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ e
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact .inl ⟨(p, 3), by simp [s.endImage_three]⟩
      · exact .inr (.inr (.inr (.inr ⟨0, hn, by simp⟩)))
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ e
      exact .inr (.inl ⟨k, h, h', rfl⟩)
    · exact .inl ⟨(p, j), e.symm⟩
  · rcases eq_add_cases (s.dir k) j with rfl | rfl | rfl | rfl
    · rcases h'.eq_or_lt with rfl | h'
      · exact .inl ⟨(p₀, 3), by rw [s.endImage_three, s.fwd_of_pos h]⟩
      · exact .inr (.inr (.inr (.inr ⟨k, h', by rw [s.fwd_of_pos h]⟩)))
    · exact .inl ⟨_, (s.endImage_left h h').symm⟩
    · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
      exact .inr (.inr (.inr (.inl ⟨i, h', rfl⟩)))
    · exact .inr (.inr (.inl ⟨k, h, h', rfl⟩))

/-- **The new arcs are an involution.** -/
theorem twistEdge_twistEdge (d : Fin (m + n) × ZMod 4) : s.twistEdge (s.twistEdge d) = d := by
  rcases s.end_cases d with ⟨e, rfl⟩ | ⟨k, h, h', rfl⟩ | ⟨k, h, h', rfl⟩ | ⟨k, h, rfl⟩ |
    ⟨k, h, rfl⟩
  · rw [s.twistEdge_endImage, s.twistEdge_endImage, s.edge_edge]
  · rw [s.twistEdge_pt h h', s.twistEdge_copy_three h h']
  · rw [s.twistEdge_copy_three h h', s.twistEdge_pt h h']
  · rw [s.twistEdge_copy_two h, s.twistEdge_fwd h]
  · rw [s.twistEdge_fwd h, s.twistEdge_copy_two h]

end TwistSite

end BorderedFloer.GeometricTwist
