import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Reversal.Monogon

/-!
# Closed paths off the loops

A closed path that never uses a loop and never turns back at once is shortest only if it passes
through every vertex at most once. A flip on such a path changes nothing at the other vertices.

## Main definitions

* `ConjectureProofs.FGDuality.Cut.IsWalk`: a closed path off the loops.
* `ConjectureProofs.FGDuality.Cut.IsShortest`: a shortest one.
* `ConjectureProofs.FGDuality.Cut.IsLoopTree`: the oriented edges off the loops have heights
  that drop at every turn.

## Main results

* `IsShortest.not_sameVertex`: a shortest closed path is embedded.
* `exists_isWalk_or_isLoopTree`: without closed paths there are heights.
* `IsShortest.shorten`, `IsShortest.exchange`: a flip at an edge of a shortest closed path.
-/

namespace ConjectureProofs.FGDuality.Cut

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

variable {E : Type*} (Γ : TrivalentRibbonGraph E)

/-- The two ends are at the same vertex. -/
def SameVertex (x y : E × Bool) : Prop :=
  y = x ∨ y = Γ.rot x ∨ y = Γ.rot (Γ.rot x)

/-- An end is at its own vertex. -/
theorem SameVertex.refl (x : E × Bool) : SameVertex Γ x x := Or.inl rfl

variable {Γ}

/-- Being at one vertex is symmetric. -/
theorem SameVertex.symm {x y : E × Bool} (h : SameVertex Γ x y) : SameVertex Γ y x := by
  rcases h with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Γ.rot_rot_rot x).symm)
  · exact Or.inr (Or.inl (Γ.rot_rot_rot x).symm)

/-- Turning keeps the vertex. -/
theorem SameVertex.rot {x y : E × Bool} (h : SameVertex Γ x y) : SameVertex Γ x (Γ.rot y) := by
  rcases h with rfl | rfl | rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl (Γ.rot_rot_rot x)

/-- Being at one vertex is transitive. -/
theorem SameVertex.trans {x y z : E × Bool} (h : SameVertex Γ x y) (h' : SameVertex Γ y z) :
    SameVertex Γ x z := by
  rcases h' with rfl | rfl | rfl
  · exact h
  · exact h.rot
  · exact h.rot.rot

/-- An edge end of a loop is at the vertex of its other end. -/
theorem sameVertex_otherEnd {z : E × Bool} (h : Γ.IsLoop z.1) : SameVertex Γ z (otherEnd z) := by
  rcases (Reversal.isLoop_iff_rot Γ z).1 h with e | e
  · exact Or.inr (Or.inl e.symm)
  · exact SameVertex.symm (show SameVertex Γ (otherEnd z) z from Or.inr (Or.inl e.symm))

/-- A vertex with two ends of edges that are not loops has no end of a loop. -/
theorem not_isLoop_of_sameVertex {x y z : E × Bool} (hxy : SameVertex Γ x y) (hne : x ≠ y)
    (hx : ¬ Γ.IsLoop x.1) (hy : ¬ Γ.IsLoop y.1) (hz : SameVertex Γ x z) : ¬ Γ.IsLoop z.1 := by
  intro hl
  have ho := hz.trans (sameVertex_otherEnd hl)
  have hzx : z ≠ x := fun e => hx (e ▸ hl)
  have hzy : z ≠ y := fun e => hy (e ▸ hl)
  have hox : otherEnd z ≠ x := fun e => hx (show Γ.IsLoop x.1 by rw [← e]; exact hl)
  have hoy : otherEnd z ≠ y := fun e => hy (show Γ.IsLoop y.1 by rw [← e]; exact hl)
  have hoz := otherEnd_ne z
  rcases hxy with rfl | rfl | rfl
  · exact hne rfl
  · rcases hz with e | e | e
    · exact hzx e
    · exact hzy e
    · rcases ho with e' | e' | e'
      · exact hox e'
      · exact hoy e'
      · exact hoz (e'.trans e.symm)
  · rcases hz with e | e | e
    · exact hzx e
    · rcases ho with e' | e' | e'
      · exact hox e'
      · exact hoz (e'.trans e.symm)
      · exact hoy e'
    · exact hzy e

/-- A left or right turn arrives at the vertex it leaves from, at another end. -/
theorem sameVertex_of_turn {d x : E × Bool} (h : x = Γ.left d ∨ x = Γ.right d) :
    SameVertex Γ (otherEnd d) x ∧ x ≠ otherEnd d := by
  rcases h with rfl | rfl
  · refine ⟨SameVertex.symm (show SameVertex Γ (Γ.left d) (otherEnd d) from
      Or.inr (Or.inl (rot_left Γ d).symm)), fun e => ?_⟩
    exact Γ.rot_ne (Γ.left d) ((rot_left Γ d).trans e.symm)
  · exact ⟨Or.inr (Or.inl (right_apply Γ d)), fun e => Γ.rot_ne _ ((right_apply Γ d).symm.trans e)⟩

/-- An end at the vertex of arrival, other than the arriving one, is reached by a turn. -/
theorem turn_of_sameVertex {d x : E × Bool} (h : SameVertex Γ (otherEnd d) x)
    (hne : x ≠ otherEnd d) : x = Γ.left d ∨ x = Γ.right d := by
  rcases h with e | e | e
  · exact absurd e hne
  · exact Or.inr (e.trans (right_apply Γ d).symm)
  · refine Or.inl ((left_eq_iff Γ d x).2 ?_).symm
    rw [e, Γ.rot_rot_rot]

variable (Γ)

/-- A closed path of `n` edges that are not loops, turning left or right at each step. -/
structure IsWalk (n : ℕ) (f : ℕ → E × Bool) : Prop where
  /-- The path is not empty. -/
  pos : 0 < n
  /-- The path is closed. -/
  periodic : ∀ k, f (k + n) = f k
  /-- The path avoids the loops. -/
  not_loop : ∀ k, ¬ Γ.IsLoop (f k).1
  /-- Every step turns left or right. -/
  step : ∀ k, f (k + 1) = Γ.left (f k) ∨ f (k + 1) = Γ.right (f k)

/-- A shortest closed path off the loops. -/
structure IsShortest (n : ℕ) (f : ℕ → E × Bool) : Prop extends IsWalk Γ n f where
  /-- No closed path off the loops is shorter. -/
  le : ∀ m g, IsWalk Γ m g → n ≤ m

variable {Γ} {n : ℕ} {f : ℕ → E × Bool}

/-- A closed path may start at any of its steps. -/
theorem IsWalk.shift (h : IsWalk Γ n f) (s : ℕ) : IsWalk Γ n fun k => f (s + k) :=
  ⟨h.pos, fun k => by rw [← Nat.add_assoc, h.periodic], fun k => h.not_loop _, fun k => h.step _⟩

/-- So may a shortest one. -/
theorem IsShortest.shift (h : IsShortest Γ n f) (s : ℕ) : IsShortest Γ n fun k => f (s + k) :=
  ⟨h.toIsWalk.shift s, h.le⟩

/-- A closed path depends on the step modulo its length. -/
theorem IsWalk.apply_mod (h : IsWalk Γ n f) (k : ℕ) : f (k % n) = f k := by
  have e : ∀ m j, f (j + n * m) = f j := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => intro j; rw [Nat.mul_succ, ← Nat.add_assoc, h.periodic, ih]
  rw [← e (k / n) (k % n), Nat.mod_add_div]

/-- A closed path returns after its length. -/
theorem IsWalk.apply_self (h : IsWalk Γ n f) : f n = f 0 := by
  simpa using h.periodic 0

/-- The two ends of an edge of a closed path are at vertices without loops. -/
theorem IsWalk.not_isLoop_rot (h : IsWalk Γ n f) (k : ℕ) {z : E × Bool}
    (hz : SameVertex Γ (f k) z ∨ SameVertex Γ (otherEnd (f k)) z) : ¬ Γ.IsLoop z.1 := by
  have hn := h.pos
  rcases hz with hz | hz
  · obtain ⟨j, hj⟩ : ∃ j, f (j + 1) = f k :=
      ⟨k + n - 1, by rw [show k + n - 1 + 1 = k + n by omega, h.periodic]⟩
    obtain ⟨hs, hne⟩ := sameVertex_of_turn (h.step j)
    rw [hj] at hs hne
    exact not_isLoop_of_sameVertex hs hne.symm (h.not_loop j) (h.not_loop k) (hs.trans hz)
  · obtain ⟨hs, hne⟩ := sameVertex_of_turn (h.step k)
    exact not_isLoop_of_sameVertex hs hne.symm (h.not_loop k) (h.not_loop _) hz

/-- A closed path without loops has at least two steps. -/
theorem IsWalk.two_le (h : IsWalk Γ n f) : 2 ≤ n := by
  by_contra hn
  obtain rfl : n = 1 := by have := h.pos; omega
  have h0 := h.step 0
  rw [h.apply_self] at h0
  refine h.not_loop 0 ((Reversal.isLoop_iff_rot Γ _).2 ?_)
  rcases h0 with e | e
  · exact Or.inl ((congrArg Γ.rot e).trans (rot_left Γ _))
  · exact Or.inr ((right_apply Γ _).symm.trans e.symm)

/-- **A shortest closed path is embedded.** -/
theorem IsShortest.not_sameVertex (h : IsShortest Γ n f) (j : ℕ) :
    0 < j → j < n → ∀ k, ¬ SameVertex Γ (f k) (f (k + j)) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj hjn k hk
    obtain ⟨hs, -⟩ := sameVertex_of_turn (h.step (k + j - 1))
    rw [show k + j - 1 + 1 = k + j by omega] at hs
    by_cases hb : f k = otherEnd (f (k + j - 1))
    · have hb' : f (k + j - 1) = otherEnd (f k) := by rw [hb, otherEnd_otherEnd_eq]
      rcases (by omega : j = 1 ∨ j = 2 ∨ 2 < j) with rfl | rfl | hj2
      · exact otherEnd_ne (f k) hb'.symm
      · exact (sameVertex_of_turn (h.step k)).2 hb'
      · refine ih (j - 2) (by omega) (by omega) (by omega) (k + 1) ?_
        rw [show k + 1 + (j - 2) = k + j - 1 by omega, hb']
        exact (sameVertex_of_turn (h.step k)).1.symm
    · have hw : IsWalk Γ j fun i => f (k + i % j) := by
        refine ⟨hj, fun i => by rw [Nat.add_mod_right], fun i => h.not_loop _, fun i => ?_⟩
        have hlt := Nat.mod_lt i hj
        rw [Nat.add_mod, Nat.add_mod]
        rcases (by omega : i % j + 1 < j ∨ i % j + 1 = j) with hi | hi
        · have e1 : (i + 1) % j = i % j + 1 := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < j), Nat.mod_eq_of_lt hi]
          simpa only [Nat.zero_mod, ← Nat.add_mod, e1, ← Nat.add_assoc] using h.step (k + i % j)
        · have e1 : (i + 1) % j = 0 := by
            rw [← Nat.mod_add_mod, hi, Nat.mod_self]
          simp only [← Nat.add_mod, e1, Nat.add_zero]
          rw [show i % j = j - 1 by omega, ← Nat.add_sub_assoc hj]
          exact turn_of_sameVertex (hs.trans hk.symm) hb
      exact absurd (h.le j _ hw) (by omega)

/-- A shortest closed path visits no vertex twice. -/
theorem IsShortest.not_sameVertex_of_ne (h : IsShortest Γ n f) {a b : ℕ} (hab : a ≠ b)
    (ha : a < n) (hb : b < n) : ¬ SameVertex Γ (f a) (f b) := by
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · have := h.not_sameVertex (b - a) (by omega) (by omega) a
    rwa [show a + (b - a) = b by omega] at this
  · have := h.not_sameVertex (a - b) (by omega) (by omega) b
    rw [show b + (a - b) = a by omega] at this
    exact fun hh => this hh.symm

variable (Γ)

/-- The oriented edges that are not loops have heights that drop along every turn to another
such edge. -/
def IsLoopTree : Prop :=
  ∃ h : E × Bool → ℕ, ∀ d d' : E × Bool, ¬ Γ.IsLoop d.1 → ¬ Γ.IsLoop d'.1 →
    (d' = Γ.left d ∨ d' = Γ.right d) → h d' < h d

/-- Without a closed path off the loops the graph is a tree off its loops. -/
theorem exists_isWalk_or_isLoopTree [Finite E] :
    (∃ n f, IsWalk Γ n f) ∨ IsLoopTree Γ := by
  classical
  set R : E × Bool → E × Bool → Prop := fun d d' =>
    ¬ Γ.IsLoop d.1 ∧ ¬ Γ.IsLoop d'.1 ∧ (d' = Γ.left d ∨ d' = Γ.right d) with hR
  by_cases hc : ∃ a, Relation.TransGen R a a
  · left
    obtain ⟨a, ha⟩ := hc
    have key : ∀ x, Relation.TransGen R a x →
        ∃ (n : ℕ) (g : ℕ → E × Bool), 0 < n ∧ g 0 = a ∧ g n = x ∧ ∀ i < n, R (g i) (g (i + 1)) := by
      intro x hx
      induction hx with
      | @single b hb =>
        refine ⟨1, fun i => if i = 0 then a else b, one_pos, rfl, rfl, fun i hi => ?_⟩
        obtain rfl : i = 0 := by omega
        exact hb
      | @tail b c _ hbc ih =>
        obtain ⟨n, g, hn, g0, gn, hg⟩ := ih
        refine ⟨n + 1, fun i => if i ≤ n then g i else c, by omega, by simpa using g0,
          by simp, fun i hi => ?_⟩
        rcases (by omega : i < n ∨ i = n) with hlt | rfl
        · simpa [hlt.le, Nat.succ_le_of_lt hlt] using hg i hlt
        · simpa [gn] using hbc
    obtain ⟨n, g, hn, g0, gn, hg⟩ := key a ha
    have hstep : ∀ k, R (g (k % n)) (g ((k + 1) % n)) := fun k => by
      have hlt := Nat.mod_lt k hn
      have hs := hg _ hlt
      rcases (by omega : k % n + 1 < n ∨ k % n + 1 = n) with h1 | h1
      · rwa [← Nat.mod_add_mod, Nat.mod_eq_of_lt h1]
      · rw [h1, gn, ← g0] at hs
        rwa [← Nat.mod_add_mod, h1, Nat.mod_self]
    exact ⟨n, fun k => g (k % n), hn, fun k => by rw [Nat.add_mod_right],
      fun k => (hstep k).1, fun k => (hstep k).2.2⟩
  · right
    push Not at hc
    refine ⟨fun d => {y | Relation.TransGen R d y}.ncard, fun d d' h h' ht => ?_⟩
    refine Set.ncard_lt_ncard ⟨fun y hy => Relation.TransGen.head ⟨h, h', ht⟩ hy, fun hsub => ?_⟩
      (Set.toFinite _)
    exact hc d' (hsub (Relation.TransGen.single ⟨h, h', ht⟩))

section Flip

variable {Γ} [DecidableEq E]

/-- The ends at a vertex away from the edge of `e`. -/
def Outside (Γ : TrivalentRibbonGraph E) (e x : E × Bool) : Prop :=
  ¬ SameVertex Γ e x ∧ ¬ SameVertex Γ (otherEnd e) x

omit [DecidableEq E] in
/-- Being outside an edge depends on the vertex alone. -/
theorem Outside.of_sameVertex {e x y : E × Bool} (h : Outside Γ e x) (hxy : SameVertex Γ x y) :
    Outside Γ e y :=
  ⟨fun h' => h.1 (h'.trans hxy.symm), fun h' => h.2 (h'.trans hxy.symm)⟩

/-- A flip does not touch the vertices away from its edge. -/
theorem Outside.flip_rot {e x : E × Bool} (h : Outside Γ e x) :
    (Γ.flip e.1).rot x = Γ.rot x := by
  refine flip_rot_of_end_ne ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨fun e' => h.1 (e' ▸ SameVertex.refl Γ _), fun e' => h.2 (e' ▸ SameVertex.refl Γ _),
    fun e' => h.1 (Or.inr (Or.inl e')), fun e' => h.1 (Or.inr (Or.inr e')),
    fun e' => h.2 (Or.inr (Or.inl e')), fun e' => h.2 (Or.inr (Or.inr e'))⟩

/-- Turns at an untouched vertex are not changed. -/
theorem Outside.flip_turns {e d : E × Bool} (h : Outside Γ e (otherEnd d)) :
    (Γ.flip e.1).left d = Γ.left d ∧ (Γ.flip e.1).right d = Γ.right d := by
  refine ⟨(left_eq_iff _ _ _).2 ?_, ?_⟩
  · rw [(h.of_sameVertex (sameVertex_of_turn (Or.inl rfl)).1).flip_rot, rot_left]
  · rw [right_apply, right_apply, h.flip_rot]

/-- An edge that is not a loop and has an end at an untouched vertex stays not a loop. -/
theorem Outside.not_isLoop_flip {e d : E × Bool} (h : Outside Γ e d) (hd : ¬ Γ.IsLoop d.1) :
    ¬ (Γ.flip e.1).IsLoop d.1 := by
  rw [Reversal.isLoop_iff_rot] at hd ⊢
  rintro (e' | e')
  · exact hd (Or.inl (h.flip_rot.symm.trans e'))
  · have h2 : (Γ.flip e.1).rot (Γ.rot (Γ.rot d)) = d :=
      (h.of_sameVertex (Or.inr (Or.inr rfl))).flip_rot.trans (Γ.rot_rot_rot d)
    refine hd (Or.inr ?_)
    rw [(Γ.flip e.1).rot.injective (e'.trans h2.symm), Γ.rot_rot_rot]

variable {n : ℕ} {f : ℕ → E × Bool}

omit [DecidableEq E] in
/-- The ends of a shortest path that stay outside a flip at its second edge. -/
theorem IsShortest.outside (h : IsShortest Γ n f) {j : ℕ} (hj : j < n) (h1 : j ≠ 1)
    (h2 : j ≠ 2 % n) : Outside Γ (f 1) (f j) := by
  have hn := h.toIsWalk.two_le
  refine ⟨h.not_sameVertex_of_ne (Ne.symm h1) (by omega) hj, fun hh => ?_⟩
  refine h.not_sameVertex_of_ne (Ne.symm h2) (Nat.mod_lt _ h.pos) hj ?_
  rw [h.toIsWalk.apply_mod]
  exact (sameVertex_of_turn (h.step 1)).1.symm.trans hh

/-- An edge of a shortest path of three or more edges, other than the flipped one, stays not a
loop. -/
theorem IsShortest.not_isLoop_flip (h : IsShortest Γ n f) (hn : 3 ≤ n) {j : ℕ} (hj : j < n)
    (h1 : j ≠ 1) : ¬ (Γ.flip (f 1).1).IsLoop (f j).1 := by
  by_cases h2 : j = 2
  · subst h2
    have hout : Outside Γ (f 1) (otherEnd (f 2)) := by
      have h3 : Outside Γ (f 1) (f (3 % n)) := by
        rcases (by omega : n = 3 ∨ 3 < n) with e | e
        · subst e
          exact h.outside (by omega) (by omega) (by decide)
        · rw [Nat.mod_eq_of_lt e]
          exact h.outside e (by omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
      rw [h.toIsWalk.apply_mod] at h3
      exact h3.of_sameVertex (sameVertex_of_turn (h.step 2)).1.symm
    exact hout.not_isLoop_flip (d := otherEnd (f 2)) (h.not_loop 2)
  · exact (h.outside hj h1 (by rw [Nat.mod_eq_of_lt (by omega)]; exact h2)).not_isLoop_flip
      (h.not_loop j)

/-- The steps away from the flipped edge keep their turns. -/
theorem IsShortest.turns_flip (h : IsShortest Γ n f) (hn : 3 ≤ n) {j : ℕ} (h2 : 2 ≤ j)
    (hj : j < n) : (Γ.flip (f 1).1).left (f j) = Γ.left (f j) ∧
      (Γ.flip (f 1).1).right (f j) = Γ.right (f j) := by
  refine Outside.flip_turns ?_
  have h3 : Outside Γ (f 1) (f ((j + 1) % n)) := by
    rcases (by omega : j + 1 = n ∨ j + 1 < n) with e | e
    · rw [e, Nat.mod_self]
      exact h.outside h.pos (by omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
    · rw [Nat.mod_eq_of_lt e]
      exact h.outside e (by omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
  rw [h.toIsWalk.apply_mod] at h3
  exact h3.of_sameVertex (sameVertex_of_turn (h.step j)).1.symm

/-- **Two equal turns in a row are shortened by the flip between them.** -/
theorem IsShortest.shorten (h : IsShortest Γ n f) (hn : 3 ≤ n)
    (hturn : f 1 = Γ.left (f 0) ∧ f 2 = Γ.left (f 1) ∨
      f 1 = Γ.right (f 0) ∧ f 2 = Γ.right (f 1)) :
    IsWalk (Γ.flip (f 1).1) (n - 1)
      fun i => if i % (n - 1) = 0 then f 0 else f (i % (n - 1) + 1) := by
  refine ⟨by omega, fun i => by simp only [Nat.add_mod_right], fun i => ?_, fun i => ?_⟩
  · have := Nat.mod_lt i (show 0 < n - 1 by omega)
    split_ifs with hi
    · exact h.not_isLoop_flip hn h.pos (by omega)
    · exact h.not_isLoop_flip hn (by omega) (by omega)
  · have hlt := Nat.mod_lt i (show 0 < n - 1 by omega)
    have emod : (i + 1) % (n - 1) = (i % (n - 1) + 1) % (n - 1) := (Nat.mod_add_mod _ _ _).symm
    by_cases hi : i % (n - 1) = 0
    · rw [hi, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < n - 1)] at emod
      simp only [hi, emod, if_pos, one_ne_zero, if_false]
      have hl : ¬ Γ.IsLoop (otherEnd (f 1)).1 := h.not_loop 1
      rcases hturn with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · left
        refine ((left_eq_iff _ _ _).2 ?_).symm
        obtain ⟨-, g2, -⟩ := (flip_vertices Γ _ rfl hl).1
        rw [otherEnd_otherEnd_eq] at g2
        have hp : Γ.rot (f 1) = otherEnd (f 0) := by rw [e1, rot_left]
        have hs : Γ.rot (Γ.rot (otherEnd (f 1))) = f 2 := by
          rw [← rot_left Γ (f 1), ← e2, Γ.rot_rot_rot]
        rw [hs] at g2
        exact g2.trans hp
      · right
        obtain ⟨-, g2, -⟩ := (flip_vertices Γ _ rfl (h.not_loop 1)).1
        have hq : Γ.rot (Γ.rot (f 1)) = otherEnd (f 0) := by
          rw [e1, right_apply, Γ.rot_rot_rot]
        rw [hq, ← right_apply Γ (f 1), ← e2] at g2
        rw [right_apply]
        exact g2.symm
    · have hnext : (if (i + 1) % (n - 1) = 0 then f 0 else f ((i + 1) % (n - 1) + 1)) =
          f (i % (n - 1) + 1 + 1) := by
        rcases (by omega : i % (n - 1) + 1 < n - 1 ∨ i % (n - 1) + 1 = n - 1) with e | e
        · rw [emod, Nat.mod_eq_of_lt e, if_neg (Nat.succ_ne_zero _)]
        · rw [emod, e, Nat.mod_self, if_pos rfl, show n - 1 + 1 = n by omega, h.toIsWalk.apply_self]
      obtain ⟨tl, tr⟩ := h.turns_flip hn (j := i % (n - 1) + 1) (by omega) (by omega)
      simp only [hi, if_false]
      rw [hnext, tl, tr]
      exact h.step _

/-- **A left and a right turn are exchanged by the flip between them.** -/
theorem IsShortest.exchange (h : IsShortest Γ n f) (hL : f 1 = Γ.left (f 0))
    (hR : f 2 = Γ.right (f 1)) :
    IsWalk (Γ.flip (f 1).1) n (fun i => if i % n = 1 then otherEnd (f 1) else f i) ∧
      otherEnd (f 1) = (Γ.flip (f 1).1).right (f 0) ∧
      f 2 = (Γ.flip (f 1).1).left (otherEnd (f 1)) := by
  have hn := h.toIsWalk.two_le
  have hk : ¬ Γ.IsLoop (f 1).1 := h.not_loop 1
  obtain ⟨-, -, g6⟩ : (Γ.flip (f 1).1).rot _ = _ ∧ (Γ.flip (f 1).1).rot _ = _ ∧
      (Γ.flip (f 1).1).rot _ = _ := (flip_vertices Γ _ (u := otherEnd (f 1)) rfl hk).1
  obtain ⟨-, -, g3⟩ := (flip_vertices Γ _ rfl hk).1
  have hp : Γ.rot (f 1) = otherEnd (f 0) := by rw [hL, rot_left]
  have hr : Γ.rot (otherEnd (f 1)) = f 2 := by rw [hR, right_apply]
  rw [otherEnd_otherEnd_eq, hp] at g6
  rw [hr] at g3
  have t1 : otherEnd (f 1) = (Γ.flip (f 1).1).right (f 0) := by
    rw [right_apply]; exact g6.symm
  have t2 : f 2 = (Γ.flip (f 1).1).left (otherEnd (f 1)) :=
    ((left_eq_iff _ _ _).2 (by rw [otherEnd_otherEnd_eq]; exact g3)).symm
  refine ⟨⟨h.pos, fun i => by simp only [Nat.add_mod_right, h.periodic], fun i => ?_,
    fun i => ?_⟩, t1, t2⟩
  · split_ifs with hi
    · exact FGDuality.not_isLoop_flip Γ _ hk
    · rw [← h.toIsWalk.apply_mod i]
      rcases (by omega : n = 2 ∨ 3 ≤ n) with rfl | hn3
      · rw [show i % 2 = 0 by omega, Reversal.isLoop_iff_rot]
        rw [h.toIsWalk.apply_self] at g3 hr
        rintro (e | e)
        · exact Γ.rot_ne (f 1) (by rw [hp, ← e, g3])
        · exact Γ.rot_ne (otherEnd (f 1)) (by rw [hr, ← e, g6])
      · exact h.not_isLoop_flip hn3 (Nat.mod_lt _ h.pos) hi
  · have hlt := Nat.mod_lt i h.pos
    have emod : (i + 1) % n = (i % n + 1) % n := (Nat.mod_add_mod _ _ _).symm
    rcases (by omega : i % n = 0 ∨ i % n = 1 ∨ 2 ≤ i % n) with hi | hi | hi
    · rw [hi, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < n)] at emod
      simp only [hi, emod, if_pos, zero_ne_one, if_false]
      rw [← h.toIsWalk.apply_mod i, hi]
      exact Or.inr t1
    · have h2 : (i + 1) % n ≠ 1 := by
        rcases (by omega : n = 2 ∨ 2 < n) with e | e <;> simp only [emod, hi] <;>
          [subst e; rw [Nat.mod_eq_of_lt e]] <;> omega
      have e2 : f (i + 1) = f 2 := by
        rw [← h.toIsWalk.apply_mod (i + 1), emod, hi, h.toIsWalk.apply_mod]
      simp only [hi, h2, if_pos, if_false]
      rw [e2]
      exact Or.inl t2
    · have h2 : (i + 1) % n ≠ 1 := by
        rcases (by omega : i % n + 1 = n ∨ i % n + 1 < n) with e | e
        · rw [emod, e, Nat.mod_self]; omega
        · rw [emod, Nat.mod_eq_of_lt e]; omega
      have hne : i % n ≠ 1 := by omega
      obtain ⟨tl, tr⟩ := h.turns_flip (by omega) hi hlt
      rw [h.toIsWalk.apply_mod] at tl tr
      simp only [hne, h2, if_false]
      rw [tl, tr]
      exact h.step _

end Flip

end ConjectureProofs.FGDuality.Cut
