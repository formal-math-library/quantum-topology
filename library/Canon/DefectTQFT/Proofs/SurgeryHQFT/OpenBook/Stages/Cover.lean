/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Stages.Excursion
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Stages.Static

/-!
# The flips of the open book of a word

Excursions at rest and excursions of every letter come before the flips of a word.  Then every
triangle of the row and every edge of it inside the page is taken by a flip, and the whole is one
run that ends at the row renamed by the permutation of the word.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.bookWord`, `bookFlips`: the word with excursions and
  its flips.
* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.IsCut`: a flip removes a diagonal.

## Main results

* `runs_bookFlips`, `bookFlips_closing`: the run and its end.
* `exists_pair`, `exists_cut`: all triangles and inner edges are taken.
-/

open Function

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Stages

open Model (Vertex rename centres rimEdges)

variable {n : ℕ}

/-- Every letter and its inverse. -/
def allLetters (n : ℕ) : List (Fin (n - 1) × Bool) :=
  (List.finRange (n - 1)).flatMap fun i => [(i, true), (i, false)]

theorem mem_allLetters (a : Fin (n - 1) × Bool) : a ∈ allLetters n :=
  List.mem_flatMap.2 ⟨a.1, List.mem_finRange _, by obtain ⟨i, b⟩ := a; cases b <;> simp⟩

/-- A word with the excursions of all letters before it. -/
def bookWord (w : List (Fin (n - 1) × Bool)) : List (Fin (n - 1) × Bool) :=
  excursion (allLetters n) ++ w

theorem monodromy_bookWord (w : List (Fin (n - 1) × Bool)) (p : ℂ) :
    monodromy (bookWord w) p = monodromy w p :=
  monodromy_excursion_append _ w p

theorem strandPerm_bookWord (w : List (Fin (n - 1) × Bool)) :
    Braid.strandPerm (bookWord w) = Braid.strandPerm w := by
  rw [bookWord, Braid.strandPerm_append, strandPerm_excursion, mul_one]

/-- The flips of the open book of a word. -/
def bookFlips (w : List (Fin (n - 1) × Bool)) : List (Flip (Vertex n) (4 * (n + 1))) :=
  staticFlips n ++ wordFlips (bookWord w)

/-- **The flips are a run** along the strands of the word with excursions. -/
theorem runs_bookFlips (w : List (Fin (n - 1) × Bool)) :
    Runs (centres (bookWord w)) 0 (rowTable n) (bookFlips w) (bookWord w).length := by
  refine ((runs_staticFlips n).1.congr fun t ht => ?_).append ?_
  · obtain rfl : t = 0 := le_antisymm ht.2 ht.1
    exact funext fun k => (Braid.strand_zero (bookWord w) k).symm
  · rw [(runs_staticFlips n).2]
    exact runs_wordFlips _

/-- **The run ends at the row**, renamed by the permutation of the word. -/
theorem bookFlips_closing (w : List (Fin (n - 1) × Bool)) (x : Fin (4 * (n + 1))) :
    rowTable n (wordIndex (bookWord w) x) =
      renameTri (rename (Braid.strandPerm (bookWord w))) (after (rowTable n) (bookFlips w) x) := by
  rw [bookFlips, after_append, (runs_staticFlips n).2, after_wordFlips]

theorem mem_bookFlips_of_static {w : List (Fin (n - 1) × Bool)}
    {E : List (Flip (Vertex n) (4 * (n + 1)))} (hE : E ∈ staticWalks n)
    {f : Flip (Vertex n) (4 * (n + 1))} (hf : f ∈ E) : f ∈ bookFlips w :=
  List.mem_append_left _ (List.mem_flatMap.2 ⟨E, hE, List.mem_append_left _ hf⟩)

theorem mem_bookFlips_of_letter {w : List (Fin (n - 1) × Bool)} {a : Fin (n - 1) × Bool}
    {f : Flip (Vertex n) (4 * (n + 1))} (hf : f ∈ letterFlips a) : f ∈ bookFlips w :=
  List.mem_append_right _ (mem_wordFlips_excursion w (mem_allLetters a) hf)

theorem cornerLeft_mem : ∀ n, [cornerLeft n] ∈ staticWalks n
  | 0 | 1 | _ + 2 => by simp [staticWalks]

theorem cornerRight_mem : ∀ n, [cornerRight n] ∈ staticWalks n
  | 0 | 1 | _ + 2 => by simp [staticWalks]

/-- **Every triangle is taken by a flip.** -/
theorem exists_pair (w : List (Fin (n - 1) × Bool)) (x : Fin (4 * (n + 1))) :
    ∃ f ∈ bookFlips w, ∃ b, f.pair b = x := by
  obtain ⟨y, rfl⟩ := (number n).surjective x
  rcases y with ⟨k, c⟩ | ⟨g, c⟩ | c
  rotate_left 2
  · cases c
    · exact ⟨_, mem_bookFlips_of_static (cornerLeft_mem n) List.mem_cons_self, false, rfl⟩
    · exact ⟨_, mem_bookFlips_of_static (cornerRight_mem n) List.mem_cons_self, false, rfl⟩
  all_goals
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n
      all_goals
        first
          | exact k.elim0
          | (obtain rfl := Subsingleton.elim k 0
             cases c
             · exact ⟨lowRightFlip, mem_bookFlips_of_static (E := [lowRightFlip])
                 (by simp [staticWalks]) List.mem_cons_self, false, rfl⟩
             · exact ⟨highLeftFlip, mem_bookFlips_of_static (E := [highLeftFlip])
                 (by simp [staticWalks]) List.mem_cons_self, false, rfl⟩)
          | (obtain rfl : g = 0 := Fin.fin_one_eq_zero g
             cases c
             · exact ⟨_, mem_bookFlips_of_static (cornerLeft_mem 0) List.mem_cons_self, true, rfl⟩
             · exact ⟨_, mem_bookFlips_of_static (cornerRight_mem 0) List.mem_cons_self, true, rfl⟩)
          | (fin_cases g <;> cases c
             · exact ⟨_, mem_bookFlips_of_static (cornerLeft_mem 1) List.mem_cons_self, true, rfl⟩
             · exact ⟨highLeftFlip, mem_bookFlips_of_static (E := [highLeftFlip])
                 (by simp [staticWalks]) List.mem_cons_self, true, rfl⟩
             · exact ⟨lowRightFlip, mem_bookFlips_of_static (E := [lowRightFlip])
                 (by simp [staticWalks]) List.mem_cons_self, true, rfl⟩
             · exact ⟨_, mem_bookFlips_of_static (cornerRight_mem 1) List.mem_cons_self, true,
                 rfl⟩)
    · have key : ∀ y : Index n, column y ≤ 4 * n + 1 →
          ∃ f ∈ bookFlips w, ∃ b, f.pair b = number n y := fun y hy => by
        obtain ⟨j, hj⟩ := exists_windowIndex (i := (⟨min (column y / 4) (n - 2), by omega⟩ :
          Fin (n - 1))) (x := y) (by simp; omega) (by simp; omega)
        obtain ⟨b, m, d, hd⟩ := exists_pair_window j
        refine ⟨((windowFlips b)[m.val]'(by rw [length_windowFlips]; exact m.isLt)).map
            (embed ⟨min (column y / 4) (n - 2), by omega⟩)
            (place ⟨min (column y / 4) (n - 2), by omega⟩),
          mem_bookFlips_of_letter (a := (⟨min (column y / 4) (n - 2), by omega⟩, b))
            (List.mem_map.2 ⟨_, List.getElem_mem _, rfl⟩), d, ?_⟩
        show place _ _ = _
        rw [hd, place_apply, hj]
      refine key _ ?_
      cases c <;> simp [column] <;> omega

/-- A flip removes the diagonal between two vertices. -/
def IsCut {V : Type*} {N : ℕ} (f : Flip V N) (u v : V) : Prop :=
  (f.vertex (f.order 1) = u ∧ f.vertex (f.order 3) = v) ∨
    (f.vertex (f.order 1) = v ∧ f.vertex (f.order 3) = u)

theorem IsCut.symm {V : Type*} {N : ℕ} {f : Flip V N} {u v : V} (h : IsCut f u v) : IsCut f v u :=
  Or.symm h

/-- The diagonals removed in a window. -/
theorem exists_cut_window : ∀ e ∈ ([(false, .bot, .c), (false, .top, .b), (false, .a, .top),
      (false, .e, .bot), (false, .c, .b), (false, .q, .e), (false, .p, .a), (true, .b, .bot),
      (true, .a, .bot), (true, .top, .c), (true, .top, .e)] : List (Bool × Local × Local)),
    ∃ k : Fin 9, IsCut ((windowFlips e.1)[k.val]'(by rw [length_windowFlips]; exact k.isLt))
      e.2.1 e.2.2 := by
  unfold IsCut
  decide +kernel

variable (w : List (Fin (n - 1) × Bool))

theorem exists_cut_letter {e : Bool × Local × Local}
    (he : e ∈ ([(false, .bot, .c), (false, .top, .b), (false, .a, .top),
      (false, .e, .bot), (false, .c, .b), (false, .q, .e), (false, .p, .a), (true, .b, .bot),
      (true, .a, .bot), (true, .top, .c), (true, .top, .e)] : List (Bool × Local × Local)))
    (i : Fin (n - 1)) : ∃ f ∈ bookFlips w, IsCut f (embed i e.2.1) (embed i e.2.2) := by
  obtain ⟨k, hk⟩ := exists_cut_window e he
  exact ⟨_, mem_bookFlips_of_letter (a := (i, e.1))
    (List.mem_map.2 ⟨_, List.getElem_mem _, rfl⟩),
    hk.imp (fun h => ⟨congrArg (embed i) h.1, congrArg (embed i) h.2⟩)
      fun h => ⟨congrArg (embed i) h.1, congrArg (embed i) h.2⟩⟩

/-- The diagonals at a slot. -/
theorem exists_cut_slot (k : Fin n) :
    (∃ f ∈ bookFlips w, IsCut f .bottom (.leftEnd k)) ∧
      (∃ f ∈ bookFlips w, IsCut f .bottom (.rightEnd k)) ∧
      (∃ f ∈ bookFlips w, IsCut f .top (.leftEnd k)) ∧
      ∃ f ∈ bookFlips w, IsCut f .top (.rightEnd k) := by
  rcases Nat.lt_or_ge (k.val + 1) n with hk | hk
  · have h := fun e he => exists_cut_letter w (e := e) he ⟨k.val, by omega⟩
    exact ⟨(h (true, .a, .bot) (by simp)).imp fun f hf => ⟨hf.1, hf.2.symm⟩,
      (h (true, .b, .bot) (by simp)).imp fun f hf => ⟨hf.1, hf.2.symm⟩,
      (h (false, .a, .top) (by simp)).imp fun f hf => ⟨hf.1, hf.2.symm⟩,
      h (false, .top, .b) (by simp)⟩
  rcases Nat.eq_zero_or_pos k.val with h0 | h0
  · obtain rfl : n = 1 := by omega
    obtain rfl := Subsingleton.elim k 0
    refine ⟨⟨lowLeftFlip, mem_bookFlips_of_static (E := [cornerLeft 1, lowLeftFlip])
        (by simp [staticWalks]) (by simp), Or.inl ⟨rfl, rfl⟩⟩,
      ⟨lowRightFlip, mem_bookFlips_of_static (E := [lowRightFlip])
        (by simp [staticWalks]) (by simp), Or.inl ⟨rfl, rfl⟩⟩,
      ⟨highLeftFlip, mem_bookFlips_of_static (E := [highLeftFlip])
        (by simp [staticWalks]) (by simp), Or.inr ⟨rfl, rfl⟩⟩,
      ⟨highRightFlip, mem_bookFlips_of_static (E := [cornerRight 1, highRightFlip])
        (by simp [staticWalks]) (by simp), Or.inr ⟨rfl, rfl⟩⟩⟩
  · obtain ⟨j, hj⟩ : ∃ j : Fin (n - 1), (⟨j.val + 1, by omega⟩ : Fin n) = k :=
      ⟨⟨k.val - 1, by omega⟩, Fin.ext (by simp; omega)⟩
    rw [← hj]
    have h := fun e he => exists_cut_letter w (e := e) he j
    exact ⟨h (false, .bot, .c) (by simp),
      (h (false, .e, .bot) (by simp)).imp fun f hf => ⟨hf.1, hf.2.symm⟩,
      h (true, .top, .c) (by simp), h (true, .top, .e) (by simp)⟩

/-- The diagonal of a gap. -/
theorem exists_cut_gap (g : Fin (n + 1)) :
    ∃ f ∈ bookFlips w, IsCut f (gapRight g) (gapLeft g) := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · obtain rfl : g = 0 := Fin.fin_one_eq_zero g
      exact ⟨middleFlip, mem_bookFlips_of_static (E := [middleFlip]) (by simp [staticWalks])
        (by simp), Or.inl ⟨rfl, rfl⟩⟩
    · fin_cases g
      · exact ⟨sideLeftFlip, mem_bookFlips_of_static (E := [cornerLeft 1, sideLeftFlip])
          (by simp [staticWalks]) (by simp), Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨sideRightFlip, mem_bookFlips_of_static (E := [cornerRight 1, sideRightFlip])
          (by simp [staticWalks]) (by simp), Or.inl ⟨rfl, rfl⟩⟩
  by_cases h0 : g.val = 0
  · obtain rfl : g = 0 := Fin.ext h0
    obtain ⟨f, hf, hc⟩ := exists_cut_letter w (e := (false, .p, .a)) (by simp) ⟨0, by omega⟩
    refine ⟨f, hf, ?_⟩
    rw [show (0 : Fin (n + 1)) = ⟨0, by omega⟩ from rfl, gapRight_of_lt (show 0 < n by omega)]
    simpa [embed] using hc.symm
  by_cases hn' : g.val = n
  · obtain ⟨f, hf, hc⟩ := exists_cut_letter w (e := (false, .q, .e)) (by simp) ⟨n - 2, by omega⟩
    refine ⟨f, hf, ?_⟩
    rw [show g = ⟨(n - 2) + 2, by omega⟩ from Fin.ext (by simp; omega)]
    have hL : gapLeft (n := n) ⟨(n - 2) + 2, by omega⟩ = .rightEnd ⟨(n - 2) + 1, by omega⟩ :=
      gapLeft_succ (show (n - 2) + 1 + 1 < n + 1 by omega)
    rw [hL]
    exact hc
  · obtain ⟨j, hj⟩ : ∃ j : Fin (n - 1), (⟨j.val + 1, by omega⟩ : Fin (n + 1)) = g :=
      ⟨⟨g.val - 1, by omega⟩, Fin.ext (by simp; omega)⟩
    obtain ⟨f, hf, hc⟩ := exists_cut_letter w (e := (false, .c, .b)) (by simp) j
    exact ⟨f, hf, by
      simpa [← hj, embed, gapRight_of_lt (show j.val + 1 < n by omega),
        gapLeft_succ (show j.val + 1 < n + 1 by omega)] using hc⟩

/-- **Every edge of the row is on the boundary or is taken by a flip.** -/
theorem exists_cut (x : Index n) (l : Fin 3) :
    (∃ e ∈ rimEdges n, (row x (l + 1) = e.1 ∧ row x (l + 2) = e.2) ∨
        (row x (l + 1) = e.2 ∧ row x (l + 2) = e.1)) ∨
      (∃ k, (row x (l + 1) = .leftEnd k ∧ row x (l + 2) = .rightEnd k) ∨
        (row x (l + 1) = .rightEnd k ∧ row x (l + 2) = .leftEnd k)) ∨
      ∃ f ∈ bookFlips w, IsCut f (row x (l + 1)) (row x (l + 2)) := by
  have flip : ∀ {u v}, (∃ f ∈ bookFlips w, IsCut f u v) → ∃ f ∈ bookFlips w, IsCut f v u :=
    fun h => h.imp fun f hf => ⟨hf.1, hf.2.symm⟩
  have left : ∃ f ∈ bookFlips w, IsCut f .bottom .leftUp :=
    ⟨_, mem_bookFlips_of_static (cornerLeft_mem n) List.mem_cons_self, Or.inl ⟨rfl, rfl⟩⟩
  have right : ∃ f ∈ bookFlips w, IsCut f .rightDown .top :=
    ⟨_, mem_bookFlips_of_static (cornerRight_mem n) List.mem_cons_self, Or.inl ⟨rfl, rfl⟩⟩
  rcases x with ⟨k, c⟩ | ⟨g, c⟩ | c
  · obtain ⟨bl, br, tl, tr⟩ := exists_cut_slot w k
    cases c <;> fin_cases l
    · exact Or.inr (Or.inl ⟨k, Or.inr ⟨rfl, rfl⟩⟩)
    · exact Or.inr (Or.inr (flip bl))
    · exact Or.inr (Or.inr br)
    · exact Or.inr (Or.inr (flip tr))
    · exact Or.inr (Or.inr tl)
    · exact Or.inr (Or.inl ⟨k, Or.inl ⟨rfl, rfl⟩⟩)
  · have gap := exists_cut_gap w g
    have hL : g = 0 ∨ ∃ k, gapLeft g = .rightEnd k := by
      by_cases h : g = 0
      · exact Or.inl h
      · exact Or.inr ⟨_, dif_neg h⟩
    have hR : g = Fin.last n ∨ ∃ k, gapRight g = .leftEnd k := by
      by_cases h : g = Fin.last n
      · exact Or.inl h
      · exact Or.inr ⟨_, dif_neg h⟩
    cases c <;> fin_cases l
    · exact Or.inr (Or.inr gap)
    · refine Or.inr (Or.inr ?_)
      show ∃ f ∈ bookFlips w, IsCut f (gapLeft g) .bottom
      rcases hL with rfl | ⟨k, hk⟩
      · exact flip left
      · rw [hk]
        exact flip (exists_cut_slot w k).2.1
    · rcases hR with rfl | ⟨k, hk⟩
      · exact Or.inl ⟨(.bottom, .rightDown), by simp [rimEdges],
          Or.inl ⟨rfl, gapRight_last⟩⟩
      · refine Or.inr (Or.inr ?_)
        show ∃ f ∈ bookFlips w, IsCut f .bottom (gapRight g)
        rw [hk]
        exact (exists_cut_slot w k).1
    · rcases hL with rfl | ⟨k, hk⟩
      · exact Or.inl ⟨(.top, .leftUp), by simp [rimEdges], Or.inl ⟨rfl, rfl⟩⟩
      · refine Or.inr (Or.inr ?_)
        show ∃ f ∈ bookFlips w, IsCut f .top (gapLeft g)
        rw [hk]
        exact (exists_cut_slot w k).2.2.2
    · exact Or.inr (Or.inr (flip gap))
    · refine Or.inr (Or.inr ?_)
      show ∃ f ∈ bookFlips w, IsCut f (gapRight g) .top
      rcases hR with rfl | ⟨k, hk⟩
      · rw [gapRight_last]
        exact right
      · rw [hk]
        exact flip (exists_cut_slot w k).2.2.1
  · cases c <;> fin_cases l <;> simp [row, rimEdges]
    · exact left
    · exact flip right

end DefectTQFT.SurgeryHQFT.OpenBook.Stages

end
