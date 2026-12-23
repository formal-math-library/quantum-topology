/-
Tests for Reidemeister moves and oriented tangles in a disk.
-/
import Canon.BarNatan.OrientedTangle
import Canon.BarNatan.OrientedTangleDiagram.Sanity
import Canon.Lemmas.BarNatan.TangleComposite
import Canon.Lemmas.BarNatan.TangleLinking
import Canon.Lemmas.BarNatan.TangleMove

/-!
# Tests for Reidemeister moves and oriented tangles in a disk

The tests use the diagrams of the tests for oriented tangle diagrams
(`Canon/BarNatan/OrientedTangleDiagram/Sanity.lean`) and two strands hooked into each other.

* The pictures of the moves: the curl removed by the first move is a positive or a negative
  crossing, the two crossings removed by the second move have opposite signs, and the third move
  takes a strand across the crossing of the two others, the three strands lying at three
  heights.
* Moves: the pictures, with any directions that their diagrams admit, moves inside larger
  diagrams and in turned disks (the curl on the other side, the second move with the other
  strand on top); what a single move does to the crossings, and diagrams not related by a single
  move.
* Oriented tangles: diagrams that draw the same tangle and diagrams that do not, told apart by
  the ends that the strands join, by the number of closed strands and by the linking numbers of
  the strands (a crossing change, the clasp, the Hopf link and its reverse); placing diagrams
  into the holes of a planar arc diagram is compatible with the moves, the radial diagrams act
  as identities on oriented tangles and placing is associative on them; a crossing placed into
  the hole of a disk turned by a half turn, and the two crossings of the picture of the second
  move placed into the holes of its outside, which draw the tangle of that picture.
-/

namespace BarNatan.OrientedTangleSanity

open BarNatan BarNatan.OrientedTangleDiagramSanity

/-! ### The pictures of the moves -/

/-- The first move removes a curl, which is a positive crossing of the strand with itself for
the one value of the bit and a negative crossing for the other, however the strand is
directed. -/
theorem rMove_kink_sign (a : Bool) :
    OrientedTangleDiagram.RMove (OrientedTangleDiagram.kink false a)
      (OrientedTangleDiagram.strand a) ∧
    (OrientedTangleDiagram.kink false a).sign (0 : Fin 1) = 1 ∧
    OrientedTangleDiagram.RMove (OrientedTangleDiagram.kink true a)
      (OrientedTangleDiagram.strand a) ∧
    (OrientedTangleDiagram.kink true a).sign (0 : Fin 1) = -1 :=
  ⟨.r1 false a, (sign_kink a).1, .r1 true a, (sign_kink a).2⟩

/-- The third move does not change the ends that the strands join: in both of its pictures the
strand `i` joins the ends `i` and `i + 3`. -/
theorem rMove_triangle_strandPair (h : Equiv.Perm (Fin 3)) (a b c : Bool) (q : Fin 6) :
    OrientedTangleDiagram.RMove (OrientedTangleDiagram.triangle h a b c)
      (OrientedTangleDiagram.triangle' h a b c) ∧
    (OrientedTangleDiagram.triangle h a b c).toTangleDiagram.strandPair q = q + 3 ∧
      (OrientedTangleDiagram.triangle' h a b c).toTangleDiagram.strandPair q = q + 3 := by
  have key : ∀ q : Fin 6, (TangleDiagram.triangle 1).strandPair q = q + 3 ∧
      (TangleDiagram.triangle' 1).strandPair q = q + 3 := by
    decide +kernel
  exact ⟨.r3 h a b c, key q⟩

/-- The third move takes the strand `0` across the crossing of the two other strands: on its
way from the end `0` it first meets the strand `2` in the one picture and the strand `1` in the
other, that is, the arc from the end `0` arrives at the same crossing as the arc from the end
`5` in `triangle` and as the arc from the end `1` in `triangle'`. -/
theorem rMove_triangle_first (h : Equiv.Perm (Fin 3)) (a b c : Bool) :
    OrientedTangleDiagram.RMove (OrientedTangleDiagram.triangle h a b c)
      (OrientedTangleDiagram.triangle' h a b c) ∧
    (∃ (x : Fin 3) (p p' : Fin 4),
      (OrientedTangleDiagram.triangle h a b c).arcs.pair (Sum.inl (0 : Fin 6)) = Sum.inr ⟨x, p⟩ ∧
      (OrientedTangleDiagram.triangle h a b c).arcs.pair (Sum.inl (5 : Fin 6)) =
        Sum.inr ⟨x, p'⟩) ∧
    ∃ (x : Fin 3) (p p' : Fin 4),
      (OrientedTangleDiagram.triangle' h a b c).arcs.pair (Sum.inl (0 : Fin 6)) = Sum.inr ⟨x, p⟩ ∧
      (OrientedTangleDiagram.triangle' h a b c).arcs.pair (Sum.inl (1 : Fin 6)) =
        Sum.inr ⟨x, p'⟩ := by
  refine ⟨.r3 h a b c, ?_⟩
  change (∃ (c : Fin 3) (p p' : Fin 4),
      (TangleDiagram.triangle 1).arcs.pair (Sum.inl (0 : Fin 6)) = Sum.inr ⟨c, p⟩ ∧
      (TangleDiagram.triangle 1).arcs.pair (Sum.inl (5 : Fin 6)) = Sum.inr ⟨c, p'⟩) ∧
    ∃ (c : Fin 3) (p p' : Fin 4),
      (TangleDiagram.triangle' 1).arcs.pair (Sum.inl (0 : Fin 6)) = Sum.inr ⟨c, p⟩ ∧
      (TangleDiagram.triangle' 1).arcs.pair (Sum.inl (1 : Fin 6)) = Sum.inr ⟨c, p'⟩
  decide +kernel

/-- The three strands of the pictures of the third move lie at the heights `h`: when the arcs
from an end `q` of the strand `i` and from an end `q'` of another strand `j` arrive at the same
crossing of one of the two pictures, the strand `i` passes over there iff it lies higher than
the strand `j`.  Every crossing of the two pictures is reached in this way, so one strand passes
over both others and one passes under both others, before and after the move. -/
theorem rMove_triangle_over (h : Equiv.Perm (Fin 3)) (a b c : Bool)
    (T : OrientedTangleDiagram [a, b, c, !a, !b, !c])
    (hT : T = OrientedTangleDiagram.triangle h a b c ∨
      T = OrientedTangleDiagram.triangle' h a b c) :
    OrientedTangleDiagram.RMove (OrientedTangleDiagram.triangle h a b c)
      (OrientedTangleDiagram.triangle' h a b c) ∧
    (∀ (i j : Fin 3) (q q' : Fin 6) (x : Fin T.numCrossings) (p p' : Fin 4), i ≠ j →
      ((q : ℕ) = i ∨ (q : ℕ) = i + 3) → ((q' : ℕ) = j ∨ (q' : ℕ) = j + 3) →
      T.arcs.pair (Sum.inl q) = Sum.inr ⟨x, p⟩ → T.arcs.pair (Sum.inl q') = Sum.inr ⟨x, p'⟩ →
      (T.oddOver x = decide (p = 1 ∨ p = 3) ↔ h j < h i)) ∧
    ∀ x : Fin T.numCrossings, ∃ (q q' : Fin 6) (p p' : Fin 4), q ≠ q' ∧
      T.arcs.pair (Sum.inl q) = Sum.inr ⟨x, p⟩ ∧ T.arcs.pair (Sum.inl q') = Sum.inr ⟨x, p'⟩ := by
  refine ⟨.r3 h a b c, ?_⟩
  have lt_iff : ∀ i j : Fin 3, i ≠ j → (decide (h i < h j) = false ↔ h j < h i) := by
    intro i j hij
    have hne : h i ≠ h j := h.injective.ne hij
    rw [decide_eq_false_iff_not, not_lt]
    exact ⟨fun hle => lt_of_le_of_ne hle (Ne.symm hne), le_of_lt⟩
  have key : ∀ (V : TangleDiagram 6) (hV : V.numCrossings = 3),
      (∀ (i j : Fin 3) (q q' : Fin 6) (c : Fin V.numCrossings) (p p' : Fin 4), i ≠ j →
        ((q : ℕ) = i ∨ (q : ℕ) = i + 3) → ((q' : ℕ) = j ∨ (q' : ℕ) = j + 3) →
        V.arcs.pair (Sum.inl q) = Sum.inr ⟨c, p⟩ → V.arcs.pair (Sum.inl q') = Sum.inr ⟨c, p'⟩ →
        (Fin.cast hV c, decide (p = 1 ∨ p = 3), i, j) ∈
          [((0 : Fin 3), false, (0 : Fin 3), (1 : Fin 3)), (0, true, 1, 0), (1, false, 0, 2),
            (1, true, 2, 0), (2, false, 1, 2), (2, true, 2, 1)]) →
      ∀ (i j : Fin 3) (q q' : Fin 6) (c : Fin V.numCrossings) (p p' : Fin 4), i ≠ j →
        ((q : ℕ) = i ∨ (q : ℕ) = i + 3) → ((q' : ℕ) = j ∨ (q' : ℕ) = j + 3) →
        V.arcs.pair (Sum.inl q) = Sum.inr ⟨c, p⟩ → V.arcs.pair (Sum.inl q') = Sum.inr ⟨c, p'⟩ →
        (![decide (h 0 < h 1), decide (h 0 < h 2), decide (h 1 < h 2)] (Fin.cast hV c) =
          decide (p = 1 ∨ p = 3) ↔ h j < h i) := by
    intro V hV hkey i j q q' c p p' hij hq hq' hc hc'
    have hmem := hkey i j q q' c p p' hij hq hq' hc hc'
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
    rcases hmem with ⟨h1, h2, rfl, rfl⟩ | ⟨h1, h2, rfl, rfl⟩ | ⟨h1, h2, rfl, rfl⟩ |
      ⟨h1, h2, rfl, rfl⟩ | ⟨h1, h2, rfl, rfl⟩ | ⟨h1, h2, rfl, rfl⟩ <;> rw [h1, h2]
    · exact lt_iff 0 1 (by decide)
    · exact decide_eq_true_iff
    · exact lt_iff 0 2 (by decide)
    · exact decide_eq_true_iff
    · exact lt_iff 1 2 (by decide)
    · exact decide_eq_true_iff
  rcases hT with rfl | rfl
  · refine ⟨key (TangleDiagram.triangle h) rfl ?_, ?_⟩
    · change ∀ (i j : Fin 3) (q q' : Fin 6) (c : Fin 3) (p p' : Fin 4), i ≠ j →
        ((q : ℕ) = i ∨ (q : ℕ) = i + 3) → ((q' : ℕ) = j ∨ (q' : ℕ) = j + 3) →
        (TangleDiagram.triangle 1).arcs.pair (Sum.inl q) = Sum.inr ⟨c, p⟩ →
        (TangleDiagram.triangle 1).arcs.pair (Sum.inl q') = Sum.inr ⟨c, p'⟩ →
        (c, decide (p = 1 ∨ p = 3), i, j) ∈
          [((0 : Fin 3), false, (0 : Fin 3), (1 : Fin 3)), (0, true, 1, 0), (1, false, 0, 2),
            (1, true, 2, 0), (2, false, 1, 2), (2, true, 2, 1)]
      decide +kernel
    · change ∀ c : Fin 3, ∃ (q q' : Fin 6) (p p' : Fin 4), q ≠ q' ∧
        (TangleDiagram.triangle 1).arcs.pair (Sum.inl q) = Sum.inr ⟨c, p⟩ ∧
        (TangleDiagram.triangle 1).arcs.pair (Sum.inl q') = Sum.inr ⟨c, p'⟩
      decide +kernel
  · refine ⟨key (TangleDiagram.triangle' h) rfl ?_, ?_⟩
    · change ∀ (i j : Fin 3) (q q' : Fin 6) (c : Fin 3) (p p' : Fin 4), i ≠ j →
        ((q : ℕ) = i ∨ (q : ℕ) = i + 3) → ((q' : ℕ) = j ∨ (q' : ℕ) = j + 3) →
        (TangleDiagram.triangle' 1).arcs.pair (Sum.inl q) = Sum.inr ⟨c, p⟩ →
        (TangleDiagram.triangle' 1).arcs.pair (Sum.inl q') = Sum.inr ⟨c, p'⟩ →
        (c, decide (p = 1 ∨ p = 3), i, j) ∈
          [((0 : Fin 3), false, (0 : Fin 3), (1 : Fin 3)), (0, true, 1, 0), (1, false, 0, 2),
            (1, true, 2, 0), (2, false, 1, 2), (2, true, 2, 1)]
      decide +kernel
    · change ∀ c : Fin 3, ∃ (q q' : Fin 6) (p p' : Fin 4), q ≠ q' ∧
        (TangleDiagram.triangle' 1).arcs.pair (Sum.inl q) = Sum.inr ⟨c, p⟩ ∧
        (TangleDiagram.triangle' 1).arcs.pair (Sum.inl q') = Sum.inr ⟨c, p'⟩
      decide +kernel

/-! ### Moves -/

/-- The three moves between the pictures in small disks, with the strands directed in any way,
are moves, and so is the first move performed backwards, which creates a curl. -/
theorem rMove_examples (b a c : Bool) (h : Equiv.Perm (Fin 3)) :
    OrientedTangleDiagram.RMove (OrientedTangleDiagram.kink b a)
      (OrientedTangleDiagram.strand a) ∧
    OrientedTangleDiagram.RMove (OrientedTangleDiagram.strand a)
      (OrientedTangleDiagram.kink b a) ∧
    OrientedTangleDiagram.RMove (OrientedTangleDiagram.bigon a c)
      (OrientedTangleDiagram.parallel a c) ∧
    OrientedTangleDiagram.RMove (OrientedTangleDiagram.triangle h a b c)
      (OrientedTangleDiagram.triangle' h a b c) :=
  ⟨.r1 b a, (OrientedTangleDiagram.RMove.r1 b a).symm, .r2 a c, .r3 h a b c⟩

/-- The first move between any two oriented diagrams whose diagrams without directions are the
curl and the strand: the directions of a strand across a disk are fixed by the string, so the
two diagrams are the directed pictures of the move. -/
theorem rMove_of_toTangleDiagram_kink {s : List Bool} (b : Bool) (L L' : OrientedTangleDiagram s)
    (h : (⟨s.length, L.toTangleDiagram, L'.toTangleDiagram⟩ :
        Σ k, TangleDiagram k × TangleDiagram k) =
      ⟨2, TangleDiagram.kink b, TangleDiagram.strand⟩) :
    OrientedTangleDiagram.RMove L L' := by
  obtain ⟨a, c, rfl⟩ : ∃ a c, s = [a, c] := by
    have hl : s.length = 2 := congrArg Sigma.fst h
    match s, hl with
    | [a, c], _ => exact ⟨a, c, rfl⟩
  obtain ⟨D, st, p1, p2, p3, lf, p4⟩ := L
  obtain ⟨D', st', p1', p2', p3', lf', p4'⟩ := L'
  obtain ⟨h1, h2⟩ := Prod.mk.inj (eq_of_heq (Sigma.mk.inj h).2)
  have h1 : D = TangleDiagram.kink b := h1
  have h2 : D' = TangleDiagram.strand := h2
  subst h1 h2
  have hc : c = !a := by
    have e : TangleDiagram.strand.arcs.pair (Sum.inl (0 : Fin 2)) = Sum.inl (1 : Fin 2) := by
      decide +kernel
    have h3 := p1' (Sum.inl (0 : Fin 2))
    rw [e, p3', p3'] at h3
    exact h3
  subst hc
  have r : ∀ b, reached (TangleDiagram.kink b).arcs {0} 5 = Finset.univ ∧
      reached TangleDiagram.strand.arcs {0} 1 = Finset.univ := by decide +kernel
  have hst : st = (OrientedTangleDiagram.kink b a).start := funext fun x =>
    start_eq_of_reached p1 p2 (OrientedTangleDiagram.kink b a).start_pair
      (OrientedTangleDiagram.kink b a).start_opp {0}
      (fun q hq => (p3 q).trans ((OrientedTangleDiagram.kink b a).start_outer q).symm) 5 x
      ((r b).1 ▸ Finset.mem_univ x)
  have hst' : st' = (OrientedTangleDiagram.strand a).start := funext fun x =>
    start_eq_of_reached p1' p2' (OrientedTangleDiagram.strand a).start_pair
      (OrientedTangleDiagram.strand a).start_opp {0}
      (fun q hq => (p3' q).trans ((OrientedTangleDiagram.strand a).start_outer q).symm) 1 x
      ((r b).2 ▸ Finset.mem_univ x)
  have e1 : (⟨TangleDiagram.kink b, st, p1, p2, p3, lf, p4⟩ : OrientedTangleDiagram [a, !a]) =
      OrientedTangleDiagram.kink b a := mk_congr hst (funext fun l => l.elim0)
  have e2 : (⟨TangleDiagram.strand, st', p1', p2', p3', lf', p4'⟩ :
      OrientedTangleDiagram [a, !a]) = OrientedTangleDiagram.strand a :=
    mk_congr hst' (funext fun l => l.elim0)
  rw [e1, e2]
  exact .r1 b a

/-- The second move between any two oriented diagrams whose diagrams without directions are
the two pictures of the move: the string fixes the directions of both strands. -/
theorem rMove_of_toTangleDiagram_bigon {s : List Bool} (L L' : OrientedTangleDiagram s)
    (h : (⟨s.length, L.toTangleDiagram, L'.toTangleDiagram⟩ :
        Σ k, TangleDiagram k × TangleDiagram k) =
      ⟨4, TangleDiagram.bigon, TangleDiagram.parallel⟩) :
    OrientedTangleDiagram.RMove L L' := by
  obtain ⟨a, c, c', a', rfl⟩ : ∃ a c c' a', s = [a, c, c', a'] := by
    have hl : s.length = 4 := congrArg Sigma.fst h
    match s, hl with
    | [a, c, c', a'], _ => exact ⟨a, c, c', a', rfl⟩
  obtain ⟨D, st, p1, p2, p3, lf, p4⟩ := L
  obtain ⟨D', st', p1', p2', p3', lf', p4'⟩ := L'
  obtain ⟨h1, h2⟩ := Prod.mk.inj (eq_of_heq (Sigma.mk.inj h).2)
  have h1 : D = TangleDiagram.bigon := h1
  have h2 : D' = TangleDiagram.parallel := h2
  subst h1 h2
  have r : reached TangleDiagram.bigon.arcs {0, 1} 5 = Finset.univ ∧
      reached TangleDiagram.parallel.arcs {0, 1} 1 = Finset.univ := by decide +kernel
  have hst' : st' = (OrientedTangleDiagram.parallel a c).start := funext fun x =>
    start_eq_of_reached p1' p2' (OrientedTangleDiagram.parallel a c).start_pair
      (OrientedTangleDiagram.parallel a c).start_opp ({0, 1} : Finset (Fin 4))
      (fun q hq => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl
        · exact (p3' (0 : Fin 4)).trans
            ((OrientedTangleDiagram.parallel a c).start_outer (0 : Fin 4)).symm
        · exact (p3' (1 : Fin 4)).trans
            ((OrientedTangleDiagram.parallel a c).start_outer (1 : Fin 4)).symm) 1 x
      (r.2 ▸ Finset.mem_univ x)
  have hc : c' = !c := (p3' (2 : Fin 4)).symm.trans
    ((congrFun hst' _).trans ((OrientedTangleDiagram.parallel a c).start_outer (2 : Fin 4)))
  have ha : a' = !a := (p3' (3 : Fin 4)).symm.trans
    ((congrFun hst' _).trans ((OrientedTangleDiagram.parallel a c).start_outer (3 : Fin 4)))
  subst hc ha
  have hst : st = (OrientedTangleDiagram.bigon a c).start := funext fun x =>
    start_eq_of_reached p1 p2 (OrientedTangleDiagram.bigon a c).start_pair
      (OrientedTangleDiagram.bigon a c).start_opp ({0, 1} : Finset (Fin 4))
      (fun q hq => (p3 q).trans ((OrientedTangleDiagram.bigon a c).start_outer q).symm) 5 x
      (r.1 ▸ Finset.mem_univ x)
  have e1 : (⟨TangleDiagram.bigon, st, p1, p2, p3, lf, p4⟩ :
      OrientedTangleDiagram [a, c, !c, !a]) = OrientedTangleDiagram.bigon a c :=
    mk_congr hst (funext fun l => l.elim0)
  have e2 : (⟨TangleDiagram.parallel, st', p1', p2', p3', lf', p4'⟩ :
      OrientedTangleDiagram [a, c, !c, !a]) = OrientedTangleDiagram.parallel a c :=
    mk_congr hst' (funext fun l => l.elim0)
  rw [e1, e2]
  exact .r2 a c

/-- The third move between any two oriented diagrams whose diagrams without directions are the
two pictures of the move, at any heights: the string fixes the directions of the three
strands. -/
theorem rMove_of_toTangleDiagram_triangle {s : List Bool} (h : Equiv.Perm (Fin 3))
    (L L' : OrientedTangleDiagram s)
    (hL : (⟨s.length, L.toTangleDiagram, L'.toTangleDiagram⟩ :
        Σ k, TangleDiagram k × TangleDiagram k) =
      ⟨6, TangleDiagram.triangle h, TangleDiagram.triangle' h⟩) :
    OrientedTangleDiagram.RMove L L' := by
  obtain ⟨a, b, c, a', b', c', rfl⟩ : ∃ a b c a' b' c', s = [a, b, c, a', b', c'] := by
    have hl : s.length = 6 := congrArg Sigma.fst hL
    match s, hl with
    | [a, b, c, a', b', c'], _ => exact ⟨a, b, c, a', b', c', rfl⟩
  obtain ⟨D, st, p1, p2, p3, lf, p4⟩ := L
  obtain ⟨D', st', p1', p2', p3', lf', p4'⟩ := L'
  obtain ⟨h1, h2⟩ := Prod.mk.inj (eq_of_heq (Sigma.mk.inj hL).2)
  have h1 : D = TangleDiagram.triangle h := h1
  have h2 : D' = TangleDiagram.triangle' h := h2
  subst h1 h2
  have r : reached (TangleDiagram.triangle 1).arcs {0, 1, 2} 5 = Finset.univ ∧
      reached (TangleDiagram.triangle' 1).arcs {0, 1, 2} 5 = Finset.univ := by decide +kernel
  have hst : st = (OrientedTangleDiagram.triangle h a b c).start := funext fun x =>
    start_eq_of_reached p1 p2 (OrientedTangleDiagram.triangle h a b c).start_pair
      (OrientedTangleDiagram.triangle h a b c).start_opp ({0, 1, 2} : Finset (Fin 6))
      (fun q hq => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl
        · exact (p3 (0 : Fin 6)).trans
            ((OrientedTangleDiagram.triangle h a b c).start_outer (0 : Fin 6)).symm
        · exact (p3 (1 : Fin 6)).trans
            ((OrientedTangleDiagram.triangle h a b c).start_outer (1 : Fin 6)).symm
        · exact (p3 (2 : Fin 6)).trans
            ((OrientedTangleDiagram.triangle h a b c).start_outer (2 : Fin 6)).symm) 5 x
      (r.1 ▸ Finset.mem_univ x)
  have ha : a' = !a := (p3 (3 : Fin 6)).symm.trans
    ((congrFun hst _).trans ((OrientedTangleDiagram.triangle h a b c).start_outer (3 : Fin 6)))
  have hb : b' = !b := (p3 (4 : Fin 6)).symm.trans
    ((congrFun hst _).trans ((OrientedTangleDiagram.triangle h a b c).start_outer (4 : Fin 6)))
  have hc : c' = !c := (p3 (5 : Fin 6)).symm.trans
    ((congrFun hst _).trans ((OrientedTangleDiagram.triangle h a b c).start_outer (5 : Fin 6)))
  subst ha hb hc
  have hst' : st' = (OrientedTangleDiagram.triangle' h a b c).start := funext fun x =>
    start_eq_of_reached p1' p2' (OrientedTangleDiagram.triangle' h a b c).start_pair
      (OrientedTangleDiagram.triangle' h a b c).start_opp ({0, 1, 2} : Finset (Fin 6))
      (fun q hq => (p3' q).trans ((OrientedTangleDiagram.triangle' h a b c).start_outer q).symm)
      5 x (r.2 ▸ Finset.mem_univ x)
  have e1 : (⟨TangleDiagram.triangle h, st, p1, p2, p3, lf, p4⟩ :
      OrientedTangleDiagram [a, b, c, !a, !b, !c]) = OrientedTangleDiagram.triangle h a b c :=
    mk_congr hst (funext fun l => l.elim0)
  have e2 : (⟨TangleDiagram.triangle' h, st', p1', p2', p3', lf', p4'⟩ :
      OrientedTangleDiagram [a, b, c, !a, !b, !c]) = OrientedTangleDiagram.triangle' h a b c :=
    mk_congr hst' (funext fun l => l.elim0)
  rw [e1, e2]
  exact .r3 h a b c

/-- `U` is a record of the diagram obtained by placing the diagrams `T i` into the holes of the
oriented planar arc diagram with the record `D`: it is the composite record
`D.composite T J ν hJ` for some numbering `J` of its regions and some order `ν` of its closed
curves made of arcs of `D` and of the `T i`. -/
def IsComposite {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}
    (D : OrientedPlanarArcCode (Fin d) ss s) (T : ∀ i, OrientedTangleDiagram (ss i))
    (U : OrientedTangleDiagram s) : Prop :=
  ∃ (m : ℕ) (J : D.PieceRegion T → Fin m) (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T)
    (hJ : D.IsRegionGluing T J), U = D.composite T J ν hJ

/-- A composite record is a result of placing the diagrams into the holes. -/
theorem IsComposite.isActOriented {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}
    {D : OrientedPlanarArcCode (Fin d) ss s} {T : ∀ i, OrientedTangleDiagram (ss i)}
    {U : OrientedTangleDiagram s} (h : IsComposite D T U) : D.IsActOriented T U := by
  obtain ⟨m, J, ν, hJ, rfl⟩ := h
  exact OrientedPlanarArcCode.isActOriented_composite hJ ν

/-- A move inside a larger diagram: removing the curl in the second of two holes on a strand,
whatever diagram the first hole contains and whichever records of the two composite diagrams
are taken. -/
theorem rMove_twoHoles (T : OrientedTangleDiagram [true, false]) (b : Bool)
    {U U' : OrientedTangleDiagram [true, false]}
    (hU : IsComposite twoHoles ![T, OrientedTangleDiagram.kink b true] U)
    (hU' : IsComposite twoHoles ![T, OrientedTangleDiagram.strand true] U') :
    OrientedTangleDiagram.RMove U U' := by
  obtain ⟨m, J, ν, hJ, rfl⟩ := hU
  obtain ⟨m', J', ν', hJ', rfl⟩ := hU'
  exact .act twoHoles ![T, OrientedTangleDiagram.kink b true]
    ![T, OrientedTangleDiagram.strand true] 1 J ν hJ J' ν' hJ' (.r1 b true) fun j hj =>
      match j, hj with
      | 0, _ => rfl
      | 1, h => absurd rfl h

/-- The curl on the other side of its strand is removed by the first move, performed in a disk
turned by a half turn; the move creates it as well. -/
theorem rMove_kinkLeft (b : Bool) :
    OrientedTangleDiagram.RMove (kinkLeft b) (OrientedTangleDiagram.strand true) ∧
    OrientedTangleDiagram.RMove (OrientedTangleDiagram.strand true) (kinkLeft b) := by
  obtain ⟨U, hU, hiso⟩ := exists_isActOriented_turn_kink b
  obtain ⟨U', hU', hiso'⟩ := exists_isActOriented_turn_strand
  have h1 : OrientedTangleDiagram.RMove U U' :=
    .act_of_isActOriented (turn true) (fun _ => OrientedTangleDiagram.kink (!b) false)
      (fun _ => OrientedTangleDiagram.strand false) 0 U U' hU hU' (.r1 (!b) false)
      fun j hj => absurd (Subsingleton.elim j 0) hj
  have h2 : OrientedTangleDiagram.RMove (OrientedTangleDiagram.strand true) (kinkLeft b) :=
    (h1.relabel hiso').symm.relabel hiso
  exact ⟨h2.symm, h2⟩

/-- The second move with the other strand on top is a move: it is the second move performed in
a disk turned by a half turn. -/
theorem rMove_bigonUnder :
    OrientedTangleDiagram.RMove bigonUnder (OrientedTangleDiagram.parallel true true) := by
  obtain ⟨U, hU, hiso⟩ := exists_isActOriented_turn4_bigon
  obtain ⟨U', hU', hiso'⟩ := exists_isActOriented_turn4_parallel
  have h1 : OrientedTangleDiagram.RMove U U' :=
    .act_of_isActOriented turn4 (fun _ => OrientedTangleDiagram.bigon false false)
      (fun _ => OrientedTangleDiagram.parallel false false) 0 U U' hU hU' (.r2 false false)
      fun j hj => absurd (Subsingleton.elim j 0) hj
  exact ((h1.relabel hiso').symm.relabel hiso).symm

/-- A single move changes the number of crossings, except in a diagram with at least three
crossings. -/
theorem rMove_numCrossings {s : List Bool} {T T' : OrientedTangleDiagram s}
    (h : OrientedTangleDiagram.RMove T T') :
    T.numCrossings ≠ T'.numCrossings ∨ 3 ≤ T.numCrossings := by
  have h1 := rMove_numNegative h
  have h2 := numNegative_add_numPositive T
  have h3 := numNegative_add_numPositive T'
  omega

/-- A single move changes the sum of the signs of the crossings by at most one: the first move
removes or creates one crossing, the second removes or creates two crossings of opposite signs,
and the third keeps the signs. -/
theorem rMove_sum_sign {s : List Bool} {T T' : OrientedTangleDiagram s}
    (h : OrientedTangleDiagram.RMove T T') :
    ∑ x, T.sign x ≤ ∑ x, T'.sign x + 1 ∧ ∑ x, T'.sign x ≤ ∑ x, T.sign x + 1 := by
  have h1 := rMove_numNegative h
  rw [sum_sign, sum_sign]
  omega

/-- Diagrams that are not related by a single move: a strand and itself; two curls; a crossing
and the crossing with the other strand on top; the Hopf link and the Hopf link with one of its
closed curves reversed; the right-handed and the left-handed trefoil; the trefoil and the closed
curve without crossings. -/
theorem not_rMove_examples (a b b' : Bool) :
    ¬ OrientedTangleDiagram.RMove (OrientedTangleDiagram.strand a)
      (OrientedTangleDiagram.strand a) ∧
    ¬ OrientedTangleDiagram.RMove (OrientedTangleDiagram.kink b a)
      (OrientedTangleDiagram.kink b' a) ∧
    ¬ OrientedTangleDiagram.RMove (crossing true true true) (crossing false true true) ∧
    ¬ OrientedTangleDiagram.RMove hopf hopfRev ∧
    ¬ OrientedTangleDiagram.RMove (trefoil true) (trefoil false) ∧
    ¬ OrientedTangleDiagram.RMove (trefoil b) (circle b') := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h1 := rMove_numCrossings h
    have h2 : (OrientedTangleDiagram.strand a).numCrossings = 0 := rfl
    omega
  · have h1 := rMove_numCrossings h
    have h2 : (OrientedTangleDiagram.kink b a).numCrossings = 1 := rfl
    have h3 : (OrientedTangleDiagram.kink b' a).numCrossings = 1 := rfl
    omega
  · exact absurd (rMove_numCrossings h) (by decide)
  · exact absurd (rMove_numCrossings h) (by decide)
  · have h1 := rMove_numNegative h
    have h2 := trefoil_values
    omega
  · have h1 := rMove_numNegative h
    have h2 := numNegative_add_numPositive (trefoil b)
    have h3 := numNegative_add_numPositive (circle b')
    have h4 : (trefoil b).numCrossings = 3 := rfl
    have h5 : (circle b').numCrossings = 0 := rfl
    omega

/-- Two moves are not one move: two curls in the two holes on a strand and two strands in these
holes are not related by a single move, although the diagrams in both holes are related by a
move; the two composite diagrams draw the same oriented tangle. -/
theorem not_rMove_twoKinks {U U' : OrientedTangleDiagram [true, false]}
    (hU : IsComposite twoHoles (fun _ => OrientedTangleDiagram.kink true true) U)
    (hU' : IsComposite twoHoles (fun _ => OrientedTangleDiagram.strand true) U') :
    ¬ OrientedTangleDiagram.RMove U U' ∧ OrientedTangle.mk U = OrientedTangle.mk U' := by
  have hU := hU.isActOriented
  have hU' := hU'.isActOriented
  refine ⟨fun h => ?_, OrientedTangle.mk_eq_of_isActOriented hU hU'
    fun _ => Quot.sound (Or.inr (.r1 true true))⟩
  have h1 := rMove_numNegative h
  have h2 := (isActOriented_numNegative hU).1
  have h3 := (isActOriented_numNegative hU').1
  have h4 := (isActOriented_numNegative hU).2
  have h5 := (isActOriented_numNegative hU').2
  have h6 := (numNegative_values true true).2.1
  have h7 := (numNegative_values true true).1
  have h8 := (numPositive_values true true).2.1
  have h9 := (numPositive_values true true).1
  rw [Fin.sum_univ_two] at h2 h3 h4 h5
  omega

/-- The records of these two diagrams: the strand with two curls is not related to the strand by
a single move, in either direction. -/
theorem not_rMove_twoKinks_strand :
    ¬ OrientedTangleDiagram.RMove twoKinks (OrientedTangleDiagram.strand true) ∧
    ¬ OrientedTangleDiagram.RMove (OrientedTangleDiagram.strand true) twoKinks := by
  have h0 : twoKinks.numNegative = 2 := by decide
  have h7 := (numNegative_values true true).1
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := rMove_numNegative h
    omega
  · have h1 := rMove_numNegative h
    omega

/-- A move changes neither the ends that the strands join nor the number of closed strands. -/
theorem rMove_strandPair {s : List Bool} {T T' : OrientedTangleDiagram s}
    (h : OrientedTangleDiagram.RMove T T') :
    T.toTangleDiagram.strandPair = T'.toTangleDiagram.strandPair ∧
      T.toTangleDiagram.numClosed = T'.toTangleDiagram.numClosed :=
  h.strandPair_eq

/-! ### Oriented tangles -/

/-- Two diagrams draw the same oriented tangle iff one is obtained from the other by a finite
sequence of moves, of moves performed backwards and of changes of the record. -/
theorem mk_eq_mk_iff {s : List Bool} (T T' : OrientedTangleDiagram s) :
    OrientedTangle.mk T = OrientedTangle.mk T' ↔
      Relation.EqvGen (fun T T' : OrientedTangleDiagram s =>
        T.Iso T' ∨ OrientedTangleDiagram.RMove T T') T T' :=
  orientedTangle_eq_iff T T'

/-- A strand with a curl and the strand draw the same oriented tangle, and so does the strand
with a curl on its other side. -/
theorem orientedTangle_kink (b a : Bool) :
    OrientedTangle.mk (OrientedTangleDiagram.kink b a) =
      OrientedTangle.mk (OrientedTangleDiagram.strand a) ∧
    OrientedTangle.mk (kinkLeft b) = OrientedTangle.mk (OrientedTangleDiagram.strand true) :=
  ⟨Quot.sound (Or.inr (.r1 b a)), Quot.sound (Or.inr (rMove_kinkLeft b).1)⟩

/-- Every oriented tangle is drawn by a diagram. -/
theorem orientedTangle_exists_mk {s : List Bool} (x : OrientedTangle s) :
    ∃ T : OrientedTangleDiagram s, OrientedTangle.mk T = x :=
  Quot.exists_rep x

/-- Placing diagrams into the holes of an oriented planar arc diagram is compatible with the
moves: the composite diagram has a record, and if the diagrams in the holes draw the same
oriented tangles, so do the composite diagrams, whichever records of them are taken. -/
theorem orientedTangle_composite {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}
    (D : OrientedPlanarArcCode (Fin d) ss s) (T T' : ∀ i, OrientedTangleDiagram (ss i)) :
    (∃ U, IsComposite D T U) ∧
    ∀ U U', (∀ i, OrientedTangle.mk (T i) = OrientedTangle.mk (T' i)) → IsComposite D T U →
      IsComposite D T' U' → OrientedTangle.mk U = OrientedTangle.mk U' := by
  refine ⟨?_, fun U U' h hU hU' =>
    OrientedTangle.mk_eq_of_isActOriented hU.isActOriented hU'.isActOriented h⟩
  obtain ⟨m, J, hJ⟩ := D.exists_isRegionGluing T
  exact ⟨_, m, J, (Fintype.equivFin _).symm, hJ, rfl⟩

/-- The radial diagrams act as identities on oriented tangles: a diagram placed into the hole of
a radial diagram draws the same oriented tangle, whichever record of the composite diagram is
taken. -/
theorem orientedTangle_radial {s : List Bool} {R : OrientedPlanarArcCode (Fin 1) (fun _ => s) s}
    (hR : R.toPlanarArcCode.toArcDiagram = ArcDiagram.radial s.length)
    {T U : OrientedTangleDiagram s} (hU : IsComposite R (fun _ => T) U) :
    OrientedTangle.mk U = OrientedTangle.mk T :=
  orientedTangle_iso (hU.isActOriented.radial hR)

/-- Placing diagrams into holes is associative on oriented tangles: if `F` is a record of the
planar arc diagram obtained by placing the planar arc diagrams with the records `E i` into the
holes of `D`, then the diagrams `T i j` placed into the holes of `F` draw the same oriented
tangle as the diagrams `V i`, obtained by placing the `T i j` into the holes of `E i`, placed
into the holes of `D`. -/
theorem orientedTangle_assoc {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}
    {D : OrientedPlanarArcCode (Fin d) ss s} {e : Fin d → ℕ}
    {ts : ∀ i, Fin (e i) → List Bool} {E : ∀ i, OrientedPlanarArcCode (Fin (e i)) (ts i) (ss i)}
    {F : OrientedPlanarArcCode (Fin (∑ i, e i))
      (fun c => ts (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) s}
    (hF : D.IsSubst E finSigmaFinEquiv F) {T : ∀ i j, OrientedTangleDiagram (ts i j)}
    {V : ∀ i, OrientedTangleDiagram (ss i)} {U W : OrientedTangleDiagram s}
    (hV : ∀ i, IsComposite (E i) (T i) (V i)) (hU : IsComposite D V U)
    (hW : IsComposite F (fun c => T (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) W) :
    OrientedTangle.mk W = OrientedTangle.mk U :=
  orientedTangle_iso (OrientedPlanarArcCode.IsActOriented.assoc hF
    (fun i => (hV i).isActOriented) hU.isActOriented hW.isActOriented)

/-- The strand with two curls draws the same oriented tangle as the strand. -/
theorem orientedTangle_twoKinks :
    OrientedTangle.mk twoKinks = OrientedTangle.mk (OrientedTangleDiagram.strand true) := by
  obtain ⟨U, hU, hiso⟩ := exists_isActOriented_twoHoles_kink
  obtain ⟨U', hU', hiso'⟩ := exists_isActOriented_twoHoles_strand
  exact ((orientedTangle_iso hiso).symm.trans (OrientedTangle.mk_eq_of_isActOriented hU hU'
    fun _ => Quot.sound (Or.inr (.r1 true true)))).trans (orientedTangle_iso hiso')

/-- The picture of the second move with either strand on top draws the same oriented tangle as
two parallel strands. -/
theorem orientedTangle_bigon :
    OrientedTangle.mk (OrientedTangleDiagram.bigon true true) =
      OrientedTangle.mk (OrientedTangleDiagram.parallel true true) ∧
    OrientedTangle.mk bigonUnder = OrientedTangle.mk (OrientedTangleDiagram.parallel true true) :=
  ⟨Quot.sound (Or.inr (.r2 true true)), Quot.sound (Or.inr rMove_bigonUnder)⟩

/-- The ends joined by the strands and the number of closed strands of the oriented tangle drawn
by a diagram are those of the diagram. -/
theorem strandPair_mk {s : List Bool} (T : OrientedTangleDiagram s) :
    (OrientedTangle.mk T).strandPair = T.toTangleDiagram.strandPair ∧
      (OrientedTangle.mk T).numClosed = T.toTangleDiagram.numClosed :=
  ⟨rfl, rfl⟩

set_option maxRecDepth 100000 in
/-- Oriented tangles are told apart by the ends that their strands join: two strands that cross
once do not draw the tangle of two parallel strands, whichever strand is on top. -/
theorem orientedTangle_crossing_ne (o : Bool) :
    OrientedTangle.mk (crossing o true true) ≠
      OrientedTangle.mk (OrientedTangleDiagram.parallel true true) := fun h => by
  have h1 : ∀ o, (crossing o true true).toTangleDiagram.strandPair (0 : Fin 4) = (2 : Fin 4) := by
    decide +kernel
  have h2 : (OrientedTangleDiagram.parallel true true).toTangleDiagram.strandPair (0 : Fin 4) =
      (3 : Fin 4) := by
    decide +kernel
  have h3 := congrArg (fun x : OrientedTangle [true, true, false, false] =>
    x.strandPair (0 : Fin 4)) h
  simp only [(strandPair_mk _).1] at h3
  rw [h1, h2] at h3
  exact absurd h3 (by decide)

set_option maxRecDepth 100000 in
/-- Oriented tangles are told apart by the number of their closed strands: the Hopf link is
neither the trefoil nor the closed curve without crossings. -/
theorem orientedTangle_hopf_ne (b : Bool) :
    OrientedTangle.mk hopf ≠ OrientedTangle.mk (trefoil b) ∧
    OrientedTangle.mk hopf ≠ OrientedTangle.mk (circle b) := by
  have h1 : hopf.toTangleDiagram.numClosed = 2 := by decide +kernel
  have h2 : ∀ b, (trefoil b).toTangleDiagram.numClosed = 1 := by decide +kernel
  have h3 : ∀ b, (circle b).toTangleDiagram.numClosed = 1 := by decide +kernel
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h4 := congrArg OrientedTangle.numClosed h
    rw [(strandPair_mk _).2, (strandPair_mk _).2, h1, h2] at h4
    exact absurd h4 (by decide)
  · have h4 := congrArg OrientedTangle.numClosed h
    rw [(strandPair_mk _).2, (strandPair_mk _).2, h1, h3] at h4
    exact absurd h4 (by decide)

/-- Two strands hooked into each other: the two strands of the picture of the second move,
`BarNatan.TangleDiagram.bigon`, with the second crossing changed, so that the strand between the
ends `0` and `3` passes over the other strand at the first crossing and under it at the
second. -/
def clasp (a c : Bool) : OrientedTangleDiagram [a, c, !c, !a] where
  toTangleDiagram := TangleDiagram.ofTable 4 2 ![4, 5, 10, 11, 0, 1, 9, 8, 7, 6, 2, 3]
    ![false, false] 5 ![0, 1, 2, 3, 3, 0, 1, 4, 3, 4, 1, 2] 3
  start := OrientedTangleDiagram.tableStart 4 2 ![a, c, !c, !a, !a, !c, a, c, !c, !a, c, a]
  start_pair := by decide +revert
  start_opp := by decide +revert
  start_outer := by decide +revert
  left := Fin.elim0
  left_mem := fun l => l.elim0

/-- A colour at every marked point of a diagram with crossings, read from a list: the marked
points being numbered in one list, first the ends and then the four darts of each crossing in
turn, the point number `x` has the colour `t[x]`. -/
def tableColouring {n k : ℕ} (t : List Bool) (x : ArcEnd (Fin n) (fun _ => 4) k) : Bool :=
  t.getD (TangleDiagram.pointEquiv k n x) false

/-- Oriented tangles are told apart by the linking number of their strands, when the strands
join the same ends: a single crossing with one strand on top does not draw the tangle of the
crossing with the other strand on top, however the strands are directed. -/
theorem orientedTangle_crossing_ne_crossing (a c : Bool) :
    OrientedTangle.mk (crossing false a c) ≠ OrientedTangle.mk (crossing true a c) ∧
    (∀ q : Fin 4, (crossing false a c).toTangleDiagram.strandPair q =
      (crossing true a c).toTangleDiagram.strandPair q) := by
  have hκ : ∀ o a c : Bool, (crossing o a c).IsStrandColouring
      (tableColouring [false, true, false, true, false, true, false, true]) := by
    unfold OrientedTangleDiagram.IsStrandColouring
    decide +kernel
  have m1 : ∀ a c : Bool, (crossing false a c).mixedSign
      (tableColouring [false, true, false, true, false, true, false, true]) =
        (crossing false a c).sign (0 : Fin 1) := by
    decide +kernel
  have e : ∀ o a c : Bool, (crossing o a c).arcs.pair (Sum.inl (0 : Fin 4)) =
      Sum.inr ⟨(0 : Fin 1), (0 : Fin 4)⟩ ∧ (crossing o a c).arcs.pair (Sum.inl (1 : Fin 4)) =
      Sum.inr ⟨(0 : Fin 1), (1 : Fin 4)⟩ := by
    decide +kernel
  have hs : ∀ a c : Bool, (crossing true a c).sign (0 : Fin 1) ≠
      (crossing false a c).sign (0 : Fin 1) := by
    decide
  refine ⟨fun h => ?_, by revert a c; decide +kernel⟩
  obtain ⟨κ', hκ', hq, h1⟩ := OrientedTangle.exists_isStrandColouring_of_mk_eq h (hκ false a c)
  have h0 : κ' (Sum.inr ⟨(0 : Fin 1), (0 : Fin 4)⟩) ≠ κ' (Sum.inr ⟨(0 : Fin 1), (1 : Fin 4)⟩) := by
    rw [← (e true a c).1, ← (e true a c).2, hκ'.1, hκ'.1, hq, hq]
    exact Bool.false_ne_true
  have h2 : (crossing true a c).mixedSign κ' = (crossing true a c).sign (0 : Fin 1) :=
    (Fin.sum_univ_one _).trans (if_neg h0)
  rw [h2, m1] at h1
  exact hs a c h1

/-- A single crossing placed into the hole of a planar arc diagram: in the disk turned by a half
turn, the crossing whose strands are directed towards the ends `0` and `1` draws the oriented
tangle of the crossing whose strands are directed away from the ends `0` and `1`, with the same
strand on top, and not that of the crossing with the other strand on top, whichever record of
the composite diagram is taken. -/
theorem orientedTangle_turn4_crossing (o : Bool)
    {U : OrientedTangleDiagram [true, true, false, false]}
    (hU : IsComposite turn4 (fun _ => crossing o false false) U) :
    OrientedTangle.mk U = OrientedTangle.mk (crossing o true true) ∧
    OrientedTangle.mk U ≠ OrientedTangle.mk (crossing (!o) true true) := by
  obtain ⟨U₀, hU₀, hiso⟩ := exists_isActOriented_turn4_crossing o
  have h1 : OrientedTangle.mk U = OrientedTangle.mk (crossing o true true) :=
    (orientedTangle_iso (isActOriented_iso hU.isActOriented hU₀)).trans (orientedTangle_iso hiso)
  refine ⟨h1, fun h2 => ?_⟩
  have h3 := (orientedTangle_crossing_ne_crossing true true).1
  cases o
  · exact h3 (h1.symm.trans h2)
  · exact h3 (h2.symm.trans h1)

set_option maxRecDepth 100000 in
/-- Two strands hooked into each other do not draw the tangle of two parallel strands, although
their strands join the same ends: the two crossings of the clasp have the same sign, those of
the picture of the second move have opposite signs. -/
theorem orientedTangle_clasp_ne (a c : Bool) :
    OrientedTangle.mk (clasp a c) ≠ OrientedTangle.mk (OrientedTangleDiagram.parallel a c) ∧
    (∀ q : Fin 4, (clasp a c).toTangleDiagram.strandPair q =
      (OrientedTangleDiagram.parallel a c).toTangleDiagram.strandPair q) ∧
    (clasp a c).sign (0 : Fin 2) = (clasp a c).sign (1 : Fin 2) := by
  have hκ : ∀ a c : Bool, (clasp a c).IsStrandColouring (tableColouring
      [true, false, false, true, true, false, true, false, false, true, false, true]) := by
    unfold OrientedTangleDiagram.IsStrandColouring
    decide +kernel
  have m1 : ∀ a c : Bool, (clasp a c).mixedSign (tableColouring
      [true, false, false, true, true, false, true, false, false, true, false, true]) ≠ 0 := by
    decide +kernel
  refine ⟨fun h => ?_, by revert a c; decide +kernel, by revert a c; decide⟩
  obtain ⟨κ', -, -, h1⟩ := OrientedTangle.exists_isStrandColouring_of_mk_eq h (hκ a c)
  exact m1 a c (h1.symm.trans (Finset.sum_eq_zero fun x _ => x.elim0))

set_option maxRecDepth 100000 in
/-- Two crossings in both of which the strand through the darts `0` and `2` passes over, placed
into the two holes of `bigonOutside`, give a record of two strands hooked into each other. -/
theorem exists_isActOriented_bigonOutside_clasp :
    ∃ U, bigonOutside.IsActOriented (fun _ => crossing false true true) U ∧
      U.Iso (clasp true true) := by
  refine ⟨_, ⟨.mk (planarCode TangleDiagram.bigon) Fin.elim0 (fun l => l.elim0) (by decide),
    ⟨ArcDiagram.ext (by decide) (by decide),
      Sum.elim (fun a : Fin 5 => a)
        (fun y => match y with
          | ⟨0, r⟩ => (![0, 1, 4, 3] : Fin 4 → Fin 5) r
          | ⟨1, r⟩ => (![4, 1, 2, 3] : Fin 4 → Fin 5) r), ?_, ?_⟩, rfl⟩,
    Equiv.refl (Fin 2), fun _ => 0, Equiv.refl (Fin 0), Equiv.refl (Fin 5), ?_⟩
  · refine ⟨fun r : Fin 5 => ⟨Sum.inl r, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      decide +kernel
  · unfold OrientedPlanarArcCode.IsLeftGluing
    decide +kernel
  · decide +kernel

/-- A diagram is obtained by placing its crossings into the holes of the planar arc diagram that
it is outside small disks around them.  The two crossings of the picture of the second move,
placed into the two holes of `bigonOutside`, draw the oriented tangle of that picture, which is
the tangle of two parallel strands; when the second crossing is changed, they draw the tangle of
two strands hooked into each other, which is a different one; whichever records of the composite
diagrams are taken. -/
theorem orientedTangle_bigonOutside {U U' : OrientedTangleDiagram [true, true, false, false]}
    (hU : IsComposite bigonOutside ![crossing false true true, crossing true true true] U)
    (hU' : IsComposite bigonOutside (fun _ => crossing false true true) U') :
    OrientedTangle.mk U = OrientedTangle.mk (OrientedTangleDiagram.bigon true true) ∧
    OrientedTangle.mk U = OrientedTangle.mk (OrientedTangleDiagram.parallel true true) ∧
    OrientedTangle.mk U' = OrientedTangle.mk (clasp true true) ∧
    OrientedTangle.mk U' ≠ OrientedTangle.mk U := by
  obtain ⟨U₀, hU₀, hiso⟩ := exists_isActOriented_bigonOutside
  obtain ⟨U₁, hU₁, hiso'⟩ := exists_isActOriented_bigonOutside_clasp
  have h1 : OrientedTangle.mk U = OrientedTangle.mk (OrientedTangleDiagram.bigon true true) :=
    (orientedTangle_iso (isActOriented_iso hU.isActOriented hU₀)).trans (orientedTangle_iso hiso)
  have h2 : OrientedTangle.mk U' = OrientedTangle.mk (clasp true true) :=
    (orientedTangle_iso (isActOriented_iso hU'.isActOriented hU₁)).trans (orientedTangle_iso hiso')
  have h3 := h1.trans orientedTangle_bigon.1
  exact ⟨h1, h3, h2, fun h => (orientedTangle_clasp_ne true true).1 (h2.symm.trans (h.trans h3))⟩

set_option maxRecDepth 100000 in
/-- The Hopf link, the Hopf link with one closed curve reversed and two closed curves without
crossings side by side draw three different oriented tangles, although each has two closed
strands: the linking numbers of the two closed strands are `1`, `-1` and `0`. -/
theorem orientedTangle_hopf_ne_hopfRev :
    OrientedTangle.mk hopf ≠ OrientedTangle.mk hopfRev ∧
    OrientedTangle.mk hopf ≠ OrientedTangle.mk (circles false) ∧
    OrientedTangle.mk hopfRev ≠ OrientedTangle.mk (circles false) ∧
    hopf.toTangleDiagram.numClosed = 2 ∧ (circles false).toTangleDiagram.numClosed = 2 := by
  have hκ : hopf.IsStrandColouring
      (tableColouring [false, true, false, true, false, true, false, true]) := by
    unfold OrientedTangleDiagram.IsStrandColouring
    decide +kernel
  have hκ' : hopfRev.IsStrandColouring
      (tableColouring [false, true, false, true, false, true, false, true]) := by
    unfold OrientedTangleDiagram.IsStrandColouring
    decide +kernel
  have m1 : hopf.mixedSign
      (tableColouring [false, true, false, true, false, true, false, true]) = 2 := by
    decide +kernel
  have m2 : hopfRev.mixedSign
      (tableColouring [false, true, false, true, false, true, false, true]) = -2 := by
    decide +kernel
  have s2 : ∀ x : Fin hopfRev.numCrossings, hopfRev.sign x = -1 := by decide
  have p2 : ∀ κ, hopfRev.mixedSign κ ≤ 0 := fun κ => Finset.sum_nonpos fun x _ => by
    split_ifs
    · exact le_rfl
    · rw [s2]
      decide
  have p3 : ∀ κ, (circles false).mixedSign κ = 0 := fun κ =>
    Finset.sum_eq_zero fun x _ => x.elim0
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, by decide +kernel, by decide +kernel⟩
  · obtain ⟨κ', -, -, h1⟩ := OrientedTangle.exists_isStrandColouring_of_mk_eq h hκ
    have h2 := p2 κ'
    rw [h1, m1] at h2
    exact absurd h2 (by decide)
  · obtain ⟨κ', -, -, h1⟩ := OrientedTangle.exists_isStrandColouring_of_mk_eq h hκ
    rw [p3, m1] at h1
    exact absurd h1 (by decide)
  · obtain ⟨κ', -, -, h1⟩ := OrientedTangle.exists_isStrandColouring_of_mk_eq h hκ'
    rw [p3, m2] at h1
    exact absurd h1 (by decide)

end BarNatan.OrientedTangleSanity
