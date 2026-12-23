/-
The space that plaquette curves cellulate.
-/
import Canon.LatticeConjectures.PlaquetteCurves
import Canon.Lemmas.LatticeConjectures.WalkerWang.Surface.Weight
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Constructions
import Mathlib.Data.Real.Basic

/-!
# The space cellulated by plaquette curves

The barycentric subdivision of a cellulation has one tetrahedron for each flag: a vertex of the
resolved one-skeleton, an edge at it, a passage of a two-cell along the edge and a three-cell on a
side of it. Such a flag is a point of a curve on the middle of an edge, seen from a hexagon, with
one of the two sides of the curve there. A two-cell that runs several times along an edge gives
flags for each passage, so the cellulation need not be regular.

## Main definitions

* `LatticeConjectures.PlaquetteCurves.Flag`: the flags.
* `LatticeConjectures.PlaquetteCurves.cellulatedSpace`: the space glued from their tetrahedra.
* `LatticeConjectures.PlaquetteCurves.toCellulatedSpace`: the point with given coordinates.
-/

open CombinatorialMapB

namespace LatticeConjectures

universe u

variable {D : Type u} {V E F : Type*} [Finite D] [DecidableEq D]
  {Γ : CombinatorialMapB D V E F} {P : Type*}

namespace PlaquetteCurves

variable (L : PlaquetteCurves Γ P)

/-- The flags: a point of a curve on the middle of an edge as seen from the hexagon at one of
its ends, and the side after it (`true`) or before it (`false`), counted counterclockwise. -/
abbrev Flag : Type u :=
  {x : Γ.SidePoint L.mid L.corner // x.2.1 = false} × Bool

/-- The other flag with the same edge, two-cell and three-cell: at the other end of the edge,
where the two sides change places. -/
def otherEnd : L.Flag → L.Flag
  | (⟨⟨d, false, top, i⟩, _⟩, side) => (⟨joinPoint ⟨d, false, top, i⟩, rfl⟩, !side)
  | (⟨⟨_, true, _, _⟩, h⟩, _) => nomatch h

/-- From the middle of an edge a curve comes to a middle of an edge again. -/
theorem exists_next_mid (f : L.Flag) : ∃ k, (L.next^[k + 1] f.1.1).2.1 = false := by
  have hinj : Function.Injective L.next := fun x y h =>
    L.chord.injective (Function.LeftInverse.injective joinPoint_joinPoint h)
  obtain ⟨n, hn, hper⟩ := hinj.mem_periodicPts f.1.1
  exact ⟨n - 1, by rw [Nat.sub_add_cancel hn, hper.eq]; exact f.1.2⟩

/-- The other flag with the same vertex, two-cell and three-cell: along the curve, across any
corners, to the next middle of an edge. The sides change places along each chord. -/
def otherEdge (f : L.Flag) : L.Flag :=
  (⟨L.chord (L.next^[Nat.find (L.exists_next_mid f)] f.1.1), by
      have h := Nat.find_spec (L.exists_next_mid f)
      rwa [Function.iterate_succ_apply', next, joinPoint_side] at h⟩,
    not^[Nat.find (L.exists_next_mid f) + 1] f.2)

/-- The other flag with the same vertex, edge and three-cell: the neighbouring point on the
circle round the edge, which runs counterclockwise on either sheet and passes from the last
point of one sheet to the last of the other and from the first to the first. -/
def otherCell : L.Flag → L.Flag
  | (⟨⟨d, false, top, i⟩, _⟩, true) =>
    if h : (i : ℕ) + 1 < L.mid (Γ.edge d) top then
      (⟨⟨d, false, top, ⟨i + 1, h⟩⟩, rfl⟩, false)
    else if h' : 0 < L.mid (Γ.edge d) (!top) then
      (⟨⟨d, false, !top, ⟨L.mid (Γ.edge d) (!top) - 1, Nat.sub_lt h' Nat.one_pos⟩⟩, rfl⟩, true)
    else (⟨⟨d, false, top, ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩⟩, rfl⟩, false)
  | (⟨⟨d, false, top, i⟩, _⟩, false) =>
    if 0 < (i : ℕ) then
      (⟨⟨d, false, top, ⟨i - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩⟩, rfl⟩, true)
    else if h' : 0 < L.mid (Γ.edge d) (!top) then
      (⟨⟨d, false, !top, ⟨0, h'⟩⟩, rfl⟩, false)
    else
      (⟨⟨d, false, top, ⟨L.mid (Γ.edge d) top - 1,
        Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt) Nat.one_pos⟩⟩, rfl⟩, true)
  | (⟨⟨_, true, _, _⟩, h⟩, _) => nomatch h

/-- The four changes of a flag: of its vertex, its edge, its two-cell and its three-cell. -/
def change : Fin 4 → L.Flag → L.Flag :=
  ![L.otherEnd, L.otherEdge, L.otherCell, fun f => (f.1, !f.2)]

/-- Two flags at middles of edges are equal when dart, sheet, number and side agree. -/
theorem flag_ext {d d' : D} {top top' side side' : Bool}
    {i : Fin (Γ.sidePoints L.mid L.corner d false top)}
    {i' : Fin (Γ.sidePoints L.mid L.corner d' false top')} (hd : d = d') (ht : top = top')
    (hi : (i : ℕ) = i') (hs : side = side') :
    ((⟨⟨d, false, top, i⟩, rfl⟩, side) : L.Flag) = (⟨⟨d', false, top', i'⟩, rfl⟩, side') := by
  subst hd ht hs
  rw [Fin.ext hi]

/-- The change of the edge follows the curve to the next middle of an edge. -/
theorem otherEdge_eq (f : L.Flag) {k : ℕ} (hk : ∀ j, j < k → (L.next^[j + 1] f.1.1).2.1 = true)
    (hend : (L.next^[k + 1] f.1.1).2.1 = false) :
    L.otherEdge f = (⟨L.chord (L.next^[k] f.1.1), by
      rwa [Function.iterate_succ_apply', next, joinPoint_side] at hend⟩, not^[k + 1] f.2) := by
  obtain rfl : Nat.find (L.exists_next_mid f) = k :=
    (Nat.find_eq_iff _).2 ⟨hend, fun j hj h => Bool.false_ne_true (h.symm.trans (hk j hj))⟩
  rfl

/-- Every curve comes to a middle of an edge again, after any corners. -/
theorem exists_next_middle (f : L.Flag) :
    ∃ k, (∀ j, j < k → (L.next^[j + 1] f.1.1).2.1 = true) ∧
      (L.next^[k + 1] f.1.1).2.1 = false :=
  ⟨Nat.find (L.exists_next_mid f), fun _ hj => by simpa using Nat.find_min _ hj,
    Nat.find_spec (L.exists_next_mid f)⟩

/-- Where the curve continues: from the other end of a chord it comes back along the curve. -/
theorem iterate_next_chord (x : Γ.SidePoint L.mid L.corner) :
    ∀ k j, j ≤ k → L.next^[j] (L.chord (L.next^[k] x)) = L.chord (L.next^[k - j] x)
  | k, 0, _ => rfl
  | k, j + 1, hj => by
    rw [Function.iterate_succ_apply', iterate_next_chord x k j (by omega),
      show k - j = (k - (j + 1)) + 1 by omega, Function.iterate_succ_apply']
    simp only [next, L.chord_chord, joinPoint_joinPoint]

/-- The change of the edge is an involution. -/
theorem involutive_otherEdge : Function.Involutive L.otherEdge := by
  intro f
  obtain ⟨k, hk, hend⟩ := L.exists_next_middle f
  rw [L.otherEdge_eq f hk hend]
  have hk' : ∀ j, j < k → (L.next^[j + 1] (L.chord (L.next^[k] f.1.1))).2.1 = true := by
    intro j hj
    rw [L.iterate_next_chord _ k (j + 1) hj]
    have := hk (k - (j + 1)) (by omega)
    rwa [Function.iterate_succ_apply', next, joinPoint_side] at this
  have hend' : (L.next^[k + 1] (L.chord (L.next^[k] f.1.1))).2.1 = false := by
    rw [Function.iterate_succ_apply', L.iterate_next_chord _ k k le_rfl, Nat.sub_self,
      Function.iterate_zero_apply, next, L.chord_chord, joinPoint_side]
    exact f.1.2
  rw [L.otherEdge_eq _ hk' hend']
  have hside : ∀ (m : ℕ) (b : Bool), not^[m] (not^[m] b) = b := fun m b => by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply', Bool.not_not, ih]
  refine Prod.ext (Subtype.ext ?_) (hside _ _)
  change L.chord (L.next^[k] (L.chord (L.next^[k] f.1.1))) = f.1.1
  rw [L.iterate_next_chord _ k k le_rfl, Nat.sub_self, Function.iterate_zero_apply, L.chord_chord]

/-- The change of the edge has no fixed point. -/
theorem otherEdge_ne (f : L.Flag) : L.otherEdge f ≠ f := by
  obtain ⟨k, hk, hend⟩ := L.exists_next_middle f
  rw [L.otherEdge_eq f hk hend]
  intro h
  refine L.isCurveFamily.iterate_ne_chord k f.1.1 ((L.chord_chord _).symm.trans ?_)
  exact congrArg L.chord (congrArg (fun g : L.Flag => g.1.1) h)

/-- The change of the two-cell is an involution. -/
theorem involutive_otherCell : Function.Involutive L.otherCell
  | (⟨⟨d, false, top, i⟩, _⟩, true) => by
    have hi : (i : ℕ) < L.mid (Γ.edge d) top := i.isLt
    simp only [otherCell]
    split_ifs with h h'
    · simp only
      rw [if_pos (Nat.succ_pos _)]
      exact L.flag_ext rfl (by simp) (by simp) rfl
    · simp only [Bool.not_not]
      rw [dif_neg (by omega), dif_pos (by omega : 0 < L.mid (Γ.edge d) top)]
      exact L.flag_ext rfl (by simp) (by simp only; omega) rfl
    · simp only
      rw [if_neg (lt_irrefl 0), dif_neg h']
      exact L.flag_ext rfl (by simp) (by simp only; omega) rfl
  | (⟨⟨d, false, top, i⟩, _⟩, false) => by
    have hi : (i : ℕ) < L.mid (Γ.edge d) top := i.isLt
    simp only [otherCell]
    split_ifs with h h'
    · simp only
      rw [dif_pos (by omega : (i : ℕ) - 1 + 1 < L.mid (Γ.edge d) top)]
      exact L.flag_ext rfl (by simp) (by simp only; omega) rfl
    · simp only [Bool.not_not]
      rw [if_neg (lt_irrefl 0), dif_pos (by omega : 0 < L.mid (Γ.edge d) top)]
      exact L.flag_ext rfl (by simp) (by simp only; omega) rfl
    · simp only
      rw [dif_neg (by omega), dif_neg h']
      exact L.flag_ext rfl (by simp) (by simp only; omega) rfl
  | (⟨⟨_, true, _, _⟩, h⟩, _) => nomatch h

/-- The change of the two-cell has no fixed point. -/
theorem otherCell_ne : ∀ f : L.Flag, L.otherCell f ≠ f
  | (⟨⟨d, false, top, i⟩, _⟩, true) => by
    simp only [otherCell]
    split_ifs with h h' <;> intro e
    · exact Bool.false_ne_true (congrArg Prod.snd e)
    · exact Bool.not_ne_self top (congrArg (fun g : L.Flag => g.1.1.2.2.1) e)
    · exact Bool.false_ne_true (congrArg Prod.snd e)
  | (⟨⟨d, false, top, i⟩, _⟩, false) => by
    simp only [otherCell]
    split_ifs with h h' <;> intro e
    · exact Bool.false_ne_true (congrArg Prod.snd e).symm
    · exact Bool.not_ne_self top (congrArg (fun g : L.Flag => g.1.1.2.2.1) e)
    · exact Bool.false_ne_true (congrArg Prod.snd e).symm
  | (⟨⟨_, true, _, _⟩, h⟩, _) => nomatch h

/-- The four changes of a flag are involutions. -/
theorem involutive_change (k : Fin 4) : Function.Involutive (L.change k) := by
  fin_cases k
  · intro f
    change L.otherEnd (L.otherEnd f) = f
    obtain ⟨⟨⟨d, c, top, i⟩, h⟩, side⟩ := f
    obtain rfl : c = false := h
    exact Prod.ext (Subtype.ext (joinPoint_joinPoint ⟨d, false, top, i⟩)) (by cases side <;> rfl)
  · exact L.involutive_otherEdge
  · exact L.involutive_otherCell
  · intro f
    exact Prod.ext rfl (Bool.not_not _)

/-- The four changes of a flag have no fixed points. -/
theorem change_ne (k : Fin 4) (f : L.Flag) : L.change k f ≠ f := by
  fin_cases k
  · change L.otherEnd f ≠ f
    obtain ⟨⟨⟨d, c, top, i⟩, h⟩, side⟩ := f
    obtain rfl : c = false := h
    exact fun e => joinPoint_ne ⟨d, false, top, i⟩ (congrArg (fun g : L.Flag => g.1.1) e)
  · exact L.otherEdge_ne f
  · exact L.otherCell_ne f
  · exact fun e => Bool.not_ne_self f.2 (congrArg Prod.snd e)

/-- The face pairings of the tetrahedra: for each entry `i` the change of flags in that entry
matches the facets opposite to the vertex `i` in pairs, each with a facet of a different
tetrahedron and each facet with exactly one. -/
def facePairing (i : Fin 4) :
    {σ : Equiv.Perm L.Flag // Function.Involutive σ ∧ ∀ f, σ f ≠ f} :=
  ⟨(L.involutive_change i).toPerm, L.involutive_change i, L.change_ne i⟩

/-- A face pairing is the change of flags in its entry. -/
theorem coe_facePairing (i : Fin 4) : ⇑(L.facePairing i).1 = L.change i :=
  rfl

/-- The space cellulated by plaquette curves: one tetrahedron for each flag, its vertices
standing for the barycentres of the vertex, the edge, the two-cell and the three-cell, glued to
the tetrahedron of the flag that differs in the entry `i` along the facet opposite to the
vertex `i`. This is the closed pseudo-manifold of a family of face pairings: every facet is
paired with exactly one other facet. It is a three-manifold when the curves are a cellulation.

See more: walker-wang-3-1-tqfts p.13 ; rst-traversing-three-manifold p.11
Convention: the space alone, with the quotient topology of the face pairings of the barycentric subdivision, equal coordinates glued; any cellulation by curves, dual ones included; off cellulations that pseudo-manifold only, possibly empty or disconnected; one-sheet circles close last to first. -/
def cellulatedSpace : TopCat.{u} :=
  TopCat.of (Quot fun a b : Σ _ : L.Flag, stdSimplex ℝ (Fin 4) =>
    ∃ i, b.1 = (L.facePairing i).1 a.1 ∧ a.2 = b.2 ∧ (a.2 : Fin 4 → ℝ) i = 0)

/-- The point of the cellulated space with barycentric coordinates `t` in the tetrahedron of the
flag `f`. -/
def toCellulatedSpace (f : L.Flag) (t : stdSimplex ℝ (Fin 4)) : L.cellulatedSpace :=
  Quot.mk _ ⟨f, t⟩

end PlaquetteCurves

end LatticeConjectures
