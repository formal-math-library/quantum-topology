/-
From the strings of a network to changed, smoothed and flipped diagram codes.
-/
import Canon.Lemmas.BMWPlanar.Bridge
import Canon.Lemmas.LinkPoly.KauffmanDescent

/-!
# Changing, smoothing and flipping, on pairings of points

A diagram code that has the arcs of a state of `Canon.Lemmas.BMWPlanar.Model` follows the state
through the operations on codes that Kauffman's relation and the third Reidemeister move use:

* `PlanarAlgebraB.BMW.Model.Presents.exists_relabel_turn`: states whose pairings agree on the
  darts after turns of some boxes have codes that differ by a relabelling; a box turned by a
  quarter turn changes its flag.
* `PlanarAlgebraB.BMW.Model.Presents.switch`: changing the flag of a box changes its crossing.
* `PlanarAlgebraB.BMW.Model.Presents.resolve`: cutting the darts of a box out of the pairing in
  two pairs smooths its crossing.
* `PlanarAlgebraB.BMW.Model.Presents.conj_trianglePerm_apply_pt`: carrying the pairing along by
  the exchange of passages at a triangle (`PlanarAlgebraB.BMW.Model.trianglePerm`) gives the arcs
  of the code with the triangle flipped.
-/

namespace PlanarAlgebraB

namespace BMW

namespace Model

open Diagram

/-! ### Relabellings with quarter turns -/

/-- A relabelling with quarter turns, for any arcs `f` on the darts of the first code that the
first state has: when the boxes of two states correspond, with the same names, and the pairings
agree on their darts after turns of some boxes, a box that makes a quarter turn, one way or the
other, changing its flag and every other box keeping it, then a bijection of the crossings and
a rotation of the darts at each crossing carry the arcs `f` to the arcs of the second code, and
over strands to over strands. -/
theorem Presents.exists_relabel_turn {bn bn' : List ℕ} {fl fl' : List Bool} {S S' : St}
    {D D' : PD} (f : D.Dart → D.Dart) (hnum : D.numCrossings = bn.length)
    (hf : ∀ d : D.Dart, S.e (pt bn d) = pt bn (f d))
    (hover : ∀ d : D.Dart,
      D.isOver d = PD.overOfOdd (fun c : D.Crossing => fl.getD (c : ℕ) false) d)
    (h' : Presents bn' fl' S' D') (hnd' : bn'.Nodup)
    (σ : Fin bn.length ≃ Fin bn'.length) (hσ : ∀ c, bn'.getD (σ c) 0 = bn.getD c 0)
    (rn : ℕ → ZMod 4)
    (hfl : ∀ c, fl'.getD (σ c) false =
      (fl.getD c false != decide (rn (bn.getD c 0) = 1 ∨ rn (bn.getD c 0) = 3)))
    (he : ∀ (c : Fin bn.length) (k : ZMod 4),
      S'.e (turn rn (Pt.dart (bn.getD c 0) k)) = turn rn (S.e (Pt.dart (bn.getD c 0) k))) :
    ∃ (e : D.Crossing ≃ D'.Crossing) (r : D.Crossing → ZMod 4),
      (∀ x i, D'.edge (e x, i + r x) = (e (f (x, i)).1, (f (x, i)).2 + r (f (x, i)).1)) ∧
        ∀ x i, D'.isOver (e x, i + r x) = D.isOver (x, i) := by
  let ε : D.Crossing ≃ D'.Crossing :=
    (finCongr hnum).trans (σ.trans (finCongr h'.num.symm))
  have hε : ∀ c : D.Crossing, bn'.getD (ε c) 0 = bn.getD c 0 := fun c => hσ (finCongr hnum c)
  refine ⟨ε, fun c => rn (bn.getD c 0), fun c i => ?_, fun c i => ?_⟩
  · have h1 : S.e (Pt.dart (bn.getD (c : ℕ) 0) i) =
        Pt.dart (bn.getD ((f (c, i)).1 : ℕ) 0) (f (c, i)).2 := hf (c, i)
    have h2 := he (finCongr hnum c) i
    simp only [finCongr_apply, Fin.val_cast] at h2
    rw [h1] at h2
    apply pt_injective hnd' (le_of_eq h'.num)
    rw [← h'.apply_pt]
    simp only [pt, hε]
    exact h2
  · rw [h'.isOver, hover]
    have hfl' : fl'.getD (ε c) false =
        (fl.getD c false != decide (rn (bn.getD c 0) = 1 ∨ rn (bn.getD c 0) = 3)) :=
      hfl (finCongr hnum c)
    have key : ∀ (j r : ZMod 4) (t : Bool),
        (decide (j + r = 1 ∨ j + r = 3) == (t != decide (r = 1 ∨ r = 3))) =
          (decide (j = 1 ∨ j = 3) == t) := by decide
    simp only [PD.overOfOdd]
    rw [hfl']
    exact key i _ _

/-! ### Changing and smoothing a crossing -/

/-- **Changing a crossing.**  The code with the crossing `c` changed has the arcs of the same
state, with the flag of the box of `c` changed. -/
theorem Presents.switch {bn : List ℕ} {fl fl' : List Bool} {S : St} {D : PD}
    (h : Presents bn fl S D) (c : D.Crossing)
    (hfl : ∀ t : ℕ, fl'.getD t false = if t = c then !fl.getD t false else fl.getD t false) :
    Presents bn fl' S (LinkPoly.KauffmanDescent.switch D c) := by
  refine ⟨h.num, h.edge, h.loops, fun d => ?_⟩
  show (if d.1 = c then !D.isOver d else D.isOver d) = _
  rw [h.isOver]
  simp only [PD.overOfOdd, hfl]
  by_cases hd : d.1 = c
  · rw [if_pos hd, if_pos (congrArg Fin.val hd)]
    generalize decide (d.2 = 1 ∨ d.2 = 3) = u
    generalize fl.getD (d.1 : ℕ) false = v
    cases u <;> cases v <;> rfl
  · rw [if_neg hd, if_neg fun h' => hd (Fin.ext h')]

theorem getD_eraseIdx {α : Type*} (l : List α) (i j : ℕ) (d : α) :
    (l.eraseIdx i).getD j d = l.getD (if j < i then j else j + 1) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eraseIdx]
  split_ifs <;> rfl

/-- **Smoothing a crossing.**  The smoothing `D.resolve c b` has the arcs of the state with the
darts of the box of `c` cut out in the two pairs of the smoothing: `0` with `1` and `2` with `3`
when the flag of the box differs from `b`, and `0` with `3` and `2` with `1` when it is `b`. -/
theorem Presents.resolve {bn : List ℕ} {fl : List Bool} {S : St} {D : PD}
    (h : Presents bn fl S D) (hnd : bn.Nodup) (c : D.Crossing) (b : Bool) :
    Presents (bn.eraseIdx c) (fl.eraseIdx c)
      (cut (Pt.dart (bn.getD c 0) 2) (Pt.dart (bn.getD c 0) (if fl.getD c false = b then 1 else 3))
        (cut (Pt.dart (bn.getD c 0) 0)
          (Pt.dart (bn.getD c 0) (if fl.getD c false = b then 3 else 1)) S))
      (D.resolve c b) := by
  have hinj : Function.Injective (pt bn : D.Dart → Pt) := pt_injective hnd (le_of_eq h.num)
  have hc : (c : ℕ) < bn.length := by rw [← h.num]; exact c.2
  -- the two arcs of the smoothing
  have hs0 : D.smooth (fun _ => b) (c, 0) = (c, if fl.getD c false = b then 3 else 1) := by
    have e1 : D.isOver (c, 0) = !fl.getD c false := by
      rw [h.isOver]
      have : ¬ ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3) := by decide
      simp [PD.overOfOdd, this]
    unfold PD.smooth
    rw [e1]
    cases fl.getD (c : ℕ) false <;> cases b <;> simp <;> decide
  have hs2 : D.smooth (fun _ => b) (c, 2) = (c, if fl.getD c false = b then 1 else 3) := by
    have e1 : D.isOver (c, 2) = !fl.getD c false := by
      rw [h.isOver]
      have : ¬ ((2 : ZMod 4) = 1 ∨ (2 : ZMod 4) = 3) := by decide
      simp [PD.overOfOdd, this]
    unfold PD.smooth
    rw [e1]
    cases fl.getD (c : ℕ) false <;> cases b <;> simp <;> decide
  have e0 : ∀ k : ZMod 4, Pt.dart (bn.getD c 0) k = pt bn ((c, k) : D.Dart) := fun _ => rfl
  have h1 : ∀ d : D.Dart, detach S.e (pt bn (c, 0)) (pt bn (D.smooth (fun _ => b) (c, 0)))
      (pt bn d) = pt bn (detach D.edge (c, 0) (D.smooth (fun _ => b) (c, 0)) d) :=
    fun d => detach_map hinj h.edge _ _ d
  have h2 : ∀ d : D.Dart,
      detach (detach S.e (pt bn (c, 0)) (pt bn (D.smooth (fun _ => b) (c, 0)))) (pt bn (c, 2))
        (pt bn (D.smooth (fun _ => b) (c, 2))) (pt bn d) = pt bn (D.resolveEdge c b d) := by
    intro d
    rw [PD.resolveEdge_eq_detach]
    exact detach_map hinj h1 _ _ d
  have hname : ∀ x : (D.resolve c b).Crossing,
      (bn.eraseIdx c).getD x 0 = bn.getD (PD.skip c x) 0 := fun x => by
    rw [getD_eraseIdx]
    exact congrArg (fun n => bn.getD n 0) (PD.skip_val c x).symm
  refine ⟨?_, fun d => ?_, ?_, fun d => ?_⟩
  · show D.numCrossings - 1 = _
    rw [List.length_eraseIdx, if_pos hc, h.num]
  · show detach (detach S.e (Pt.dart (bn.getD c 0) 0)
        (Pt.dart (bn.getD c 0) (if fl.getD c false = b then 3 else 1)))
        (Pt.dart (bn.getD c 0) 2) (Pt.dart (bn.getD c 0) (if fl.getD c false = b then 1 else 3))
        (Pt.dart ((bn.eraseIdx c).getD d.1 0) d.2) = _
    rw [e0, e0, e0, e0, ← hs0, ← hs2, hname]
    have e3 := h2 (PD.skip c d.1, d.2)
    simp only [pt] at e3 ⊢
    rw [e3, hname]
    have e4 : PD.skip c ((D.resolve c b).edge d).1 = (D.resolveEdge c b (PD.skip c d.1, d.2)).1 :=
      PD.skip_unskip c _ (D.resolveEdge_fst_ne c b _ (PD.skip_ne c d.1))
    rw [e4]
    rfl
  · show D.loops + D.resolveLoops c b = S.loops +
      (if S.e (Pt.dart (bn.getD c 0) 0) =
        Pt.dart (bn.getD c 0) (if fl.getD c false = b then 3 else 1) then 1 else 0) +
      (if detach S.e (Pt.dart (bn.getD c 0) 0)
          (Pt.dart (bn.getD c 0) (if fl.getD c false = b then 3 else 1))
          (Pt.dart (bn.getD c 0) 2) =
        Pt.dart (bn.getD c 0) (if fl.getD c false = b then 1 else 3) then 1 else 0)
    rw [e0, e0, e0, e0, ← hs0, ← hs2, h.apply_pt, h1, PD.resolveLoops_eq_detach, h.loops,
      if_congr hinj.eq_iff rfl rfl, if_congr hinj.eq_iff rfl rfl]
    omega
  · show D.isOver (PD.skip c d.1, d.2) = _
    rw [h.isOver]
    simp only [PD.overOfOdd]
    rw [getD_eraseIdx]
    exact congrArg (fun n => decide (d.2 = 1 ∨ d.2 = 3) == fl.getD n false) (PD.skip_val c d.1)

/-! ### A triangle -/

/-- The exchange of passages at a triangle, on the points: as `Diagram.PD.trianglePerm`, for the
darts `a`, `b`, `c` given by the names of their boxes. -/
def trianglePerm (a b c : ℕ × ZMod 4) : Equiv.Perm Pt :=
  Equiv.swap (Pt.dart a.1 (a.2 + 1)) (Pt.dart b.1 (b.2 + 2)) *
    Equiv.swap (Pt.dart a.1 (a.2 + 1 + 2)) (Pt.dart b.1 b.2) *
    Equiv.swap (Pt.dart b.1 (b.2 + 1)) (Pt.dart c.1 (c.2 + 2)) *
    Equiv.swap (Pt.dart b.1 (b.2 + 1 + 2)) (Pt.dart c.1 c.2) *
    Equiv.swap (Pt.dart c.1 (c.2 + 1)) (Pt.dart a.1 (a.2 + 2)) *
    Equiv.swap (Pt.dart c.1 (c.2 + 1 + 2)) (Pt.dart a.1 a.2)

/-- **Flipping a triangle.**  The arcs of a code after the exchange of passages at the triangle
with corners at the darts `a`, `b`, `c` are the pairing of its state carried along by the
exchange of passages. -/
theorem Presents.conj_trianglePerm_apply_pt {bn : List ℕ} {fl : List Bool} {S : St} {D : PD}
    (h : Presents bn fl S D) (hnd : bn.Nodup) (a b c d : D.Dart) :
    (conj (trianglePerm (bn.getD a.1 0, a.2) (bn.getD b.1 0, b.2) (bn.getD c.1 0, c.2)) S).e
        (pt bn d) =
      pt bn (D.trianglePerm a b c (D.edge ((D.trianglePerm a b c).symm d))) := by
  have hinj : Function.Injective (pt bn : D.Dart → Pt) := pt_injective hnd (le_of_eq h.num)
  have hP : ∀ y : D.Dart,
      trianglePerm (bn.getD a.1 0, a.2) (bn.getD b.1 0, b.2) (bn.getD c.1 0, c.2) (pt bn y) =
        pt bn (D.trianglePerm a b c y) := by
    intro y
    have e : ∀ u v z : D.Dart,
        Equiv.swap (pt bn u) (pt bn v) (pt bn z) = pt bn (Equiv.swap u v z) :=
      fun u v z => hinj.swap_apply u v z
    have r1 : ∀ u : D.Dart, Pt.dart (bn.getD u.1 0) (u.2 + 1) = pt bn (D.rot u) := fun _ => rfl
    have r2 : ∀ u : D.Dart, Pt.dart (bn.getD u.1 0) (u.2 + 2) = pt bn (D.opp u) := fun _ => rfl
    have r3 : ∀ u : D.Dart, Pt.dart (bn.getD u.1 0) (u.2 + 1 + 2) = pt bn (D.opp (D.rot u)) :=
      fun _ => rfl
    have r4 : ∀ u : D.Dart, Pt.dart (bn.getD u.1 0) u.2 = pt bn u := fun _ => rfl
    simp only [trianglePerm, PD.trianglePerm, Equiv.Perm.mul_apply]
    rw [r1 a, r2 b, r3 a, r4 b, r1 b, r2 c, r3 b, r4 c, r1 c, r2 a, r3 c, r4 a, e, e, e, e, e, e]
  have hP' : ∀ y : D.Dart,
      (trianglePerm (bn.getD a.1 0, a.2) (bn.getD b.1 0, b.2) (bn.getD c.1 0, c.2)).symm (pt bn y) =
        pt bn ((D.trianglePerm a b c).symm y) := by
    intro y
    rw [Equiv.symm_apply_eq, hP, Equiv.apply_symm_apply]
  show trianglePerm _ _ _ (S.e ((trianglePerm _ _ _).symm (pt bn d))) =
    pt bn (D.trianglePerm a b c (D.edge ((D.trianglePerm a b c).symm d)))
  rw [hP', h.apply_pt, hP]

end Model

end BMW

end PlanarAlgebraB
