/-
A circle without crossings in a network, and the components of the code of a closed network.
-/
import Canon.Lemmas.BMWPlanar.Bridge
import Canon.Lemmas.LinkPoly.DescentSkein
import Canon.PlanarAlgebra.Annular

/-!
# Circles without crossings in a network

A list of slices with boxes labelled by `R` and `Q` is followed by the states of
`Canon.Lemmas.BMWPlanar.Model`.  This file treats the closed strings of such a list:

* `PlanarAlgebraB.BMW.Model.Presents.iso_addLoop`: a cap closed at once by a cup adds a circle
  without crossings to the code.
* `PlanarAlgebraB.BMW.Model.Presents.iso_addLoop_around`: a string around a valid closed list of
  slices adds a circle without crossings to the code.
* `PlanarAlgebraB.BMW.Model.Presents.numComponents_pos`: the code of a closed list of slices that
  is not empty has a component.
-/

namespace PlanarAlgebraB

namespace BMW

namespace Model

open Diagram

/-! ### Names and flags -/

theorem boxFlags_append (w w' : List (Slice Label)) :
    boxFlags (w ++ w') = boxFlags w ++ boxFlags w' := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    obtain ⟨i, (_ | _) | ⟨k, lab⟩⟩ := g
    · simpa [boxFlags] using ih
    · simpa [boxFlags] using ih
    · cases lab <;> simpa [boxFlags] using ih

/-! ### More closed strings -/

/-- The state with `k` more closed strings. -/
def addLoops (k : ℕ) (S : St) : St :=
  ⟨S.e, S.row, S.loops + k⟩

theorem step_addLoops (k : ℕ) (S : St) (ng : ℕ × Slice Label) :
    step (addLoops k S) ng = addLoops k (step S ng) := by
  obtain ⟨ν, i, (_ | _) | ⟨j, lab⟩⟩ := ng
  · have e : ∀ T : St, step T (ν, i, Sum.inl false) = cupStep i T := fun _ => rfl
    rw [e, e]
    by_cases hi : i + 2 ≤ S.row.length
    · obtain ⟨l, r, p, q, hrow, hl⟩ := exists_row_eq hi
      have hrow' : (addLoops k S).row = l ++ p :: q :: r := hrow
      rw [cupStep_of_row hrow hl, cupStep_of_row hrow' hl]
      exact St.ext rfl rfl (Nat.add_right_comm _ _ _)
    · rw [cupStep_of_length_lt (S := S) (by omega),
        cupStep_of_length_lt (S := addLoops k S) (by show S.row.length < _; omega)]
  · rfl
  · have e : ∀ T : St, step T (ν, i, Sum.inr ⟨j, lab⟩) = boxStep ν i T := fun _ => rfl
    rw [e, e]
    by_cases hi : i + 2 ≤ S.row.length
    · obtain ⟨l, r, p, q, hrow, hl⟩ := exists_row_eq hi
      have hrow' : (addLoops k S).row = l ++ p :: q :: r := hrow
      rw [boxStep_of_row ν hrow hl, boxStep_of_row ν hrow' hl]
      rfl
    · rw [boxStep_of_length_lt (S := S) ν (by omega),
        boxStep_of_length_lt (S := addLoops k S) ν (by show S.row.length < _; omega)]

/-- Closed strings that are there before a list of named slices is read are there after. -/
theorem runWord_addLoops (k : ℕ) (nw : List (ℕ × Slice Label)) (S : St) :
    runWord nw (addLoops k S) = addLoops k (runWord nw S) := by
  induction nw generalizing S with
  | nil => rfl
  | cons ng nw ih => rw [runWord_cons, runWord_cons, step_addLoops, ih]

/-- A code with one more circle without crossings has the arcs of the state with one more
closed string. -/
theorem Presents.addLoop {bn : List ℕ} {fl : List Bool} {S : St} {D : PD}
    (h : Presents bn fl S D) : Presents bn fl (addLoops 1 S) D.addLoop :=
  ⟨h.num, h.edge, congrArg (· + 1) h.loops, h.isOver⟩

/-- Two codes that have the arcs of the same state, with the same names and flags for the
boxes, differ by a relabelling. -/
theorem Presents.iso_of_eq {bn : List ℕ} {fl : List Bool} {S : St} {D D' : PD}
    (h : Presents bn fl S D) (h' : Presents bn fl S D') (hnd : bn.Nodup) : D.Iso D' :=
  h.iso h' hnd (Equiv.refl _) (fun _ => rfl) (fun _ => rfl) (fun _ => 0) (fun _ => Or.inl rfl)
    (fun c k => by rw [turn_zero, turn_zero]) rfl

/-! ### A cap closed by a cup -/

/-- A cap that is closed at once by a cup: one more string closes up, and nothing else
changes. -/
theorem runWord_cap_cup {S : St} (hS : WF S) {m m' i : ℕ} (hf : Fresh S (m, Slice.cap i))
    (hi : i ≤ S.row.length) :
    runWord [(m, Slice.cap i), (m', Slice.cup i)] S = addLoops 1 S := by
  have h1 : runWord [(m, Slice.cap i), (m', Slice.cup i)] S = cupStep i (capStep m i S) := rfl
  have hrow : S.row = S.row.take i ++ S.row.drop i := (List.take_append_drop i S.row).symm
  have hl : (S.row.take i).length = i := by simp; omega
  have hleg : S.e (Pt.leg m false) = Pt.leg m true := (hf _ ⟨false, rfl⟩).1
  rw [h1, capStep_of_row m hrow hl,
    cupStep_of_row (l := S.row.take i) (p := Pt.leg m false) (q := Pt.leg m true)
      (r := S.row.drop i) rfl hl]
  refine St.ext ?_ hrow.symm ?_
  · exact detach_of_eq hS.pairing.1 hleg
  · show S.loops + (if S.e (Pt.leg m false) = Pt.leg m true then 1 else 0) = S.loops + 1
    rw [if_pos hleg]

/-- **A cap closed at once by a cup adds a circle without crossings.**  A code that has the arcs
of the state read off a list of named slices with such a pair differs by a relabelling from a
code for the list without the pair, with one more circle. -/
theorem Presents.iso_addLoop {nu nv : List (ℕ × Slice Label)} {μ μ' i : ℕ} {D D' : PD}
    (hadm : Admissible (nu ++ [(μ, Slice.cap i), (μ', Slice.cup i)] ++ nv))
    (hrow : i ≤ (runWord nu init).row.length)
    (hD : Presents (boxNames (nu ++ [(μ, Slice.cap i), (μ', Slice.cup i)] ++ nv))
      (boxFlags ((nu ++ [(μ, Slice.cap i), (μ', Slice.cup i)] ++ nv).map Prod.snd))
      (runWord (nu ++ [(μ, Slice.cap i), (μ', Slice.cup i)] ++ nv) init) D)
    (hD' : Presents (boxNames (nu ++ nv)) (boxFlags ((nu ++ nv).map Prod.snd))
      (runWord (nu ++ nv) init) D') : D.Iso D'.addLoop := by
  have hadm₀ : Admissible (nu ++ nv) :=
    List.Pairwise.sublist (List.Sublist.append (List.sublist_append_left nu _)
      (List.Sublist.refl nv)) hadm
  have hS₀ : WF (runWord nu init) := wf_runWord_init hadm.left.left
  have hfm : Fresh (runWord nu init) (μ, (Slice.cap i : Slice Label)) :=
    fresh_runWord_init hadm.left (by simp)
  have hbn : boxNames (nu ++ [(μ, Slice.cap i), (μ', Slice.cup i)] ++ nv) =
      boxNames (nu ++ nv) := by
    have h0 : boxNames [(μ, (Slice.cap i : Slice Label)), (μ', Slice.cup i)] = [] := rfl
    rw [boxNames_append, boxNames_append, boxNames_append, h0, List.append_nil]
  have hfl : boxFlags ((nu ++ [(μ, Slice.cap i), (μ', Slice.cup i)] ++ nv).map Prod.snd) =
      boxFlags ((nu ++ nv).map Prod.snd) := by
    have h0 : boxFlags ([(μ, (Slice.cap i : Slice Label)), (μ', Slice.cup i)].map Prod.snd) =
        [] := rfl
    rw [List.map_append, List.map_append, List.map_append, boxFlags_append, boxFlags_append,
      boxFlags_append, h0, List.append_nil]
  have hrun : runWord (nu ++ [(μ, Slice.cap i), (μ', Slice.cup i)] ++ nv) init =
      addLoops 1 (runWord (nu ++ nv) init) := by
    rw [runWord_append, runWord_append, runWord_cap_cup hS₀ hfm hrow, runWord_addLoops,
      ← runWord_append]
  rw [hbn, hfl, hrun] at hD
  exact hD.iso_of_eq hD'.addLoop (nodup_boxNames hadm₀)

/-! ### A string around a closed list -/

/-- The named slices of a list moved `j` strings to the right, with their names. -/
def shiftWord (j : ℕ) (nw : List (ℕ × Slice Label)) : List (ℕ × Slice Label) :=
  nw.map fun ng => (ng.1, ng.2.shift j)

theorem named_shift (j : ℕ) (ng : ℕ × Slice Label) :
    named (ng.1, ng.2.shift j) = named ng := by
  obtain ⟨ν, i, (_ | _) | ⟨k, lab⟩⟩ := ng <;> rfl

theorem boxNames_shiftWord (j : ℕ) (nw : List (ℕ × Slice Label)) :
    boxNames (shiftWord j nw) = boxNames nw := by
  induction nw with
  | nil => rfl
  | cons ng nw ih =>
    obtain ⟨ν, i, (_ | _) | ⟨k, lab⟩⟩ := ng
    · exact ih
    · exact ih
    · exact congrArg (ν :: ·) ih

theorem boxFlags_shiftWord (j : ℕ) (nw : List (ℕ × Slice Label)) :
    boxFlags ((shiftWord j nw).map Prod.snd) = boxFlags (nw.map Prod.snd) := by
  induction nw with
  | nil => rfl
  | cons ng nw ih =>
    obtain ⟨ν, i, (_ | _) | ⟨k, lab⟩⟩ := ng
    · exact ih
    · exact ih
    · cases lab
      · exact congrArg (true :: ·) ih
      · exact congrArg (false :: ·) ih

/-- Moving an admissible list of named slices keeps it admissible. -/
theorem admissible_shiftWord {j : ℕ} {nw : List (ℕ × Slice Label)} :
    Admissible (shiftWord j nw) ↔ Admissible nw := by
  rw [Admissible, Admissible, shiftWord, List.pairwise_map]
  simp only [named_shift]

/-- The state with one more point hanging at the far left and one more at the far right. -/
def wrap (a b : Pt) (S : St) : St :=
  ⟨S.e, a :: S.row ++ [b], S.loops⟩

/-- A slice that fits below the row of a state is read in the same way when one more point
hangs on either side and the slice is moved one string to the right. -/
theorem step_wrap (a b : Pt) {s : Bool} {c : ℕ} {S : St} (ng : ℕ × Slice Label)
    (hfit : ng.2.Fits s c) (hS : S.row.length = c) :
    step (wrap a b S) (ng.1, ng.2.shift 1) = wrap a b (step S ng) := by
  obtain ⟨ν, i, (_ | _) | ⟨j, lab⟩⟩ := ng
  · have hi : i + 2 ≤ c := hfit
    obtain ⟨l, r, p, q, hrow, hl⟩ := exists_row_eq (S := S) (i := i) (by omega)
    have hrow' : (wrap a b S).row = (a :: l) ++ p :: q :: (r ++ [b]) := by
      show a :: S.row ++ [b] = _
      rw [hrow]
      simp
    show cupStep (1 + i) (wrap a b S) = wrap a b (cupStep i S)
    rw [cupStep_of_row hrow hl, cupStep_of_row hrow' (by simp [hl]; omega)]
    exact St.ext rfl (by simp [wrap]) rfl
  · have hi : i ≤ c := hfit
    have hrow : S.row = S.row.take i ++ S.row.drop i := (List.take_append_drop i S.row).symm
    have hl : (S.row.take i).length = i := by simp; omega
    have hrow' : (wrap a b S).row = (a :: S.row.take i) ++ (S.row.drop i ++ [b]) := by
      show a :: S.row ++ [b] = _
      rw [List.cons_append, List.cons_append, ← List.append_assoc, List.take_append_drop]
    show capStep ν (1 + i) (wrap a b S) = wrap a b (capStep ν i S)
    rw [capStep_of_row ν hrow hl, capStep_of_row ν hrow' (by simp [hl]; omega)]
    exact St.ext rfl (by simp [wrap]) rfl
  · have hi : i + j ≤ c := hfit.1
    cases lab <;>
    · obtain ⟨l, r, p, q, hrow, hl⟩ := exists_row_eq (S := S) (i := i) (by omega)
      have hrow' : (wrap a b S).row = (a :: l) ++ p :: q :: (r ++ [b]) := by
        show a :: S.row ++ [b] = _
        rw [hrow]
        simp
      show boxStep ν (1 + i) (wrap a b S) = wrap a b (boxStep ν i S)
      rw [boxStep_of_row ν hrow hl, boxStep_of_row ν hrow' (by simp [hl]; omega)]
      exact St.ext rfl (by simp [wrap]) rfl

/-- A valid list of slices is read in the same way when one more point hangs on either side
and the slices are moved one string to the right. -/
theorem runWord_wrap (a b : Pt) {s : Bool} {c c' : ℕ} {nw : List (ℕ × Slice Label)} {S : St}
    (hv : Valid s c (nw.map Prod.snd) c') (hS : S.row.length = c) :
    runWord (shiftWord 1 nw) (wrap a b S) = wrap a b (runWord nw S) := by
  induction nw generalizing c S with
  | nil => rfl
  | cons ng nw ih =>
    obtain ⟨hfit, hw⟩ := hv
    rw [shiftWord, List.map_cons, runWord_cons, runWord_cons, step_wrap a b ng hfit hS]
    exact ih hw (length_row_step ng hfit hS)

/-- **A string around a closed list of slices adds a circle without crossings.**  A code that
has the arcs of the state read off a cap, then a valid closed list of named slices drawn between
the two legs of the cap, then a cup that joins the legs, differs by a relabelling from a code for
the list itself, with one more circle. -/
theorem Presents.iso_addLoop_around {μ μ' : ℕ} {nw : List (ℕ × Slice Label)} {s : Bool}
    {D D' : PD} (hv : Valid s 0 (nw.map Prod.snd) 0)
    (hadm : Admissible ((μ, Slice.cap 0) :: shiftWord 1 nw ++ [(μ', Slice.cup 0)]))
    (hD : Presents (boxNames ((μ, Slice.cap 0) :: shiftWord 1 nw ++ [(μ', Slice.cup 0)]))
      (boxFlags (((μ, Slice.cap 0) :: shiftWord 1 nw ++ [(μ', Slice.cup 0)]).map Prod.snd))
      (runWord ((μ, Slice.cap 0) :: shiftWord 1 nw ++ [(μ', Slice.cup 0)]) init) D)
    (hD' : Presents (boxNames nw) (boxFlags (nw.map Prod.snd)) (runWord nw init) D') :
    D.Iso D'.addLoop := by
  have hadm' : Admissible ((μ, (Slice.cap 0 : Slice Label)) :: shiftWord 1 nw) :=
    Admissible.left (nw' := [(μ', Slice.cup 0)]) hadm
  rw [Admissible, List.pairwise_cons] at hadm'
  have hadm₀ : Admissible nw := admissible_shiftWord.1 hadm'.2
  have hdis : ∀ ng ∈ nw, Disjoint (named ng) (named (μ, (Slice.cap 0 : Slice Label))) := by
    intro ng hng
    have := hadm'.1 _ (List.mem_map.2 ⟨ng, hng, rfl⟩)
    rw [named_shift] at this
    exact this.symm
  have hS : WF (runWord nw init) := wf_runWord_init hadm₀
  have hfm : Fresh (runWord nw init) (μ, (Slice.cap 0 : Slice Label)) :=
    Fresh.runWord wf_init hadm₀ (fun ng _ => fresh_init ng) (fresh_init _) hdis
  have hleg : (runWord nw init).e (Pt.leg μ false) = Pt.leg μ true := (hfm _ ⟨false, rfl⟩).1
  have hrow : (runWord nw init).row = [] :=
    List.length_eq_zero_iff.1 (length_row_run hv rfl)
  have hbn : boxNames ((μ, Slice.cap 0) :: shiftWord 1 nw ++ [(μ', Slice.cup 0)]) =
      boxNames nw := by
    have h0 : boxNames [(μ', (Slice.cup 0 : Slice Label))] = [] := rfl
    rw [boxNames_append, h0, List.append_nil]
    exact boxNames_shiftWord 1 nw
  have hfl : boxFlags (((μ, Slice.cap 0) :: shiftWord 1 nw ++ [(μ', Slice.cup 0)]).map
      Prod.snd) = boxFlags (nw.map Prod.snd) := by
    have h0 : boxFlags ([(μ', (Slice.cup 0 : Slice Label))].map Prod.snd) = [] := rfl
    rw [List.map_append, boxFlags_append, h0, List.append_nil]
    exact boxFlags_shiftWord 1 nw
  have hrun : runWord ((μ, Slice.cap 0) :: shiftWord 1 nw ++ [(μ', Slice.cup 0)]) init =
      addLoops 1 (runWord nw init) := by
    have h1 : step init (μ, (Slice.cap 0 : Slice Label)) =
        wrap (Pt.leg μ false) (Pt.leg μ true) init := rfl
    have h2 : (wrap (Pt.leg μ false) (Pt.leg μ true) (runWord nw init)).row =
        [] ++ Pt.leg μ false :: Pt.leg μ true :: [] := by
      show Pt.leg μ false :: (runWord nw init).row ++ [Pt.leg μ true] = _
      rw [hrow]
      rfl
    have h3 : runWord [(μ', (Slice.cup 0 : Slice Label))]
        (wrap (Pt.leg μ false) (Pt.leg μ true) (runWord nw init)) =
        cupStep 0 (wrap (Pt.leg μ false) (Pt.leg μ true) (runWord nw init)) := rfl
    rw [List.cons_append, runWord_cons, runWord_append, h1, runWord_wrap _ _ hv rfl, h3,
      cupStep_of_row (i := 0) h2 rfl]
    refine St.ext ?_ hrow.symm ?_
    · exact detach_of_eq hS.pairing.1 hleg
    · show (runWord nw init).loops +
        (if (runWord nw init).e (Pt.leg μ false) = Pt.leg μ true then 1 else 0) = _
      rw [if_pos hleg]
      rfl
  rw [hbn, hfl, hrun] at hD
  exact hD.iso_of_eq hD'.addLoop (nodup_boxNames hadm₀)

/-! ### Lists of caps and cups -/

/-- Reading caps and cups only, every point that hangs is paired with a point that hangs. -/
theorem apply_mem_row_runWord {nw : List (ℕ × Slice Label)} (hbox : boxNames nw = []) {S : St}
    (hS : WF S) (hadm : Admissible nw) (hf : ∀ ng ∈ nw, Fresh S ng)
    (hc : ∀ p ∈ S.row, S.e p ∈ S.row) :
    ∀ p ∈ (runWord nw S).row, (runWord nw S).e p ∈ (runWord nw S).row := by
  induction nw generalizing S with
  | nil => exact hc
  | cons ng nw ih =>
    rw [Admissible, List.pairwise_cons] at hadm
    have hS' : WF (step S ng) := hS.step fun x hx => (hf ng List.mem_cons_self x hx).2
    have hf' : ∀ ng' ∈ nw, Fresh (step S ng) ng' := fun ng' h' =>
      Fresh.step hS (hf ng' (List.mem_cons_of_mem _ h')) (hadm.1 ng' h')
    have hfresh := hf ng List.mem_cons_self
    obtain ⟨ν, i, (_ | _) | ⟨j, lab⟩⟩ := ng
    · refine ih hbox hS' hadm.2 hf' ?_
      have e : step S (ν, i, Sum.inl false) = cupStep i S := rfl
      rw [e]
      by_cases hi : i + 2 ≤ S.row.length
      · obtain ⟨l, r, p, q, hrow, hl⟩ := exists_row_eq hi
        have he := hS.pairing.1
        have hne := hS.pairing.2
        have hnd := hS.nodup
        rw [hrow] at hnd
        have hp : p ∈ S.row := by rw [hrow]; simp
        have hq : q ∈ S.row := by rw [hrow]; simp
        have hpq : p ≠ q := by
          intro hpq
          have := (List.nodup_append.1 hnd).2.1
          rw [hpq] at this
          exact (List.nodup_cons.1 this).1 (by simp)
        have hmem : ∀ y ∈ S.row, y ≠ p → y ≠ q → y ∈ l ++ r := by
          intro y hy h1 h2
          rw [hrow] at hy
          simp only [List.mem_append, List.mem_cons] at hy ⊢
          tauto
        have hsub : ∀ y ∈ l ++ r, y ∈ S.row ∧ y ≠ p ∧ y ≠ q := by
          intro y hy
          rw [List.nodup_append] at hnd
          rw [List.mem_append] at hy
          refine ⟨by rw [hrow]; simp only [List.mem_append, List.mem_cons]; tauto, ?_, ?_⟩
          · rintro rfl
            rcases hy with hy | hy
            · exact hnd.2.2 y hy y (by simp) rfl
            · exact (List.nodup_cons.1 hnd.2.1).1 (by simp [hy])
          · rintro rfl
            rcases hy with hy | hy
            · exact hnd.2.2 y hy y (by simp) rfl
            · exact (List.nodup_cons.1 (List.nodup_cons.1 hnd.2.1).2).1 hy
        rw [cupStep_of_row hrow hl]
        intro x hx
        obtain ⟨hxr, hxp, hxq⟩ := hsub x hx
        show detach S.e p q x ∈ l ++ r
        rw [detach_apply_eq_ite he hne hpq, if_neg hxp, if_neg hxq]
        by_cases h1 : S.e x = p
        · rw [if_pos h1]
          refine hmem _ (hc q hq) (fun h => hxq ?_) (hne q)
          rw [← he x, h1, ← h, he]
        · rw [if_neg h1]
          by_cases h2 : S.e x = q
          · rw [if_pos h2]
            refine hmem _ (hc p hp) (hne p) (fun h => hxp ?_)
            rw [← he x, h2, ← h, he]
          · rw [if_neg h2]
            exact hmem _ (hc x hxr) h1 h2
      · rw [cupStep_of_length_lt (by omega)]
        exact hc
    · refine ih hbox hS' hadm.2 hf' ?_
      have e : step S (ν, i, Sum.inl true) = capStep ν i S := rfl
      rw [e]
      have hrow : S.row = S.row.take i ++ S.row.drop i := (List.take_append_drop i S.row).symm
      have hmem : ∀ y ∈ S.row,
          y ∈ S.row.take i ++ Pt.leg ν false :: Pt.leg ν true :: S.row.drop i := by
        intro y hy
        rw [hrow] at hy
        simp only [List.mem_append, List.mem_cons] at hy ⊢
        tauto
      intro x hx
      have hx' : x ∈ S.row.take i ++ Pt.leg ν false :: Pt.leg ν true :: S.row.drop i := hx
      show S.e x ∈ S.row.take i ++ Pt.leg ν false :: Pt.leg ν true :: S.row.drop i
      simp only [List.mem_append, List.mem_cons] at hx'
      rcases hx' with hx' | rfl | rfl | hx'
      · exact hmem _ (hc x (List.mem_of_mem_take hx'))
      · rw [(hfresh _ ⟨false, rfl⟩).1]
        simp [base]
      · rw [(hfresh _ ⟨true, rfl⟩).1]
        simp [base]
      · exact hmem _ (hc x (List.mem_of_mem_drop hx'))
    · exact absurd hbox (by simp [boxNames])

/-! ### The components of the code of a closed list -/

/-- **The code of a closed list of slices that is not empty has a component.** -/
theorem Presents.numComponents_pos {nw : List (ℕ × Slice Label)} (hadm : Admissible nw)
    (hne : nw ≠ []) {s : Bool} (hv : Valid s 0 (nw.map Prod.snd) 0) {fl : List Bool} {D : PD}
    (hD : Presents (boxNames nw) fl (runWord nw init) D) : 0 < D.numComponentsB := by
  by_cases hbox : boxNames nw = []
  · have hloops : 0 < D.loops := by
      rw [hD.loops]
      obtain ⟨nw', ng, rfl⟩ := (List.eq_nil_or_concat' nw).resolve_left hne
      rw [List.map_append] at hv
      obtain ⟨c, hv', hlast⟩ := hv.of_append
      have hlen : (runWord nw' init).row.length = c := length_row_run hv' rfl
      have hS : WF (runWord nw' init) := wf_runWord_init hadm.left
      rw [boxNames_append] at hbox
      have hbox' : boxNames nw' = [] := (List.append_eq_nil_iff.1 hbox).1
      have hcl := apply_mem_row_runWord hbox' wf_init hadm.left (fun ng' _ => fresh_init ng')
        (fun p hp => nomatch hp)
      obtain ⟨ν, i, (_ | _) | ⟨j, lab⟩⟩ := ng
      · obtain ⟨hfit, hc⟩ := hlast
        have hfit' : i + 2 ≤ c := hfit
        have hc' : c - 2 + 0 = 0 := hc
        obtain ⟨l, r, p, q, hrow, hl⟩ := exists_row_eq (S := runWord nw' init) (i := i)
          (by omega)
        have hlen' := congrArg List.length hrow
        simp only [List.length_append, List.length_cons] at hlen'
        have hl0 : l = [] := List.length_eq_zero_iff.1 (by omega)
        have hr0 : r = [] := List.length_eq_zero_iff.1 (by omega)
        subst hl0 hr0
        have hpq : (runWord nw' init).e p = q := by
          have h1 := hcl p (by rw [hrow]; simp)
          rw [hrow] at h1
          simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h1
          exact h1.resolve_left (hS.pairing.2 p)
        rw [runWord_append]
        have e : runWord [(ν, i, Sum.inl false)] (runWord nw' init) =
            cupStep i (runWord nw' init) := rfl
        rw [e, cupStep_of_row hrow hl]
        show 0 < (runWord nw' init).loops + if (runWord nw' init).e p = q then 1 else 0
        rw [if_pos hpq]
        exact Nat.succ_pos _
      · obtain ⟨-, hc⟩ := hlast
        have hc' : c - 0 + 2 = 0 := hc
        omega
      · exact absurd hbox (by simp [boxNames])
    exact Nat.lt_of_lt_of_le hloops (Nat.le_add_left _ _)
  · have hpos : 0 < D.numCrossings := by
      rw [hD.num]
      exact List.length_pos_iff.2 hbox
    exact LinkPoly.Descent.numComponents_pos_of_crossing D ⟨0, hpos⟩

end Model

end BMW

end PlanarAlgebraB
