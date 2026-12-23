/-
The strings of a network labelled by `R` and `Q`, as a pairing of points.
-/
import Canon.PlanarAlgebra.BMW
import Canon.Lemmas.Diagram.ResolveMoves
import Canon.Lemmas.Diagram.SmoothedFlip
import Mathlib.Data.List.GetD

/-!
# The strings of a network as a pairing of points

A list of slices with boxes labelled by `R` and `Q` draws strings between the end points of its
boxes.  This file follows these strings by a pairing of a fixed set of points: every box has four
end points (its darts), every dart has a mark, and every cap has two legs.  Before anything is
read, each dart is paired with its mark and the two legs of each cap with each other.  Reading a
slice cuts pairs of marks and legs out of the pairing (`Diagram.detach`): a cup joins the two
strings that hang at its place, and a box attaches the strings that hang at its place to its two
upper darts and lets the marks of its two lower darts hang.  Boxes and caps carry names, so that
two lists of slices which share some slices can be read with the same names for these.

Cuts of disjoint pairs commute, and this is what the file is about: the pairing read off a list
of slices changes in a controlled way when the beginning of the list is changed.

No diagram code occurs in this file: it only uses pairings of points.

## Main definitions

* `PlanarAlgebraB.BMW.Model.Pt`, `PlanarAlgebraB.BMW.Model.base`: the points and their pairing
  before anything is read.
* `PlanarAlgebraB.BMW.Model.St`, `PlanarAlgebraB.BMW.Model.step`, `PlanarAlgebraB.BMW.Model.runWord`:
  the pairing, the row of hanging points and the number of closed strings, after a list of named
  slices has been read.
* `PlanarAlgebraB.BMW.Model.Sim`: two states whose pairings correspond, on a set of points and up
  to a permutation of the points.
* `PlanarAlgebraB.BMW.Model.cut`, `PlanarAlgebraB.BMW.Model.conj`: a pair cut out of the pairing
  of a state, and the pairing of a state carried along by a permutation.
* `PlanarAlgebraB.BMW.Model.nameFrom`: the slices of a list named by consecutive numbers.
* `PlanarAlgebraB.BMW.Model.pt`: the point of a dart of the `n` crossings named by a list.

## Main results

* `PlanarAlgebraB.BMW.Model.Sim.runWord`: reading the same named slices keeps two states in
  correspondence.
* `PlanarAlgebraB.BMW.Model.runWord_cut`, `PlanarAlgebraB.BMW.Model.runWord_conj`: cutting a pair
  of darts out of the pairing, or moving the darts by a permutation, commutes with reading
  slices.
* `PlanarAlgebraB.BMW.Model.wf_runWord_init`, `PlanarAlgebraB.BMW.Model.nodup_boxNames`,
  `PlanarAlgebraB.BMW.Model.admissible_of_nodup_key`: the state read off an admissible list is
  well formed, its boxes have different names, and names that differ are admissible.
-/

namespace PlanarAlgebraB

namespace BMW

namespace Model

open Diagram

/-- The points that the strings of a network join: the end point `k` of the box named `c` (its
dart; `0`, `1`, `2`, `3` are the upper left, lower left, lower right and upper right end
points), the mark of such a dart, and the two legs of the cap named `m`. -/
inductive Pt : Type
  | dart (c : ℕ) (k : ZMod 4)
  | mark (c : ℕ) (k : ZMod 4)
  | leg (m : ℕ) (b : Bool)
  deriving DecidableEq

/-- The pairing before anything is read: every dart is paired with its mark, and the two legs
of a cap are paired with each other. -/
def base : Pt → Pt
  | .dart c k => .mark c k
  | .mark c k => .dart c k
  | .leg m b => .leg m (!b)

theorem base_base (x : Pt) : base (base x) = x := by
  cases x <;> simp [base]

theorem base_ne (x : Pt) : base x ≠ x := by
  cases x <;> simp [base]

/-- What has been read of a network above a horizontal line: the pairing of the points, the
points that hang on the line, from left to right, and the number of closed strings. -/
@[ext]
structure St where
  /-- The pairing of the points. -/
  e : Pt → Pt
  /-- The points that hang on the line. -/
  row : List Pt
  /-- The number of closed strings. -/
  loops : ℕ

/-- Nothing has been read. -/
def init : St :=
  ⟨base, [], 0⟩

/-- A pairing: an involution without fixed points. -/
def IsPairing (e : Pt → Pt) : Prop :=
  Function.Involutive e ∧ ∀ x, e x ≠ x

theorem isPairing_base : IsPairing base :=
  ⟨base_base, base_ne⟩

theorem IsPairing.detach {e : Pt → Pt} (h : IsPairing e) (a b : Pt) : IsPairing (detach e a b) :=
  ⟨detach_involutive h.1 a b, detach_ne h.2 a b⟩

theorem IsPairing.apply_eq_iff {e : Pt → Pt} (h : IsPairing e) {x y : Pt} : e x = y ↔ x = e y :=
  ⟨fun hxy => by rw [← hxy, h.1], fun hxy => by rw [hxy, h.1]⟩

/-- The cap named `m` is read with `i` strings on its left: its two legs hang at the places `i`
and `i + 1`. -/
def capStep (m i : ℕ) (S : St) : St :=
  ⟨S.e, S.row.take i ++ Pt.leg m false :: Pt.leg m true :: S.row.drop i, S.loops⟩

/-- A cup is read with `i` strings on its left: the points that hang at the places `i` and
`i + 1` are cut out of the pairing, which joins their strings; if they were paired, a string
closes up. -/
def cupStep (i : ℕ) (S : St) : St :=
  match S.row.drop i with
  | p :: q :: r => ⟨detach S.e p q, S.row.take i ++ r, S.loops + if S.e p = q then 1 else 0⟩
  | _ => S

/-- The box named `c` is read with `i` strings on its left: the points that hang at the places
`i` and `i + 1` are cut out with the marks of the upper left and the upper right dart of the
box, and the marks of its lower left and lower right dart hang in their place. -/
def boxStep (c i : ℕ) (S : St) : St :=
  match S.row.drop i with
  | p :: q :: r => ⟨detach (detach S.e p (Pt.mark c 0)) q (Pt.mark c 3),
      S.row.take i ++ Pt.mark c 1 :: Pt.mark c 2 :: r, S.loops⟩
  | _ => S

/-- One named slice is read. -/
def step (S : St) : ℕ × Slice Label → St
  | (_, i, Sum.inl false) => cupStep i S
  | (m, i, Sum.inl true) => capStep m i S
  | (c, i, Sum.inr _) => boxStep c i S

/-- A list of named slices is read. -/
def runWord (nw : List (ℕ × Slice Label)) (S : St) : St :=
  nw.foldl step S

@[simp]
theorem runWord_cons (ng : ℕ × Slice Label) (nw : List (ℕ × Slice Label)) (S : St) :
    runWord (ng :: nw) S = runWord nw (step S ng) :=
  rfl

theorem runWord_append (nw nw' : List (ℕ × Slice Label)) (S : St) :
    runWord (nw ++ nw') S = runWord nw' (runWord nw S) :=
  List.foldl_append

/-- The points that carry the name of a named slice: the marks of a box and the legs of a
cap. -/
def named : ℕ × Slice Label → Set Pt
  | (_, _, Sum.inl false) => ∅
  | (m, _, Sum.inl true) => {x | ∃ b, x = Pt.leg m b}
  | (c, _, Sum.inr _) => {x | ∃ k, x = Pt.mark c k}

/-- The names of a list of named slices are admissible when different boxes have different
names and different caps have different names. -/
def Admissible (nw : List (ℕ × Slice Label)) : Prop :=
  nw.Pairwise fun ng ng' => Disjoint (named ng) (named ng')

/-- The names of the boxes of a list of named slices, from top to bottom. -/
def boxNames : List (ℕ × Slice Label) → List ℕ
  | [] => []
  | (c, _, Sum.inr _) :: nw => c :: boxNames nw
  | (_, _, Sum.inl _) :: nw => boxNames nw

/-- The over-strand flags of the boxes of a list of slices, from top to bottom: `true` for the
label `R`. -/
def boxFlags : List (Slice Label) → List Bool
  | [] => []
  | (_, Sum.inr ⟨_, Label.R⟩) :: w => true :: boxFlags w
  | (_, Sum.inr ⟨_, Label.Q⟩) :: w => false :: boxFlags w
  | (_, Sum.inl _) :: w => boxFlags w

/-- The empty word has no boxes. -/
theorem boxFlags_nil : boxFlags [] = [] := by
  simp [boxFlags]

/-! ### The row of hanging points -/

theorem capStep_of_row {S : St} {l r : List Pt} (m : ℕ) {i : ℕ} (h : S.row = l ++ r)
    (hl : l.length = i) :
    capStep m i S = ⟨S.e, l ++ Pt.leg m false :: Pt.leg m true :: r, S.loops⟩ := by
  subst hl
  unfold capStep
  rw [h, List.take_left, List.drop_left]

theorem cupStep_of_row {S : St} {l r : List Pt} {p q : Pt} {i : ℕ} (h : S.row = l ++ p :: q :: r)
    (hl : l.length = i) :
    cupStep i S = ⟨detach S.e p q, l ++ r, S.loops + if S.e p = q then 1 else 0⟩ := by
  subst hl
  unfold cupStep
  rw [h, List.take_left, List.drop_left]

theorem boxStep_of_row {S : St} {l r : List Pt} {p q : Pt} (c : ℕ) {i : ℕ}
    (h : S.row = l ++ p :: q :: r) (hl : l.length = i) :
    boxStep c i S = ⟨detach (detach S.e p (Pt.mark c 0)) q (Pt.mark c 3),
      l ++ Pt.mark c 1 :: Pt.mark c 2 :: r, S.loops⟩ := by
  subst hl
  unfold boxStep
  rw [h, List.take_left, List.drop_left]

theorem exists_row_eq {S : St} {i : ℕ} (h : i + 2 ≤ S.row.length) :
    ∃ (l r : List Pt) (p q : Pt), S.row = l ++ p :: q :: r ∧ l.length = i := by
  have h0 : S.row = S.row.take i ++ S.row.drop i := (List.take_append_drop i S.row).symm
  have hlen : (S.row.drop i).length = S.row.length - i := List.length_drop
  rcases hd : S.row.drop i with _ | ⟨p, _ | ⟨q, r⟩⟩
  · rw [hd] at hlen; simp at hlen; omega
  · rw [hd] at hlen; simp at hlen; omega
  · exact ⟨S.row.take i, r, p, q, by rw [← hd]; exact h0, by simp; omega⟩

theorem cupStep_of_length_lt {S : St} {i : ℕ} (h : S.row.length < i + 2) : cupStep i S = S := by
  have hlen : (S.row.drop i).length = S.row.length - i := List.length_drop
  unfold cupStep
  rcases hd : S.row.drop i with _ | ⟨p, _ | ⟨q, r⟩⟩
  · rfl
  · rfl
  · rw [hd] at hlen; simp at hlen; omega

theorem boxStep_of_length_lt {S : St} (c : ℕ) {i : ℕ} (h : S.row.length < i + 2) :
    boxStep c i S = S := by
  have hlen : (S.row.drop i).length = S.row.length - i := List.length_drop
  unfold boxStep
  rcases hd : S.row.drop i with _ | ⟨p, _ | ⟨q, r⟩⟩
  · rfl
  · rfl
  · rw [hd] at hlen; simp at hlen; omega

/-- A slice that fits below a row of `a` hanging points leaves as many hanging points as it has
end points on its lower side. -/
theorem length_row_step {s : Bool} {a : ℕ} {S : St} (ng : ℕ × Slice Label)
    (hfit : ng.2.Fits s a) (hS : S.row.length = a) :
    (Model.step S ng).row.length = a - ng.2.top + ng.2.bot := by
  obtain ⟨ν, i, (_ | _) | ⟨k, lab⟩⟩ := ng
  · have hi : i + 2 ≤ a := hfit
    obtain ⟨l, r, p, q, hrow, hl⟩ := exists_row_eq (S := S) (i := i) (by omega)
    have hlen := congrArg List.length hrow
    simp only [List.length_append, List.length_cons] at hlen
    show (cupStep i S).row.length = a - 2 + 0
    rw [cupStep_of_row hrow hl]
    simp only [List.length_append]
    omega
  · have hi : i ≤ a := hfit
    have hrow : S.row = S.row.take i ++ S.row.drop i := (List.take_append_drop i S.row).symm
    have hl : (S.row.take i).length = i := by simp; omega
    have hlen := congrArg List.length hrow
    simp only [List.length_append] at hlen
    show (capStep ν i S).row.length = a - 0 + 2
    rw [capStep_of_row ν hrow hl]
    simp only [List.length_append, List.length_cons]
    omega
  · cases lab <;>
    · have hi : i + 2 ≤ a := hfit.1
      obtain ⟨l, r, p, q, hrow, hl⟩ := exists_row_eq (S := S) (i := i) (by omega)
      have hlen := congrArg List.length hrow
      simp only [List.length_append, List.length_cons] at hlen
      show (boxStep ν i S).row.length = a - 2 + 2
      rw [boxStep_of_row ν hrow hl]
      simp only [List.length_append, List.length_cons]
      omega

/-- A valid list of slices from `a` to `b` end points, read below a row of `a` hanging points,
leaves `b` hanging points. -/
theorem length_row_run {s : Bool} {a b : ℕ} {nw : List (ℕ × Slice Label)} {S : St}
    (h : Valid s a (nw.map Prod.snd) b) (hS : S.row.length = a) :
    (Model.runWord nw S).row.length = b := by
  induction nw generalizing a S with
  | nil => exact hS.trans h
  | cons ng nw ih =>
    obtain ⟨hfit, hw⟩ := h
    exact ih hw (length_row_step ng hfit hS)

/-- The points that hang below a slice hung above it or carry its name. -/
theorem mem_row_step {S : St} {ng : ℕ × Slice Label} {y : Pt} (hy : y ∈ (Model.step S ng).row) :
    y ∈ S.row ∨ y ∈ named ng := by
  obtain ⟨ν, i, (_ | _) | ⟨k, lab⟩⟩ := ng
  · by_cases hi : i + 2 ≤ S.row.length
    · obtain ⟨l, r, p, q, hrow, hl⟩ := exists_row_eq hi
      have e : Model.step S (ν, i, Sum.inl false) = cupStep i S := rfl
      rw [e, cupStep_of_row hrow hl] at hy
      left
      rw [hrow]
      simp only [List.mem_append, List.mem_cons] at hy ⊢
      tauto
    · have e : Model.step S (ν, i, Sum.inl false) = cupStep i S := rfl
      rw [e, cupStep_of_length_lt (by omega)] at hy
      exact Or.inl hy
  · have e : Model.step S (ν, i, Sum.inl true) = capStep ν i S := rfl
    rw [e] at hy
    simp only [capStep, List.mem_append, List.mem_cons] at hy
    rcases hy with hy | hy | hy | hy
    · exact Or.inl (List.mem_of_mem_take hy)
    · exact Or.inr ⟨false, hy⟩
    · exact Or.inr ⟨true, hy⟩
    · exact Or.inl (List.mem_of_mem_drop hy)
  · have e : Model.step S (ν, i, Sum.inr ⟨k, lab⟩) = boxStep ν i S := rfl
    by_cases hi : i + 2 ≤ S.row.length
    · obtain ⟨l, r, p, q, hrow, hl⟩ := exists_row_eq hi
      rw [e, boxStep_of_row ν hrow hl] at hy
      simp only [List.mem_append, List.mem_cons] at hy
      rcases hy with hy | hy | hy | hy
      · exact Or.inl (by rw [hrow]; simp [hy])
      · exact Or.inr ⟨1, hy⟩
      · exact Or.inr ⟨2, hy⟩
      · exact Or.inl (by rw [hrow]; simp [hy])
    · rw [e, boxStep_of_length_lt ν (by omega)] at hy
      exact Or.inl hy

/-! ### Well-formed states and fresh names -/

/-- A state is well formed when its pairing is a pairing and the points that hang on the line
are different marks and legs. -/
structure WF (S : St) : Prop where
  pairing : IsPairing S.e
  nodup : S.row.Nodup
  marker : ∀ x ∈ S.row, ∀ c k, x ≠ Pt.dart c k

/-- The name of a named slice is fresh for a state when the points that carry the name are
paired as before anything was read and do not hang on the line. -/
def Fresh (S : St) (ng : ℕ × Slice Label) : Prop :=
  ∀ x ∈ named ng, S.e x = base x ∧ x ∉ S.row

theorem wf_init : WF init :=
  ⟨isPairing_base, List.nodup_nil, fun _ h => nomatch h⟩

theorem fresh_init (ng : ℕ × Slice Label) : Fresh init ng :=
  fun _ _ => ⟨rfl, fun h => nomatch h⟩

/-- The partner of a point carrying a name: a dart, or the other leg of the cap. -/
theorem base_named {ng : ℕ × Slice Label} {x : Pt} (hx : x ∈ named ng) :
    (∃ c k, base x = Pt.dart c k) ∨ base x ∈ named ng := by
  obtain ⟨ν, i, (_ | _) | ⟨k, lab⟩⟩ := ng
  · exact absurd hx (Set.notMem_empty x)
  · obtain ⟨b, rfl⟩ := hx
    exact Or.inr ⟨!b, rfl⟩
  · obtain ⟨j, rfl⟩ := hx
    exact Or.inl ⟨ν, j, rfl⟩

/-- Reading a slice does not change the partner of a point that, like its partner, neither
hangs on the line nor carries the name of the slice. -/
theorem step_e_of {S : St} (hS : WF S) {ng : ℕ × Slice Label} {x : Pt} (hx : x ∉ S.row)
    (hx' : x ∉ named ng) (hex : S.e x ∉ S.row) (hex' : S.e x ∉ named ng) :
    (Model.step S ng).e x = S.e x := by
  obtain ⟨ν, i, (_ | _) | ⟨k, lab⟩⟩ := ng
  · by_cases hi : i + 2 ≤ S.row.length
    · obtain ⟨l, r, p, q, hrow, hl⟩ := exists_row_eq hi
      have e : Model.step S (ν, i, Sum.inl false) = cupStep i S := rfl
      have hp : p ∈ S.row := by rw [hrow]; simp
      have hq : q ∈ S.row := by rw [hrow]; simp
      rw [e, cupStep_of_row hrow hl]
      exact detach_of_apply_ne hS.pairing.1 (fun h => hx (h ▸ hp)) (fun h => hx (h ▸ hq))
        (fun h => hex (h ▸ hp)) (fun h => hex (h ▸ hq))
    · have e : Model.step S (ν, i, Sum.inl false) = cupStep i S := rfl
      rw [e, cupStep_of_length_lt (by omega)]
  · rfl
  · have e : Model.step S (ν, i, Sum.inr ⟨k, lab⟩) = boxStep ν i S := rfl
    by_cases hi : i + 2 ≤ S.row.length
    · obtain ⟨l, r, p, q, hrow, hl⟩ := exists_row_eq hi
      have hp : p ∈ S.row := by rw [hrow]; simp
      have hq : q ∈ S.row := by rw [hrow]; simp
      have hm : ∀ j, x ≠ Pt.mark ν j := fun j h => hx' ⟨j, h⟩
      have hm' : ∀ j, S.e x ≠ Pt.mark ν j := fun j h => hex' ⟨j, h⟩
      rw [e, boxStep_of_row ν hrow hl]
      have h1 : detach S.e p (Pt.mark ν 0) x = S.e x :=
        detach_of_apply_ne hS.pairing.1 (fun h => hx (h ▸ hp)) (hm 0) (fun h => hex (h ▸ hp))
          (hm' 0)
      show detach (detach S.e p (Pt.mark ν 0)) q (Pt.mark ν 3) x = S.e x
      rw [← h1]
      exact detach_of_apply_ne (hS.pairing.detach _ _).1 (fun h => hx (h ▸ hq)) (hm 3)
        (fun h => hex (h1 ▸ h ▸ hq)) (fun h => hm' 3 (h1 ▸ h))
    · rw [e, boxStep_of_length_lt ν (by omega)]

/-- Reading a slice whose name is fresh keeps a state well formed. -/
theorem WF.step {S : St} (hS : WF S) {ng : ℕ × Slice Label} (hf : ∀ x ∈ named ng, x ∉ S.row) :
    WF (Model.step S ng) := by
  obtain ⟨ν, i, (_ | _) | ⟨k, lab⟩⟩ := ng
  · by_cases hi : i + 2 ≤ S.row.length
    · obtain ⟨l, r, p, q, hrow, hl⟩ := exists_row_eq hi
      have e : Model.step S (ν, i, Sum.inl false) = cupStep i S := rfl
      rw [e, cupStep_of_row hrow hl]
      have hsub : (l ++ r).Sublist S.row := by
        rw [hrow]
        exact List.Sublist.append_left ((List.sublist_cons_self q r).trans
          (List.sublist_cons_self p _)) l
      exact ⟨hS.pairing.detach _ _, hS.nodup.sublist hsub,
        fun x hx => hS.marker x (hsub.subset hx)⟩
    · have e : Model.step S (ν, i, Sum.inl false) = cupStep i S := rfl
      rw [e, cupStep_of_length_lt (by omega)]
      exact hS
  · have e : Model.step S (ν, i, Sum.inl true) = capStep ν i S := rfl
    have hrow : S.row = S.row.take i ++ S.row.drop i := (List.take_append_drop i S.row).symm
    have h0 := hf _ ⟨false, rfl⟩
    have h1 := hf _ ⟨true, rfl⟩
    have hnd := hS.nodup
    rw [hrow] at h0 h1 hnd
    rw [List.mem_append] at h0 h1
    rw [e]
    refine ⟨hS.pairing, ?_, ?_⟩
    · show (S.row.take i ++ Pt.leg ν false :: Pt.leg ν true :: S.row.drop i).Nodup
      rw [List.nodup_append] at hnd ⊢
      refine ⟨hnd.1, ?_, ?_⟩
      · rw [List.nodup_cons, List.nodup_cons]
        refine ⟨?_, fun h => h1 (Or.inr h), hnd.2.1⟩
        simp only [List.mem_cons, Pt.leg.injEq, Bool.false_eq_true, and_false, false_or]
        exact fun h => h0 (Or.inr h)
      · intro a ha b hb
        simp only [List.mem_cons] at hb
        rcases hb with rfl | rfl | hb
        · exact fun h => h0 (Or.inl (h ▸ ha))
        · exact fun h => h1 (Or.inl (h ▸ ha))
        · exact hnd.2.2 a ha b hb
    · intro x hx
      show ∀ c k, x ≠ Pt.dart c k
      have hx' : x ∈ S.row.take i ++ Pt.leg ν false :: Pt.leg ν true :: S.row.drop i := hx
      simp only [List.mem_append, List.mem_cons] at hx'
      rcases hx' with hx' | rfl | rfl | hx'
      · exact hS.marker x (List.mem_of_mem_take hx')
      · exact fun c k h => nomatch h
      · exact fun c k h => nomatch h
      · exact hS.marker x (List.mem_of_mem_drop hx')
  · have e : Model.step S (ν, i, Sum.inr ⟨k, lab⟩) = boxStep ν i S := rfl
    by_cases hi : i + 2 ≤ S.row.length
    · obtain ⟨l, r, p, q, hrow, hl⟩ := exists_row_eq hi
      rw [e, boxStep_of_row ν hrow hl]
      have h1 := hf _ ⟨1, rfl⟩
      have h2 := hf _ ⟨2, rfl⟩
      have hnd := hS.nodup
      rw [hrow] at h1 h2 hnd
      simp only [List.mem_append, List.mem_cons, not_or] at h1 h2
      refine ⟨(hS.pairing.detach _ _).detach _ _, ?_, ?_⟩
      · show (l ++ Pt.mark ν 1 :: Pt.mark ν 2 :: r).Nodup
        rw [List.nodup_append] at hnd ⊢
        have hr : r.Nodup := (List.nodup_cons.1 (List.nodup_cons.1 hnd.2.1).2).2
        refine ⟨hnd.1, ?_, ?_⟩
        · rw [List.nodup_cons, List.nodup_cons]
          refine ⟨?_, h2.2.2.2, hr⟩
          simp only [List.mem_cons, Pt.mark.injEq, true_and]
          rintro (h | h)
          · exact absurd h (by decide)
          · exact h1.2.2.2 h
        · intro a ha b hb
          simp only [List.mem_cons] at hb
          rcases hb with rfl | rfl | hb
          · exact fun h => h1.1 (h ▸ ha)
          · exact fun h => h2.1 (h ▸ ha)
          · exact hnd.2.2 a ha b (by simp [hb])
      · intro x hx
        show ∀ c k, x ≠ Pt.dart c k
        have hx' : x ∈ l ++ Pt.mark ν 1 :: Pt.mark ν 2 :: r := hx
        simp only [List.mem_append, List.mem_cons] at hx'
        rcases hx' with hx' | rfl | rfl | hx'
        · exact hS.marker x (by rw [hrow]; simp [hx'])
        · exact fun c k h => nomatch h
        · exact fun c k h => nomatch h
        · exact hS.marker x (by rw [hrow]; simp [hx'])
    · rw [e, boxStep_of_length_lt ν (by omega)]
      exact hS

/-- Reading a slice keeps the other names fresh. -/
theorem Fresh.step {S : St} (hS : WF S) {ng ng' : ℕ × Slice Label} (hf' : Fresh S ng')
    (hd : Disjoint (named ng) (named ng')) : Fresh (Model.step S ng) ng' := by
  intro x hx
  have hx' : x ∉ named ng := fun h => Set.disjoint_left.1 hd h hx
  obtain ⟨hex, hxr⟩ := hf' x hx
  have hb : base x ∉ S.row ∧ base x ∉ named ng := by
    rcases base_named hx with ⟨c, k, hck⟩ | hb
    · rw [hck]
      refine ⟨fun h => hS.marker _ h c k rfl, fun h => ?_⟩
      obtain ⟨ν, i, (_ | _) | ⟨k', lab⟩⟩ := ng
      · exact h
      · obtain ⟨b, hb⟩ := h
        exact nomatch hb
      · obtain ⟨j, hj⟩ := h
        exact nomatch hj
    · exact ⟨(hf' _ hb).2, fun h => Set.disjoint_left.1 hd h hb⟩
  refine ⟨?_, fun h => ?_⟩
  · rw [step_e_of hS hxr hx' (hex ▸ hb.1) (hex ▸ hb.2), hex]
  · rcases mem_row_step h with h | h
    · exact hxr h
    · exact hx' h

/-- Reading named slices whose names are fresh and admissible keeps a state well formed. -/
theorem WF.runWord {S : St} (hS : WF S) {nw : List (ℕ × Slice Label)} (hadm : Admissible nw)
    (hf : ∀ ng ∈ nw, Fresh S ng) : WF (Model.runWord nw S) := by
  induction nw generalizing S with
  | nil => exact hS
  | cons ng nw ih =>
    rw [Admissible, List.pairwise_cons] at hadm
    exact ih (hS.step fun x hx => (hf ng List.mem_cons_self x hx).2) hadm.2 fun ng' h' =>
      Fresh.step hS (hf ng' (List.mem_cons_of_mem _ h')) (hadm.1 ng' h')

/-- Names that are fresh before named slices with other names are read are fresh after. -/
theorem Fresh.runWord {S : St} (hS : WF S) {nw : List (ℕ × Slice Label)} (hadm : Admissible nw)
    (hf : ∀ ng ∈ nw, Fresh S ng) {ng' : ℕ × Slice Label} (hf' : Fresh S ng')
    (hd : ∀ ng ∈ nw, Disjoint (named ng) (named ng')) : Fresh (Model.runWord nw S) ng' := by
  induction nw generalizing S with
  | nil => exact hf'
  | cons ng nw ih =>
    rw [Admissible, List.pairwise_cons] at hadm
    exact ih (hS.step fun x hx => (hf ng List.mem_cons_self x hx).2) hadm.2
      (fun ng'' h'' => Fresh.step hS (hf ng'' (List.mem_cons_of_mem _ h'')) (hadm.1 ng'' h''))
      (Fresh.step hS hf' (hd ng (List.mem_cons_self)))
      fun ng'' h'' => hd ng'' (List.mem_cons_of_mem _ h'')

/-! ### Pairings that correspond -/

/-- The pairings `e` and `e'` correspond on the set `L`, up to the permutation `π` of the
points: `L` is closed under `e'`, and `π` carries the partner under `e'` of a point of `L` to the
partner under `e` of its image. -/
structure Agree (π : Equiv.Perm Pt) (L : Set Pt) (e e' : Pt → Pt) : Prop where
  pairing : IsPairing e
  pairing' : IsPairing e'
  closed : ∀ x ∈ L, e' x ∈ L
  agree : ∀ x ∈ L, e (π x) = π (e' x)

/-- Pairings that correspond still do after corresponding pairs are cut out, on the points
other than those of the pair. -/
theorem Agree.detach {π : Equiv.Perm Pt} {L : Set Pt} {e e' : Pt → Pt} (h : Agree π L e e')
    {a b : Pt} (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) :
    Agree π (L \ {a, b}) (detach e (π a) (π b)) (detach e' a b) := by
  have hπab : π a ≠ π b := fun h' => hab (π.injective h')
  have inv : ∀ p q, e' p = q → e' q = p := fun p q hpq => by rw [← hpq, h.pairing'.1]
  have hne := h.pairing'.2
  refine ⟨h.pairing.detach _ _, h.pairing'.detach _ _, ?_, ?_⟩
  · rintro x ⟨hx, hxab⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hxab
    have hcx := h.closed x hx
    have hca := h.closed a ha
    have hcb := h.closed b hb
    rw [detach_apply_eq_ite h.pairing'.1 h.pairing'.2 hab, if_neg hxab.1, if_neg hxab.2]
    refine ⟨?_, ?_⟩
    · split_ifs <;> assumption
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      grind
  · rintro x ⟨hx, hxab⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hxab
    have h1 := h.agree x hx
    have h2 := h.agree a ha
    have h3 := h.agree b hb
    have hinj := π.injective
    rw [detach_apply_eq_ite h.pairing.1 h.pairing.2 hπab,
      detach_apply_eq_ite h.pairing'.1 h.pairing'.2 hab, if_neg hxab.1, if_neg hxab.2,
      if_neg fun h' => hxab.1 (hinj h'), if_neg fun h' => hxab.2 (hinj h'), h1, h2, h3]
    by_cases hxa : e' x = a
    · rw [if_pos hxa, if_pos (congrArg π hxa)]
    · rw [if_neg hxa, if_neg fun h' => hxa (hinj h')]
      by_cases hxb : e' x = b
      · rw [if_pos hxb, if_pos (congrArg π hxb)]
      · rw [if_neg hxb, if_neg fun h' => hxb (hinj h')]

/-- Two states correspond on the set `L`, up to the permutation `π` of the points: their
pairings correspond, `π` carries the row of the second state to the row of the first, and the
points that hang in the second state belong to `L`. -/
structure Sim (π : Equiv.Perm Pt) (L : Set Pt) (S S' : St) : Prop extends Agree π L S.e S'.e where
  nodup' : S'.row.Nodup
  marker' : ∀ x ∈ S'.row, ∀ c k, x ≠ Pt.dart c k
  row : S.row = S'.row.map π
  row_mem : ∀ x ∈ S'.row, x ∈ L

theorem Sim.wf' {π : Equiv.Perm Pt} {L : Set Pt} {S S' : St} (h : Sim π L S S') : WF S' :=
  ⟨h.pairing', h.nodup', h.marker'⟩

/-- Reading the same named slice keeps two states in correspondence, when the points that carry
its name are points of comparison, fixed by the permutation, that do not hang: the points of
comparison that are lost hung before or carry the name. -/
theorem Sim.step {π : Equiv.Perm Pt} {L : Set Pt} {S S' : St} (h : Sim π L S S')
    {ng : ℕ × Slice Label} (hf : ∀ x ∈ named ng, x ∈ L ∧ π x = x ∧ x ∉ S'.row) :
    ∃ L' : Set Pt, L' ⊆ L ∧ (∀ x ∈ L, x ∉ L' → x ∈ S'.row ∨ x ∈ named ng) ∧
      Sim π L' (Model.step S ng) (Model.step S' ng) ∧
      (Model.step S ng).loops + S'.loops = (Model.step S' ng).loops + S.loops := by
  have hwf : WF (Model.step S' ng) := h.wf'.step fun x hx => (hf x hx).2.2
  have hlen : S.row.length = S'.row.length := by rw [h.row, List.length_map]
  obtain ⟨ν, i, (_ | _) | ⟨k, lab⟩⟩ := ng
  · have e : ∀ T : St, Model.step T (ν, i, Sum.inl false) = cupStep i T := fun _ => rfl
    rw [e] at hwf
    by_cases hi : i + 2 ≤ S'.row.length
    · obtain ⟨l, r, p, q, hrow, hl⟩ := exists_row_eq hi
      have hrow' : S.row = l.map π ++ π p :: π q :: r.map π := by rw [h.row, hrow]; simp
      have hl' : (l.map π).length = i := by rw [List.length_map, hl]
      have hp : p ∈ S'.row := by rw [hrow]; simp
      have hq : q ∈ S'.row := by rw [hrow]; simp
      have hnd := h.nodup'
      rw [hrow] at hnd
      have hpq : p ≠ q := by
        intro hpq
        have := (List.nodup_append.1 hnd).2.1
        rw [hpq] at this
        exact (List.nodup_cons.1 this).1 (by simp)
      rw [e, e]
      rw [cupStep_of_row hrow hl] at hwf ⊢
      rw [cupStep_of_row hrow' hl']
      refine ⟨L \ {p, q}, Set.sdiff_subset, ?_, ?_, ?_⟩
      · intro x hx hx'
        left
        by_contra hcon
        apply hx'
        refine ⟨hx, ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨fun hxp => hcon (hxp ▸ hp), fun hxq => hcon (hxq ▸ hq)⟩
      · refine { toAgree := h.toAgree.detach (h.row_mem p hp) (h.row_mem q hq) hpq
                 nodup' := hwf.nodup
                 marker' := hwf.marker
                 row := by simp
                 row_mem := ?_ }
        intro x hx
        have hx' : x ∈ l ++ r := hx
        refine ⟨h.row_mem x
          (by rw [hrow]; simp only [List.mem_append, List.mem_cons] at hx' ⊢; tauto), ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        rw [List.nodup_append] at hnd
        rw [List.mem_append] at hx'
        constructor
        · rintro rfl
          rcases hx' with hx' | hx'
          · exact hnd.2.2 x hx' x (by simp) rfl
          · exact (List.nodup_cons.1 hnd.2.1).1 (by simp [hx'])
        · rintro rfl
          rcases hx' with hx' | hx'
          · exact hnd.2.2 x hx' x (by simp) rfl
          · exact (List.nodup_cons.1 (List.nodup_cons.1 hnd.2.1).2).1 hx'
      · show S.loops + (if S.e (π p) = π q then 1 else 0) + S'.loops =
          S'.loops + (if S'.e p = q then 1 else 0) + S.loops
        have hiff : S.e (π p) = π q ↔ S'.e p = q := by
          rw [h.agree p (h.row_mem p hp)]
          exact π.injective.eq_iff
        rw [if_congr hiff rfl rfl]
        omega
    · rw [e, e, cupStep_of_length_lt (by omega), cupStep_of_length_lt (by omega)]
      exact ⟨L, subset_rfl, fun x hx hx' => absurd hx hx', h, Nat.add_comm _ _⟩
  · have e : ∀ T : St, Model.step T (ν, i, Sum.inl true) = capStep ν i T := fun _ => rfl
    rw [e] at hwf
    rw [e, e]
    refine ⟨L, subset_rfl, fun x hx hx' => absurd hx hx', ?_, Nat.add_comm _ _⟩
    refine { toAgree := h.toAgree
             nodup' := hwf.nodup
             marker' := hwf.marker
             row := ?_
             row_mem := ?_ }
    · show S.row.take i ++ Pt.leg ν false :: Pt.leg ν true :: S.row.drop i =
        (S'.row.take i ++ Pt.leg ν false :: Pt.leg ν true :: S'.row.drop i).map π
      rw [h.row, List.map_append, List.map_cons, List.map_cons, List.map_take, List.map_drop,
        (hf _ ⟨false, rfl⟩).2.1, (hf _ ⟨true, rfl⟩).2.1]
    · intro x hx
      have hx' : x ∈ S'.row.take i ++ Pt.leg ν false :: Pt.leg ν true :: S'.row.drop i := hx
      simp only [List.mem_append, List.mem_cons] at hx'
      rcases hx' with hx' | rfl | rfl | hx'
      · exact h.row_mem x (List.mem_of_mem_take hx')
      · exact (hf _ ⟨false, rfl⟩).1
      · exact (hf _ ⟨true, rfl⟩).1
      · exact h.row_mem x (List.mem_of_mem_drop hx')
  · have e : ∀ T : St, Model.step T (ν, i, Sum.inr ⟨k, lab⟩) = boxStep ν i T := fun _ => rfl
    rw [e] at hwf
    by_cases hi : i + 2 ≤ S'.row.length
    · obtain ⟨l, r, p, q, hrow, hl⟩ := exists_row_eq hi
      have hrow' : S.row = l.map π ++ π p :: π q :: r.map π := by rw [h.row, hrow]; simp
      have hl' : (l.map π).length = i := by rw [List.length_map, hl]
      have hp : p ∈ S'.row := by rw [hrow]; simp
      have hq : q ∈ S'.row := by rw [hrow]; simp
      have hnd := h.nodup'
      rw [hrow] at hnd
      have hpq : p ≠ q := by
        intro hpq
        have := (List.nodup_append.1 hnd).2.1
        rw [hpq] at this
        exact (List.nodup_cons.1 this).1 (by simp)
      have hm : ∀ j, Pt.mark ν j ∈ L ∧ π (Pt.mark ν j) = Pt.mark ν j ∧ Pt.mark ν j ∉ S'.row :=
        fun j => hf _ ⟨j, rfl⟩
      have hpm : ∀ j, p ≠ Pt.mark ν j := fun j hj => (hm j).2.2 (hj ▸ hp)
      have hqm : ∀ j, q ≠ Pt.mark ν j := fun j hj => (hm j).2.2 (hj ▸ hq)
      have h03 : Pt.mark ν 0 ≠ Pt.mark ν 3 := by simp; decide
      rw [e, e]
      rw [boxStep_of_row ν hrow hl] at hwf ⊢
      rw [boxStep_of_row ν hrow' hl']
      have hA1 := h.toAgree.detach (h.row_mem p hp) (hm 0).1 (hpm 0)
      have hq1 : q ∈ L \ {p, Pt.mark ν 0} := by
        refine ⟨h.row_mem q hq, ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨fun hh => hpq hh.symm, hqm 0⟩
      have hm3 : Pt.mark ν 3 ∈ L \ {p, Pt.mark ν 0} := by
        refine ⟨(hm 3).1, ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨fun hh => hpm 3 hh.symm, fun hh => h03 hh.symm⟩
      have hA2 := hA1.detach hq1 hm3 (hqm 3)
      rw [(hm 0).2.1, (hm 3).2.1] at hA2
      refine ⟨(L \ {p, Pt.mark ν 0}) \ {q, Pt.mark ν 3},
        Set.sdiff_subset.trans Set.sdiff_subset, ?_, ?_, Nat.add_comm _ _⟩
      · intro x hx hx'
        by_contra hcon
        rw [not_or] at hcon
        apply hx'
        refine ⟨⟨hx, ?_⟩, ?_⟩
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          exact ⟨fun hxp => hcon.1 (hxp ▸ hp), fun hxm => hcon.2 ⟨0, hxm⟩⟩
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          exact ⟨fun hxq => hcon.1 (hxq ▸ hq), fun hxm => hcon.2 ⟨3, hxm⟩⟩
      · refine { toAgree := hA2
                 nodup' := hwf.nodup
                 marker' := hwf.marker
                 row := ?_
                 row_mem := ?_ }
        · show l.map π ++ Pt.mark ν 1 :: Pt.mark ν 2 :: r.map π =
            (l ++ Pt.mark ν 1 :: Pt.mark ν 2 :: r).map π
          rw [List.map_append, List.map_cons, List.map_cons, (hm 1).2.1, (hm 2).2.1]
        · intro x hx
          have hx' : x ∈ l ++ Pt.mark ν 1 :: Pt.mark ν 2 :: r := hx
          have hxL : x ∈ L := by
            simp only [List.mem_append, List.mem_cons] at hx'
            rcases hx' with hx' | rfl | rfl | hx'
            · exact h.row_mem x (by rw [hrow]; simp [hx'])
            · exact (hm 1).1
            · exact (hm 2).1
            · exact h.row_mem x (by rw [hrow]; simp [hx'])
          have hnd' := hwf.nodup
          have hxp : x ≠ p ∧ x ≠ q := by
            simp only [List.mem_append, List.mem_cons] at hx'
            rw [List.nodup_append] at hnd
            rcases hx' with hx' | rfl | rfl | hx'
            · exact ⟨fun hh => hnd.2.2 x hx' p (by simp) hh, fun hh => hnd.2.2 x hx' q (by simp) hh⟩
            · exact ⟨fun hh => hpm 1 hh.symm, fun hh => hqm 1 hh.symm⟩
            · exact ⟨fun hh => hpm 2 hh.symm, fun hh => hqm 2 hh.symm⟩
            · have h1 := (List.nodup_cons.1 hnd.2.1).1
              have h2 := (List.nodup_cons.1 (List.nodup_cons.1 hnd.2.1).2).1
              exact ⟨fun hh => h1 (by simp [← hh, hx']), fun hh => h2 (hh ▸ hx')⟩
          have hxm : x ≠ Pt.mark ν 0 ∧ x ≠ Pt.mark ν 3 := by
            simp only [List.mem_append, List.mem_cons] at hx'
            rcases hx' with hx' | rfl | rfl | hx'
            · exact ⟨fun hh => (hm 0).2.2 (by rw [← hh, hrow]; simp [hx']),
                fun hh => (hm 3).2.2 (by rw [← hh, hrow]; simp [hx'])⟩
            · constructor <;> (simp; decide)
            · constructor <;> (simp; decide)
            · exact ⟨fun hh => (hm 0).2.2 (by rw [← hh, hrow]; simp [hx']),
                fun hh => (hm 3).2.2 (by rw [← hh, hrow]; simp [hx'])⟩
          refine ⟨⟨hxL, ?_⟩, ?_⟩
          · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
            exact ⟨hxp.1, hxm.1⟩
          · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
            exact ⟨hxp.2, hxm.2⟩
    · rw [e, e, boxStep_of_length_lt ν (by omega), boxStep_of_length_lt ν (by omega)]
      exact ⟨L, subset_rfl, fun x hx hx' => absurd hx hx', h, Nat.add_comm _ _⟩

/-- Reading the same named slices keeps two states in correspondence, when the names are
admissible and the points that carry them are points of comparison, fixed by the permutation,
that do not hang.  No dart is lost from the points of comparison, and the two readings close up
the same number of strings. -/
theorem Sim.runWord {π : Equiv.Perm Pt} {L : Set Pt} {S S' : St} (h : Sim π L S S')
    {nw : List (ℕ × Slice Label)} (hadm : Admissible nw)
    (hf : ∀ ng ∈ nw, ∀ x ∈ named ng, x ∈ L ∧ π x = x ∧ x ∉ S'.row) :
    ∃ L' : Set Pt, L' ⊆ L ∧ (∀ c k, Pt.dart c k ∈ L → Pt.dart c k ∈ L') ∧
      Sim π L' (Model.runWord nw S) (Model.runWord nw S') ∧
      (Model.runWord nw S).loops + S'.loops = (Model.runWord nw S').loops + S.loops := by
  induction nw generalizing L S S' with
  | nil => exact ⟨L, subset_rfl, fun _ _ hd => hd, h, Nat.add_comm _ _⟩
  | cons ng nw ih =>
    rw [Admissible, List.pairwise_cons] at hadm
    obtain ⟨L₁, hL₁, hlost, hsim, hloops⟩ := h.step (hf ng List.mem_cons_self)
    have hf₁ : ∀ ng' ∈ nw, ∀ x ∈ named ng', x ∈ L₁ ∧ π x = x ∧ x ∉ (Model.step S' ng).row := by
      intro ng' hng' x hx
      obtain ⟨hxL, hπ, hxr⟩ := hf ng' (List.mem_cons_of_mem _ hng') x hx
      have hdis : x ∉ named ng := fun hh => Set.disjoint_left.1 (hadm.1 ng' hng') hh hx
      refine ⟨?_, hπ, fun hh => ?_⟩
      · by_contra hcon
        rcases hlost x hxL hcon with hh | hh
        · exact hxr hh
        · exact hdis hh
      · rcases mem_row_step hh with hh | hh
        · exact hxr hh
        · exact hdis hh
    obtain ⟨L₂, hL₂, hdart, hsim₂, hloops₂⟩ := ih hsim hadm.2 hf₁
    refine ⟨L₂, hL₂.trans hL₁, fun c k hd => hdart c k ?_, hsim₂, ?_⟩
    · by_contra hcon
      rcases hlost _ hd hcon with hh | hh
      · exact h.marker' _ hh c k rfl
      · obtain ⟨ν, i, (_ | _) | ⟨k', lab⟩⟩ := ng
        · exact hh
        · obtain ⟨b, hb⟩ := hh
          exact nomatch hb
        · obtain ⟨j, hj⟩ := hh
          exact nomatch hj
    · rw [runWord_cons, runWord_cons]
      omega

/-! ### Cutting a pair of darts out of the pairing of a state -/

/-- The state with the pair `d`, `d'` cut out of its pairing; if the two points were paired, a
string closes up. -/
def cut (d d' : Pt) (S : St) : St :=
  ⟨detach S.e d d', S.row, S.loops + if S.e d = d' then 1 else 0⟩

/-- Cutting a pair of darts out of the pairing commutes with reading a slice of another
name. -/
theorem step_cut {S : St} (hS : WF S) {ng : ℕ × Slice Label} (hf : Fresh S ng) {c c' : ℕ}
    {k k' : ZMod 4} (hne : Pt.dart c k ≠ Pt.dart c' k') (hc : ∀ j, Pt.mark c j ∉ named ng)
    (hc' : ∀ j, Pt.mark c' j ∉ named ng) :
    Model.step (cut (Pt.dart c k) (Pt.dart c' k') S) ng =
      cut (Pt.dart c k) (Pt.dart c' k') (Model.step S ng) := by
  have he := hS.pairing.1
  have hn := hS.pairing.2
  obtain ⟨ν, i, (_ | _) | ⟨j, lab⟩⟩ := ng
  · have e : ∀ T : St, Model.step T (ν, i, Sum.inl false) = cupStep i T := fun _ => rfl
    rw [e, e]
    by_cases hi : i + 2 ≤ S.row.length
    · obtain ⟨l, r, p, q, hrow, hl⟩ := exists_row_eq hi
      have hp : p ∈ S.row := by rw [hrow]; simp
      have hq : q ∈ S.row := by rw [hrow]; simp
      have hnd := hS.nodup
      rw [hrow] at hnd
      have hpq : p ≠ q := by
        intro hpq
        have := (List.nodup_append.1 hnd).2.1
        rw [hpq] at this
        exact (List.nodup_cons.1 this).1 (by simp)
      have hrow' : (cut (Pt.dart c k) (Pt.dart c' k') S).row = l ++ p :: q :: r := hrow
      rw [cupStep_of_row hrow hl, cupStep_of_row hrow' hl]
      have h1 := (hS.marker p hp c k).symm
      have h2 := (hS.marker q hq c k).symm
      have h3 := (hS.marker p hp c' k').symm
      have h4 := (hS.marker q hq c' k').symm
      refine St.ext ?_ rfl ?_
      · exact detach_detach_comm he hn hne hpq h1 h2 h3 h4
      · have := detach_closed_comm he hn hne hpq h1 h2 h3 h4
        show S.loops + (if S.e (Pt.dart c k) = Pt.dart c' k' then 1 else 0) +
            (if detach S.e (Pt.dart c k) (Pt.dart c' k') p = q then 1 else 0) =
          S.loops + (if S.e p = q then 1 else 0) +
            (if detach S.e p q (Pt.dart c k) = Pt.dart c' k' then 1 else 0)
        omega
    · rw [cupStep_of_length_lt (S := S) (by omega),
        cupStep_of_length_lt (S := cut (Pt.dart c k) (Pt.dart c' k') S)
          (by show S.row.length < _; omega)]
  · rfl
  · have e : ∀ T : St, Model.step T (ν, i, Sum.inr ⟨j, lab⟩) = boxStep ν i T := fun _ => rfl
    rw [e, e]
    by_cases hi : i + 2 ≤ S.row.length
    · obtain ⟨l, r, p, q, hrow, hl⟩ := exists_row_eq hi
      have hp : p ∈ S.row := by rw [hrow]; simp
      have hq : q ∈ S.row := by rw [hrow]; simp
      have hrow' : (cut (Pt.dart c k) (Pt.dart c' k') S).row = l ++ p :: q :: r := hrow
      rw [boxStep_of_row ν hrow hl, boxStep_of_row ν hrow' hl]
      have hcν : c ≠ ν := fun hh => hc 0 ⟨0, by rw [hh]⟩
      have hcν' : c' ≠ ν := fun hh => hc' 0 ⟨0, by rw [hh]⟩
      have hm : ∀ t, S.e (Pt.mark ν t) = Pt.dart ν t ∧ Pt.mark ν t ∉ S.row := fun t => hf _ ⟨t, rfl⟩
      have hpm : ∀ t, p ≠ Pt.mark ν t := fun t hh => (hm t).2 (hh ▸ hp)
      have hqm : ∀ t, q ≠ Pt.mark ν t := fun t hh => (hm t).2 (hh ▸ hq)
      have h1 := (hS.marker p hp c k).symm
      have h2 := (hS.marker q hq c k).symm
      have h3 := (hS.marker p hp c' k').symm
      have h4 := (hS.marker q hq c' k').symm
      have d1 : ∀ t, Pt.dart c k ≠ Pt.mark ν t := fun t hh => nomatch hh
      have d2 : ∀ t, Pt.dart c' k' ≠ Pt.mark ν t := fun t hh => nomatch hh
      have P1 := hS.pairing.detach p (Pt.mark ν 0)
      have c1 := detach_detach_comm he hn hne (hpm 0) h1 (d1 0) h3 (d2 0)
      have c2 := detach_detach_comm P1.1 P1.2 hne (hqm 3) h2 (d1 3) h4 (d2 3)
      have l1 := detach_closed_comm he hn hne (hpm 0) h1 (d1 0) h3 (d2 0)
      have l2 := detach_closed_comm P1.1 P1.2 hne (hqm 3) h2 (d1 3) h4 (d2 3)
      -- the points that hang are not paired with the marks of the new box
      have z1 : S.e p ≠ Pt.mark ν 0 := fun hh => hS.marker p hp ν 0
        (by rw [← (hm 0).1, ← hh, he])
      have hdm : ∀ t, detach S.e (Pt.dart c k) (Pt.dart c' k') (Pt.mark ν t) = Pt.dart ν t := by
        intro t
        rw [detach_of_apply_ne he (d1 t).symm (d2 t).symm, (hm t).1]
        · rw [(hm t).1]; exact fun hh => hcν (by injection hh with h1 h2; exact h1.symm)
        · rw [(hm t).1]; exact fun hh => hcν' (by injection hh with h1 h2; exact h1.symm)
      have Pc := hS.pairing.detach (Pt.dart c k) (Pt.dart c' k')
      have z2 : detach S.e (Pt.dart c k) (Pt.dart c' k') p ≠ Pt.mark ν 0 := fun hh =>
        hS.marker p hp ν 0 (by rw [← hdm 0, ← hh, Pc.1])
      have hpm1 : detach S.e p (Pt.mark ν 0) (Pt.mark ν 3) = Pt.dart ν 3 := by
        rw [detach_of_apply_ne he (hpm 3).symm (by simp; decide), (hm 3).1]
        · rw [(hm 3).1]; exact (hS.marker p hp ν 3).symm
        · rw [(hm 3).1]; exact fun hh => nomatch hh
      have z3 : detach S.e p (Pt.mark ν 0) q ≠ Pt.mark ν 3 := fun hh =>
        hS.marker q hq ν 3 (by rw [← hpm1, ← hh, P1.1])
      have Pc1 := P1.detach (Pt.dart c k) (Pt.dart c' k')
      have hdm1 : detach (detach S.e p (Pt.mark ν 0)) (Pt.dart c k) (Pt.dart c' k') (Pt.mark ν 3) =
          Pt.dart ν 3 := by
        rw [detach_of_apply_ne P1.1 (d1 3).symm (d2 3).symm, hpm1]
        · rw [hpm1]; exact fun hh => hcν (by injection hh with h1 h2; exact h1.symm)
        · rw [hpm1]; exact fun hh => hcν' (by injection hh with h1 h2; exact h1.symm)
      have z4 : detach (detach S.e p (Pt.mark ν 0)) (Pt.dart c k) (Pt.dart c' k') q ≠
          Pt.mark ν 3 := fun hh => hS.marker q hq ν 3 (by rw [← hdm1, ← hh, Pc1.1])
      refine St.ext ?_ rfl ?_
      · show detach (detach (detach S.e (Pt.dart c k) (Pt.dart c' k')) p (Pt.mark ν 0)) q
            (Pt.mark ν 3) =
          detach (detach (detach S.e p (Pt.mark ν 0)) q (Pt.mark ν 3)) (Pt.dart c k)
            (Pt.dart c' k')
        rw [c1, c2]
      · show S.loops + (if S.e (Pt.dart c k) = Pt.dart c' k' then 1 else 0) =
          S.loops + (if detach (detach S.e p (Pt.mark ν 0)) q (Pt.mark ν 3) (Pt.dart c k) =
            Pt.dart c' k' then 1 else 0)
        rw [if_neg z2, if_neg z1] at l1
        rw [if_neg z4, if_neg z3] at l2
        omega
    · rw [boxStep_of_length_lt (S := S) ν (by omega),
        boxStep_of_length_lt (S := cut (Pt.dart c k) (Pt.dart c' k') S) ν
          (by show S.row.length < _; omega)]

/-- Cutting a pair of darts out of the pairing commutes with reading named slices of other
names. -/
theorem runWord_cut {S : St} (hS : WF S) {nw : List (ℕ × Slice Label)} (hadm : Admissible nw)
    (hf : ∀ ng ∈ nw, Fresh S ng) {c c' : ℕ} {k k' : ZMod 4} (hne : Pt.dart c k ≠ Pt.dart c' k')
    (hc : ∀ ng ∈ nw, ∀ j, Pt.mark c j ∉ named ng) (hc' : ∀ ng ∈ nw, ∀ j, Pt.mark c' j ∉ named ng) :
    Model.runWord nw (cut (Pt.dart c k) (Pt.dart c' k') S) =
      cut (Pt.dart c k) (Pt.dart c' k') (Model.runWord nw S) := by
  induction nw generalizing S with
  | nil => rfl
  | cons ng nw ih =>
    rw [Admissible, List.pairwise_cons] at hadm
    rw [runWord_cons, runWord_cons, step_cut hS (hf ng List.mem_cons_self) hne
      (hc ng List.mem_cons_self) (hc' ng List.mem_cons_self)]
    exact ih (hS.step fun x hx => (hf ng List.mem_cons_self x hx).2) hadm.2
      (fun ng' h' => Fresh.step hS (hf ng' (List.mem_cons_of_mem _ h')) (hadm.1 ng' h'))
      (fun ng' h' => hc ng' (List.mem_cons_of_mem _ h'))
      (fun ng' h' => hc' ng' (List.mem_cons_of_mem _ h'))

/-! ### Carrying the pairing of a state along by a permutation -/

/-- The state whose pairing is the pairing of `S` carried along by the permutation `P`. -/
def conj (P : Equiv.Perm Pt) (S : St) : St :=
  ⟨fun x => P (S.e (P.symm x)), S.row, S.loops⟩

/-- Carrying the pairing along by a permutation that fixes the points that hang and the points
that carry the name of a slice commutes with reading the slice. -/
theorem step_conj {S : St} {P : Equiv.Perm Pt} {ng : ℕ × Slice Label}
    (hrow : ∀ x ∈ S.row, P x = x) (hn : ∀ x ∈ named ng, P x = x) :
    Model.step (conj P S) ng = conj P (Model.step S ng) := by
  obtain ⟨ν, i, (_ | _) | ⟨j, lab⟩⟩ := ng
  · have e : ∀ T : St, Model.step T (ν, i, Sum.inl false) = cupStep i T := fun _ => rfl
    rw [e, e]
    by_cases hi : i + 2 ≤ S.row.length
    · obtain ⟨l, r, p, q, hrow', hl⟩ := exists_row_eq hi
      have hp : P p = p := hrow p (by rw [hrow']; simp)
      have hq : P q = q := hrow q (by rw [hrow']; simp)
      have hrow'' : (conj P S).row = l ++ p :: q :: r := hrow'
      rw [cupStep_of_row hrow' hl, cupStep_of_row hrow'' hl]
      refine St.ext (detach_conj P S.e hp hq) rfl ?_
      have hp' : P.symm p = p := by rw [Equiv.symm_apply_eq, hp]
      have hiff : P (S.e (P.symm p)) = q ↔ S.e p = q := by
        rw [hp']
        constructor
        · intro hh
          rw [← hq] at hh
          exact P.injective hh
        · intro hh
          rw [hh, hq]
      show S.loops + (if P (S.e (P.symm p)) = q then 1 else 0) =
        S.loops + (if S.e p = q then 1 else 0)
      rw [if_congr hiff rfl rfl]
    · rw [cupStep_of_length_lt (S := S) (by omega),
        cupStep_of_length_lt (S := conj P S) (by show S.row.length < _; omega)]
  · rfl
  · have e : ∀ T : St, Model.step T (ν, i, Sum.inr ⟨j, lab⟩) = boxStep ν i T := fun _ => rfl
    rw [e, e]
    by_cases hi : i + 2 ≤ S.row.length
    · obtain ⟨l, r, p, q, hrow', hl⟩ := exists_row_eq hi
      have hp : P p = p := hrow p (by rw [hrow']; simp)
      have hq : P q = q := hrow q (by rw [hrow']; simp)
      have hrow'' : (conj P S).row = l ++ p :: q :: r := hrow'
      rw [boxStep_of_row ν hrow' hl, boxStep_of_row ν hrow'' hl]
      refine St.ext ?_ rfl rfl
      show detach (detach (fun x => P (S.e (P.symm x))) p (Pt.mark ν 0)) q (Pt.mark ν 3) =
        fun x => P (detach (detach S.e p (Pt.mark ν 0)) q (Pt.mark ν 3) (P.symm x))
      rw [detach_conj P S.e hp (hn _ ⟨0, rfl⟩), detach_conj P _ hq (hn _ ⟨3, rfl⟩)]
    · rw [boxStep_of_length_lt (S := S) ν (by omega),
        boxStep_of_length_lt (S := conj P S) ν (by show S.row.length < _; omega)]

/-- Carrying the pairing along by a permutation that fixes the points that hang and the points
that carry the names of the slices commutes with reading named slices. -/
theorem runWord_conj {S : St} {P : Equiv.Perm Pt} {nw : List (ℕ × Slice Label)}
    (hrow : ∀ x ∈ S.row, P x = x) (hn : ∀ ng ∈ nw, ∀ x ∈ named ng, P x = x) :
    Model.runWord nw (conj P S) = conj P (Model.runWord nw S) := by
  induction nw generalizing S with
  | nil => rfl
  | cons ng nw ih =>
    rw [runWord_cons, runWord_cons, step_conj hrow (hn ng List.mem_cons_self)]
    refine ih (fun x hx => ?_) fun ng' h' => hn ng' (List.mem_cons_of_mem _ h')
    rcases mem_row_step hx with hx | hx
    · exact hrow x hx
    · exact hn ng List.mem_cons_self x hx

/-! ### Names -/

theorem Admissible.left {nw nw' : List (ℕ × Slice Label)} (h : Admissible (nw ++ nw')) :
    Admissible nw :=
  (List.pairwise_append.1 h).1

theorem Admissible.right {nw nw' : List (ℕ × Slice Label)} (h : Admissible (nw ++ nw')) :
    Admissible nw' :=
  (List.pairwise_append.1 h).2.1

theorem Admissible.disjoint {nw nw' : List (ℕ × Slice Label)} (h : Admissible (nw ++ nw'))
    {ng ng' : ℕ × Slice Label} (hng : ng ∈ nw) (hng' : ng' ∈ nw') :
    Disjoint (named ng) (named ng') :=
  (List.pairwise_append.1 h).2.2 ng hng ng' hng'

/-- The state read off an admissible list of named slices is well formed. -/
theorem wf_runWord_init {nw : List (ℕ × Slice Label)} (h : Admissible nw) :
    WF (runWord nw init) :=
  wf_init.runWord h fun ng _ => fresh_init ng

/-- The names of the slices that follow are fresh for the state read off the slices before. -/
theorem fresh_runWord_init {nw nw' : List (ℕ × Slice Label)} (h : Admissible (nw ++ nw'))
    {ng : ℕ × Slice Label} (hng : ng ∈ nw') : Fresh (runWord nw init) ng :=
  Fresh.runWord wf_init h.left (fun ng' _ => fresh_init ng') (fresh_init ng)
    fun _ hng' => h.disjoint hng' hng

theorem boxNames_append (nw nw' : List (ℕ × Slice Label)) :
    boxNames (nw ++ nw') = boxNames nw ++ boxNames nw' := by
  induction nw with
  | nil => rfl
  | cons ng nw ih =>
    obtain ⟨ν, i, (_ | _) | ⟨k, lab⟩⟩ := ng
    · simpa [boxNames] using ih
    · simpa [boxNames] using ih
    · simpa [boxNames] using ih

theorem mem_boxNames {nw : List (ℕ × Slice Label)} {c : ℕ} (h : c ∈ boxNames nw) :
    ∃ ng ∈ nw, ∀ k, Pt.mark c k ∈ named ng := by
  induction nw with
  | nil => exact absurd h (by simp [boxNames])
  | cons ng nw ih =>
    obtain ⟨ν, i, (_ | _) | ⟨k, lab⟩⟩ := ng
    · obtain ⟨ng', h1, h2⟩ := ih h
      exact ⟨ng', List.mem_cons_of_mem _ h1, h2⟩
    · obtain ⟨ng', h1, h2⟩ := ih h
      exact ⟨ng', List.mem_cons_of_mem _ h1, h2⟩
    · rcases List.mem_cons.1 h with rfl | h
      · exact ⟨_, List.mem_cons_self, fun j => ⟨j, rfl⟩⟩
      · obtain ⟨ng', h1, h2⟩ := ih h
        exact ⟨ng', List.mem_cons_of_mem _ h1, h2⟩

/-- Different boxes of an admissible list have different names. -/
theorem nodup_boxNames {nw : List (ℕ × Slice Label)} (h : Admissible nw) :
    (boxNames nw).Nodup := by
  induction nw with
  | nil => exact List.nodup_nil
  | cons ng nw ih =>
    rw [Admissible, List.pairwise_cons] at h
    obtain ⟨ν, i, (_ | _) | ⟨k, lab⟩⟩ := ng
    · exact ih h.2
    · exact ih h.2
    · refine List.nodup_cons.2 ⟨fun hmem => ?_, ih h.2⟩
      obtain ⟨ng', h1, h2⟩ := mem_boxNames hmem
      exact Set.disjoint_left.1 (h.1 ng' h1) ⟨0, rfl⟩ (h2 0)

/-! ### Names by numbers -/

/-- The slices of a list named by the numbers from `N` on. -/
def nameFrom (N : ℕ) (w : List (Slice Label)) : List (ℕ × Slice Label) :=
  (List.range' N w.length).zip w

/-- The slices of a list of slices with names. -/
theorem map_snd_nameFrom (N : ℕ) (w : List (Slice Label)) : (nameFrom N w).map Prod.snd = w := by
  unfold nameFrom
  rw [List.map_snd_zip]
  simp

/-- The names of a list of slices named from `N` on. -/
theorem map_fst_nameFrom (N : ℕ) (w : List (Slice Label)) :
    (nameFrom N w).map Prod.fst = List.range' N w.length := by
  unfold nameFrom
  rw [List.map_fst_zip]
  simp

/-- The kind and the name of a named slice that carries its name: a cap or a box. -/
def key : ℕ × Slice Label → Option (Bool × ℕ)
  | (_, _, Sum.inl false) => none
  | (m, _, Sum.inl true) => some (false, m)
  | (c, _, Sum.inr _) => some (true, c)

/-- The name in the key of a named slice is its name. -/
theorem snd_key {ng : ℕ × Slice Label} {p : Bool × ℕ} (h : key ng = some p) : p.2 = ng.1 := by
  obtain ⟨ν, i, (_ | _) | g⟩ := ng
  · exact absurd h (by simp [key])
  · obtain rfl : (false, ν) = p := Option.some.inj h
    rfl
  · obtain rfl : (true, ν) = p := Option.some.inj h
    rfl

/-- Named slices of different kinds or with different names carry their names on different
points. -/
theorem disjoint_named_of_key {ng ng' : ℕ × Slice Label}
    (h : key ng = none ∨ key ng ≠ key ng') : Disjoint (named ng) (named ng') := by
  obtain ⟨ν, i, (_ | _) | g⟩ := ng
  · exact Set.empty_disjoint _
  · obtain ⟨ν', i', (_ | _) | g'⟩ := ng'
    · exact Set.disjoint_empty _
    · refine Set.disjoint_left.2 ?_
      rintro x ⟨b, rfl⟩ ⟨b', hb'⟩
      rcases h with h | h
      · exact absurd h (by simp [key])
      · exact h (by show some (false, ν) = some (false, ν'); rw [(Pt.leg.inj hb').1])
    · refine Set.disjoint_left.2 ?_
      rintro x ⟨b, rfl⟩ ⟨k, hk⟩
      exact nomatch hk
  · obtain ⟨ν', i', (_ | _) | g'⟩ := ng'
    · exact Set.disjoint_empty _
    · refine Set.disjoint_left.2 ?_
      rintro x ⟨k, rfl⟩ ⟨b, hb⟩
      exact nomatch hb
    · refine Set.disjoint_left.2 ?_
      rintro x ⟨k, rfl⟩ ⟨k', hk'⟩
      rcases h with h | h
      · exact absurd h (by simp [key])
      · exact h (by show some (true, ν) = some (true, ν'); rw [(Pt.mark.inj hk').1])

/-- A list of named slices in which no two caps and no two boxes have the same name has
admissible names. -/
theorem admissible_of_nodup_key {nw : List (ℕ × Slice Label)} (h : (nw.filterMap key).Nodup) :
    Admissible nw := by
  induction nw with
  | nil => exact List.Pairwise.nil
  | cons ng nw ih =>
    rw [Admissible, List.pairwise_cons]
    rcases hk : key ng with _ | k
    · rw [List.filterMap_cons_none hk] at h
      exact ⟨fun ng' _ => disjoint_named_of_key (Or.inl hk), ih h⟩
    · rw [List.filterMap_cons_some hk, List.nodup_cons] at h
      refine ⟨fun ng' h' => disjoint_named_of_key (Or.inr fun e => h.1 ?_), ih h.2⟩
      exact List.mem_filterMap.2 ⟨ng', h', by rw [← e, hk]⟩

/-- The names in the keys of a list of named slices are names of the list. -/
theorem snd_mem_of_mem_filterMap_key {nw : List (ℕ × Slice Label)} {p : Bool × ℕ}
    (h : p ∈ nw.filterMap key) : p.2 ∈ nw.map Prod.fst := by
  obtain ⟨ng, hng, hk⟩ := List.mem_filterMap.1 h
  rw [snd_key hk]
  exact List.mem_map_of_mem (f := Prod.fst) hng

/-- Named slices with different names have different keys. -/
theorem nodup_filterMap_key {nw : List (ℕ × Slice Label)} (h : (nw.map Prod.fst).Nodup) :
    (nw.filterMap key).Nodup := by
  induction nw with
  | nil => exact List.nodup_nil
  | cons ng nw ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases hk : key ng with _ | k
    · rw [List.filterMap_cons_none hk]
      exact ih h.2
    · rw [List.filterMap_cons_some hk, List.nodup_cons]
      refine ⟨fun hmem => h.1 ?_, ih h.2⟩
      rw [← snd_key hk]
      exact snd_mem_of_mem_filterMap_key hmem

/-! ### The points of the darts of a code -/

/-- The point of the dart `d` of a code whose crossings carry the names `bn`. -/
def pt (bn : List ℕ) {n : ℕ} (d : Fin n × ZMod 4) : Pt :=
  Pt.dart (bn.getD d.1 0) d.2

theorem pt_injective {bn : List ℕ} (hnd : bn.Nodup) {n : ℕ} (hn : n ≤ bn.length) :
    Function.Injective (pt bn : Fin n × ZMod 4 → Pt) := by
  rintro ⟨c, k⟩ ⟨c', k'⟩ h
  simp only [pt, Pt.dart.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hc : (c : ℕ) < bn.length := lt_of_lt_of_le c.2 hn
  have hc' : (c' : ℕ) < bn.length := lt_of_lt_of_le c'.2 hn
  rw [List.getD_eq_getElem _ _ hc, List.getD_eq_getElem _ _ hc'] at h1
  exact Prod.ext (Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 h1)) h2

end Model

end BMW

end PlanarAlgebraB
