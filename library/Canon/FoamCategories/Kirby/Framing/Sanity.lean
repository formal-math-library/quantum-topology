/-
Tests of framings and linking numbers of framed tangle diagrams.
-/
import Canon.FoamCategories.Kirby.Framing
import Canon.FoamCategories.Kirby.TangleWord.Sanity
import Canon.Lemmas.Braid.ColourLinking
import Mathlib.Tactic.Ring

/-!
# Tests of framings and linking numbers

* The round circle has framing `0` and a kinked circle `1` or `-1` after the sign of its kink,
  which is its linking number with its push-off in the blackboard framing; the kink does not count
  for a round circle beside it.
* The two Hopf links have linking numbers `-1` and `1`, two circles that lie one above the other
  have `0`.
* The linking number of two components is the signed number of the crossings at which the first
  is above, so nothing is rounded; it does not depend on the order of the components, and it
  changes its sign when one of them is run the other way, which keeps all framings.
* Framed isotopy keeps framings and linking numbers, so circles of two framings are not isotopic.
* A framed tangle that draws the closure of a braid has the linking numbers of the closed braid in
  space, which the integral of Gauss gives; the square of a generator closes to a Hopf link.
-/

namespace FoamCat.FramingTest

open Diagram.Layered FoamCat.TangleWordTest

variable {r : ℕ} {u v : List Bool}

/-- The first of two components, running upwards. -/
def strandA : TangleStrand 2 := (some 0, true)

/-- The second of two components, running upwards. -/
def strandB : TangleStrand 2 := (some 1, true)

/-- Two circles that cross twice: the first is above at the upper crossing if `above` holds. -/
def clasp (above : Bool) : List (TangleLayer 2) :=
  [([], .cup strandA, []), ([strandA, strandA.reverse], .cup strandB, []),
    ([strandA], .cross strandA.reverse strandB true, [strandB.reverse]),
    ([strandA], .cross strandB strandA.reverse (!above), [strandB.reverse]),
    ([], .cap strandA.reverse, [strandB, strandB.reverse]), ([], .cap strandB.reverse, [])]

/-- A circle of the strand `a` with one kink. -/
def kinkedCircle (a : TangleStrand r) (above : Bool) : List (TangleLayer r) :=
  [([], .cup a, []), ([a], .cup a, [a.reverse]), ([], .cross a a above, [a.reverse, a.reverse]),
    ([a], .cap a.reverse, [a.reverse]), ([], .cap a.reverse, [])]

/-- The places of the segments lie below any bound on the numbers of layers and their segments. -/
theorem segmentAt_lt {ls : List (TangleLayer r)} (n : ℕ) (hlen : ls.length ≤ n)
    (hwide : ∀ j < n, ((ls[j]?).map fun l =>
      decide ((layerSegments l j).length ≤ n)).getD true = true)
    {s : ℕ × ℕ} {σ : Segment r} (h : segmentAt ls s = some σ) : s.1 < n ∧ s.2 < n := by
  simp only [segmentAt, Option.bind_eq_some_iff] at h
  obtain ⟨l, hl, hm⟩ := h
  obtain ⟨hj, -⟩ := List.getElem?_eq_some_iff.1 hl
  obtain ⟨hm', -⟩ := List.getElem?_eq_some_iff.1 hm
  refine ⟨by omega, ?_⟩
  have := hwide s.1 (by omega)
  simp only [hl, Option.map_some, Option.getD_some, decide_eq_true_eq] at this
  omega

/-- A list of places is a circuit of a component if its neighbours join up and it has every place
of the component. -/
theorem isCircuit_of_checks {ls : List (TangleLayer r)} (n : ℕ) (hlen : ls.length ≤ n)
    (hwide : ∀ j < n, ((ls[j]?).map fun l =>
      decide ((layerSegments l j).length ≤ n)).getD true = true)
    (i : Fin r) (path : List (ℕ × ℕ)) (hne : path ≠ []) (hnodup : path.Nodup)
    (hname : ∀ s ∈ path, (segmentAt ls s).map (fun σ => σ.strand.1) = some (some i))
    (hchain : List.IsChain (fun s t => (segmentAt ls s).map (·.head) =
      (segmentAt ls t).map (·.tail) ∧ (segmentAt ls s).isSome) (path ++ path.take 1))
    (hall : ∀ j m : Fin n,
      (segmentAt ls (j.val, m.val)).map (fun σ => σ.strand.1) = some (some i) →
        (j.val, m.val) ∈ path) : IsCircuit ls i path := by
  refine ⟨⟨hne, hnodup, fun s hs => ?_, hchain.imp fun s t h => ?_⟩, fun s σ h hi => ?_⟩
  · obtain ⟨σ, h, e⟩ := Option.map_eq_some_iff.1 (hname s hs)
    exact ⟨σ, h, e⟩
  · obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 h.2
    obtain ⟨τ, hτ, e⟩ := Option.map_eq_some_iff.1 (h.1.symm.trans (by rw [hσ]; rfl))
    exact ⟨σ, τ, hσ, hτ, e.symm⟩
  · obtain ⟨hj, hm⟩ := segmentAt_lt n hlen hwide h
    exact hall ⟨s.1, hj⟩ ⟨s.2, hm⟩ (by simp [h, hi])

/-- When every segment has a name there is no curve without one. -/
theorem not_isCycle_none_of_checks {ls : List (TangleLayer r)} (n : ℕ) (hlen : ls.length ≤ n)
    (hwide : ∀ j < n, ((ls[j]?).map fun l =>
      decide ((layerSegments l j).length ≤ n)).getD true = true)
    (h : ∀ j m : Fin n, (segmentAt ls (j.val, m.val)).map (fun σ => σ.strand.1) ≠ some none)
    (path : List (ℕ × ℕ)) : ¬ IsCycle ls none path := by
  rintro ⟨hne, -, hseg, -⟩
  obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨σ, hσ, e⟩ := hseg s hs
  obtain ⟨hj, hm⟩ := segmentAt_lt n hlen hwide hσ
  exact h ⟨s.1, hj⟩ ⟨s.2, hm⟩ (by simp [hσ, e])

/-- The framed link of one circle with one kink. -/
def kinkedLink (above : Bool) : FramedTangle 1 [] [] where
  layers := kinkedCircle (some 0, true) above
  isPath := by
    cases above <;> simp [kinkedCircle, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod,
      Piece.cup, Piece.cap, Piece.cross, TangleStrand.reverse]
  exists_circuit i := by
    obtain rfl := Subsingleton.elim i 0
    exact ⟨[(0, 0), (1, 0), (2, 0), (3, 1), (2, 2), (1, 1), (2, 1), (3, 0), (4, 0), (3, 2),
      (2, 3), (1, 2)], isCircuit_of_checks 5 (by cases above <;> decide) (by cases above <;> decide)
        0 _ (by decide) (by decide) (by cases above <;> decide) (by cases above <;> decide)
        (by cases above <;> decide)⟩
  not_isCycle_none := not_isCycle_none_of_checks 5 (by cases above <;> decide)
    (by cases above <;> decide) (by cases above <;> decide)

/-- The framed link of a circle with one kink and, beside it, a round circle. -/
def kinkBesideCircle (above : Bool) : FramedTangle 2 [] [] where
  layers := kinkedCircle strandA above ++ [([], .cup strandB, []), ([], .cap strandB.reverse, [])]
  isPath := by
    cases above <;> simp [kinkedCircle, strandA, strandB, IsPath, Layer.dom, Layer.cod, Piece.dom,
      Piece.cod, Piece.cup, Piece.cap, Piece.cross, TangleStrand.reverse]
  exists_circuit i := by
    match i with
    | 0 =>
      exact ⟨[(0, 0), (1, 0), (2, 0), (3, 1), (2, 2), (1, 1), (2, 1), (3, 0), (4, 0), (3, 2),
        (2, 3), (1, 2)], isCircuit_of_checks 7 (by cases above <;> decide)
          (by cases above <;> decide) 0 _ (by decide) (by decide) (by cases above <;> decide)
          (by cases above <;> decide) (by cases above <;> decide)⟩
    | 1 =>
      exact ⟨[(5, 0), (6, 0)], isCircuit_of_checks 7 (by cases above <;> decide)
        (by cases above <;> decide) 1 _ (by decide) (by decide) (by cases above <;> decide)
        (by cases above <;> decide) (by cases above <;> decide)⟩
  not_isCycle_none := not_isCycle_none_of_checks 7 (by cases above <;> decide)
    (by cases above <;> decide) (by cases above <;> decide)

/-- The framed link of two circles that cross twice: a Hopf link if `above` is false. -/
def claspLink (above : Bool) : FramedTangle 2 [] [] where
  layers := clasp above
  isPath := by
    cases above <;> simp [clasp, strandA, strandB, IsPath, Layer.dom, Layer.cod, Piece.dom,
      Piece.cod, Piece.cup, Piece.cap, Piece.cross, TangleStrand.reverse]
  exists_circuit i := by
    match i with
    | 0 =>
      exact ⟨[(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (3, 2), (2, 1), (1, 1)],
        isCircuit_of_checks 6 (by cases above <;> decide) (by cases above <;> decide) 0 _
          (by decide) (by decide) (by cases above <;> decide) (by cases above <;> decide)
          (by cases above <;> decide)⟩
    | 1 =>
      exact ⟨[(1, 2), (2, 2), (3, 1), (4, 1), (5, 0), (4, 2), (3, 3), (2, 3)],
        isCircuit_of_checks 6 (by cases above <;> decide) (by cases above <;> decide) 1 _
          (by decide) (by decide) (by cases above <;> decide) (by cases above <;> decide)
          (by cases above <;> decide)⟩
  not_isCycle_none := not_isCycle_none_of_checks 6 (by cases above <;> decide)
    (by cases above <;> decide) (by cases above <;> decide)

/-- The kinked circle and its push-off in the blackboard framing, to the right of its direction:
every strand becomes two parallel ones. -/
def pushedKink (above : Bool) : FramedTangle 2 [] [] where
  layers := (kinkedCircle strandA above).flatMap fun l => cableLayer (fun s =>
    ((layerSegments l 0)[s]?).elim [] fun σ =>
      if σ.strand.2 then [strandA, strandB] else [strandB.reverse, strandA.reverse]) l
  isPath := by
    cases above <;> simp [kinkedCircle, cableLayer, layerSegments, Segment.ofUpward, strandA,
      strandB, IsPath, Layer.pass, Layer.whisker, Layer.dom, Layer.cod, Piece.dom, Piece.cod,
      Piece.cup, Piece.cap, Piece.cross, TangleStrand.reverse, List.range_succ]
  exists_circuit i := by
    match i with
    | 0 =>
      exact ⟨[(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 1), (8, 2), (9, 2),
        (8, 4), (7, 5), (6, 5), (5, 5), (4, 5), (3, 4), (2, 2), (3, 2), (4, 2), (5, 1), (6, 1),
        (7, 0), (8, 0), (9, 0), (10, 0), (11, 0), (10, 2), (9, 4), (8, 6), (7, 7), (6, 7), (5, 7),
        (4, 7), (3, 6), (2, 4), (1, 2)],
        isCircuit_of_checks 12 (by cases above <;> decide) (by cases above <;> decide) 0 _
          (by decide) (by decide) (by cases above <;> decide) (by cases above <;> decide)
          (by cases above <;> decide)⟩
    | 1 =>
      exact ⟨[(1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (6, 3), (7, 3), (8, 3), (7, 4), (6, 4),
        (5, 4), (4, 4), (3, 3), (4, 3), (5, 3), (6, 2), (7, 2), (8, 1), (9, 1), (10, 1), (9, 3),
        (8, 5), (7, 6), (6, 6), (5, 6), (4, 6), (3, 5), (2, 3)],
        isCircuit_of_checks 12 (by cases above <;> decide) (by cases above <;> decide) 1 _
          (by decide) (by decide) (by cases above <;> decide) (by cases above <;> decide)
          (by cases above <;> decide)⟩
  not_isCycle_none := not_isCycle_none_of_checks 12 (by cases above <;> decide)
    (by cases above <;> decide) (by cases above <;> decide)

/-- The round circle has framing `0`. -/
theorem framing_circle : ∃ T : FramedTangle 1 [] [], T.layers = circleLayers ∧ T.framing 0 = 0 := by
  obtain ⟨T, h⟩ := exists_circle
  exact ⟨T, h, by rw [FramedTangle.framing, h]; rfl⟩

/-- A circle with a positive kink has framing `1`, with a negative one `-1`. -/
theorem framing_kinkedLink (above : Bool) :
    (kinkedLink above).framing 0 = if above then 1 else -1 := by
  cases above <;> rfl

/-- Beside a circle with a kink a round circle keeps its framing `0`: each component counts its own
crossings. -/
theorem framing_kinkBesideCircle (above : Bool) :
    (kinkBesideCircle above).framing 0 = (if above then 1 else -1) ∧
      (kinkBesideCircle above).framing 1 = 0 := by
  cases above <;> exact ⟨rfl, rfl⟩

/-- The clasped circles are a framed link. -/
theorem exists_clasp (above : Bool) : ∃ T : FramedTangle 2 [] [], T.layers = clasp above :=
  ⟨claspLink above, rfl⟩

/-- The framings of the clasped circles depend on the layers alone. -/
theorem framing_clasp : ∀ (above : Bool) (T : FramedTangle 2 [] []) (i : Fin 2),
    T.layers = clasp above → T.framing i = 0 := fun above T i h => by
  rw [FramedTangle.framing, h]
  cases above <;> fin_cases i <;> rfl

/-- So does their linking number. -/
theorem linkingNumber_clasp : ∀ (above : Bool) (T : FramedTangle 2 [] []),
    T.layers = clasp above → T.linkingNumber 0 1 = if above then 0 else -1 := fun above T h => by
  rw [FramedTangle.linkingNumber, if_neg (by decide), h]
  cases above <;> rfl

/-- **The Hopf link has linking number `-1`**, two circles that lie one above the other `0`; all
these circles have framing `0`. -/
theorem linkingNumber_claspLink (above : Bool) :
    (claspLink above).linkingNumber 0 1 = (if above then 0 else -1) ∧
      ∀ i, (claspLink above).framing i = 0 :=
  ⟨linkingNumber_clasp above _ rfl, fun i => framing_clasp above _ i rfl⟩

/-- **The framing is the linking number with the push-off**, here for a kinked circle. -/
theorem linkingNumber_pushedKink (above : Bool) :
    (pushedKink above).linkingNumber 0 1 = (kinkedLink above).framing 0 := by
  cases above <;> rfl

/-- The linking number does not depend on the order of the components. -/
theorem linkingNumber_comm {u v : List Bool} (T : FramedTangle r u v) (i j : Fin r) :
    T.linkingNumber i j = T.linkingNumber j i := by
  by_cases h : i = j
  · subst h; rfl
  · simp only [FramedTangle.linkingNumber, if_neg h, if_neg (Ne.symm h), crossingSum]
    congr 2
    refine List.map_congr_left fun l _ => ?_
    rcases l.2.1 with f | x | x | ⟨x, y, o⟩
    · rfl
    · rfl
    · rfl
    · simp only [or_comm]

/-- A component has its framing as linking number with itself. -/
theorem linkingNumber_self {u v : List Bool} (T : FramedTangle r u v) (i : Fin r) :
    T.linkingNumber i i = T.framing i :=
  if_pos rfl

/-- The weight of a piece in a signed sum of crossings. -/
def pairSign (P : Option (Fin r) → Option (Fin r) → Prop) [DecidableRel P] :
    Piece (TangleStrand r) PEmpty.{1} → ℤ
  | .inr (.inr (.inr (x, y, above))) => if P x.1 y.1 then crossingSign x y above else 0
  | _ => 0

/-- A signed sum of crossings is the sum of the weights of the pieces. -/
theorem crossingSum_eq_total (P : Option (Fin r) → Option (Fin r) → Prop) [DecidableRel P]
    (ls : List (TangleLayer r)) :
    crossingSum P ls = RegularIsotopySanity.total (pairSign P) ls := by
  show _ = (ls.map fun l => pairSign P l.2.1).sum
  refine congrArg List.sum (List.map_congr_left fun l _ => ?_)
  rcases l.2.1 with f | x | x | ⟨x, y, o⟩ <;> rfl

/-- A step of framed isotopy keeps a signed sum of crossings over a symmetric set of pairs. -/
theorem crossingSum_eq_of_step (P : Option (Fin r) → Option (Fin r) → Prop) [DecidableRel P]
    (hP : ∀ a b, P a b ↔ P b a) {ls ls' : List (TangleLayer r)} (h : TangleStep ls ls') :
    crossingSum P ls = crossingSum P ls' := by
  rcases h with h | ⟨B, C, M, M', p, q, ⟨x, above, rfl, rfl⟩, rfl, rfl⟩
  · rw [crossingSum_eq_total, crossingSum_eq_total]
    refine RegularIsotopySanity.total_eq_of_step _ _ _ _ ?_ ?_ (fun _ => ⟨rfl, rfl⟩) h ?_
    · rintro ⟨a, da⟩ ⟨b, db⟩ above
      by_cases ha : P a b <;> cases above <;> cases da <;> cases db <;>
        simp [pairSign, Piece.cross, crossingSign, ha, (hP a b).symm]
    · rintro ⟨a, da⟩ ⟨b, db⟩ above
      by_cases ha : P a b <;> cases above <;> cases da <;> cases db <;>
        simp [pairSign, Piece.cross, crossingSign, TangleStrand.reverse, ha, (hP a b).symm]
    · refine List.sum_eq_zero fun n hn => ?_
      obtain ⟨⟨p, g, q⟩, -, rfl⟩ := List.mem_map.1 hn
      rcases g with f | g
      · exact f.elim
      · rfl
  · simp [crossingSum, Layer.whisker, Piece.cross, Piece.cup, Piece.cap]

/-- **Framed isotopy keeps framings.** -/
theorem framing_eq_of_isotopic {u v : List Bool} {T T' : FramedTangle r u v}
    (h : T.IsFramedIsotopic T') (i : Fin r) : T.framing i = T'.framing i :=
  congrArg (Quot.lift (fun T : FramedTangle r u v => T.framing i)
    fun _ _ h => crossingSum_eq_of_step _ (fun _ _ => and_comm) h) (Quot.eqvGen_sound h)

/-- **Framed isotopy keeps linking numbers.** -/
theorem linkingNumber_eq_of_isotopic {u v : List Bool} {T T' : FramedTangle r u v}
    (h : T.IsFramedIsotopic T') (i j : Fin r) : T.linkingNumber i j = T'.linkingNumber i j := by
  unfold FramedTangle.linkingNumber
  by_cases e : i = j
  · rw [if_pos e, if_pos e, framing_eq_of_isotopic h i]
  · rw [if_neg e, if_neg e]
    exact congrArg (· / 2) (congrArg (Quot.lift (fun T : FramedTangle r u v =>
      crossingSum (fun a b => a = some i ∧ b = some j ∨ a = some j ∧ b = some i) T.layers)
      fun _ _ h => crossingSum_eq_of_step _ (fun a b => by tauto) h) (Quot.eqvGen_sound h))

/-- The sign of a crossing at which the component `i` passes over the component `j`. -/
def overSign (i j : Fin r) : Piece (TangleStrand r) PEmpty.{1} → ℤ
  | .inr (.inr (.inr (x, y, above))) =>
    let (a, b) := if above then (x.1, y.1) else (y.1, x.1)
    if a = some i ∧ b = some j then crossingSign x y above else 0
  | _ => 0

/-- The direction of a strand of the component `i`, as a sign. -/
def upSign (i : Fin r) (x : TangleStrand r) : ℤ :=
  if x.1 = some i then if x.2 then 1 else -1 else 0

/-- The pairs of a strand of `i` and a strand of `j` after it, counted with the directions. -/
def pairSum (i j : Fin r) : List (TangleStrand r) → ℤ
  | [] => 0
  | x :: w => upSign i x * (w.map (upSign j)).sum + pairSum i j w

/-- The pairs in two words and between them. -/
theorem pairSum_append (i j : Fin r) : ∀ A B : List (TangleStrand r),
    pairSum i j (A ++ B) =
      pairSum i j A + pairSum i j B + (A.map (upSign i)).sum * (B.map (upSign j)).sum
  | [], B => by simp [pairSum]
  | x :: A, B => by
    simp only [List.cons_append, pairSum, pairSum_append i j A B, List.map_append,
      List.sum_append, List.map_cons, List.sum_cons]
    ring

/-- The two strands of a cup or a cap run in opposite directions. -/
theorem upSign_reverse (i : Fin r) (x : TangleStrand r) : upSign i x.reverse = -upSign i x := by
  obtain ⟨c, d⟩ := x
  cases d <;> by_cases h : c = some i <;> simp [upSign, TangleStrand.reverse, h]

/-- No strand belongs to two components. -/
theorem upSign_mul (i j : Fin r) (hij : i ≠ j) (x : TangleStrand r) :
    upSign i x * upSign j x = 0 := by
  obtain ⟨c, d⟩ := x
  by_cases h : c = some i
  · simp [upSign, h, hij]
  · simp [upSign, h]

/-- A crossing changes the pairs of strands by its sign if the first component is above, and by
the opposite if the second is. -/
theorem two_mul_overSign (i j : Fin r) (hij : i ≠ j) (x y : TangleStrand r) (above : Bool) :
    2 * overSign i j (.cross x y above) =
      pairSign (fun a b => a = some i ∧ b = some j ∨ a = some j ∧ b = some i) (.cross x y above) +
        upSign i x * upSign j y - upSign i y * upSign j x := by
  have hji := hij.symm
  obtain ⟨c, d⟩ := x
  obtain ⟨c', d'⟩ := y
  have key : ∀ c : Option (Fin r), c = some i ∨ c = some j ∨ c ≠ some i ∧ c ≠ some j := fun c => by
    tauto
  rcases key c with rfl | rfl | ⟨h1, h2⟩ <;> rcases key c' with rfl | rfl | ⟨h3, h4⟩ <;>
    cases above <;> simp [overSign, pairSign, Piece.cross, upSign, crossingSign, *] <;>
    cases d <;> cases d' <;> rfl

/-- Along a diagram the crossings of two components with the first above, counted twice, are
those with either above and the pairs that are gone. -/
theorem two_mul_total_overSign (i j : Fin r) (hij : i ≠ j) : ∀ {a b : List (TangleStrand r)}
    {ls : List (TangleLayer r)}, IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim a ls b →
    2 * RegularIsotopySanity.total (overSign i j) ls =
      crossingSum (fun a b => a = some i ∧ b = some j ∨ a = some j ∧ b = some i) ls +
        pairSum i j a - pairSum i j b
  | a, b, [], h => by
    obtain rfl : a = b := h
    simp [RegularIsotopySanity.total, crossingSum]
  | a, b, (p, g, q) :: ls, h => by
    obtain ⟨rfl, h⟩ := h
    have ih := two_mul_total_overSign i j hij h
    rw [crossingSum_eq_total] at ih ⊢
    rw [RegularIsotopySanity.total_cons, RegularIsotopySanity.total_cons, mul_add, ih]
    simp only [Layer.cod, Layer.dom, pairSum_append]
    rcases g with f | x | x | ⟨x, y, above⟩
    · exact f.elim
    · simp [overSign, pairSign, Piece.cod, Piece.dom, pairSum, upSign_reverse, upSign_mul i j hij]
    · simp [overSign, pairSign, Piece.cod, Piece.dom, pairSum, upSign_reverse, upSign_mul i j hij]
    · have := two_mul_overSign i j hij x y above
      simp only [Piece.cross] at this
      rw [this]
      simp only [Piece.cod, Piece.dom, pairSum, List.map_append, List.sum_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil]
      ring

/-- Words of arcs have no such pairs. -/
theorem pairSum_arcs (i j : Fin r) : ∀ w : List Bool,
    pairSum i j (w.map fun b => ((none : Option (Fin r)), b)) = 0
  | [] => rfl
  | b :: w => by simp [pairSum, pairSum_arcs i j w, upSign]

/-- The signed number of the crossings of two components is even: each of the two is above at as
many. -/
theorem crossingSum_eq_two_mul (T : FramedTangle r u v) {i j : Fin r} (h : i ≠ j) :
    crossingSum (fun a b => a = some i ∧ b = some j ∨ a = some j ∧ b = some i) T.layers =
      2 * RegularIsotopySanity.total (overSign i j) T.layers := by
  have e := two_mul_total_overSign i j h T.isPath
  rw [pairSum_arcs, pairSum_arcs, add_zero, sub_zero] at e
  exact e.symm

/-- **The linking number is the signed number of the crossings at which the first of the two
components passes over the second.** -/
theorem linkingNumber_eq_total_overSign (T : FramedTangle r u v) {i j : Fin r} (h : i ≠ j) :
    T.linkingNumber i j = RegularIsotopySanity.total (overSign i j) T.layers := by
  rw [FramedTangle.linkingNumber, if_neg h, crossingSum_eq_two_mul T h,
    Int.mul_ediv_cancel_left _ two_ne_zero]

/-- A strand, run the other way if it belongs to the component `i`. -/
def reverseStrand (i : Fin r) (x : TangleStrand r) : TangleStrand r :=
  if x.1 = some i then x.reverse else x

/-- A layer with the component `i` run the other way. -/
def reverseLayer (i : Fin r) (l : TangleLayer r) : TangleLayer r :=
  let f := reverseStrand i
  (l.1.map f, match l.2.1 with
    | .inl g => g.elim
    | .inr (.inl x) => .cap (f x)
    | .inr (.inr (.inl x)) => .cup (f x)
    | .inr (.inr (.inr (x, y, above))) => .cross (f x) (f y) above, l.2.2.map f)

/-- Both strands of a cup or a cap are run the other way. -/
theorem reverseStrand_reverse (i : Fin r) (x : TangleStrand r) :
    reverseStrand i x.reverse = (reverseStrand i x).reverse := by
  by_cases h : x.1 = some i <;> simp [reverseStrand, TangleStrand.reverse, h]

/-- The words below and above a layer with one component run the other way. -/
theorem dom_cod_reverseLayer (i : Fin r) (l : TangleLayer r) :
    (reverseLayer i l).dom TangleStrand.reverse PEmpty.elim =
        (l.dom TangleStrand.reverse PEmpty.elim).map (reverseStrand i) ∧
      (reverseLayer i l).cod TangleStrand.reverse PEmpty.elim =
        (l.cod TangleStrand.reverse PEmpty.elim).map (reverseStrand i) := by
  obtain ⟨p, f | x | x | ⟨x, y, o⟩, q⟩ := l
  · exact f.elim
  all_goals
    simp [reverseLayer, Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.cap, Piece.cup,
      Piece.cross, reverseStrand_reverse]

/-- The layers still fit together. -/
theorem isPath_reverseLayer (i : Fin r) : ∀ {a b : List (TangleStrand r)}
    {ls : List (TangleLayer r)}, IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim a ls b →
      IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim (a.map (reverseStrand i))
        (ls.map (reverseLayer i)) (b.map (reverseStrand i))
  | _, _, [], h => congrArg _ h
  | _, _, l :: _, h => ⟨by rw [h.1, (dom_cod_reverseLayer i l).1], by
      rw [(dom_cod_reverseLayer i l).2]; exact isPath_reverseLayer i h.2⟩

/-- A segment, run the other way if it belongs to the component `i`. -/
def reverseSegment (i : Fin r) (σ : Segment r) : Segment r :=
  if σ.strand.1 = some i then (σ.strand.reverse, σ.head, σ.tail) else σ

/-- The segment of a strand that is run the other way. -/
theorem ofUpward_reverseStrand (i : Fin r) (x : TangleStrand r) (a b : ℕ × ℕ) :
    Segment.ofUpward (reverseStrand i x) a b = reverseSegment i (Segment.ofUpward x a b) := by
  obtain ⟨c, d⟩ := x
  by_cases h : c = some i <;> cases d <;>
    simp [reverseStrand, reverseSegment, Segment.ofUpward, TangleStrand.reverse, h]

/-- The segments of a word of straight strands. -/
theorem mapIdx_reverseStrand (i : Fin r) (w : List (TangleStrand r)) (a b : ℕ → ℕ × ℕ) :
    (w.map (reverseStrand i)).mapIdx (fun n x => Segment.ofUpward x (a n) (b n)) =
      (w.mapIdx fun n x => Segment.ofUpward x (a n) (b n)).map (reverseSegment i) :=
  List.ext_getElem? fun n => by
    simp only [List.getElem?_mapIdx, List.getElem?_map]
    cases w[n]? <;> simp [ofUpward_reverseStrand]

/-- The segments of a layer with one component run the other way. -/
theorem layerSegments_reverseLayer (i : Fin r) (l : TangleLayer r) (j : ℕ) :
    layerSegments (reverseLayer i l) j = (layerSegments l j).map (reverseSegment i) := by
  obtain ⟨p, f | x | x | ⟨x, y, o⟩, q⟩ := l
  · exact f.elim
  all_goals
    simp [reverseLayer, layerSegments, Piece.dom, Piece.cod, Piece.cap, Piece.cup,
      Piece.cross, ofUpward_reverseStrand, mapIdx_reverseStrand]

/-- The segments keep their places. -/
theorem segmentAt_reverseLayer (i : Fin r) (ls : List (TangleLayer r)) (s : ℕ × ℕ) :
    segmentAt (ls.map (reverseLayer i)) s = (segmentAt ls s).map (reverseSegment i) := by
  simp only [segmentAt, List.getElem?_map]
  cases ls[s.1]? <;> simp [layerSegments_reverseLayer]

/-- A closed curve stays one, passed in the opposite order if it belongs to the component. -/
theorem isCycle_reverseLayer (i : Fin r) {ls : List (TangleLayer r)} {c : Option (Fin r)}
    {path : List (ℕ × ℕ)} (h : IsCycle ls c path) :
    ∃ path', (∀ s, s ∈ path' ↔ s ∈ path) ∧ IsCycle (ls.map (reverseLayer i)) c path' := by
  obtain ⟨hne, hnd, hseg, hch⟩ := h
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hmem : ∀ s ∈ a :: l ++ [a], s ∈ a :: l := fun s hs => by
    simpa [or_comm, or_assoc] using hs
  by_cases hc : c = some i
  · refine ⟨a :: l.reverse, by simp, by simp, by simpa using hnd, fun s hs => ?_, ?_⟩
    · obtain ⟨σ, hσ, e⟩ := hseg s (by simpa using hs)
      exact ⟨reverseSegment i σ, by rw [segmentAt_reverseLayer, hσ]; rfl, by
        simp [reverseSegment, e, hc, TangleStrand.reverse]⟩
    · rw [show a :: l.reverse ++ (a :: l.reverse).take 1 = (a :: l ++ [a]).reverse by simp,
        List.isChain_reverse]
      refine hch.imp_of_mem_imp fun s t hs ht ⟨σ, τ, hσ, hτ, e⟩ => ?_
      obtain ⟨σ', hσ', eσ⟩ := hseg s (hmem s hs)
      obtain ⟨τ', hτ', eτ⟩ := hseg t (hmem t ht)
      obtain rfl : σ = σ' := Option.some_injective _ (hσ.symm.trans hσ')
      obtain rfl : τ = τ' := Option.some_injective _ (hτ.symm.trans hτ')
      exact ⟨reverseSegment i τ, reverseSegment i σ, by rw [segmentAt_reverseLayer, hτ]; rfl,
        by rw [segmentAt_reverseLayer, hσ]; rfl, by simp [reverseSegment, eσ, eτ, hc, e]⟩
  · have key : ∀ s σ, segmentAt ls s = some σ → σ.strand.1 = c →
        segmentAt (ls.map (reverseLayer i)) s = some σ := fun s σ h e => by
      rw [segmentAt_reverseLayer, h]
      simp [reverseSegment, e, hc]
    refine ⟨a :: l, by simp, by simp, hnd, fun s hs => ?_, ?_⟩
    · obtain ⟨σ, hσ, e⟩ := hseg s hs
      exact ⟨σ, key s σ hσ e, e⟩
    · refine hch.imp_of_mem_imp fun s t hs ht ⟨σ, τ, hσ, hτ, e⟩ => ?_
      obtain ⟨σ', hσ', eσ⟩ := hseg s (hmem s hs)
      obtain ⟨τ', hτ', eτ⟩ := hseg t (hmem t ht)
      obtain rfl : σ = σ' := Option.some_injective _ (hσ.symm.trans hσ')
      obtain rfl : τ = τ' := Option.some_injective _ (hτ.symm.trans hτ')
      exact ⟨σ, τ, key s σ hσ eσ, key t τ hτ eτ, e⟩

/-- Running a component the other way twice changes nothing. -/
theorem reverseLayer_reverseLayer (i : Fin r) (l : TangleLayer r) :
    reverseLayer i (reverseLayer i l) = l := by
  have h : ∀ x : TangleStrand r, reverseStrand i (reverseStrand i x) = x := fun x => by
    by_cases h : x.1 = some i <;> simp [reverseStrand, TangleStrand.reverse, h, Prod.ext_iff]
  obtain ⟨p, f | x | x | ⟨x, y, o⟩, q⟩ := l
  · exact f.elim
  all_goals simp [reverseLayer, Piece.cap, Piece.cup, Piece.cross, h, Function.comp_def]

/-- The framed tangle with its closed component `i` run the other way. -/
def reverseComponent (T : FramedTangle r u v) (i : Fin r) : FramedTangle r u v where
  layers := T.layers.map (reverseLayer i)
  isPath := by simpa [reverseStrand, Function.comp_def] using isPath_reverseLayer i T.isPath
  exists_circuit j := by
    obtain ⟨path, h, hall⟩ := T.exists_circuit j
    obtain ⟨path', hmem, h'⟩ := isCycle_reverseLayer i h
    refine ⟨path', h', fun s σ hσ e => (hmem s).2 ?_⟩
    rw [segmentAt_reverseLayer, Option.map_eq_some_iff] at hσ
    obtain ⟨τ, hτ, rfl⟩ := hσ
    refine hall s τ hτ (Eq.trans ?_ e)
    by_cases h : τ.strand.1 = some i <;> simp [reverseSegment, TangleStrand.reverse, h]
  not_isCycle_none path h := by
    obtain ⟨path', -, h'⟩ := isCycle_reverseLayer i h
    have e : reverseLayer i ∘ reverseLayer i = id := funext (reverseLayer_reverseLayer i)
    rw [List.map_map, e, List.map_id] at h'
    exact T.not_isCycle_none path' h'

/-- Running the component `i` the other way multiplies a signed number of crossings by the factor
that each of them gets. -/
theorem crossingSum_reverseLayer (i : Fin r) (P : Option (Fin r) → Option (Fin r) → Prop)
    [DecidableRel P] (e : ℤ) (he : ∀ a b, P a b →
      (if a = some i then -1 else 1) * (if b = some i then -1 else 1) = e)
    (ls : List (TangleLayer r)) :
    crossingSum P (ls.map (reverseLayer i)) = e * crossingSum P ls := by
  rw [crossingSum, crossingSum, List.map_map, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun l _ => ?_)
  have name : ∀ x : TangleStrand r, (reverseStrand i x).1 = x.1 := fun x => by
    unfold reverseStrand; split <;> rfl
  obtain ⟨p, f | x | x | ⟨x, y, above⟩, q⟩ := l
  · exact f.elim
  · simp [reverseLayer, Piece.cap]
  · simp [reverseLayer, Piece.cup]
  · simp only [Function.comp_apply, reverseLayer, Piece.cross, name]
    split_ifs with h
    · rw [← he _ _ h]
      obtain ⟨a, d⟩ := x
      obtain ⟨b, d'⟩ := y
      by_cases ha : a = some i <;> by_cases hb : b = some i <;> cases d <;> cases d' <;>
        cases above <;> simp [reverseStrand, crossingSign, TangleStrand.reverse, ha, hb]
    · simp

/-- **Framings do not depend on the directions of the components.** -/
theorem framing_reverseComponent (T : FramedTangle r u v) (i j : Fin r) :
    (reverseComponent T i).framing j = T.framing j :=
  (crossingSum_reverseLayer i _ 1 (by rintro _ _ ⟨rfl, rfl⟩; split <;> rfl) T.layers).trans
    (one_mul _)

/-- **Running one of two components the other way changes the sign of their linking number.** -/
theorem linkingNumber_reverseComponent (T : FramedTangle r u v) {i j : Fin r} (h : i ≠ j) :
    (reverseComponent T i).linkingNumber i j = -T.linkingNumber i j := by
  have e := crossingSum_reverseLayer i
    (fun a b => a = some i ∧ b = some j ∨ a = some j ∧ b = some i) (-1) (by
      rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [h.symm]) T.layers
  have e' := crossingSum_eq_two_mul (reverseComponent T i) h
  rw [linkingNumber_eq_total_overSign _ h, linkingNumber_eq_total_overSign _ h]
  have := crossingSum_eq_two_mul T h
  change crossingSum _ (reverseComponent T i).layers = _ at e
  omega

/-- So the other Hopf link has linking number `1`. -/
theorem linkingNumber_reverseComponent_claspLink :
    (reverseComponent (claspLink false) 0).linkingNumber 0 1 = 1 := by
  rw [linkingNumber_reverseComponent _ (by decide), (linkingNumber_claspLink false).1]
  rfl

/-- So circles with kinks of different signs are not isotopic, nor is one with a kink the round
circle. -/
theorem not_isFramedIsotopic_kinkedLink : ¬ (kinkedLink true).IsFramedIsotopic (kinkedLink false) ∧
    ∃ T : FramedTangle 1 [] [], T.layers = circleLayers ∧
      ∀ above, ¬ (kinkedLink above).IsFramedIsotopic T := by
  obtain ⟨T, hT, h⟩ := framing_circle
  refine ⟨fun hi => ?_, T, hT, fun above hi => ?_⟩ <;> have e := framing_eq_of_isotopic hi 0
  · simp [framing_kinkedLink] at e
  · rw [framing_kinkedLink, h] at e
    cases above <;> simp at e

/-! ### Curves in space -/

/-- The strand in the place `k` of a row with the names `col`, running upwards. -/
def upStrand (col : ℕ → Fin r) (k : ℕ) : TangleStrand r := (some (col k), true)

/-- The first `k` strands of the row. -/
def upRow (col : ℕ → Fin r) (k : ℕ) : List (TangleStrand r) := (List.range k).map (upStrand col)

/-- The closing arcs of the first `k` strands, on the right of the braid. -/
def backRow (col : ℕ → Fin r) (k : ℕ) : List (TangleStrand r) :=
  (upRow col k).reverse.map TangleStrand.reverse

/-- The layers of a braid word among `n` strands that run upwards, with the arcs `q` on the right.
The first letter is the top layer, and `col` names the places above it. -/
def braidLayers (n : ℕ) (q : List (TangleStrand r)) :
    (ℕ → Fin r) → List (ℕ × Bool) → List (TangleLayer r)
  | _, [] => []
  | col, x :: w => braidLayers n q (col ∘ Equiv.swap x.1 (x.1 + 1)) w ++
      [(upRow col x.1, .cross (upStrand col (x.1 + 1)) (upStrand col x.1) x.2,
        (upRow col n).drop (x.1 + 2) ++ q)]

/-- The layers of the closure of a braid word: nested cups, the letters and nested caps. -/
def closedBraidLayers (n : ℕ) (col : ℕ → Fin r) (w : List (ℕ × Bool)) : List (TangleLayer r) :=
  ((List.range n).map fun k => (upRow col k, .cup (upStrand col k), backRow col k)) ++
    braidLayers n (backRow col n) col w ++
      (List.range n).reverse.map fun k =>
        (upRow col k, .cap (upStrand col k).reverse, backRow col k)

/-- The signed number of the crossings of two components of such a diagram. -/
theorem crossingSum_closedBraidLayers (n : ℕ) (col : ℕ → Fin r) (w : List (ℕ × Bool))
    (i j : Fin r) : crossingSum (fun a b => a = some i ∧ b = some j ∨ a = some j ∧ b = some i)
      (closedBraidLayers n col w) = Braid.colourCrossings i j col w := by
  have key : ∀ (w : List (ℕ × Bool)) (col : ℕ → Fin r) (q : List (TangleStrand r)),
      crossingSum (fun a b => a = some i ∧ b = some j ∨ a = some j ∧ b = some i)
        (braidLayers n q col w) = Braid.colourCrossings i j col w := by
    intro w
    induction w with
    | nil => intro col q; rfl
    | cons x w ih =>
      intro col q
      have h := ih (col ∘ Equiv.swap x.1 (x.1 + 1)) q
      rw [crossingSum] at h ⊢
      rw [braidLayers, List.map_append, List.sum_append, h, Braid.colourCrossings, add_comm]
      refine congrArg (· + _) ?_
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Piece.cross,
        upStrand, crossingSign, Option.some.injEq]
      refine if_congr ⟨fun h => ?_, fun h => ?_⟩ (by simp) rfl <;> tauto
  have h := key w col (backRow col n)
  rw [crossingSum] at h ⊢
  rw [closedBraidLayers, List.map_append, List.map_append, List.sum_append, List.sum_append, h]
  simp [Piece.cup, Piece.cap, Function.comp_def]

open scoped Manifold in
/-- **The linking number is that of the curves in space.**  A framed tangle that draws the closure
of a braid word has the linking numbers that the integral of Gauss gives for the closed braid. -/
theorem linkingNumber_eq_of_isClosedBraidFrom {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    {f : Fin r → Fin n} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) r}
    (hL : Braid.IsClosedBraidFrom w f L) {col : ℕ → Fin r}
    (hcol : ∀ k : Fin n, (Braid.strandPerm w).SameCycle (f (col k)) k) (T : FramedTangle r [] [])
    (hT : T.layers = closedBraidLayers n col (w.map fun x => (x.1.val, x.2))) {i j : Fin r}
    (h : i ≠ j) : T.linkingNumber i j = L.linkingNumber i j := by
  have hf : ∀ a : Fin r, col (f a) = a := fun a =>
    (hL.1 (f a)).unique (hcol (f a)) (Equiv.Perm.SameCycle.refl _ _)
  have e := hL.two_mul_linkingNumber (col := col) (fun k l =>
    ⟨fun h => (hcol k).symm.trans (h ▸ hcol l), fun h =>
      (hL.1 l).unique ((hcol k).trans h) (hcol l)⟩) h
  rw [hf, hf, ← crossingSum_closedBraidLayers n] at e
  rw [FramedTangle.linkingNumber, if_neg h, hT, ← e, Int.mul_ediv_cancel_left _ two_ne_zero]

/-- The closure of the square of a generator, whose components are numbered by their strands. -/
def squareClosure (above : Bool) : FramedTangle 2 [] [] where
  layers := closedBraidLayers 2 (fun k => Fin.ofNat 2 k) [(0, above), (0, above)]
  isPath := by cases above <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exists_circuit i := by
    match i with
    | 0 =>
      exact ⟨[(0, 0), (1, 0), (2, 0), (3, 1), (4, 0), (5, 0), (4, 2), (3, 3), (2, 3), (1, 2)],
        isCircuit_of_checks 6 (by cases above <;> decide) (by cases above <;> decide) 0 _
          (by decide) (by decide) (by cases above <;> decide) (by cases above <;> decide)
          (by cases above <;> decide)⟩
    | 1 =>
      exact ⟨[(1, 1), (2, 1), (3, 0), (4, 1), (3, 2), (2, 2)],
        isCircuit_of_checks 6 (by cases above <;> decide) (by cases above <;> decide) 1 _
          (by decide) (by decide) (by cases above <;> decide) (by cases above <;> decide)
          (by cases above <;> decide)⟩
  not_isCycle_none := not_isCycle_none_of_checks 6 (by cases above <;> decide)
    (by cases above <;> decide) (by cases above <;> decide)

/-- The squares of a generator and of its inverse close to Hopf links with linking numbers `1` and
`-1`. -/
theorem linkingNumber_squareClosure (above : Bool) :
    (squareClosure above).linkingNumber 0 1 = if above then 1 else -1 := by
  cases above <;> rfl

end FoamCat.FramingTest
