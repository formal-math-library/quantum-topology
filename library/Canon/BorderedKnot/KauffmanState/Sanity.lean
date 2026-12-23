/-
Tests of marked sliced diagrams and their Kauffman states.
-/
import Canon.BorderedKnot.KauffmanState
import Canon.Diagram.Presents.Sanity
import Canon.Diagram.Sliced.Sanity
import Canon.Lemmas.Diagram.KinkedUnlink
import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.NatCard
import Canon.Lemmas.BorderedKnot.KauffmanBasis.LocalTable
import Canon.Lemmas.BorderedKnot.KauffmanBasis.Reversal

/-!
# Tests of marked sliced diagrams and their Kauffman states

* The circle: a diagram of the unknot and not of the left-handed trefoil, without crossings, with
  the two regions at the marked edge and the empty Kauffman state.
* The closure of `σ₁³`: five regions, exactly three Kauffman states, with the Maslov and
  Alexander gradings `(-2, -1)`, `(-1, 0)`, `(0, 1)`, and the opposite ones for the mirror image.
* Words that are no marked diagrams: two circles, a wrong orientation.
* Bridge position: the first row is the global maximum and the last one the marked minimum, every
  line is crossed as often upwards as downwards, and the minimum is of one of the kinds `LR`,
  `RL`, which both occur.
* The local values for all directions of the strands, the unknot value, and two circles as no
  marked diagram: the complement has two regions more than crossings.
* The reversed diagram presents the reversed knot.
-/

namespace BorderedKnot

open scoped Manifold

namespace KauffmanStateSanity

open Diagram MarkedSlicedDiagram

/-! ### Diagrams -/

/-- The circle. -/
def circle : MarkedSlicedDiagram :=
  ⟨[[.max], [.min]], [[], [true, false], []], by decide, by decide, by decide⟩

/-- The closure of `σ₁³`, both strands upwards. -/
def trefoil : MarkedSlicedDiagram :=
  ⟨Sliced.Example.trefoil, Sliced.Example.trefoilUp, by decide, by decide, by decide⟩

/-- Its mirror image. -/
def trefoilNeg : MarkedSlicedDiagram :=
  ⟨Sliced.Example.trefoilNeg, Sliced.Example.trefoilUp, by decide, by decide, by decide⟩

/-- Two nested circles and a circle with two upward ends at its maximum are no marked diagrams. -/
theorem not_markedSlicedDiagram :
    (¬ ∃ D : MarkedSlicedDiagram, D.word = Sliced.Example.nested) ∧
      ¬ ∃ D : MarkedSlicedDiagram, D.word = [[.max], [.min]] ∧ D.dir = [[], [true, true], []] := by
  refine ⟨?_, ?_⟩
  · rintro ⟨D, h⟩
    have := D.oneComponent
    rw [h] at this
    exact absurd this (by decide)
  · rintro ⟨D, h, h'⟩
    have := D.oriented
    rw [h, h'] at this
    exact absurd this (by decide)

/-- The piece of a row and its position. -/
theorem piece_values :
    pieceIndex [.id, .max, .id] = 2 ∧ pieceKind [.id, .max, .id] = .max ∧
      pieceIndex [.crossPos, .id, .id] = 1 ∧ pieceKind [.crossPos, .id, .id] = .crossPos ∧
      upwardPoints [true, true, false, false] = {1, 2} ∧ upwardPoints [false, true] = {2} := by
  decide

/-- The circle is a diagram of the unknot. -/
theorem exists_isDiagramOf_circle :
    ∃ K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      circle.IsDiagramOf K := by
  have h0 : (Sliced.toPD circle.word).numCrossings = 0 := by decide
  have h1 : (Sliced.toPD circle.word).loops = 1 := by decide
  let o : (Sliced.toPD circle.word).Orientation :=
    ⟨fun _ => true, fun d => absurd d.1.isLt (by omega), fun d => absurd d.1.isLt (by omega),
      fun _ => true⟩
  have h := PD.isDiagramOfSphere_unlink_of_numCrossings_eq_zero _ o h0
  have cast : ∀ n, n = 1 →
      ∀ L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n,
      (Sliced.toPD circle.word).IsDiagramOfSphere o L →
      ∃ K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        (Sliced.toPD circle.word).IsDiagramOfSphere o K := by
    rintro n rfl L hL
    exact ⟨L, hL⟩
  obtain ⟨K, hK⟩ := cast _ h1 _ h
  exact ⟨K, o, fun c => absurd c.isLt (by omega), hK⟩

/-- The circle is no diagram of the left-handed trefoil. -/
theorem not_isDiagramOf_circle : ¬ circle.IsDiagramOf Knot.leftTrefoil.toSphere := by
  rintro ⟨o, -, h⟩
  exact absurd
    (PD.PresentsSanity.three_le_numCrossings_of_isDiagramOf_leftTrefoil _ o
      (PD.isDiagramOfSphere_toSphere_iff.1 h)) (by decide)

/-- The closure of `σ₁`, both strands upwards. -/
def curlDiagram : MarkedSlicedDiagram :=
  ⟨[[.max], [.id, .max, .id], [.crossPos, .id, .id], [.id, .min, .id], [.min]],
    [[], [true, false], [true, true, false, false], [true, true, false, false], [true, false], []],
    by decide, by decide, by decide⟩

/-- A diagram with one crossing is no diagram of the left-handed trefoil. -/
theorem not_isDiagramOf_curl : ¬ curlDiagram.IsDiagramOf Knot.leftTrefoil.toSphere := by
  rintro ⟨o, -, h⟩
  exact absurd
    (PD.PresentsSanity.three_le_numCrossings_of_isDiagramOf_leftTrefoil _ o
      (PD.isDiagramOfSphere_toSphere_iff.1 h)) (by decide +kernel)

/-- A negative crossing is a crossing. -/
theorem numCrossings_neg :
    ∀ D : MarkedSlicedDiagram, D.word = [[.max], [.id, .max, .id], [.crossNeg, .id, .id],
      [.crossNeg, .id, .id], [.crossNeg, .id, .id], [.id, .min, .id], [.min]] →
      D.numCrossings = 3 := by
  rintro ⟨w, o, _, _, _⟩ rfl
  rfl

/-! ### Regions -/

/-- Whether two intervals are glued, by computation. -/
def glueCheck (w : List (List Elementary)) (p q : ℕ × ℕ) : Bool :=
  let s := Sliced.layer w p.1
  let c := pieceIndex s
  decide (p.1 < w.length ∧ q.1 = p.1 + 1 ∧ p.2 ≤ simpleEnds s true ∧
    q.2 ≤ simpleEnds (Sliced.layer w q.1) true) &&
  match pieceKind s with
  | .max => decide (q.2 ≠ c ∧ p.2 = mergeInterval c q.2)
  | .min => decide (p.2 ≠ c ∧ q.2 = mergeInterval c p.2)
  | _ => decide (p.2 ≠ c ∧ q.2 = p.2)

theorem glueCheck_of_isGlued {D : MarkedSlicedDiagram} {p q : D.LineInterval}
    (h : D.IsGlued p q) : glueCheck D.word p.1 q.1 = true := by
  obtain ⟨hj, hq, t, ht, h⟩ := h
  simp only [glueCheck, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨hj, hq, p.2.2, q.2.2⟩, ?_⟩
  revert h
  split <;> rintro ⟨e, e'⟩ <;> subst e <;> simp_all

theorem regionOf_pos {D : MarkedSlicedDiagram} {p : ℕ × ℕ}
    (h : p.1 ≤ D.word.length ∧ p.2 ≤ simpleEnds (Sliced.layer D.word p.1) true) :
    D.regionOf p = Quot.mk _ ⟨p, h⟩ :=
  dif_pos h

theorem regionOf_eq {D : MarkedSlicedDiagram} {p q : ℕ × ℕ}
    (h : glueCheck D.word p q = true) : D.regionOf p = D.regionOf q := by
  simp only [glueCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hj, hq, hp', hq'⟩, hm⟩ := h
  rw [regionOf_pos ⟨hj.le, hp'⟩, regionOf_pos ⟨by omega, hq'⟩]
  refine Quot.sound ⟨hj, hq, ?_⟩
  revert hm
  split <;> intro hm <;> simp only [decide_eq_true_eq] at hm
  · next e => exact ⟨q.2, hm.1, by simp [e, hm.2]⟩
  · next e => exact ⟨p.2, hm.1, by simp [e, hm.2]⟩
  · next e e' =>
    refine ⟨p.2, hm.1, ?_⟩
    revert e e'
    cases pieceKind (Sliced.layer D.word p.1) <;> simp [hm.2]

/-- The intervals of all lines of a word. -/
def intervals (w : List (List Elementary)) : List (ℕ × ℕ) :=
  (List.range (w.length + 1)).flatMap fun j =>
    (List.range (simpleEnds (Sliced.layer w j) true + 1)).map fun t => (j, t)

theorem mem_intervals {D : MarkedSlicedDiagram} (p : D.LineInterval) :
    p.1 ∈ intervals D.word := by
  simp only [intervals, List.mem_flatMap, List.mem_range, List.mem_map]
  exact ⟨p.1.1, Nat.lt_succ_of_le p.2.1, p.1.2, Nat.lt_succ_of_le p.2.2, rfl⟩

theorem mk_eq_regionOf {D : MarkedSlicedDiagram} (p : D.LineInterval) :
    (Quot.mk _ p : D.Region) = D.regionOf p.1 :=
  (regionOf_pos p.2).symm

/-- A parent of each interval of the closure of `σ₁³`, towards the top of its region. -/
def parent : ℕ × ℕ → ℕ × ℕ
  | (2, 1) => (1, 1)
  | (2, 2) => (2, 2)
  | (2, 3) => (1, 1)
  | (2, 4) => (1, 2)
  | (3, 1) => (3, 1)
  | (4, 1) => (4, 1)
  | (5, 1) => (6, 1)
  | (1, 1) => (1, 1)
  | (6, 1) => (5, 3)
  | (6, 2) => (5, 4)
  | (1, 2) => (0, 0)
  | (j + 1, t) => (j, t)
  | p => p

/-- The number of the region of each interval of the closure of `σ₁³`. -/
def label (p : ℕ × ℕ) : Fin 5 :=
  (([[0], [0, 1, 0], [0, 1, 2, 1, 0], [0, 3, 2, 1, 0], [0, 4, 2, 1, 0], [0, 1, 2, 1, 0],
    [0, 1, 0], [0]] : List (List (Fin 5))).getD p.1 []).getD p.2 0

/-- The top interval of a region. -/
def top (r : Fin 5) : ℕ × ℕ :=
  [(0, 0), (1, 1), (2, 2), (3, 1), (4, 1)].getD r.val (0, 0)

theorem label_glued :
    ∀ p ∈ intervals trefoil.word, ∀ q ∈ intervals trefoil.word,
      glueCheck trefoil.word p q = true → label p = label q := by
  decide +kernel

theorem parent_step :
    ∀ p ∈ intervals trefoil.word, (parent p = p ∨ glueCheck trefoil.word p (parent p) = true ∨
      glueCheck trefoil.word (parent p) p = true) ∧ parent p ∈ intervals trefoil.word ∧
      (parent^[8]) p = top (label p) := by
  decide +kernel

theorem regionOf_top (p : trefoil.LineInterval) :
    trefoil.regionOf p.1 = trefoil.regionOf (top (label p.1)) := by
  rw [← (parent_step _ (mem_intervals p)).2.2]
  suffices ∀ n, (parent^[n]) p.1 ∈ intervals trefoil.word ∧
      trefoil.regionOf p.1 = trefoil.regionOf ((parent^[n]) p.1) from (this 8).2
  intro n
  induction n with
  | zero => exact ⟨mem_intervals p, rfl⟩
  | succ n ih =>
    obtain ⟨h, hm, -⟩ := parent_step _ ih.1
    rw [Function.iterate_succ_apply']
    refine ⟨hm, ih.2.trans ?_⟩
    rcases h with e | e | e
    · rw [e]
    · exact regionOf_eq e
    · exact (regionOf_eq e).symm

/-- The regions of the closure of `σ₁³`. -/
noncomputable def regionEquiv : trefoil.Region ≃ Fin 5 where
  toFun := Quot.lift (fun p => label p.1) fun p q h =>
    label_glued _ (mem_intervals p) _ (mem_intervals q) (glueCheck_of_isGlued h)
  invFun r := trefoil.regionOf (top r)
  left_inv r := by
    induction r using Quot.ind with
    | mk p => exact ((mk_eq_regionOf p).trans (regionOf_top p)).symm
  right_inv r := by
    have h : (top r).1 ≤ trefoil.word.length ∧
        (top r).2 ≤ simpleEnds (Sliced.layer trefoil.word (top r).1) true := by
      revert r; decide
    show Quot.lift _ _ (trefoil.regionOf (top r)) = r
    rw [regionOf_pos h]
    revert r
    decide

/-- The region numbered by the label. -/
theorem regionEquiv_regionOf (p : ℕ × ℕ) (h : p ∈ intervals trefoil.word) :
    regionEquiv (trefoil.regionOf p) = label p := by
  simp only [intervals, List.mem_flatMap, List.mem_range, List.mem_map] at h
  obtain ⟨j, hj, t, ht, rfl⟩ := h
  show Quot.lift _ _ (trefoil.regionOf (j, t)) = _
  rw [regionOf_pos ⟨Nat.lt_succ_iff.1 hj, Nat.lt_succ_iff.1 ht⟩]

/-- The closure of `σ₁³` has three crossings and five regions, two of them at the marked edge. -/
theorem region_count :
    trefoil.numCrossings = 3 ∧ Nat.card trefoil.Region = 5 ∧
      trefoil.markedRegions.ncard = 2 := by
  refine ⟨by decide, ?_, ?_⟩
  · rw [Nat.card_congr regionEquiv, Nat.card_fin]
  · refine Set.ncard_pair fun h => ?_
    have := congrArg regionEquiv h
    rw [regionEquiv_regionOf _ (by decide), regionEquiv_regionOf _ (by decide)] at this
    exact absurd this (by decide)

/-- The number of the region at a corner. -/
def cornerLabel (i : ℕ) (q : Corner) : Fin 5 :=
  let j := trefoil.crossingRows.getD i 0
  let c := pieceIndex (Sliced.layer trefoil.word j)
  match q with
  | .north => label (j, c)
  | .south => label (j + 1, c)
  | .west => label (j, c - 1)
  | .east => label (j, c + 1)

theorem regionEquiv_corner (i : Fin trefoil.numCrossings) (q : Corner) :
    regionEquiv (trefoil.cornerRegion (trefoil.crossingRows.getD i 0) q) = cornerLabel i q := by
  cases q
  all_goals
    refine regionEquiv_regionOf _ ?_
    revert i
    decide

theorem mem_marked (r : trefoil.Region) :
    r ∈ trefoil.markedRegions ↔ regionEquiv r = 0 ∨ regionEquiv r = 1 := by
  have h0 : regionEquiv (trefoil.regionOf (0, 0)) = 0 :=
    (regionEquiv_regionOf _ (by decide)).trans (by decide)
  have h1 : regionEquiv (trefoil.regionOf (trefoil.word.length - 1, 1)) = 1 :=
    (regionEquiv_regionOf _ (by decide)).trans (by decide)
  rw [← h0, ← h1, regionEquiv.apply_eq_iff_eq, regionEquiv.apply_eq_iff_eq]
  exact Iff.rfl

/-- Exactly three lists of corners are Kauffman states. -/
theorem isKauffmanState_iff (q : List Corner) :
    trefoil.IsKauffmanState q ↔ q = [.east, .north, .north] ∨ q = [.south, .east, .north] ∨
      q = [.south, .south, .east] := by
  have key : ∀ a b c : Corner,
      ((∀ i : Fin trefoil.numCrossings, cornerLabel i ([a, b, c].getD i .north) ≠ 0 ∧
          cornerLabel i ([a, b, c].getD i .north) ≠ 1) ∧
        ∀ r : Fin 5, r ≠ 0 ∧ r ≠ 1 → ∃ i : Fin trefoil.numCrossings, cornerLabel i ([a, b, c].getD i .north) = r ∧
          ∀ i' : Fin trefoil.numCrossings, cornerLabel i' ([a, b, c].getD i' .north) = r → i' = i) ↔
      ([a, b, c] = [.east, .north, .north] ∨ [a, b, c] = [.south, .east, .north] ∨
        [a, b, c] = [.south, .south, .east]) := by
    decide +kernel
  have split3 : ∀ q : List Corner, q.length = trefoil.numCrossings →
      ∃ a b c, q = [a, b, c] := fun q h => by
    match q, h with
    | [a, b, c], _ => exact ⟨a, b, c, rfl⟩
  constructor
  · rintro ⟨hl, h1, h2⟩
    obtain ⟨a, b, c, rfl⟩ := split3 q hl
    refine (key a b c).1 ⟨fun i => ?_, fun r hr => ?_⟩
    · have := h1 i
      rw [mem_marked, regionEquiv_corner, not_or] at this
      exact this
    · obtain ⟨i, hi, hu⟩ := h2 (regionEquiv.symm r) (by
        rw [mem_marked, Equiv.apply_symm_apply, not_or]; exact hr)
      refine ⟨i, ?_, fun i' h' => hu i' ?_⟩
      · rw [← regionEquiv_corner i, hi, Equiv.apply_symm_apply]
      · exact regionEquiv.injective
          ((regionEquiv_corner i' _).trans (h'.trans (regionEquiv.apply_symm_apply r).symm))
  · intro hq
    obtain ⟨a, b, c, rfl⟩ : ∃ a b c, q = [a, b, c] := by
      rcases hq with h | h | h <;> exact ⟨_, _, _, h⟩
    obtain ⟨h1, h2⟩ := (key a b c).2 hq
    refine ⟨region_count.1.symm, fun i => ?_, fun r hr => ?_⟩
    · rw [mem_marked, regionEquiv_corner, not_or]
      exact h1 i
    · rw [mem_marked, not_or] at hr
      obtain ⟨i, hi, hu⟩ := h2 _ hr
      exact ⟨i, regionEquiv.injective ((regionEquiv_corner i _).trans hi),
        fun i' h' => hu i' ((regionEquiv_corner i' _).symm.trans (congrArg regionEquiv h'))⟩

/-- The gradings of the three states. -/
theorem grading_values :
    trefoil.stateMaslov [.east, .north, .north] = -2 ∧
      trefoil.stateMaslov [.south, .east, .north] = -1 ∧
      trefoil.stateMaslov [.south, .south, .east] = 0 ∧
      trefoil.stateAlexander [.east, .north, .north] = -1 ∧
      trefoil.stateAlexander [.south, .east, .north] = 0 ∧
      trefoil.stateAlexander [.south, .south, .east] = 1 := by
  decide +kernel

/-- The mirror image has the opposite gradings. -/
theorem grading_values_neg :
    trefoilNeg.stateMaslov [.east, .north, .north] = 2 ∧
      trefoilNeg.stateAlexander [.east, .north, .north] = 1 ∧
      trefoilNeg.stateAlexander [.south, .south, .east] = -1 := by
  decide +kernel

/-- The stated default off the states: missing corners count as north, and the list
`[north, north, north]` that this gives is not a state of the closure of `σ₁³`. -/
theorem grading_default :
    trefoil.stateMaslov [] = trefoil.stateMaslov [.north, .north, .north] ∧
      trefoil.stateAlexander [] = trefoil.stateAlexander [.north, .north, .north] ∧
      ¬ trefoil.IsKauffmanState [] := by
  refine ⟨by decide +kernel, by decide +kernel, fun h => ?_⟩
  have := h.1
  revert this
  decide

/-! ### Bridge position -/

/-- The circle run through in the other sense. -/
def circleReverse : MarkedSlicedDiagram :=
  ⟨[[.max], [.min]], [[], [false, true], []], by decide, by decide, by decide⟩

theorem eq_singleton_max {s : List Elementary} (h₀ : simpleEnds s true = 0)
    (h₁ : s.countP (fun e => e ≠ Elementary.id) = 1) : s = [.max] := by
  rcases s with _ | ⟨e, _ | ⟨e', s⟩⟩
  · simp at h₁
  · cases e <;> simp [simpleEnds, Elementary.ends] at h₀ h₁ ⊢
  · cases e <;> cases e' <;> simp [simpleEnds, Elementary.ends] at h₀ h₁

theorem eq_singleton_min {s : List Elementary} (h₀ : simpleEnds s false = 0)
    (h₁ : s.countP (fun e => e ≠ Elementary.id) = 1) : s = [.min] := by
  rcases s with _ | ⟨e, _ | ⟨e', s⟩⟩
  · simp at h₁
  · cases e <;> simp [simpleEnds, Elementary.ends] at h₀ h₁ ⊢
  · cases e <;> cases e' <;> simp [simpleEnds, Elementary.ends] at h₀ h₁

theorem simpleEnds_getLast : ∀ {w : List (List Elementary)} {t : ℕ}, IsSliced w 0 t →
    ∀ s, w.getLast? = some s → simpleEnds s false = 0
  | [], _, _, s, h => by simp at h
  | [r], _, hw, s, h => by
    obtain rfl : r = s := by simpa using h
    exact hw.2.symm
  | _ :: r :: w, _, hw, s, h => simpleEnds_getLast hw.2 s (by simpa using h)

/-- The first row is the global maximum and the last row the marked global minimum. -/
theorem bridge_position : ∀ D : MarkedSlicedDiagram,
    D.word.head? = some [.max] ∧ D.word.getLast? = some [.min] := by
  intro D
  have hne : D.word ≠ [] := fun h => by
    have := D.oneComponent
    rw [h] at this
    exact absurd this (by decide)
  obtain ⟨hw, hr⟩ := D.closed
  obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 fun h => hne (List.getLast?_eq_none_iff.1 h)
  refine ⟨?_, by rw [hs, eq_singleton_min (simpleEnds_getLast hw s hs)
    (hr s (List.mem_of_getLast? hs))]⟩
  rcases h : D.word with _ | ⟨r, w⟩
  · exact absurd h hne
  · rw [h] at hw hr
    rw [List.head?_cons, eq_singleton_max hw.1 (hr r List.mem_cons_self)]

theorem orientedRow_top_eq_nil {t b : List Bool}
    (h : Sliced.orientedRow [.max] t b = true) : t = [] := by
  rcases t with _ | ⟨x, t⟩ <;> rcases b with _ | ⟨y, _ | ⟨y', b⟩⟩ <;>
    simp_all [Sliced.orientedRow]

theorem orientedRow_balance {s : List Elementary} {t b : List Bool} :
    Sliced.orientedRow s t b = true →
      t.count true + b.count false = t.count false + b.count true := by
  fun_induction Sliced.orientedRow s t b <;>
    simp_all only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, List.count_nil,
      List.count_cons, reduceCtorEq, false_implies, implies_true, and_imp]
  all_goals
    intros
    repeat' split
    all_goals simp_all (config := { decide := true }) <;> omega

theorem balanced_of_isOrientation : ∀ {w : List (List Elementary)} {t : List Bool}
    {o : List (List Bool)}, Sliced.IsOrientation w (t :: o) → t.count true = t.count false →
      ∀ l ∈ t :: o, l.count true = l.count false
  | [], t, [], _, ht, l, hl => by
    obtain rfl : l = t := by simpa using hl
    exact ht
  | [], _, _ :: _, h, _, _, _ => h.elim
  | _ :: _, _, [], h, _, _, _ => h.elim
  | s :: w, t, b :: o, h, ht, l, hl => by
    rcases List.mem_cons.1 hl with rfl | hl
    · exact ht
    · have hb := orientedRow_balance h.1
      exact balanced_of_isOrientation h.2 (by omega) l hl

/-- A horizontal line meets the oriented knot as often upwards as downwards. -/
theorem lines_balanced : ∀ D : MarkedSlicedDiagram, ∀ l ∈ D.dir,
    l.count true = l.count false := by
  intro D
  have ho := D.oriented
  obtain ⟨h, -⟩ := bridge_position D
  rcases hw : D.word with _ | ⟨r, w⟩
  · simp [hw] at h
  obtain rfl : r = [.max] := by simpa [hw] using h
  rcases hd : D.dir with _ | ⟨t, _ | ⟨b, o⟩⟩ <;> rw [hw, hd] at ho
  · exact ho.elim
  · exact ho.elim
  · obtain rfl := orientedRow_top_eq_nil ho.1
    exact balanced_of_isOrientation ho rfl

theorem orientedRow_min {t b : List Bool} (h : Sliced.orientedRow [.min] t b = true) :
    t = [true, false] ∨ t = [false, true] := by
  rcases t with _ | ⟨x, _ | ⟨x', _ | ⟨x'', t⟩⟩⟩ <;> rcases b with _ | ⟨y, b⟩ <;>
    simp_all [Sliced.orientedRow]
  cases x <;> simp_all

theorem minimum_directions : ∀ {w : List (List Elementary)} {o : List (List Bool)},
    Sliced.IsOrientation w o → w.getLast? = some [.min] →
      o.getD (w.length - 1) [] = [true, false] ∨ o.getD (w.length - 1) [] = [false, true]
  | [], _, _, h => by simp at h
  | [r], o, ho, h => by
    obtain rfl : r = [.min] := by simpa using h
    rcases o with _ | ⟨t, _ | ⟨b, o⟩⟩
    · exact ho.elim
    · exact ho.elim
    · exact orientedRow_min ho.1
  | _ :: r :: w, o, ho, h => by
    rcases o with _ | ⟨t, _ | ⟨b, o⟩⟩
    · exact ho.elim
    · exact ho.elim
    · simpa using minimum_directions ho.2 (by simpa using h)

/-- A diagram in bridge position has one of two kinds, by the sense in which the marked minimum
is run through: `LR` or `RL`. -/
theorem LR_or_RL : ∀ D : MarkedSlicedDiagram,
    D.dir.getD (D.word.length - 1) [] = [true, false] ∨
      D.dir.getD (D.word.length - 1) [] = [false, true] :=
  fun D => minimum_directions D.oriented (bridge_position D).2

/-- Both kinds occur, on one word. -/
theorem LR_and_RL :
    circle.word = circleReverse.word ∧
      circle.dir.getD (circle.word.length - 1) [] = [true, false] ∧
      circleReverse.dir.getD (circleReverse.word.length - 1) [] = [false, true] := by
  decide

/-- In the circle the region outside continues past the maximum. -/
theorem outside_glued :
    ∀ D : MarkedSlicedDiagram, D.word = [[.max], [.min]] →
      D.regionOf (0, 0) = D.regionOf (1, 0) :=
  fun D h => regionOf_eq (by rw [h]; decide)

/-- The middle south corner of the closure of `σ₁³` is away from the marked edge. -/
theorem south_corner :
    ∀ D : MarkedSlicedDiagram, D.word = [[.max], [.id, .max, .id], [.crossPos, .id, .id],
      [.crossPos, .id, .id], [.crossPos, .id, .id], [.id, .min, .id], [.min]] →
      D.cornerRegion 3 .south ≠ D.regionOf (1, 1) := by
  intro D hD
  have hw : D.word = trefoil.word := hD
  let f : D.LineInterval → Fin 5 := fun p => label p.1
  have hf : ∀ p q, D.IsGlued p q → f p = f q := fun p q h => by
    have hp := mem_intervals p
    have hq := mem_intervals q
    have hg := glueCheck_of_isGlued h
    have key : ∀ w, w = trefoil.word → ∀ a ∈ intervals w, ∀ b ∈ intervals w,
        glueCheck w a b = true → label a = label b := by
      rintro w rfl; exact label_glued
    exact key _ hw _ hp _ hq hg
  intro h
  have he : D.cornerRegion 3 .south = D.regionOf (4, 1) := by
    show D.regionOf (3 + 1, pieceIndex (Sliced.layer D.word 3)) = _
    rw [hw]; rfl
  have h4 : (4, 1).1 ≤ D.word.length ∧ (4, 1).2 ≤ simpleEnds (Sliced.layer D.word (4, 1).1) true := by
    rw [hw]; decide
  have h1 : (1, 1).1 ≤ D.word.length ∧ (1, 1).2 ≤ simpleEnds (Sliced.layer D.word (1, 1).1) true := by
    rw [hw]; decide
  rw [he, regionOf_pos h4, regionOf_pos h1] at h
  exact absurd (show label (4, 1) = label (1, 1) from congrArg (Quot.lift f hf) h) (by decide)

/-- The highest Alexander grading of the closure of `σ₁³` is one. -/
theorem alexander_top :
    ∀ D : MarkedSlicedDiagram, D.word = [[.max], [.id, .max, .id], [.crossPos, .id, .id],
      [.crossPos, .id, .id], [.crossPos, .id, .id], [.id, .min, .id], [.min]] →
      D.dir = [[], [true, false], [true, true, false, false], [true, true, false, false],
        [true, true, false, false], [true, true, false, false], [true, false], []] →
      D.stateAlexander [.south, .south, .east] = 1 := by
  rintro ⟨w, o, _, _, _⟩ rfl rfl
  exact grading_values.2.2.2.2.2

/-- The lowest Maslov grading of the closure of `σ₁³` is minus two. -/
theorem maslov_bottom :
    ∀ D : MarkedSlicedDiagram, D.word = [[.max], [.id, .max, .id], [.crossPos, .id, .id],
      [.crossPos, .id, .id], [.crossPos, .id, .id], [.id, .min, .id], [.min]] →
      D.dir = [[], [true, false], [true, true, false, false], [true, true, false, false],
        [true, true, false, false], [true, true, false, false], [true, false], []] →
      D.stateMaslov [.east, .north, .north] = -2 := by
  rintro ⟨w, o, _, _, _⟩ rfl rfl
  exact grading_values.1

/-- The circle has no crossing and the empty list as its only Kauffman state. -/
theorem circle_states :
    circle.numCrossings = 0 ∧ ∀ q, circle.IsKauffmanState q ↔ q = [] := by
  refine ⟨by decide, fun q => ⟨fun h => List.length_eq_zero_iff.1 h.1, ?_⟩⟩
  rintro rfl
  refine ⟨rfl, fun i => Fin.elim0 i, fun r hr => (hr ?_).elim⟩
  have h1 : ∀ p ∈ intervals circle.word,
      p = (1, 1) ∨ p = (0, 0) ∨ glueCheck circle.word (0, 0) p = true ∨
        glueCheck circle.word p (2, 0) = true ∨ p = (2, 0) := by decide
  have h2 : glueCheck circle.word (1, 0) (2, 0) = true ∧
      glueCheck circle.word (0, 0) (1, 0) = true := by decide
  induction r using Quot.ind with
  | mk p =>
    rw [mk_eq_regionOf]
    rcases h1 _ (mem_intervals p) with e | e | e | e | e
    · exact .inr (e ▸ rfl)
    · exact .inl (e ▸ rfl)
    · exact .inl (regionOf_eq e).symm
    · exact .inl ((regionOf_eq e).trans ((regionOf_eq h2.1).symm.trans (regionOf_eq h2.2).symm))
    · exact .inl (e ▸ (regionOf_eq h2.1).symm.trans (regionOf_eq h2.2).symm)

/-- The three crossings of the closure of `σ₁³` present the mirror image of the left-handed
trefoil, directed upwards on both strands. -/
theorem trefoil_presents : trefoil.numCrossings = 3 ∧
    trefoil.IsDiagramOf Knot.rightTrefoil.toSphere := by
  refine ⟨by decide, ?_⟩
  obtain ⟨o, ho, hd⟩ := (PD.PresentsSanity.isDiagramOf_mirror_reverse_reindex _ _ _
    PD.PresentsSanity.isDiagramOf_leftTrefoil).1
  have e : Sliced.toPD Sliced.Example.trefoil = Diagram.Example.trefoilLeft.mirror :=
    Sliced.toPD_trefoil.trans (PD.codeList_injective (by decide))
  unfold MarkedSlicedDiagram.IsDiagramOf
  simp only [trefoil]
  rw [e]
  refine ⟨o, fun c i => ?_, PD.isDiagramOfSphere_toSphere_iff.2 hd⟩
  rw [ho]
  revert c i
  decide

/-- The closure of `σ₁³`, given by its rows and directions, presents the right-handed trefoil. -/
theorem trefoil_word_presents :
    ∀ D : MarkedSlicedDiagram, D.word = [[.max], [.id, .max, .id], [.crossPos, .id, .id],
      [.crossPos, .id, .id], [.crossPos, .id, .id], [.id, .min, .id], [.min]] →
      D.dir = [[], [true, false], [true, true, false, false], [true, true, false, false],
        [true, true, false, false], [true, true, false, false], [true, false], []] →
      D.IsDiagramOf Knot.rightTrefoil.toSphere := by
  rintro ⟨w, o, _, _, _⟩ rfl rfl
  exact trefoil_presents.2

/-- Diagrams of knots are not confined to one maximum and one minimum. -/
theorem exists_isDiagramOf_three_rows :
    ∃ (D : MarkedSlicedDiagram)
      (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
      D.IsDiagramOf K ∧ 2 < D.word.length :=
  ⟨trefoil, _, trefoil_presents.2, by decide⟩

open LocalTable in
/-- The local table for strands in all four pairs of directions: the four corners of a positive
crossing with the strands up, down, down and up, up and down. -/
theorem local_table (p : Corner) :
    ((diagram .east true true).stateMaslov [p] = (if p = .north then -1 else 0) ∧
      (diagram .east true true).stateAlexander [p] =
        (if p = .north then -1 / 2 else if p = .south then 1 / 2 else 0)) ∧
    ((diagram .east true false).stateMaslov [p] = (if p = .south then -1 else 0) ∧
      (diagram .east true false).stateAlexander [p] =
        (if p = .south then -1 / 2 else if p = .north then 1 / 2 else 0)) ∧
    ((diagram .north true true).stateMaslov [p] = (if p = .west then 1 else 0) ∧
      (diagram .north true true).stateAlexander [p] =
        (if p = .west then 1 / 2 else if p = .east then -1 / 2 else 0)) ∧
    ((diagram .north true false).stateMaslov [p] = (if p = .east then 1 else 0) ∧
      (diagram .north true false).stateAlexander [p] =
        (if p = .east then 1 / 2 else if p = .west then -1 / 2 else 0)) :=
  ⟨table_up_up p, table_down_down p, table_down_up p, table_up_down p⟩

open LocalTable in
/-- A negative crossing has the opposite local values. -/
theorem local_table_neg (q p : Corner) (a : Bool) :
    (diagram q false a).stateMaslov [p] = -(diagram q true a).stateMaslov [p] ∧
      (diagram q false a).stateAlexander [p] = -(diagram q true a).stateAlexander [p] :=
  gradings_neg q p a

open LocalTable in
/-- The unknot with one crossing has one Kauffman state, in bidegree zero, whatever the corner,
the kind and the directions. -/
theorem unknot_values (q : Corner) (pos a : Bool) :
    (∀ l, (diagram q pos a).IsKauffmanState l ↔ l = [q]) ∧
      (diagram q pos a).stateMaslov [q] = 0 ∧ (diagram q pos a).stateAlexander [q] = 0 :=
  unknot q pos a

/-- Two circles, one above the other, have closed oriented rows, and are no marked diagram. -/
theorem two_circles_excluded :
    IsClosedRowDiagram [[.max], [.min], [.max], [.min]] ∧
      Sliced.IsOrientation [[.max], [.min], [.max], [.min]]
        [[], [true, false], [], [true, false], []] ∧
      ∀ D : MarkedSlicedDiagram, D.word ≠ [[.max], [.min], [.max], [.min]] :=
  ⟨MarkedSlicedDiagram.two_circles.1, MarkedSlicedDiagram.two_circles.2.1,
    MarkedSlicedDiagram.word_ne_two_circles⟩

/-- The complement of a diagram of a knot has two regions more than crossings. -/
theorem card_region : ∀ D : MarkedSlicedDiagram, Nat.card D.Region = D.numCrossings + 2 :=
  fun D => D.nat_card_region

/-- Reversing all directions of a diagram of a knot gives one of the reversed knot. -/
theorem isDiagramOf_reverse {D D' : MarkedSlicedDiagram}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : D.IsDiagramOf K) (hw : D'.word = D.word)
    (hd : ∀ n < (Sliced.toPD D.word).numCrossings * 4,
      Sliced.along D'.dir ((Sliced.dartEnds D.word).getD n (0, false, 0)) =
        !Sliced.along D.dir ((Sliced.dartEnds D.word).getD n (0, false, 0))) :
    D'.IsDiagramOf K.reverse :=
  h.reverse hw hd

end KauffmanStateSanity

end BorderedKnot
