import Canon.Lemmas.Hennings.BasePoints
import Canon.Lemmas.Hennings.PassageCount
import Canon.Lemmas.Diagram.SlicedChainScan
import Canon.Lemmas.Hopf.TangleBeads

/-!
# The directions of the strands of a bottom tangle diagram

In the closure of a sliced diagram of a bottom tangle the walks from the lower ends `2 j + 1`
of the last row follow every component once, in its direction. The entrances on these walks
give a direction to the strand at every point of the horizontal lines between the rows.

## Main definitions

* `Diagram.Sliced.forwardEnds T m`: the entrances along the directed components.
* `Diagram.Sliced.lineUp T m r q`: whether the strand at the point `q` of the line above the row
  `r` points upwards.

## Main results

* `Diagram.Sliced.IsBottomTangle.lineUp_through`: the directions agree along every piece.
* `Diagram.Sliced.IsBottomTangle.lineUp_bottom`: at the bottom line the left end point of a
  component points down and the right one up.
* `Diagram.Sliced.IsBottomTangle.mem_forwardEnds_iff`: the strand enters a piece at an end of
  the side to which its direction there points away from.
-/

namespace Diagram

namespace Sliced

/-- The entrances along the directed components of the closure of a bottom tangle. -/
def forwardEnds (T : List (List Elementary)) (m : ℕ) : List (ℕ × Bool × ℕ) :=
  ((List.range m).map fun j => (T.length - 1, false, 2 * j + 1)).flatMap (orbit (closure T m))

/-- Whether the strand at the point `q` of the line above the row `r` points upwards: whether it
enters the piece above that point at its lower end. -/
def lineUp (T : List (List Elementary)) (m : ℕ) (r q : ℕ) : Bool :=
  decide ((r - 1, false, q) ∈ forwardEnds T m)

/-- The rows of a word are unchanged in its closure. -/
theorem layer_closure_of_lt (T : List (List Elementary)) (m : ℕ) {r : ℕ} (hr : r < T.length) :
    layer (closure T m) r = layer T r := by
  simp [layer, List.getD_eq_getElem?_getD, closure_getElem?_of_lt T m hr]

/-- An end of a piece of a word is an end of a piece of its closure. -/
theorem IsEnd.closure {T : List (List Elementary)} {z : ℕ × Bool × ℕ} (hz : IsEnd T z) (m : ℕ) :
    IsEnd (closure T m) z := by
  have h := lt_length_of_lt_simpleEnds hz
  rwa [IsEnd, layer_closure_of_lt T m h]

/-- In a word without upper ends no end of a piece is a top end of the first row. -/
theorem IsEnd.one_le_of_top {T : List (List Elementary)} {b : ℕ} (hT : IsSliced T b 0)
    {r q : ℕ} (hz : IsEnd T (r, true, q)) : 1 ≤ r := by
  by_contra h
  obtain rfl : r = 0 := by omega
  simp [IsEnd, simpleEnds_layer_zero hT] at hz

namespace IsBottomTangle

variable {T : List (List Elementary)} {m : ℕ}

/-- The base points from which the forward ends are read are base points of the closure. -/
theorem forward_basePoints (hT : IsBottomTangle T m) :
    Hennings.closureBracket.IsBasePoints (Sliced.closure T m)
      ((List.range m).map fun j => (T.length - 1, false, 2 * j + 1)) :=
  Hennings.closureBracket.isBasePoints_closure hT

/-- The forward ends are ends of pieces of the closure. -/
theorem isEnd_of_mem_forwardEnds (hT : IsBottomTangle T m) {z : ℕ × Bool × ℕ}
    (hz : z ∈ forwardEnds T m) : IsEnd (Sliced.closure T m) z :=
  hT.forward_basePoints.isEnd_of_mem_flatMap hz

/-- Exactly one of the two ends of a strand of a piece is a forward end. -/
theorem exit_mem_forwardEnds_iff (hT : IsBottomTangle T m) {z : ℕ × Bool × ℕ}
    (hz : IsEnd (Sliced.closure T m) z) :
    Sliced.exit (Sliced.closure T m) z ∈ forwardEnds T m ↔ z ∉ forwardEnds T m := by
  have h := hT.forward_basePoints
  refine ⟨fun he hzF => h.disjoint_map_exit he (List.mem_map_of_mem hzF), fun hzF => ?_⟩
  rcases h.mem_or_mem_map_exit hz with hm | hm
  · exact absurd hm hzF
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm
    rwa [(h.isEnd_of_mem_flatMap ha).exit_exit]

/-- The walk of a component goes on from every forward end to a forward end. -/
theorem next_mem_forwardEnds (hT : IsBottomTangle T m) {z : ℕ × Bool × ℕ}
    (hz : z ∈ forwardEnds T m) : Sliced.next (Sliced.closure T m) z ∈ forwardEnds T m := by
  have h := hT.forward_basePoints
  obtain ⟨g, hg, hzg⟩ := List.mem_flatMap.1 hz
  obtain ⟨-, -, -, hclose, hself⟩ := (h.isEnd hg).orbit_closed h.1
  refine List.mem_flatMap.2 ⟨g, hg, ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hzg
  by_cases hi' : i + 1 < (orbit (Sliced.closure T m) g).length
  · exact (List.isChain_iff_getElem.1 (isChain_orbit _ g) i hi').symm ▸ List.getElem_mem hi'
  · rw [List.getLast?_eq_getElem?,
      show (orbit (Sliced.closure T m) g).length - 1 = i by omega,
      List.getElem?_eq_getElem hi, Option.map_some, Option.some.injEq] at hclose
    rwa [hclose]

/-- Exactly one of the two entrances at a point of a line is a forward end. -/
theorem cross_mem_forwardEnds_iff (hT : IsBottomTangle T m) {z : ℕ × Bool × ℕ}
    (hz : IsEnd (Sliced.closure T m) z) :
    Sliced.cross z ∈ forwardEnds T m ↔ z ∉ forwardEnds T m := by
  have hw : IsSliced (Sliced.closure T m) 0 0 := isSliced_closure_of_isSliced hT.1
  have key : ∀ {y}, IsEnd (Sliced.closure T m) y → y ∉ forwardEnds T m →
      Sliced.cross y ∈ forwardEnds T m := by
    intro y hy hyF
    have := hT.next_mem_forwardEnds ((hT.exit_mem_forwardEnds_iff hy).2 hyF)
    rwa [Sliced.next, hy.exit_exit] at this
  refine ⟨fun hc hzF => ?_, key hz⟩
  obtain ⟨g, hg, hzg⟩ := List.mem_flatMap.1 hzF
  have h := hT.forward_basePoints
  have hgE := h.isEnd hg
  obtain ⟨-, -, -, hclose, -⟩ := hgE.orbit_closed hw
  -- the predecessor of `z` on its walk leaves its piece at the end `cross z`
  obtain ⟨x, hx, hxz⟩ : ∃ x ∈ forwardEnds T m, Sliced.next (Sliced.closure T m) x = z := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hzg
    cases i with
    | zero =>
      refine ⟨_, List.mem_flatMap.2 ⟨g, hg, List.getLast_mem (List.ne_nil_of_length_pos hi)⟩, ?_⟩
      rw [List.getLast?_eq_getLast_of_ne_nil (List.ne_nil_of_length_pos hi), Option.map_some,
        Option.some.injEq] at hclose
      rw [hclose]
      have hh := head?_orbit (Sliced.closure T m) g (List.ne_nil_of_length_pos hi)
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi, Option.some.injEq] at hh
      exact hh.symm
    | succ i =>
      exact ⟨_, List.mem_flatMap.2 ⟨g, hg, List.getElem_mem _⟩,
        List.isChain_iff_getElem.1 (isChain_orbit _ g) i hi⟩
  have hxE := hT.isEnd_of_mem_forwardEnds hx
  have : Sliced.cross z = Sliced.exit (Sliced.closure T m) x := by
    rw [← hxz, Sliced.next, hxE.exit.cross_cross hw]
  rw [this] at hc
  exact (hT.exit_mem_forwardEnds_iff hxE).1 hc hx

/-- The strand enters a piece at an end exactly when its direction there points away from the
side of that end. -/
theorem mem_forwardEnds_iff (hT : IsBottomTangle T m) {r q : ℕ} {side : Bool}
    (hz : IsEnd T (r, side, q)) :
    (r, side, q) ∈ forwardEnds T m ↔
      (if side then lineUp T m r q = false else lineUp T m (r + 1) q = true) := by
  cases side
  · simp [lineUp]
  · have h1 := hz.one_le_of_top hT.1
    simp only [lineUp, if_true, decide_eq_false_iff_not]
    have := hT.cross_mem_forwardEnds_iff (hz.closure m)
    simp only [Sliced.cross, if_true] at this
    exact ⟨fun hF hc => (this.1 hc) hF, fun hc => not_not.1 fun hF => hc (this.2 hF)⟩

/-- The direction at an end of a piece: the strand points up at a lower end where it enters and
at an upper end where it leaves. -/
def endUp (T : List (List Elementary)) (m : ℕ) (z : ℕ × Bool × ℕ) : Bool :=
  if z.2.1 then lineUp T m z.1 z.2.2 else lineUp T m (z.1 + 1) z.2.2

/-- The directions agree along the strand of every piece: through a vertical strand or a
crossing they are the same, and at an extremum they are opposite. -/
theorem lineUp_through (hT : IsBottomTangle T m) {z : ℕ × Bool × ℕ} (hz : IsEnd T z) :
    endUp T m (Sliced.exit T z) =
      if (Sliced.exit T z).2.1 = z.2.1 then !endUp T m z else endUp T m z := by
  have hex : Sliced.exit (Sliced.closure T m) z = Sliced.exit T z := by
    simp only [Sliced.exit, layer_closure_of_lt T m (lt_length_of_lt_simpleEnds hz)]
  have key := hT.exit_mem_forwardEnds_iff (hz.closure m)
  rw [hex] at key
  have h₁ := hT.mem_forwardEnds_iff (r := z.1) (side := z.2.1) (q := z.2.2) hz
  have h₂ := hT.mem_forwardEnds_iff (r := (Sliced.exit T z).1) (side := (Sliced.exit T z).2.1)
    (q := (Sliced.exit T z).2.2) hz.exit
  revert key h₁ h₂
  generalize Sliced.exit T z = z'
  obtain ⟨r, side, q⟩ := z
  obtain ⟨r', side', q'⟩ := z'
  intro key h₁ h₂
  simp only at key h₁ h₂
  rw [h₁, h₂] at key
  cases side <;> cases side' <;>
    simp only [endUp, Bool.false_eq_true, if_true, if_false] at key ⊢ <;>
    cases hb : lineUp T m r q <;> cases hb' : lineUp T m r' q' <;>
    cases hc : lineUp T m (r + 1) q <;> cases hc' : lineUp T m (r' + 1) q' <;>
    simp_all

/-- The orbit of a base point in the closure is its orbit in the tangle followed by the closing
minimum. -/
theorem orbit_closure_eq_append (hT : IsBottomTangle T m) {j : ℕ} (hj : j < m) :
    orbit (Sliced.closure T m) (T.length - 1, false, 2 * j + 1) =
        orbit T (T.length - 1, false, 2 * j + 1) ++ [(T.length, true, 2 * j)] := by
  have hscan := chainInv_scan T (2 * m) hT.1
  obtain ⟨path, -, -, -, -, -, -, hpath, -⟩ := hT.exists_pathOK_of_scan hscan.1 hscan.2
  have h := hpath ⟨j, hj⟩
  rw [(h.1.orbit_closure_eq hT.1 hj h.2).1, (h.1.orbit_eq hT.1 h.2).1]

/-- The right end point of each component is a forward end, the closing minimum is entered at
its left end. -/
theorem bottom_mem_forwardEnds (hT : IsBottomTangle T m) {j : ℕ} (hj : j < m) :
    (T.length - 1, false, 2 * j + 1) ∈ forwardEnds T m ∧
      (T.length, true, 2 * j) ∈ forwardEnds T m := by
  have hmem : (T.length - 1, false, 2 * j + 1) ∈
      (List.range m).map fun j => (T.length - 1, false, 2 * j + 1) :=
    List.mem_map_of_mem (List.mem_range.2 hj)
  refine ⟨List.mem_flatMap.2 ⟨_, hmem, ?_⟩, List.mem_flatMap.2 ⟨_, hmem, ?_⟩⟩
  · exact ((hT.forward_basePoints.isEnd hmem).orbit_closed hT.forward_basePoints.1).2.2.2.2
  · rw [hT.orbit_closure_eq_append hj]
    simp

/-- At the bottom line the left end point of a component points down and the right one up. -/
theorem lineUp_bottom (hT : IsBottomTangle T m) {j : ℕ} (hj : j < m) :
    lineUp T m T.length (2 * j) = false ∧ lineUp T m T.length (2 * j + 1) = true := by
  obtain ⟨h₁, h₂⟩ := hT.bottom_mem_forwardEnds hj
  refine ⟨?_, by simpa [lineUp] using h₁⟩
  have := hT.cross_mem_forwardEnds_iff (hT.isEnd_of_mem_forwardEnds h₂)
  simp only [Sliced.cross, if_true] at this
  simp only [lineUp, decide_eq_false_iff_not]
  exact fun hc => this.1 hc h₂

end IsBottomTangle

end Sliced

end Diagram
