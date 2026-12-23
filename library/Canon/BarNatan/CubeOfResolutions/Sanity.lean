/-
Tests of the cube of resolutions of an oriented tangle diagram.
-/
import Canon.BarNatan.CubeOfResolutions
import Canon.BarNatan.Bracket
import Canon.BarNatan.EdgeCobordism
import Canon.BarNatan.Movie
import Canon.Lemmas.BarNatan.PlanarDegree
import Canon.Lemmas.BarNatan.WireAct

/-!
# Tests of the cube of resolutions

The edges of the cube `{0, 1}ⁿ` are the strings with exactly one `⋆`: along an edge one
coordinate changes from `0` to `1`, and there is one edge for every vertex and every coordinate
in which it has `0`.  For every oriented tangle diagram the height and the place of a vertex go
up by one along an edge, the places fill the range from `-n₋` to `n₊`, the vertices placed at a
point are the summands of the Khovanov bracket in that degree, and the cobordism of an edge is
the one of `BarNatan.TangleDiagram.edgeCob`, a single saddle: no closed components and degree
`-1`.

The examples are the cube of the left-handed trefoil, with its eight smoothings at the places
`-3` to `0`, its twelve edges, a saddle that merges two circles and one that splits a circle;
the cube of the right-handed trefoil, at the places `0` to `3`; the two kinks, which are tangle
diagrams with two ends, where the saddle joins a circle to the strand; and a circle without
crossings, whose cube is a point.
-/

namespace BarNatan

namespace ResolutionCubeSanity

open TangleDiagram OrientedTangleDiagram

/-! ### The edges of the cube -/

/-- Strings with a single `⋆` label edges; strings with two `⋆` or without `⋆` do not. -/
theorem isEdgeLabel_values :
    IsEdgeLabel ![none, some false, some false] ∧ IsEdgeLabel ![some true, none, some false] ∧
      ¬ IsEdgeLabel ![none, none, some false] ∧ ¬ IsEdgeLabel ![some true, some false, some true] ∧
      ¬ IsEdgeLabel ![none, none] ∧ ¬ IsEdgeLabel (Fin.elim0 : Fin 0 → Option Bool) := by
  decide

/-- The cube `{0, 1}³` has twelve edges: the strings of length three with a single `⋆`. -/
theorem card_isEdgeLabel_three :
    (Finset.univ.filter fun ξ : Fin 3 → Option Bool => IsEdgeLabel ξ).card = 12 := by
  decide

/-- Along an edge one coordinate changes from `0` to `1`: at the coordinate of the `⋆` the
initial vertex has `0`, the terminal vertex is the initial vertex with this coordinate set to
`1`, and in every other coordinate the label is the common coordinate of the two ends. -/
theorem exists_terminal_eq_update {n : ℕ} (e : CubeEdge n) :
    ∃ j, e.label j = none ∧ e.initial j = false ∧
      e.terminal = Function.update e.initial j true ∧
      ∀ i, i ≠ j → e.label i = some (e.initial i) := by
  obtain ⟨j, hj, huniq⟩ := e.isEdgeLabel
  have hsome : ∀ i, i ≠ j → e.label i = some (e.initial i) := fun i hi => by
    cases h : e.label i with
    | none => exact absurd (huniq i h) hi
    | some b => exact congrArg some (by simp [CubeEdge.initial, h])
  refine ⟨j, hj, by simp [CubeEdge.initial, hj], funext fun i => ?_, hsome⟩
  by_cases hi : i = j
  · subst hi
    simp [CubeEdge.terminal, hj]
  · rw [Function.update_of_ne hi]
    simp [CubeEdge.terminal, hsome i hi]

/-- An edge is determined by its two ends. -/
theorem edge_ext {n : ℕ} (e e' : CubeEdge n) (h0 : e.initial = e'.initial)
    (h1 : e.terminal = e'.terminal) : e = e' := by
  have key : ∀ a b : Option Bool, a.getD false = b.getD false → a.getD true = b.getD true →
      a = b := by decide
  exact Subtype.ext (funext fun c => key _ _ (congrFun h0 c) (congrFun h1 c))

/-- There is exactly one edge out of a vertex for every coordinate in which the vertex has `0`:
the edge to the vertex with that coordinate set to `1`. -/
theorem existsUnique_edge {n : ℕ} (v : Fin n → Bool) (j : Fin n) (hj : v j = false) :
    ∃! e : CubeEdge n, e.initial = v ∧ e.terminal = Function.update v j true := by
  have hlab : IsEdgeLabel (Function.update (fun c => some (v c)) j none) :=
    ⟨j, Function.update_self _ _ _, fun i hi => by
      by_contra hne
      have hi' : Function.update (fun c => some (v c)) j none i = none := hi
      rw [Function.update_of_ne hne] at hi'
      exact Option.some_ne_none _ hi'⟩
  have h0 : CubeEdge.initial ⟨_, hlab⟩ = v := funext fun c => by
    show (Function.update (fun c => some (v c)) j none c).getD false = v c
    by_cases hc : c = j
    · subst hc
      simp [hj]
    · simp [Function.update_of_ne hc]
  have h1 : CubeEdge.terminal ⟨_, hlab⟩ = Function.update v j true := funext fun c => by
    show (Function.update (fun c => some (v c)) j none c).getD true = Function.update v j true c
    by_cases hc : c = j
    · subst hc
      simp
    · simp [Function.update_of_ne hc]
  exact ⟨⟨_, hlab⟩, ⟨h0, h1⟩, fun e' h => edge_ext _ _ (h.1.trans h0.symm) (h.2.trans h1.symm)⟩

/-- The edges of the cube are the pairs of vertices that `BarNatan.IsCubeEdge` relates: there is
an edge from `v` to `w` exactly when `w` is `v` with one more coordinate equal to `1`. -/
theorem exists_edge_iff_isCubeEdge {n : ℕ} (v w : Fin n → Bool) :
    (∃ e : CubeEdge n, e.initial = v ∧ e.terminal = w) ↔ IsCubeEdge v w := by
  constructor
  · rintro ⟨e, rfl, rfl⟩
    obtain ⟨j, -, hj, ht, -⟩ := exists_terminal_eq_update e
    rw [ht]
    exact isCubeEdge_update hj
  · intro h
    obtain ⟨c, hc, rfl⟩ := h.exists_update
    exact (existsUnique_edge v c hc).exists

/-- No edge runs backwards, from a vertex to the vertex with a coordinate set to `0`, and no
edge joins two vertices that differ in two coordinates. -/
theorem not_exists_edge :
    (¬ ∃ e : CubeEdge 3, e.initial = ![false, true, true] ∧ e.terminal = ![false, true, false]) ∧
      ¬ ∃ e : CubeEdge 3, e.initial = ![false, false, false] ∧
        e.terminal = ![false, true, true] := by
  refine ⟨?_, ?_⟩ <;> rintro ⟨e, h0, h1⟩ <;> obtain ⟨j, -, hj, ht, -⟩ := exists_terminal_eq_update e
  · rw [h0, h1] at ht
    rw [h0] at hj
    revert hj ht
    revert j
    decide
  · rw [h0, h1] at ht
    rw [h0] at hj
    revert hj ht
    revert j
    decide

/-! ### Every diagram -/

section Every

variable {s : List Bool} (T : OrientedTangleDiagram s)

/-- The height of a vertex of the cube of resolutions is the height that the Khovanov bracket
uses. -/
theorem height_eq_cubeHeight (v : T.State) : T.resolutionCube.height v = cubeHeight v :=
  rfl

/-- The vertex `0…0` has height `0` and the vertex `1…1` has height `n`, the number of
crossings; no vertex is higher. -/
theorem height_values :
    T.resolutionCube.height (fun _ => false) = 0 ∧
      T.resolutionCube.height (fun _ => true) = T.numCrossings ∧
      ∀ v, T.resolutionCube.height v ≤ T.numCrossings := by
  refine ⟨?_, ?_, fun v => ?_⟩
  · show (Finset.univ.filter fun c : Fin T.numCrossings => false = true).card = 0
    simp
  · show (Finset.univ.filter fun c : Fin T.numCrossings => true = true).card = T.numCrossings
    simp
  · show (Finset.univ.filter fun c : Fin T.numCrossings => v c = true).card ≤ T.numCrossings
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

/-- Along an edge the height goes up by one. -/
theorem height_terminal (e : CubeEdge T.numCrossings) :
    T.resolutionCube.height e.terminal = T.resolutionCube.height e.initial + 1 := by
  obtain ⟨j, -, hj, ht, -⟩ := exists_terminal_eq_update e
  rw [ht]
  exact cubeHeight_update_true hj

/-- Along an edge the place on the line goes up by one. -/
theorem position_terminal (e : CubeEdge T.numCrossings) :
    T.resolutionCube.position e.terminal = T.resolutionCube.position e.initial + 1 := by
  have h := height_terminal T e
  show ((T.resolutionCube.height e.terminal : ℕ) : ℤ) - T.numNegative =
    ((T.resolutionCube.height e.initial : ℕ) : ℤ) - T.numNegative + 1
  rw [h]
  push_cast
  ring

/-- Every crossing is positive or negative: `n = n₊ + n₋`. -/
theorem numPositive_add_numNegative : T.numPositive + T.numNegative = T.numCrossings := by
  unfold OrientedTangleDiagram.numPositive OrientedTangleDiagram.numNegative
  rw [← Finset.card_union_of_disjoint]
  · have : (Finset.univ.filter fun c => T.sign c = 1) ∪ (Finset.univ.filter fun c => T.sign c = -1)
        = Finset.univ := by
      ext c
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      unfold OrientedTangleDiagram.sign
      split_ifs <;> simp
    rw [this, Finset.card_univ, Fintype.card_fin]
  · rw [Finset.disjoint_filter]
    intro c _ h1 h2
    rw [h1] at h2
    exact absurd h2 (by decide)

/-- The places of the vertices fill the range from `-n₋` to `n₊`: the vertex `0…0` is placed at
`-n₋`, the vertex `1…1` at `n₊`, and every vertex in between. -/
theorem position_values :
    T.resolutionCube.position (fun _ => false) = -(T.numNegative : ℤ) ∧
      T.resolutionCube.position (fun _ => true) = T.numPositive ∧
      ∀ v, -(T.numNegative : ℤ) ≤ T.resolutionCube.position v ∧
        T.resolutionCube.position v ≤ T.numPositive := by
  have hn : (T.numPositive : ℤ) + T.numNegative = T.numCrossings := by
    exact_mod_cast numPositive_add_numNegative T
  have hp : ∀ v, T.resolutionCube.position v =
      (T.resolutionCube.height v : ℤ) - T.numNegative := fun _ => rfl
  obtain ⟨h0, h1, hle⟩ := height_values T
  refine ⟨?_, ?_, fun v => ⟨?_, ?_⟩⟩
  · rw [hp, h0]
    simp
  · rw [hp, h1]
    omega
  · rw [hp]
    have := Int.natCast_nonneg (T.resolutionCube.height v)
    omega
  · rw [hp]
    have : (T.resolutionCube.height v : ℤ) ≤ T.numCrossings := by exact_mod_cast hle v
    omega

/-- Two vertices are placed at the same point exactly when they have the same height. -/
theorem position_eq_iff (v w : T.State) :
    T.resolutionCube.position v = T.resolutionCube.position w ↔
      T.resolutionCube.height v = T.resolutionCube.height w := by
  show ((T.resolutionCube.height v : ℕ) : ℤ) - T.numNegative =
    ((T.resolutionCube.height w : ℕ) : ℤ) - T.numNegative ↔ _
  omega

/-- The summands of the Khovanov bracket in the degree `j` are the smoothings at the vertices
of the cube of resolutions that are placed at the point `j`. -/
theorem card_khovanovBracket_X (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) (j : ℤ) :
    Fintype.card ((khovanovBracket T lo so).obj.X j).ι =
      (Finset.univ.filter fun v => T.resolutionCube.position v = j).card := by
  refine (Fintype.card_fin _).trans (congrArg Finset.card (Finset.filter_congr fun v _ => ?_))
  show ((cubeHeight v : ℕ) : ℤ) = j + T.numNegative ↔ ((cubeHeight v : ℕ) : ℤ) - T.numNegative = j
  omega

/-- The cobordism of an edge of the cube of resolutions is the cobordism that
`BarNatan.TangleDiagram.edgeCob` attaches to the label of the edge. -/
theorem cob_eq_edgeCob (e : CubeEdge T.numCrossings) :
    T.resolutionCube.cob e = T.edgeCob e.label :=
  rfl

/-- The cobordism of an edge has no closed components: curtains and a saddle have none. -/
theorem cob_closed (e : CubeEdge T.numCrossings) : (T.resolutionCube.cob e).closed = 0 :=
  (show (T.resolutionCube.cob e).closed =
      ∑ c, (crossingCob (T.oddOver c) (e.initial c) (e.terminal c)).closed from rfl).trans
    (Finset.sum_eq_zero fun c _ => by
      have key : ∀ o b b' : Bool, (crossingCob o b b').closed = 0 := by decide
      exact key _ _ _)

/-- The cobordism of an edge has degree `-1`, the degree of one saddle: it is a product
cobordism, of degree `0`, away from the crossing that changes. -/
theorem cob_degree (e : CubeEdge T.numCrossings) : (T.resolutionCube.cob e).degree = -1 := by
  have h := ArcDiagram.degree_map T.arcs T.planar
    fun c => crossingCob (T.oddOver c) (e.initial c) (e.terminal c)
  have key : ∀ (o : Bool) (b : Option Bool),
      (crossingCob o (b.getD false) (b.getD true)).degree = if b = none then -1 else 0 := by
    decide
  obtain ⟨j, hj, huniq⟩ := e.isEdgeLabel
  have hs : (Finset.univ.filter fun c => e.label c = none) = {j} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hc => huniq c hc, fun hc => hc ▸ hj⟩
  refine h.trans ((Finset.sum_congr rfl fun c _ => key _ (e.label c)).trans ?_)
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_neg,
    mul_one, hs, Finset.card_singleton, Nat.cast_one]

end Every

/-! ### The cubes of the two trefoils -/

/-- The code of the trefoil: three crossings in a row, with the same strand on top at each. -/
def trefoilCode (b : Bool) : TangleDiagram 0 :=
  ofTable 0 3 ![7, 6, 9, 8, 11, 10, 1, 0, 3, 2, 5, 4] (fun _ => b) 5
    ![0, 1, 2, 3, 0, 4, 2, 1, 0, 3, 2, 4] 0

/-- The trefoil, directed along its two strands: left-handed if `b`, right-handed otherwise. -/
def trefoil (b : Bool) : OrientedTangleDiagram [] where
  toTangleDiagram := trefoilCode b
  start := Sum.elim (fun q => q.elim0) (fun y => ![true, true, false, false] y.2)
  start_pair := by decide +revert
  start_opp := by decide +revert
  start_outer := by decide +revert
  left := Fin.elim0
  left_mem := fun l => l.elim0

/-- The left-handed trefoil has `(n₊, n₋) = (0, 3)` and the right-handed trefoil has
`(n₊, n₋) = (3, 0)`. -/
theorem trefoil_crossings :
    (trefoil true).numCrossings = 3 ∧ (trefoil true).numPositive = 0 ∧
      (trefoil true).numNegative = 3 ∧ (trefoil false).numCrossings = 3 ∧
      (trefoil false).numPositive = 3 ∧ (trefoil false).numNegative = 0 := by
  decide

/-- The heights of the vertices `000`, `100`, `101` and `111` of the cube of the trefoil are
`0`, `1`, `2` and `3`. -/
theorem height_trefoil :
    (trefoil true).resolutionCube.height ![false, false, false] = 0 ∧
      (trefoil true).resolutionCube.height ![true, false, false] = 1 ∧
      (trefoil true).resolutionCube.height ![true, false, true] = 2 ∧
      (trefoil true).resolutionCube.height ![true, true, true] = 3 := by
  decide

/-- The cube of the left-handed trefoil is placed on the line from `-3` to `0`: the vertex
`000` at `-3`, the vertices with one `1` at `-2`, those with two at `-1` and the vertex `111`
at `0`. -/
theorem position_trefoil_left :
    (trefoil true).resolutionCube.position ![false, false, false] = -3 ∧
      (trefoil true).resolutionCube.position ![true, false, false] = -2 ∧
      (trefoil true).resolutionCube.position ![false, true, false] = -2 ∧
      (trefoil true).resolutionCube.position ![false, true, true] = -1 ∧
      (trefoil true).resolutionCube.position ![true, true, true] = 0 := by
  decide

/-- One vertex of the cube of the left-handed trefoil is placed at `-3`, three at `-2`, three
at `-1` and one at `0`, and none elsewhere. -/
theorem card_position_trefoil_left :
    (Finset.univ.filter fun v => (trefoil true).resolutionCube.position v = -3).card = 1 ∧
      (Finset.univ.filter fun v => (trefoil true).resolutionCube.position v = -2).card = 3 ∧
      (Finset.univ.filter fun v => (trefoil true).resolutionCube.position v = -1).card = 3 ∧
      (Finset.univ.filter fun v => (trefoil true).resolutionCube.position v = 0).card = 1 ∧
      (Finset.univ.filter fun v => (trefoil true).resolutionCube.position v = 1).card = 0 ∧
      (Finset.univ.filter fun v => (trefoil true).resolutionCube.position v = -4).card = 0 := by
  decide

/-- The cube of the right-handed trefoil is placed on the line from `0` to `3`: it is not the
cube of the left-handed trefoil. -/
theorem position_trefoil_right :
    (trefoil false).resolutionCube.position ![false, false, false] = 0 ∧
      (trefoil false).resolutionCube.position ![true, false, false] = 1 ∧
      (trefoil false).resolutionCube.position ![false, true, true] = 2 ∧
      (trefoil false).resolutionCube.position ![true, true, true] = 3 ∧
      (trefoil false).resolutionCube.position ≠ (trefoil true).resolutionCube.position := by
  refine ⟨by decide, by decide, by decide, by decide, fun h => ?_⟩
  exact absurd (congrFun h ![false, false, false]) (by decide)

/-- The smoothings of the left-handed trefoil: three circles at the vertex `000`, two at the
vertices with one `1`, one at the vertices with two, and two at the vertex `111`. -/
theorem card_loop_trefoil_left : ∀ v : (trefoil true).State,
    Fintype.card ((trefoil true).resolutionCube.smoothing v).Loop =
      if ∀ c, v c = true then 2 else 3 - (trefoil true).resolutionCube.height v := by
  decide +kernel

/-- The smoothings of the right-handed trefoil: two circles at the vertex `000`, and as many
circles as the height at the other vertices. -/
theorem card_loop_trefoil_right : ∀ v : (trefoil false).State,
    Fintype.card ((trefoil false).resolutionCube.smoothing v).Loop =
      if ∀ c, v c = false then 2 else (trefoil false).resolutionCube.height v := by
  decide +kernel

/-- The edge `⋆00` of the cube of the left-handed trefoil. -/
def edgeX00 : CubeEdge 3 :=
  ⟨![none, some false, some false], by decide⟩

/-- The edge `11⋆` of the cube of the left-handed trefoil. -/
def edge11X : CubeEdge 3 :=
  ⟨![some true, some true, none], by decide⟩

/-- The edge `⋆00` runs from the vertex `000` to the vertex `100`, and the edge `11⋆` from the
vertex `110` to the vertex `111`. -/
theorem edge_trefoil_ends :
    edgeX00.initial = ![false, false, false] ∧ edgeX00.terminal = ![true, false, false] ∧
      edge11X.initial = ![true, true, false] ∧ edge11X.terminal = ![true, true, true] := by
  decide

/-- Along the edge `⋆00` of the cube of the left-handed trefoil, from three circles to two, the
cobordism is one saddle, without closed components: it merges two of the circles. -/
theorem cob_trefoil_merge :
    Fintype.card ((trefoil true).resolutionCube.smoothing edgeX00.initial).Loop = 3 ∧
      Fintype.card ((trefoil true).resolutionCube.smoothing edgeX00.terminal).Loop = 2 ∧
      ((trefoil true).resolutionCube.cob edgeX00).degree = -1 ∧
      ((trefoil true).resolutionCube.cob edgeX00).closed = 0 :=
  ⟨(card_loop_trefoil_left _).trans (by decide), (card_loop_trefoil_left _).trans (by decide),
    cob_degree _ _, cob_closed _ _⟩

/-- Along the edge `11⋆` of the cube of the left-handed trefoil, from one circle to two, the
cobordism is a pair of pants: it is connected, of genus `0`, and its only component has Euler
characteristic `-1`. -/
theorem cob_trefoil_split (x y) :
    ((trefoil true).resolutionCube.cob edge11X).rel.r x y ∧
      ((trefoil true).resolutionCube.cob edge11X).genus x = 0 ∧
      ((trefoil true).resolutionCube.cob edge11X).weight x = -1 := by
  have key : ∀ s s' : (trefoil true).State, s = ![true, true, false] → s' = ![true, true, true] →
      ∀ x y, ((trefoil true).cubeCob s s').rel.r x y ∧ ((trefoil true).cubeCob s s').genus x = 0 ∧
        ((trefoil true).cubeCob s s').weight x = -1 := by
    rintro _ _ rfl rfl
    decide +kernel
  exact key _ _ edge_trefoil_ends.2.2.1 edge_trefoil_ends.2.2.2 x y

/-! ### The cubes of the kinks, tangle diagrams with two ends -/

/-- The cube of a kink has one edge, and its two vertices are placed at `0` and `1` when the
crossing is positive and at `-1` and `0` when it is negative.  In both cases the vertex placed
at `0` carries the strand with a circle, and the other vertex the strand alone. -/
theorem card_loop_kink : ∀ (b a : Bool) (v : (OrientedTangleDiagram.kink b a).State),
    Fintype.card ((OrientedTangleDiagram.kink b a).resolutionCube.smoothing v).Loop =
      if (OrientedTangleDiagram.kink b a).resolutionCube.position v = 0 then 1 else 0 := by
  decide +kernel

/-- The places of the two vertices of the cubes of the two kinks: the heights `0` and `1` for
the kink with a positive crossing, and `-1` and `0` for the kink with a negative crossing. -/
theorem position_kink : ∀ (b a : Bool) (v : (OrientedTangleDiagram.kink b a).State),
    (OrientedTangleDiagram.kink b a).resolutionCube.position v =
      (OrientedTangleDiagram.kink b a).resolutionCube.height v - if b then 1 else 0 := by
  decide

/-- Along the only edge of the cube of a kink the cobordism is connected: the saddle joins the
circle to the strand, which contains the vertical lines over the two ends. -/
theorem cob_kink_rel (b a : Bool) (e : CubeEdge (OrientedTangleDiagram.kink b a).numCrossings)
    (x y) : ((OrientedTangleDiagram.kink b a).resolutionCube.cob e).rel.r x y := by
  have key : ∀ (b : Bool) (s s' : (TangleDiagram.kink b).State), s = (fun _ => false) →
      s' = (fun _ => true) → ∀ x y, ((TangleDiagram.kink b).cubeCob s s').rel.r x y := by
    rintro b _ _ rfl rfl
    revert b
    decide +kernel
  have : Subsingleton (Fin (OrientedTangleDiagram.kink b a).numCrossings) :=
    inferInstanceAs (Subsingleton (Fin 1))
  obtain ⟨j, -, hj, ht, -⟩ := exists_terminal_eq_update e
  have h0 : e.initial = fun _ => false := funext fun c => (Subsingleton.elim c j) ▸ hj
  have h1 : e.terminal = fun _ => true := by
    rw [ht]
    exact funext fun c => (Subsingleton.elim j c) ▸ Function.update_self _ _ _
  exact key b _ _ h0 h1 x y

/-! ### A circle without crossings -/

/-- The cube of a diagram without crossings is a point: it has no edge, and its only vertex is
placed at `0`. -/
theorem cube_of_numCrossings_eq_zero {s : List Bool} (T : OrientedTangleDiagram s)
    (h0 : T.numCrossings = 0) :
    IsEmpty (CubeEdge T.numCrossings) ∧ ∀ v, T.resolutionCube.position v = 0 := by
  have : IsEmpty (Fin T.numCrossings) := h0 ▸ Fin.isEmpty'
  refine ⟨⟨fun e => ?_⟩, fun v => ?_⟩
  · obtain ⟨j, -⟩ := e.isEdgeLabel
    exact isEmptyElim j
  · show ((Finset.univ.filter fun c : Fin T.numCrossings => v c = true).card : ℤ) -
      ((Finset.univ.filter fun c : Fin T.numCrossings => T.sign c = -1).card : ℕ) = 0
    simp

/-- The only vertex of the cube of a circle without crossings carries one circle. -/
theorem card_loop_circle (v : (OrientedTangleDiagram.circles 1 fun _ => true).State) :
    Fintype.card ((OrientedTangleDiagram.circles 1 fun _ => true).resolutionCube.smoothing v).Loop
      = 1 := by
  revert v
  decide +kernel

end ResolutionCubeSanity

end BarNatan
