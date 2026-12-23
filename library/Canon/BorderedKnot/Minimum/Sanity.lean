/-
Tests of the bimodule of a minimum.
-/
import Canon.BorderedKnot.Minimum
import Canon.BorderedKnot.SliceAlgebra.Sanity
import Canon.Lemmas.BorderedKnot.MinimumProduct
import Canon.Lemmas.BorderedKnot.MinimumReach
import Canon.Lemmas.BorderedKnot.SmallValues

/-!
# Tests of the bimodule of a minimum

* Preferred states, the states below them, points and arcs.
* Edges of the operation graph, among them each kind of edge and some labels without edge.
* Operations for `c = 1`: sample sequences of both orientations, a loop labelled `1` that moves
  an exterior generator, and sequences that give zero.
* No exterior generator away from the minimum twice, no path through a boundary vertex, and a
  path between preferred states ends at the vertex of the second.
* The further sample sequences of the source, which use the edge from `L_1` to `L_1 C_2`.
* For a leftmost minimum on any line: bidegree zero and no differential; the two graphs are
  mirrors of each other.
* The minimum beyond `c = 1` is the product with the two crossings: at `c = 2` it has more
  generators than there are preferred states, with the gradings of the corners, and its laws hold
  at every place.
* The upward points above a minimum are the inserted ones below it with one end.
* Every vertex lies between boundary vertices; inserting an end undoes `minimumPoints`.
-/

namespace BorderedKnot

namespace MinimumSanity

open SliceAlgebra SliceAlgebraSanity MinimumVertex

/-- Preferred states. -/
theorem isPreferred_values :
    IsPreferred 2 1 {0} ∧ IsPreferred 2 1 {2} ∧ IsPreferred 2 1 {0, 2} ∧
      IsPreferred 4 2 {3, 4} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp +decide [IsPreferred]

/-- States that are not preferred. -/
theorem not_isPreferred_values :
    ¬ IsPreferred 2 1 {1} ∧ ¬ IsPreferred 2 1 ∅ ∧ ¬ IsPreferred 2 1 {0, 1} ∧
      ¬ IsPreferred 4 2 {0, 4} ∧ ¬ IsPreferred 2 2 {1} ∧ ¬ IsPreferred 2 0 {1} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp +decide [IsPreferred]

/-- The operation graph has the two boundary vertices, the vertex `C_2` and the two families
`U_1 ^ t` and `L_1 U_1 ^ t`, and no others. -/
theorem vertex_kinds (v : MinimumVertex) :
    v = boundaryR ∨ v = boundaryLC ∨ v = innerC ∨ (∃ t, v = power t) ∨ ∃ t, v = leftPower t := by
  cases v <;> simp

/-- The state `{0, 2}` above. -/
def both : IdemState 2 2 := ⟨{0, 2}, by decide⟩

/-- The state `{0}` above. -/
def z0 : IdemState 2 1 := ⟨{0}, by decide⟩

/-- The state `{1}` above. -/
def z1 : IdemState 2 1 := ⟨{1}, by decide⟩

/-- The state `{2}` above. -/
def z2 : IdemState 2 1 := ⟨{2}, by decide⟩

/-- The state `{1, 4}` above a minimum at `2`. -/
def z14 : IdemState 4 2 := ⟨{1, 4}, by decide⟩

/-- The state `{3, 4}` above a minimum at `2`. -/
def z34 : IdemState 4 2 := ⟨{3, 4}, by decide⟩

/-- One occupied neighbour is dropped, or both give one occupied interval. -/
theorem belowMinimum_values :
    (belowMinimum (c := 1) both (by simp +decide [IsPreferred])).1 = {0} ∧
      (belowMinimum (c := 1) z2 (by simp +decide [IsPreferred])).1 = ∅ ∧
      (belowMinimum (c := 2) z14 (by simp +decide [IsPreferred])).1 = {2} ∧
      (belowMinimum (c := 2) z34 (by simp +decide [IsPreferred])).1 = {2} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- The upward points below a minimum. -/
theorem minimumPoints_values :
    minimumPoints 1 {2, 3} = {1} ∧ minimumPoints 1 {1} = ∅ ∧
      minimumPoints 2 {1, 3, 4} = {1, 2} := by
  decide

/-- The ends of a minimum are joined. -/
theorem minimumArcs_values :
    minimumArcs 2 (Sum.inr 2) = Sum.inr 3 ∧ minimumArcs 2 (Sum.inr 3) = Sum.inr 2 := by
  decide

/-- The other strands go straight down. -/
theorem minimumArcs_through :
    minimumArcs 2 (Sum.inr 1) = Sum.inl 1 ∧ minimumArcs 2 (Sum.inr 5) = Sum.inl 3 := by
  decide

/-- The other strands come straight up. -/
theorem minimumArcs_up :
    minimumArcs 2 (Sum.inl 1) = Sum.inr 1 ∧ minimumArcs 2 (Sum.inl 2) = Sum.inr 4 := by
  decide

/-! ### The operation graph -/

/-- Paths begin and end at `R_2` and `L_1 C_2` only. -/
theorem isBoundary_values :
    IsBoundary boundaryR ∧ IsBoundary boundaryLC ∧ ¬ IsBoundary innerC ∧
      ¬ IsBoundary (power 0) ∧ ¬ IsBoundary (leftPower 0) :=
  ⟨trivial, trivial, id, id, id⟩

/-- The boundary vertices of the preferred states. -/
theorem ofState_values :
    ofState true {0} = boundaryLC ∧ ofState true {2} = boundaryR ∧
      ofState false {0} = boundaryR ∧ ofState false {2} = boundaryLC := by
  decide

/-- `L_2` out of `R_2`, and `R_1`, `U_1`, `U_1 R_1` out of `L_1 C_2`. -/
theorem edge_boundary :
    edge 0 1 false boundaryR = some innerC ∧ edge 1 0 false boundaryLC = some (power 0) ∧
      edge 2 0 false boundaryLC = some (leftPower 0) ∧
      edge 3 0 false boundaryLC = some (power 1) := by
  decide

/-- `L_1`, `U_1`, `U_1 L_1` and `U_1 ^ 2` out of `C_2`. -/
theorem edge_innerC :
    edge 1 0 false innerC = some boundaryLC ∧ edge 2 0 false innerC = some (power 0) ∧
      edge 3 0 false innerC = some (leftPower 0) ∧ edge 4 0 false innerC = some (power 1) := by
  decide

/-- `U_2` and `R_2` out of `1`. -/
theorem edge_one :
    edge 0 2 false (power 0) = some innerC ∧ edge 0 1 false (power 0) = some boundaryR := by
  decide

/-- Labels with `C_2` out of a power. -/
theorem edge_power :
    edge 1 0 true (power 0) = some boundaryLC ∧ edge 2 0 true (power 0) = some (power 0) ∧
      edge 0 0 true (power 1) = some (power 0) ∧ edge 1 0 true (power 1) = some (leftPower 0) := by
  decide

/-- Labels with `C_2` out of `L_1` times a power. -/
theorem edge_leftPower :
    edge 0 0 true (leftPower 0) = some boundaryLC ∧ edge 1 0 true (leftPower 0) = some (power 0) ∧
      edge 3 0 true (leftPower 0) = some (power 1) ∧
      edge 2 0 true (leftPower 1) = some (leftPower 1) := by
  decide

/-- Labels without edge: no exterior generator out of a boundary vertex or `C_2`, none missing out
of `L_1` times a power. -/
theorem edge_none :
    edge 0 1 true boundaryR = none ∧ edge 1 0 true boundaryLC = none ∧
      edge 1 0 true innerC = none ∧ edge 1 0 false (leftPower 0) = none := by
  decide

/-- Labels without edge: weights at the wrong leg. -/
theorem edge_none' :
    edge 1 0 false boundaryR = none ∧ edge 0 1 false boundaryLC = none ∧
      edge 0 2 false (power 1) = none ∧ edge 0 0 true (power 0) = none := by
  decide

/-- No edge has weight at both legs. -/
theorem edge_mixed :
    ∀ (p q : ℕ) (hasC : Bool) (v : MinimumVertex), 0 < p → 0 < q → edge p q hasC v = none := by
  intro p q hasC v hp hq
  cases v <;> cases hasC <;> simp [edge, hp.ne', hq.ne']

/-- Without `C_2`, only the power `1` has an edge labelled at the upward leg. -/
theorem edge_succ_upward : ∀ t q : ℕ, edge 0 q false (power (t + 1)) = none := by
  intro t q
  simp [edge]

/-! ### Operations at `c = 1` -/

/-- The weight `a` at the point `1`, `b` at `2` and zero elsewhere. -/
def at12 (a b : ℕ) : ℕ → ℕ := fun t => if t = 1 then a else if t = 2 then b else 0

theorem at12_support {m : ℕ} (hm : 2 ≤ m) (a b : ℕ) :
    ∀ t, t = 0 ∨ m < t → at12 a b t = 0 := fun t h => by
  simp only [at12]; split <;> [omega; split <;> omega]

/-- A pure element above a minimum at `1`. -/
def elem {m k : ℕ} {S : Finset ℕ} (x y : IdemState m k) (a b : ℕ) (J : Finset ℕ)
    (h : PureElement.IsAllowed m S x.1 y.1 (at12 a b) J) : PureElement m k S :=
  ⟨x, y, at12 a b, J, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- `L_2`. -/
def l2 : PureElement 2 1 {2} :=
  elem z2 z1 0 1 ∅ (isAllowed_of_bounded _ _ _ _ (at12_support le_rfl 0 1) (by decide) (by decide)
    (by decide))

/-- `L_1`. -/
def l1 : PureElement 2 1 {2} :=
  elem z1 z0 1 0 ∅ (isAllowed_of_bounded _ _ _ _ (at12_support le_rfl 1 0) (by decide) (by decide)
    (by decide))

/-- `U_1`. -/
def u1 : PureElement 2 1 {2} :=
  elem z0 z0 2 0 ∅ (isAllowed_of_bounded _ _ _ _ (at12_support le_rfl 2 0) (by decide) (by decide)
    (by decide))

/-- `C_2`. -/
def c2 : PureElement 2 1 {2} :=
  elem z0 z0 0 0 {2} (isAllowed_of_bounded _ _ _ _ (at12_support le_rfl 0 0) (by decide) (by decide)
    (by decide))

/-- `R_1` for an upward left leg. -/
def r1 : PureElement 2 1 {1} :=
  elem z0 z1 1 0 ∅ (isAllowed_of_bounded _ _ _ _ (at12_support le_rfl 1 0) (by decide) (by decide)
    (by decide))

/-- `R_2` for an upward left leg. -/
def r2 : PureElement 2 1 {1} :=
  elem z1 z2 0 1 ∅ (isAllowed_of_bounded _ _ _ _ (at12_support le_rfl 0 1) (by decide) (by decide)
    (by decide))

/-- The label of an input is read at the upward and the downward leg. -/
theorem edgeOf_values :
    edgeOf true l2 boundaryR = some innerC ∧ edgeOf true l1 innerC = some boundaryLC ∧
      edgeOf false r1 boundaryR = some innerC ∧ edgeOf false r2 innerC = some boundaryLC := by
  decide

/-- The two weights of a label are read at the points `1` and `2`, for either orientation. -/
theorem edgeOf_weights :
    ∀ a : PureElement 2 3 ∅, a.weight 1 = 0 → a.weight 2 = 2 →
      edgeOf true a (power 0) = some innerC ∧ edgeOf false a boundaryLC = some (leftPower 0) := by
  intro a h1 h2
  have hg : a.gens = ∅ := by simpa using a.gens_subset
  simp [edgeOf, edge, h1, h2, hg]

/-- A loop has no weight at the minimum. -/
theorem loop_weight :
    ∀ a : PureElement 2 3 ∅, a.weight 2 = 2 → ¬ IsLoop true boundaryR [a] boundaryR := by
  rintro a ha ⟨b, hb, -, -, h, -⟩
  obtain rfl : a = b := by simpa using hb
  omega

/-- `{0}` as a generator. -/
def g0 (S : Finset ℕ) : (minimum 2 1 1 S).Gen := ⟨z0, by simp +decide [IsPreferred]⟩

/-- `{2}` as a generator. -/
def g2 (S : Finset ℕ) : (minimum 2 1 1 S).Gen := ⟨z2, by simp +decide [IsPreferred]⟩

/-- The unit below. -/
def unit₀ {S₂ : Finset ℕ} : PureElement (2 - 2) (1 - 1) S₂ := PureElement.idem ⟨∅, by decide⟩

/-- The sequence `(L_2, L_1)` leads from `R_2` to `L_1 C_2`. -/
theorem op_left_left :
    (minimum 2 1 1 {2}).op (g2 _) [l2, l1] (g0 _) = basisElem unit₀ := by
  classical
  refine (if_pos ⟨⟨rfl, rfl, rfl⟩, by simp +decide, Or.inr
    ⟨innerC, by decide, id, by decide, trivial⟩⟩).trans ?_
  refine pureOf_eq unit₀ (Subtype.ext (by decide)) (Subtype.ext (by decide))
    (by decide) fun t => ?_
  rcases t with _ | t <;>
    simp [PureElement.totalWeight, unit₀, PureElement.idem, DAOperations.inputWeight, l1, l2,
      elem, at12]

/-- The sequence `(U_1, C_2)` leads from `L_1 C_2` to itself. -/
theorem op_power_exterior :
    (minimum 2 1 1 {2}).op (g0 _) [u1, c2] (g0 _) = basisElem unit₀ := by
  classical
  refine (if_pos ⟨⟨rfl, rfl, rfl⟩, by simp +decide, Or.inr
    ⟨leftPower 0, by decide, id, by decide, trivial⟩⟩).trans ?_
  refine pureOf_eq unit₀ (Subtype.ext (by decide)) (Subtype.ext (by decide))
    (by decide) fun t => ?_
  rcases t with _ | t <;>
    simp [PureElement.totalWeight, unit₀, PureElement.idem, DAOperations.inputWeight, u1, c2,
      elem, at12]

/-- With the left leg upward, `(R_1, R_2)` leads from `{0}` to `{2}`. -/
theorem op_right_right :
    (minimum 2 1 1 {1}).op (g0 _) [r1, r2] (g2 _) = basisElem unit₀ := by
  classical
  refine (if_pos ⟨⟨rfl, rfl, rfl⟩, by simp +decide, Or.inr
    ⟨innerC, by decide, id, by decide, trivial⟩⟩).trans ?_
  refine pureOf_eq unit₀ (Subtype.ext (by decide)) (Subtype.ext (by decide))
    (by decide) fun t => ?_
  rcases t with _ | t <;>
    simp [PureElement.totalWeight, unit₀, PureElement.idem, DAOperations.inputWeight, r1, r2,
      elem, at12]

/-- `U_2 ^ 2` at `{2}` for an upward left leg. -/
def u22 : PureElement 2 1 {1} :=
  elem z2 z2 0 4 ∅ (isAllowed_of_bounded _ _ _ _ (at12_support le_rfl 0 4) (by decide) (by decide)
    (by decide))

/-- `C_1` at `{2}`. -/
def c1' : PureElement 2 1 {1} :=
  elem z2 z2 0 0 {1} (isAllowed_of_bounded _ _ _ _ (at12_support le_rfl 0 0) (by decide) (by decide)
    (by decide))

/-- The exterior generator of a leg of the minimum may occur in several inputs. -/
theorem exists_twice :
    ∃ (x y : (minimum 2 1 1 {1}).Gen) (a b c : PureElement 2 1 {1}),
      1 ∈ b.gens ∧ 1 ∈ c.gens ∧ (minimum 2 1 1 {1}).op x [a, b, c] y ≠ 0 := by
  classical
  refine ⟨g2 _, g2 _, u22, c1', c1', by decide, by decide, ?_⟩
  suffices e : (minimum 2 1 1 {1}).op (g2 _) [u22, c1', c1'] (g2 _) = basisElem unit₀ from
    e ▸ basisElem_ne_zero _
  refine (if_pos ⟨⟨rfl, rfl, rfl, rfl⟩, by simp +decide, Or.inr
    ⟨leftPower 1, by decide, id, leftPower 0, by decide, id, by decide, trivial⟩⟩).trans ?_
  refine pureOf_eq unit₀ (Subtype.ext (by decide)) (Subtype.ext (by decide))
    (by decide) fun t => ?_
  rcases t with _ | t <;>
    simp [PureElement.totalWeight, unit₀, PureElement.idem, DAOperations.inputWeight, u22, c1',
      elem, at12]

/-- A sequence out of `{0}` that starts with a power of the downward leg. -/
theorem exists_power_exterior :
    ∃ (x y : (minimum 2 1 1 {2}).Gen) (a b : PureElement 2 1 {2}),
      0 ∈ x.1.1 ∧ a.weight 1 = 2 ∧ a.weight 2 = 0 ∧
        (minimum 2 1 1 {2}).op x [a, b] y ≠ 0 :=
  ⟨g0 _, g0 _, u1, c2, by decide, by decide, by decide,
    op_power_exterior ▸ basisElem_ne_zero _⟩

/-- No operation without input, none for a path that stops inside the graph. -/
theorem op_zero :
    (minimum 2 1 1 {2}).op (g0 _) [] (g0 _) = 0 ∧
      (minimum 2 1 1 {2}).op (g0 _) [u1] (g0 _) = 0 := by
  classical
  refine ⟨if_neg ?_, if_neg ?_⟩
  · simp +decide [IsLoop, IsPath]
  · rintro ⟨-, -, ⟨a, ha, -, h, -⟩ | ⟨h, -⟩⟩
    · cases ha
      exact absurd h (by decide)
    · exact absurd h (by decide)

/-- The generators of a leftmost minimum sit in bidegree zero, and no operation has an empty
input, on any line. -/
theorem first_no_differential {m k : ℕ} {S : Finset ℕ} (x y : (minimum m k 1 S).Gen) :
    (minimum m k 1 S).maslov x = 0 ∧ (minimum m k 1 S).alexander x = 0 ∧
      (minimum m k 1 S).op x [] y = 0 := by
  classical
  refine ⟨rfl, rfl, if_neg ?_⟩
  rintro ⟨-, -, ⟨a, ha, -⟩ | h⟩
  · simp at ha
  · exact h

/-- With the left leg upward the graph is the mirror of the graph with the right leg upward: an
element reads as the one with the two points exchanged. -/
theorem edgeOf_mirror {m k : ℕ} {S S' : Finset ℕ} (a : PureElement m k S)
    (b : PureElement m k S') (h1 : a.weight 1 = b.weight 2) (h2 : a.weight 2 = b.weight 1)
    (hg : 2 ∈ a.gens ↔ 1 ∈ b.gens) (v : MinimumVertex) :
    edgeOf true a v = edgeOf false b v := by
  simp [edgeOf, h1, h2, hg]

/-- A path of the graph reads no input with weight at both legs. -/
theorem path_unmixed {m k : ℕ} {S : Finset ℕ} {r : Bool} :
    ∀ {as : List (PureElement m k S)} {v w : MinimumVertex}, IsPath r v as w →
      ∀ a ∈ as, a.weight 1 = 0 ∨ a.weight 2 = 0 := by
  intro as
  induction as with
  | nil => simp
  | cons a as ih =>
    intro v w h b hb
    have step : ∀ u, edgeOf r a v = some u → a.weight 1 = 0 ∨ a.weight 2 = 0 := by
      intro u hu
      by_contra hc
      rw [not_or] at hc
      cases r <;>
        simp [edgeOf, edge_mixed _ _ _ _ (Nat.pos_of_ne_zero hc.1) (Nat.pos_of_ne_zero hc.2),
          edge_mixed _ _ _ _ (Nat.pos_of_ne_zero hc.2) (Nat.pos_of_ne_zero hc.1)] at hu
    cases as with
    | nil =>
      obtain rfl := List.mem_singleton.1 hb
      exact step w h.1
    | cons a' as' =>
      obtain ⟨u, hu, -, hrest⟩ := h
      rcases List.mem_cons.1 hb with rfl | hb
      · exact step u hu
      · exact ih hrest b hb

/-- A sequence with an input of weight at both legs acts by zero, for every number of points. -/
theorem op_mixed {m k : ℕ} {S : Finset ℕ} (x y : (minimum m k 1 S).Gen)
    (as : List (PureElement m k S)) (a : PureElement m k S) (ha : a ∈ as) (h1 : 0 < a.weight 1)
    (h2 : 0 < a.weight 2) : (minimum m k 1 S).op x as y = 0 := by
  classical
  refine if_neg fun h => ?_
  rcases h.2.2 with ⟨b, rfl, -, hb, -⟩ | hp
  · rw [List.mem_singleton.1 ha] at h1
    omega
  · rcases path_unmixed hp a ha with e | e <;> omega

/-- The vertex at which a path ends is that of the state reached: asking only for some boundary
vertex there gives the same sequences. -/
theorem path_end {m k : ℕ} {S : Finset ℕ} (r : Bool) (x y : (minimum m k 1 S).Gen)
    (as : List (PureElement m k S)) (w : MinimumVertex)
    (hc : DAOperations.Composable x.1 as y.1) (hp : IsPath r (ofState r x.1.1) as w) :
    IsLoop r (ofState r x.1.1) as (ofState r y.1.1) ∨
      IsPath r (ofState r x.1.1) as (ofState r y.1.1) :=
  (MinimumQuotient.spells_ofState r x y as hc).1 ⟨w, Or.inr hp⟩

/-- The state `{0}` of three points. -/
def w0 : IdemState 3 1 := ⟨{0}, by decide⟩

/-- `C_3`. -/
def c3 : PureElement 3 1 {2, 3} :=
  elem w0 w0 0 0 {3} (isAllowed_of_bounded _ _ _ _ (at12_support (by omega) 0 0) (by decide)
    (by decide) (by decide))

/-- `C_1` below. -/
def c1 : PureElement (3 - 2) (1 - 1) (minimumPoints 1 {2, 3}) :=
  let x : IdemState (3 - 2) (1 - 1) := ⟨∅, by decide⟩
  have h := isAllowed_of_bounded (S := minimumPoints 1 {2, 3}) x x (fun _ => 0) {1} (fun _ _ => rfl)
    (by decide) (by decide) (by decide)
  ⟨x, x, fun _ => 0, {1}, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- `{0}` of three points as a generator. -/
def h0 : (minimum 3 1 1 {2, 3}).Gen := ⟨w0, by simp +decide [IsPreferred]⟩

/-- The loop labelled `1` moves `C_3` to `C_1`. -/
theorem op_loop : (minimum 3 1 1 {2, 3}).op h0 [c3] h0 = basisElem c1 := by
  classical
  refine (if_pos ⟨⟨rfl, rfl⟩, by simp, Or.inl ⟨c3, rfl, rfl, rfl, rfl,
    by decide⟩⟩).trans ?_
  refine pureOf_eq c1 (Subtype.ext (by decide)) (Subtype.ext (by decide)) (by decide) fun t => ?_
  rcases t with _ | _ | t <;>
    simp [PureElement.totalWeight, c1, DAOperations.inputWeight, c3, elem, at12]

/-- The state `{0, 3}` of three points. -/
def w03 : IdemState 3 2 := ⟨{0, 3}, by decide⟩

/-- `U_1 C_3`. -/
def u1c3 : PureElement 3 2 {2, 3} :=
  elem w03 w03 2 0 {3} (isAllowed_of_bounded _ _ _ _ (at12_support (by omega) 2 0) (by decide)
    (by decide) (by decide))

/-- `C_2 C_3`. -/
def c2c3 : PureElement 3 2 {2, 3} :=
  elem w03 w03 0 0 {2, 3} (isAllowed_of_bounded _ _ _ _ (at12_support (by omega) 0 0) (by decide)
    (by decide) (by decide))

/-- The weights spell a path from `L_1 C_2` to itself, but `C_3` comes twice. -/
theorem op_twice_zero :
    ∃ x : (minimum 3 2 1 {2, 3}).Gen, (minimum 3 2 1 {2, 3}).right x = w03 ∧
      IsPath true boundaryLC [u1c3, c2c3] boundaryLC ∧
      (minimum 3 2 1 {2, 3}).op x [u1c3, c2c3] x = 0 := by
  classical
  refine ⟨⟨w03, by simp +decide [IsPreferred]⟩, rfl,
    ⟨leftPower 0, by decide, id, by decide, trivial⟩, if_neg fun h => ?_⟩
  have := h.2.1
  simp +decide at this

/-- The state `{0, 2}` of three points. -/
def w02 : IdemState 3 2 := ⟨{0, 2}, by decide⟩

/-- The weight `a` at `3` alone. -/
def at3 (a : ℕ) : ℕ → ℕ := fun t => if t = 3 then a else 0

/-- The weight `a` at `1` alone. -/
def at1 (a : ℕ) : ℕ → ℕ := fun t => if t = 1 then a else 0

/-- An element of `B(3, 2, {2})` with weight at `3` alone. -/
def elem₃ (x y : IdemState 3 2) (a : ℕ)
    (h : PureElement.IsAllowed 3 {2} x.1 y.1 (at3 a) ∅) : PureElement 3 2 {2} :=
  ⟨x, y, at3 a, ∅, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- An element of the slice of one point below the minimum. -/
def elem₁ (x y : IdemState (3 - 2) (2 - 1)) (a : ℕ)
    (h : PureElement.IsAllowed (3 - 2) (minimumPoints 1 {2}) x.1 y.1 (at1 a) ∅) :
    PureElement (3 - 2) (2 - 1) (minimumPoints 1 {2}) :=
  ⟨x, y, at1 a, ∅, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem at3_support (a : ℕ) : ∀ t, t = 0 ∨ 3 < t → at3 a t = 0 := fun _ h => if_neg (by omega)

theorem at1_support (a : ℕ) : ∀ t, t = 0 ∨ 3 - 2 < t → at1 a t = 0 := fun _ h => if_neg (by omega)

/-- The loops labelled `1` move `R_3`, `L_3` and `U_3` two places to the left. -/
theorem op_loop_moves :
    let M := minimum 3 2 1 {2}
    let x : M.Gen := ⟨w02, by simp +decide [IsPreferred]⟩
    let y : M.Gen := ⟨w03, by simp +decide [IsPreferred]⟩
    let u : IdemState (3 - 2) (2 - 1) := ⟨{0}, by decide⟩
    let v : IdemState (3 - 2) (2 - 1) := ⟨{1}, by decide⟩
    M.op x [elem₃ w02 w03 1 (isAllowed_of_bounded _ _ _ _ (at3_support 1) (by decide) (by decide)
        (by decide))] y =
        basisElem (elem₁ u v 1 (isAllowed_of_bounded _ _ _ _ (at1_support 1) (by decide) (by decide)
          (by decide))) ∧
      M.op y [elem₃ w03 w02 1 (isAllowed_of_bounded _ _ _ _ (at3_support 1) (by decide) (by decide)
        (by decide))] x =
        basisElem (elem₁ v u 1 (isAllowed_of_bounded _ _ _ _ (at1_support 1) (by decide) (by decide)
          (by decide))) ∧
      M.op y [elem₃ w03 w03 2 (isAllowed_of_bounded _ _ _ _ (at3_support 2) (by decide) (by decide)
        (by decide))] y =
        basisElem (elem₁ v v 2 (isAllowed_of_bounded _ _ _ _ (at1_support 2) (by decide) (by decide)
          (by decide))) := by
  classical
  refine ⟨?_, ?_, ?_⟩ <;>
  · refine (if_pos ⟨⟨rfl, rfl⟩, by simp, Or.inl ⟨_, rfl, by decide, rfl, rfl, by decide⟩⟩).trans ?_
    refine pureOf_eq _ (Subtype.ext (by decide)) (Subtype.ext (by decide)) (by decide) fun t => ?_
    rcases t with _ | _ | t <;>
      simp [PureElement.totalWeight, DAOperations.inputWeight, elem₁, elem₃, at1, at3]

/-- `U_1 R_1`. -/
def u1r1 : PureElement 2 1 {2} :=
  elem z0 z1 3 0 ∅ (isAllowed_of_bounded _ _ _ _ (at12_support le_rfl 3 0) (by decide) (by decide)
    (by decide))

/-- `L_1 C_2`. -/
def l1c2 : PureElement 2 1 {2} :=
  elem z1 z0 1 0 {2} (isAllowed_of_bounded _ _ _ _ (at12_support le_rfl 1 0) (by decide) (by decide)
    (by decide))

/-- `U_1 ^ 3`. -/
def u13 : PureElement 2 1 {2} :=
  elem z0 z0 6 0 ∅ (isAllowed_of_bounded _ _ _ _ (at12_support le_rfl 6 0) (by decide) (by decide)
    (by decide))

/-- The sample `(U_1 R_1, L_1 C_2, C_2)` returns to `L_1 C_2` by the edge out of `L_1`. -/
theorem op_sample :
    (minimum 2 1 1 {2}).op (g0 _) [u1r1, l1c2, c2] (g0 _) = basisElem unit₀ := by
  classical
  refine (if_pos ⟨⟨rfl, rfl, rfl, rfl⟩, by simp +decide, Or.inr
    ⟨power 1, by decide, id, leftPower 0, by decide, id, by decide, trivial⟩⟩).trans ?_
  refine pureOf_eq unit₀ (Subtype.ext (by decide)) (Subtype.ext (by decide))
    (by decide) fun t => ?_
  rcases t with _ | t <;>
    simp [PureElement.totalWeight, unit₀, PureElement.idem, DAOperations.inputWeight, u1r1, l1c2,
      c2, elem, at12]

/-- The sample `(U_1 ^ n, C_2, …, C_2)` with `n = 3`. -/
theorem op_sample_power :
    (minimum 2 1 1 {2}).op (g0 _) [u13, c2, c2, c2] (g0 _) = basisElem unit₀ := by
  classical
  refine (if_pos ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, by simp +decide, Or.inr
    ⟨leftPower 2, by decide, id, leftPower 1, by decide, id, leftPower 0, by decide, id,
      by decide, trivial⟩⟩).trans ?_
  refine pureOf_eq unit₀ (Subtype.ext (by decide)) (Subtype.ext (by decide))
    (by decide) fun t => ?_
  rcases t with _ | t <;>
    simp [PureElement.totalWeight, unit₀, PureElement.idem, DAOperations.inputWeight, u13, c2,
      elem, at12]

/-- The index falls by one along `U_1 ^ n` out of `L_1 C_2`, along `C_2` and along `U_1 ^ n L_1`
out of `C_2`. -/
theorem edge_index (n : ℕ) :
    edge (2 * (n + 1)) 0 false boundaryLC = some (leftPower n) ∧
      edge 0 0 true (leftPower (n + 1)) = some (leftPower n) ∧
      edge (2 * (n + 1) + 1) 0 false innerC = some (leftPower n) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [edge]

/-- `R_1` for an upward right leg. -/
def r1r : PureElement 2 1 {2} :=
  elem z0 z1 1 0 ∅ (isAllowed_of_bounded _ _ _ _ (at12_support le_rfl 1 0) (by decide) (by decide)
    (by decide))

/-- `R_2` for an upward right leg. -/
def r2r : PureElement 2 1 {2} :=
  elem z1 z2 0 1 ∅ (isAllowed_of_bounded _ _ _ _ (at12_support le_rfl 0 1) (by decide) (by decide)
    (by decide))

/-- The edges of `(L_2, L_1, R_1, R_2)` run through `L_1 C_2`, so the operation is zero. -/
theorem op_through_boundary :
    edgeOf true l2 boundaryR = some innerC ∧ edgeOf true l1 innerC = some boundaryLC ∧
      edgeOf true r1r boundaryLC = some (power 0) ∧ edgeOf true r2r (power 0) = some boundaryR ∧
      (minimum 2 1 1 {2}).op (g2 _) [l2, l1, r1r, r2r] (g2 _) = 0 := by
  classical
  refine ⟨by decide, by decide, by decide, by decide, if_neg ?_⟩
  rintro ⟨-, -, ⟨a, ha, -⟩ | ⟨u, hu, -, v, hv, hb, -⟩⟩
  · simp at ha
  · have hu' : u = innerC := Option.some_injective _ (hu.symm.trans (by decide))
    subst hu'
    have hv' : v = boundaryLC := Option.some_injective _ (hv.symm.trans (by decide))
    exact hb (hv' ▸ trivial)

/-- `U_1` at the middle interval. -/
def u1mid : PureElement 2 1 {2} :=
  elem z1 z1 2 0 ∅ (isAllowed_of_bounded _ _ _ _ (at12_support le_rfl 2 0) (by decide) (by decide)
    (by decide))

/-- `U_2` at the middle interval. -/
def u2mid : PureElement 2 1 {2} :=
  elem z1 z1 0 2 ∅ (isAllowed_of_bounded _ _ _ _ (at12_support le_rfl 0 2) (by decide) (by decide)
    (by decide))

/-- The samples `(R_1, R_2)` from `{0}` to `{2}` and `(L_2, U_1, R_2)` from `{2}` to itself. -/
theorem op_sample_short :
    (minimum 2 1 1 {2}).op (g0 _) [r1r, r2r] (g2 _) = basisElem unit₀ ∧
      (minimum 2 1 1 {2}).op (g2 _) [l2, u1mid, r2r] (g2 _) = basisElem unit₀ := by
  classical
  constructor
  · refine (if_pos ⟨⟨rfl, rfl, rfl⟩, by simp +decide, Or.inr
      ⟨power 0, by decide, id, by decide, trivial⟩⟩).trans ?_
    refine pureOf_eq unit₀ (Subtype.ext (by decide)) (Subtype.ext (by decide))
      (by decide) fun t => ?_
    rcases t with _ | t <;>
      simp [PureElement.totalWeight, unit₀, PureElement.idem, DAOperations.inputWeight, r1r, r2r,
        elem, at12]
  · refine (if_pos ⟨⟨rfl, rfl, rfl, rfl⟩, by simp +decide, Or.inr
      ⟨innerC, by decide, id, power 0, by decide, id, by decide, trivial⟩⟩).trans ?_
    refine pureOf_eq unit₀ (Subtype.ext (by decide)) (Subtype.ext (by decide))
      (by decide) fun t => ?_
    rcases t with _ | t <;>
      simp [PureElement.totalWeight, unit₀, PureElement.idem, DAOperations.inputWeight, l2, u1mid,
        r2r, elem, at12]

/-- The alternating sample with `n = 2`: from `{2}`, `L_2`, twice round `(U_1, U_2)`, then `L_1`
into `{0}`.  It has to begin with `L_2`, as `L_1` starts at a state that is not preferred. -/
theorem op_sample_alternating :
    (minimum 2 1 1 {2}).op (g2 _) [l2, u1mid, u2mid, u1mid, u2mid, l1] (g0 _) = basisElem unit₀ ∧
      ¬ IsPreferred 2 1 l1.left.1 := by
  classical
  refine ⟨(if_pos ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by simp +decide, Or.inr
    ⟨innerC, by decide, id, power 0, by decide, id, innerC, by decide, id, power 0, by decide, id,
      innerC, by decide, id, by decide, trivial⟩⟩).trans ?_, by simp +decide [IsPreferred]⟩
  refine pureOf_eq unit₀ (Subtype.ext (by decide)) (Subtype.ext (by decide))
    (by decide) fun t => ?_
  rcases t with _ | t <;>
    simp [PureElement.totalWeight, unit₀, PureElement.idem, DAOperations.inputWeight, l2, l1, u1mid,
      u2mid, elem, at12]

/-! ### The product beyond `c = 1` -/

/-- No generators for a minimum outside the slice. -/
theorem gen_isEmpty (S : Finset ℕ) :
    IsEmpty (minimum 2 1 0 S).Gen ∧ IsEmpty (minimum 2 1 2 S).Gen := by
  refine ⟨⟨fun z => absurd z.2.1.1 (by omega)⟩, ⟨fun p => ?_⟩⟩
  exact absurd p.1.1.1.2.2.1.2 (by omega)

open DAOperations in
/-- Every minimum is a type DA bimodule adapted to its arcs. -/
theorem minimum_laws_hold {m k c : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 m) (hc : 1 ≤ c)
    (hm : c + 1 ≤ m) (hone : c ∈ S ↔ c + 1 ∉ S) :
    (minimum m k c S).IsDABimodule ∧ (minimum m k c S).IsAdapted (minimumArcs c) :=
  ⟨(minimum_laws_of_product hc hm hS hone).1, (minimum_laws_of_product hc hm hS hone).2.1⟩

/-- When one end is upward, the upward points above a minimum are the images of those below it
under the insertion, with that end. -/
theorem points_above {c : ℕ} {S : Finset ℕ} (hone : c ∈ S ↔ c + 1 ∉ S) :
    S = insert (if c ∈ S then c else c + 1) ((minimumPoints c S).image (shiftUp c)) := by
  ext t
  simp only [minimumPoints_eq_image, Finset.image_image, Finset.mem_insert, Finset.mem_image,
    Finset.mem_erase, Function.comp_apply]
  constructor
  · intro ht
    by_cases h : t = c ∨ t = c + 1
    · left
      rcases h with rfl | rfl
      · rw [if_pos ht]
      · rw [if_neg fun h => hone.1 h ht]
    · push Not at h
      exact Or.inr ⟨t, ⟨h.2, h.1, ht⟩, by unfold shiftUp; split_ifs <;> omega⟩
  · rintro (rfl | ⟨a, ⟨h1, h2, ha⟩, rfl⟩)
    · split
      · assumption
      · rename_i h
        exact not_not.1 (mt hone.2 h)
    · convert ha using 1
      unfold shiftUp; split_ifs <;> omega

/-- The minimum at `2` over one occupied interval has, above the interval `1`, two generators
beside the one of the preferred state `{1}`; west over east has Maslov grading one more than
north over south, into which it maps. -/
theorem product_two :
    ∃ wn we ns : (minimum 3 1 2 {3}).Gen,
      (minimum 3 1 2 {3}).right wn = ⟨{1}, by decide⟩ ∧
      we ≠ ns ∧ we ≠ wn ∧
      (minimum 3 1 2 {3}).right we = ⟨{2}, by decide⟩ ∧
      (minimum 3 1 2 {3}).right ns = ⟨{2}, by decide⟩ ∧
      (minimum 3 1 2 {3}).maslov wn = 0 ∧ (minimum 3 1 2 {3}).alexander wn = 0 ∧
      (minimum 3 1 2 {3}).maslov we = (minimum 3 1 2 {3}).maslov ns + 1 := by
  let x1 : IdemState 3 1 := ⟨{1}, by decide⟩
  let x2 : IdemState 3 1 := ⟨{2}, by decide⟩
  let p2 : {z : IdemState 3 1 // IsPreferred 3 1 z.1} := ⟨x2, by simp +decide [IsPreferred, x2]⟩
  let w : CrossingState 3 1 2 := ⟨(.west, x1), by decide, by simp +decide [Corner.Fits, x1]⟩
  let n : CrossingState 3 1 2 := ⟨(.north, x2), by decide, by simp +decide [Corner.Fits, x2]⟩
  let na : CrossingState 3 1 1 := ⟨(.north, x1), by decide, by simp +decide [Corner.Fits, x1]⟩
  let ea : CrossingState 3 1 1 := ⟨(.east, x2), by decide, by simp +decide [Corner.Fits, x2]⟩
  let sb : CrossingState 3 1 1 := ⟨(.south, x2), by decide, by simp +decide [Corner.Fits, x2]⟩
  let wn : (minimum 3 1 2 {3}).Gen :=
    ⟨(⟨(p2, w), Subtype.ext (by decide)⟩, na), Subtype.ext (by decide)⟩
  let we : (minimum 3 1 2 {3}).Gen :=
    ⟨(⟨(p2, w), Subtype.ext (by decide)⟩, ea), Subtype.ext (by decide)⟩
  let ns : (minimum 3 1 2 {3}).Gen :=
    ⟨(⟨(p2, n), Subtype.ext (by decide)⟩, sb), Subtype.ext (by decide)⟩
  refine ⟨wn, we, ns, rfl, fun e => ?_, fun e => ?_, rfl, rfl, ?_, ?_, ?_⟩
  · exact absurd (congrArg (fun g : (minimum 3 1 2 {3}).Gen => g.1.2.corner) e) (by decide)
  · exact absurd (congrArg (fun g : (minimum 3 1 2 {3}).Gen => g.1.2.corner) e) (by decide)
  · show (0 : ℤ) + _ + _ = 0
    decide
  · show (0 : ℚ) + _ + _ = 0
    simp +decide [positiveCrossing, CrossingState.corner, Corner.alexander, Corner.grading, w, na,
      wn]
    norm_num
  · show (0 : ℤ) + _ + _ = (0 : ℤ) + _ + _ + 1
    decide

/-- The source of a unit arrow of the product has one Maslov degree more than its target: west
over east and north over south at `2`. -/
theorem product_degree :
    ∀ g h : (minimum 3 1 2 {3}).Gen,
      g.1.1.1.2.corner = .west → g.1.2.corner = .east →
      h.1.1.1.2.corner = .north → h.1.2.corner = .south →
      (minimum 3 1 2 {3}).maslov g = (minimum 3 1 2 {3}).maslov h + 1 := by
  intro g h g1 g2 h1 h2
  show (0 : ℤ) + g.1.1.1.2.corner.maslov _ _ + g.1.2.corner.maslov _ _ =
    (0 : ℤ) + h.1.1.1.2.corner.maslov _ _ + h.1.2.corner.maslov _ _ + 1
  rw [g1, g2, h1, h2]
  decide

/-- The unit of the product at `2` is not zero. -/
theorem exists_product_unit :
    ∃ (x : (minimum 3 1 2 {3}).Gen) (u : PureElement 3 1 {3}),
      (minimum 3 1 2 {3}).op x [u] x ≠ 0 := by
  obtain ⟨x, -⟩ := product_two
  refine ⟨x, PureElement.idem ((minimum 3 1 2 {3}).right x), ?_⟩
  rw [(minimum_laws_hold (m := 3) (k := 1) (c := 2) (S := {3}) (by decide) (by omega) le_rfl
    (by decide)).1.unit_self x]
  exact basisElem_ne_zero _

/-- Every vertex of the graph is passed by a path between boundary vertices, so there is none
that the operations never see. -/
theorem vertex_reached (v : MinimumVertex) :
    ∃ a b : MinimumVertex, a.IsBoundary ∧ b.IsBoundary ∧
      Relation.ReflTransGen (fun u w => ∃ p q hasC, MinimumVertex.edge p q hasC u = some w) a v ∧
      Relation.ReflTransGen (fun u w => ∃ p q hasC, MinimumVertex.edge p q hasC u = some w) v b :=
  MinimumVertex.exists_between_boundary v

/-- The upward points below a minimum are those to which inserting one of its two ends gives the
upward points above it. -/
theorem minimumPoints_insertion (c : ℕ) (up : Bool) (T : Finset ℕ) :
    minimumPoints c (maximumPoints c up T) = T :=
  minimumPoints_maximumPoints c up T

end MinimumSanity

end BorderedKnot
