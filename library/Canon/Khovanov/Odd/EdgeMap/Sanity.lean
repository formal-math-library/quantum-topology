/-
Tests for arrows and the edge maps of the odd Khovanov cube.
-/
import Canon.Khovanov.Odd.EdgeMap
import Canon.BarNatan.CubeOfResolutions
import Canon.Lemmas.Khovanov.LadybugFace
import Canon.Diagram.Witnesses.Standard
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction

/-!
# Tests for arrows and edge maps

The general tests read the edge maps on the circles through darts: a merge is an algebra map that
sends every circle to the circle through the same dart, and a split multiplies any preimage by
the difference of the two new circles, tail minus head.  The values are computed on the two kinks
and on the Hopf diagram.
-/

namespace OddKhovanov

namespace EdgeMapSanity

open Diagram

/-- The tail and the head of an arrow are on one circle exactly when the darts `0` and `2` are,
in every state. -/
theorem tail_eq_head_iff {D : PD} (a : Arrows D) (c : D.Crossing) (s : D.State) :
    D.dartCircle s (a.tail c) = D.dartCircle s (a.head c) ↔
      D.dartCircle s (c, 0) = D.dartCircle s (c, 2) := by
  unfold Arrows.tail Arrows.head
  cases a c <;> simp [eq_comm]

/-- Property. An edge starts where its crossing has the 0-smoothing and ends where it has the
1-smoothing, and nothing else changes. -/
theorem edge_ends {D : PD} (e : Edge D) :
    e.source e.crossing = false ∧ e.target e.crossing = true ∧
      ∀ k, k ≠ e.crossing → e.target k = e.source k :=
  ⟨e.2, by simp, fun k hk => by simp [Function.update_of_ne hk]⟩

/-- Property. The edges here are those of the cube `{0, 1}ⁿ` given by labels with one star: the
label of an edge has the star at the crossing that changes, and the ends agree. -/
theorem exists_cubeEdge {D : PD} (e : Edge D) :
    ∃ x : BarNatan.CubeEdge D.numCrossings, x.initial = e.source ∧ x.terminal = e.target := by
  refine ⟨⟨fun k => if k = e.crossing then none else some (e.source k), e.crossing, if_pos rfl,
    fun k hk => by by_contra h; simp [h] at hk⟩, ?_, ?_⟩
  · funext k
    by_cases h : k = e.crossing
    · subst h
      simp [BarNatan.CubeEdge.initial, BarNatan.CubeEdge.label, e.2]
    · simp [BarNatan.CubeEdge.initial, BarNatan.CubeEdge.label, h]
  · funext k
    by_cases h : k = e.crossing
    · subst h
      simp [BarNatan.CubeEdge.terminal, BarNatan.CubeEdge.label]
    · simp [BarNatan.CubeEdge.terminal, BarNatan.CubeEdge.label, h]

/-- Value. The Hopf diagram has the four edges of a square. -/
theorem card_edge_hopf : Fintype.card (Edge Example.hopf) = 4 := by decide +kernel

/-- Non-example. No edge starts at the last vertex of the cube. -/
theorem edge_source_ne_one {D : PD} (e : Edge D) : e.source ≠ fun _ => true :=
  fun h => Bool.noConfusion ((congrFun h e.crossing).symm.trans e.2)

/-- Value. The edge of the negative kink is a split and that of the positive kink is not. -/
theorem isSplit_kinks :
    Edge.IsSplit (⟨(fun _ => false, (0 : Fin 1)), rfl⟩ : Edge Example.kinkNeg) ∧
      ¬ Edge.IsSplit (⟨(fun _ => false, (0 : Fin 1)), rfl⟩ : Edge Example.kink) := by
  unfold Edge.IsSplit
  decide +kernel

/-- Non-example. For two overlapping circles, with the second crossing 1-smoothed, the edge at
the first crossing merges. -/
theorem not_isSplit_overlap :
    ¬ Edge.IsSplit (⟨(fun c => decide (c.val = 1), (0 : Fin 2)), rfl⟩ :
      Edge (Example.hopf.crossingChange (0 : Fin 2))) := by
  unfold Edge.IsSplit
  decide +kernel

/-- The edge of the right trefoil that changes the third crossing when the other two have the
1-smoothing. -/
def trefoilLast : Edge Example.trefoilRight :=
  ⟨(fun c => decide (c.val ≠ 2), (2 : Fin 3)), rfl⟩

/-- Value. A split need not start at a state with a single circle: the last edge of the right
trefoil starts at two circles and splits one of them, ending at three. -/
theorem isSplit_trefoilLast :
    trefoilLast.IsSplit ∧ Fintype.card (Example.trefoilRight.Circle trefoilLast.source) = 2 ∧
      Fintype.card (Example.trefoilRight.Circle trefoilLast.target) = 3 := by
  decide +kernel

/-- Value. In the square of the Hopf diagram both edges that leave the first state merge, and
both edges into the last state split. -/
theorem isSplit_hopf_square :
    (∀ c : Example.hopf.Crossing,
        ¬ Edge.IsSplit (⟨(fun _ => false, c), rfl⟩ : Edge Example.hopf)) ∧
      Edge.IsSplit (⟨(fun c => decide (c.val = 0), (1 : Fin 2)), rfl⟩ : Edge Example.hopf) ∧
      Edge.IsSplit (⟨(fun c => decide (c.val = 1), (0 : Fin 2)), rfl⟩ : Edge Example.hopf) := by
  decide +kernel

/-- Property. The tail and the head of an arrow lie on one circle at the start exactly when the
edge at its crossing splits. -/
theorem isSplit_iff {D : PD} (a : Arrows D) (e : Edge D) :
    e.IsSplit ↔ D.dartCircle e.source (a.tail e.crossing) = D.dartCircle e.source (a.head e.crossing) :=
  (tail_eq_head_iff a e.crossing e.source).symm

/-- Value. The difference of a split is tail minus head: on the negative kink, with the tail
through the dart `0`, the circle through the dart `1` minus that through the dart `3`. -/
theorem splitDifference_kinkNeg :
    splitDifference ℤ (fun _ => false : Arrows Example.kinkNeg)
        (⟨(fun _ => false, (0 : Fin 1)), rfl⟩ : Edge Example.kinkNeg) =
      circleGen ℤ Example.kinkNeg (Function.update (fun _ => false) (0 : Fin 1) true)
          ((0 : Fin 1), 1) -
        circleGen ℤ Example.kinkNeg (Function.update (fun _ => false) (0 : Fin 1) true)
          ((0 : Fin 1), 3) :=
  rfl

/-- Value. There are two arrows at each crossing, so a diagram with `n` crossings has `2 ^ n`
choices of arrows. -/
theorem card_arrows (D : PD) : Fintype.card (Arrows D) = 2 ^ D.numCrossings := by simp

/-- Value. An arrow is chosen at the crossings of the diagram and nowhere else: there are exactly
`2 ^ n` choices. -/
theorem nat_card_arrows (D : PD) : Nat.card (Arrows D) = 2 ^ D.numCrossings := by
  rw [Nat.card_eq_fintype_card, card_arrows]

/-- Property. The tail and the head of an arrow lie on the two different strands of the
0-smoothing, and the turned arrow joins the two different strands of the 1-smoothing. -/
theorem strands_ne {D : PD} (a : Arrows D) (c : D.Crossing) :
    (a.head c ≠ a.tail c ∧ a.head c ≠ D.smooth (fun _ => false) (a.tail c)) ∧
      (a.turnedHead c ≠ a.turnedTail c ∧
        a.turnedHead c ≠ D.smooth (fun _ => true) (a.turnedTail c)) := by
  unfold Arrows.turnedTail Arrows.turnedHead Arrows.tail Arrows.head PD.rot PD.smooth
  have key : ∀ i : ZMod 4, i + 2 ≠ i ∧ i + 2 ≠ i + 1 ∧ i + 2 ≠ i - 1 ∧ i ≠ i + 2 ∧
      i ≠ i + 2 + 1 ∧ i ≠ i + 2 - 1 := by decide
  cases a c <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> (try split_ifs) <;>
    simp only [ne_eq, Prod.mk.injEq, true_and] <;> decide

/-- Property. A counterclockwise quarter turn carries the two darts of the tail strand to the two
darts of the strand at the tail of the turned arrow. -/
theorem rot_tail_strand {D : PD} (a : Arrows D) (c : D.Crossing) :
    let d := D.rot (D.smooth (fun _ => false) (a.tail c))
    d = D.smooth (fun _ => true) (a.turnedTail c) := by
  unfold Arrows.turnedTail Arrows.tail PD.rot PD.smooth
  cases a c <;> simp only [D.isOver_eq] <;> cases D.oddOver c <;> simp (config := { decide := true })

/-- Property. The same for the head. -/
theorem rot_head_strand {D : PD} (a : Arrows D) (c : D.Crossing) :
    let d := D.rot (D.smooth (fun _ => false) (a.head c))
    d = D.smooth (fun _ => true) (a.turnedHead c) := by
  unfold Arrows.turnedHead Arrows.head PD.rot PD.smooth
  cases a c <;> simp only [D.isOver_eq] <;> cases D.oddOver c <;> simp (config := { decide := true })

/-- Value. With the tail on the strand through the dart `0`, the turned tail is on the strand
through the dart `1` and the turned head on the strand through the dart `3`. -/
theorem turned_values {D : PD} (a : Arrows D) (c : D.Crossing) :
    (a c = false → a.turnedTail c = (c, 1) ∧ a.turnedHead c = (c, 3)) ∧
      (a c = true → a.turnedTail c = (c, 3) ∧ a.turnedHead c = (c, 1)) := by
  constructor <;> intro h <;>
    simp [Arrows.turnedTail, Arrows.turnedHead, Arrows.tail, Arrows.head, PD.rot, h] <;> decide

/-- Value. On the kink, the arrow labelled `true` has its tail on the strand through the dart `2`
and its head on the strand through the dart `0`, so it turns to tail `3` and head `1`. -/
theorem turned_values_kink :
    Arrows.turnedTail (fun _ => true : Arrows Example.kink) (0 : Fin 1) = ((0 : Fin 1), 3) ∧
      Arrows.turnedHead (fun _ => true : Arrows Example.kink) (0 : Fin 1) = ((0 : Fin 1), 1) ∧
      Arrows.turnedTail (fun _ => false : Arrows Example.kink) (0 : Fin 1) = ((0 : Fin 1), 1) ∧
      Arrows.turnedHead (fun _ => false : Arrows Example.kink) (0 : Fin 1) = ((0 : Fin 1), 3) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The exterior algebra is that of the free module on the circles: different circles give
different elements of degree one, and a circle squares to zero. -/
theorem circle_generators (R : Type) [CommRing R] [Nontrivial R] (D : PD) (s : D.State) :
    (Function.Injective fun C : D.Circle s =>
      (ExteriorAlgebra.ι R (Finsupp.single C (1 : R)) : CircleExterior R D s)) ∧
      ∀ C : D.Circle s, (ExteriorAlgebra.ι R (Finsupp.single C (1 : R)) : CircleExterior R D s) *
        ExteriorAlgebra.ι R (Finsupp.single C 1) = 0 := by
  refine ⟨fun C C' h => ?_, fun C => ExteriorAlgebra.ι_sq_zero _⟩
  exact Finsupp.single_left_injective (one_ne_zero : (1 : R) ≠ 0) (ExteriorAlgebra.ι_inj R _ _ |>.1 h)

/-- Property. The element of every circle squares to zero, as in an exterior algebra and unlike
in Khovanov's symmetric one. -/
theorem circleGen_mul_self (D : PD) (s : D.State) (d : D.Dart) :
    circleGen ℤ D s d * circleGen ℤ D s d = 0 :=
  ExteriorAlgebra.ι_sq_zero _

/-- Value. The exterior algebra on two circles has rank four. -/
theorem finrank_circleExterior_hopf :
    Module.finrank ℤ (CircleExterior ℤ Example.hopf fun _ => false) = 4 := by
  have h : Fintype.card (Example.hopf.Circle fun _ => false) = 2 := by decide +kernel
  rw [Module.finrank_eq_card_basis
    (((Finsupp.basisSingleOne (R := ℤ)).reindex (Fintype.equivFinOfCardEq h)).ExteriorAlgebra)]
  rfl

/-- Value. Over the field with two elements the exterior algebra on two circles has `16`
elements, the sums of some of its four wedges of different circles. -/
theorem nat_card_circleExterior_hopf :
    Nat.card (CircleExterior (ZMod 2) Example.hopf fun _ => false) = 16 := by
  have h : Fintype.card (Example.hopf.Circle fun _ => false) = 2 := by decide +kernel
  rw [Nat.card_congr
    (((Finsupp.basisSingleOne (R := ZMod 2)).reindex (Fintype.equivFinOfCardEq h)).ExteriorAlgebra).equivFun.toEquiv]
  simp

/-- On a dart, a circle map is the circle through the first dart of its circle. -/
theorem circleTransfer_dartCircle_of_le {D : PD} {s t : D.State}
    (h : ∀ x y, D.dartCircle s x = D.dartCircle s y → D.dartCircle t x = D.dartCircle t y)
    (d : D.Dart) : circleTransfer D s t (D.dartCircle s d) = D.dartCircle t d :=
  h _ _ ((D.dartCircle_eq_iff_circleSetoid s _ _).2
    (Setoid.symm' _ (D.circleSetoid_circleRoot s d)))

/-- A map of exterior algebras on circles sends circles to circles. -/
theorem transferHom_circleGen_of_le {R : Type} [CommRing R] {D : PD} {s t : D.State}
    (h : ∀ x y, D.dartCircle s x = D.dartCircle s y → D.dartCircle t x = D.dartCircle t y)
    (d : D.Dart) : transferHom R D s t (circleGen R D s d) = circleGen R D t d := by
  rw [circleGen, transferHom, ExteriorAlgebra.map_apply_ι, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, circleTransfer_dartCircle_of_le h]
  rfl

/-- At a merging edge, darts on one circle at the start are on one circle at the end; at a
splitting edge, darts on one circle at the end are on one circle at the start. -/
theorem dartCircle_of_edge {D : PD} (e : Edge D) :
    (¬ e.IsSplit → ∀ x y, D.dartCircle e.source x = D.dartCircle e.source y →
        D.dartCircle e.target x = D.dartCircle e.target y) ∧
      (e.IsSplit → ∀ x y, D.dartCircle e.target x = D.dartCircle e.target y →
        D.dartCircle e.source x = D.dartCircle e.source y) := by
  rcases KhovanovB.LadybugFace.merge_or_split D.isPlanar e.source e.crossing e.2 with
    ⟨hne, -, h⟩ | ⟨heq, -, h⟩
  · exact ⟨fun _ x y hxy => (h x y).2 (Or.inl hxy), fun hs => absurd hs hne⟩
  · exact ⟨fun hs => absurd heq hs, fun _ x y hxy => (h x y).2 (Or.inl hxy)⟩

/-- A circle map sends a component without crossings to that component. -/
theorem circleTransfer_loopCircle {D : PD} (s t : D.State) (l : Fin D.loops) :
    circleTransfer D s t (D.loopCircle s l) = D.loopCircle t l :=
  rfl

/-- If the circles of `s` are those of `t` with the two different circles through `p` and `q`
joined into one, then `t` has one circle more. -/
theorem card_circle_succ {D : PD} (s t : D.State) (p q : D.Dart)
    (hne : D.dartCircle t p ≠ D.dartCircle t q)
    (hiff : ∀ x y, D.dartCircle s x = D.dartCircle s y ↔
      D.dartCircle t x = D.dartCircle t y ∨
        ((D.dartCircle t x = D.dartCircle t p ∨ D.dartCircle t x = D.dartCircle t q) ∧
          (D.dartCircle t y = D.dartCircle t p ∨ D.dartCircle t y = D.dartCircle t q))) :
    Nat.card (D.Circle t) = Nat.card (D.Circle s) + 1 := by
  have htr : ∀ d, circleTransfer D t s (D.dartCircle t d) = D.dartCircle s d :=
    circleTransfer_dartCircle_of_le fun x y h => (hiff x y).2 (Or.inl h)
  let f : D.Circle t → Option (D.Circle s) := fun C =>
    if C = D.dartCircle t q then none else some (circleTransfer D t s C)
  have hloop : ∀ (r : D.State) l d, D.loopCircle r l ≠ D.dartCircle r d := by
    intro r l d h
    simp [PD.loopCircle, PD.dartCircle] at h
  have hfd : ∀ d, D.dartCircle t d ≠ D.dartCircle t q →
      f (D.dartCircle t d) = some (D.dartCircle s d) :=
    fun d h => by simp only [f, if_neg h, htr]
  have hfl : ∀ l, f (D.loopCircle t l) = some (D.loopCircle s l) :=
    fun l => by simp only [f, if_neg (hloop t l q), circleTransfer_loopCircle]
  have hfq : f (D.dartCircle t q) = none := if_pos rfl
  have hbij : Function.Bijective f := by
    refine ⟨fun A B hAB => ?_, fun o => ?_⟩
    · rcases D.exists_eq_dartCircle_or_eq_loopCircle t A with ⟨x, rfl⟩ | ⟨l, rfl⟩ <;>
        rcases D.exists_eq_dartCircle_or_eq_loopCircle t B with ⟨y, rfl⟩ | ⟨l', rfl⟩
      · by_cases hx : D.dartCircle t x = D.dartCircle t q
        · by_cases hy : D.dartCircle t y = D.dartCircle t q
          · exact hx.trans hy.symm
          · rw [hx, hfq, hfd y hy] at hAB
            exact absurd hAB (by simp)
        · by_cases hy : D.dartCircle t y = D.dartCircle t q
          · rw [hy, hfq, hfd x hx] at hAB
            exact absurd hAB (by simp)
          · rw [hfd x hx, hfd y hy, Option.some.injEq] at hAB
            rcases (hiff x y).1 hAB with h | ⟨h₁ | h₁, h₂ | h₂⟩
            · exact h
            · exact h₁.trans h₂.symm
            · exact absurd h₂ hy
            · exact absurd h₁ hx
            · exact absurd h₁ hx
      · by_cases hx : D.dartCircle t x = D.dartCircle t q
        · rw [hx, hfq, hfl] at hAB
          exact absurd hAB (by simp)
        · rw [hfd x hx, hfl, Option.some.injEq] at hAB
          exact absurd hAB.symm (hloop _ _ _)
      · by_cases hy : D.dartCircle t y = D.dartCircle t q
        · rw [hy, hfq, hfl] at hAB
          exact absurd hAB (by simp)
        · rw [hfd y hy, hfl, Option.some.injEq] at hAB
          exact absurd hAB (hloop _ _ _)
      · rw [hfl, hfl, Option.some.injEq] at hAB
        rw [show l = l' from Sum.inr_injective hAB]
    · rcases o with _ | C
      · exact ⟨_, hfq⟩
      · rcases D.exists_eq_dartCircle_or_eq_loopCircle s C with ⟨x, rfl⟩ | ⟨l, rfl⟩
        · by_cases hx : D.dartCircle t x = D.dartCircle t q
          · refine ⟨D.dartCircle t p, (hfd p hne).trans ?_⟩
            rw [(hiff p x).2 (Or.inr ⟨Or.inl rfl, Or.inr hx⟩)]
          · exact ⟨_, hfd x hx⟩
        · exact ⟨_, hfl l⟩
  rw [Nat.card_congr (Equiv.ofBijective f hbij), Finite.card_option]

/-- Property. An edge splits exactly when the state at its end has one circle more than the state
at its start; every other edge is a merge, with one circle fewer at its end. -/
theorem isSplit_iff_card_succ {D : PD} (e : Edge D) :
    (e.IsSplit ↔ Nat.card (D.Circle e.target) = Nat.card (D.Circle e.source) + 1) ∧
      (¬ e.IsSplit ↔ Nat.card (D.Circle e.target) + 1 = Nat.card (D.Circle e.source)) := by
  rcases KhovanovB.LadybugFace.merge_or_split D.isPlanar e.source e.crossing e.2 with
    ⟨hne, -, h⟩ | ⟨heq, hne, h⟩
  · have hc := card_circle_succ e.target e.source _ _ hne h
    have hs : ¬ e.IsSplit := hne
    exact ⟨⟨fun k => absurd k hs, fun k => by omega⟩, ⟨fun _ => hc.symm, fun _ => hs⟩⟩
  · have hc := card_circle_succ e.source e.target _ _ hne h
    have hs : e.IsSplit := heq
    exact ⟨⟨fun _ => hc, fun _ => hs⟩, ⟨fun k => absurd hs k, fun k => by omega⟩⟩

/-- Property. On an edge that merges two circles, the edge map respects products and the unit,
sends the circle through each dart to the circle through that dart, and so sends both circles at
the crossing to one circle. -/
theorem edgeMap_merge {R : Type} [CommRing R] {D : PD} (a : Arrows D) (e : Edge D)
    (h : ¬ e.IsSplit) :
    (∀ x y, edgeMap R a e (x * y) = edgeMap R a e x * edgeMap R a e y) ∧
      edgeMap R a e 1 = 1 ∧
      (∀ d, edgeMap R a e (circleGen R D e.source d) = circleGen R D e.target d) ∧
      edgeMap R a e (circleGen R D e.source (a.tail e.crossing)) =
        edgeMap R a e (circleGen R D e.source (a.head e.crossing)) := by
  have hm : edgeMap R a e = (transferHom R D e.source e.target).toLinearMap :=
    if_neg h
  have hg : ∀ d, edgeMap R a e (circleGen R D e.source d) = circleGen R D e.target d := fun d => by
    rw [hm]; exact transferHom_circleGen_of_le ((dartCircle_of_edge e).1 h) d
  refine ⟨fun x y => by simp [hm], by simp [hm], hg, ?_⟩
  rw [hg, hg]
  have hq : D.dartCircle e.target (e.crossing, 0) = D.dartCircle e.target (e.crossing, 2) := by
    rcases KhovanovB.LadybugFace.merge_or_split D.isPlanar e.source e.crossing e.2 with
      ⟨-, hq, -⟩ | ⟨heq, -, -⟩
    · exact hq
    · exact absurd heq h
  simp only [circleGen, (tail_eq_head_iff a e.crossing e.target).2 hq]

/-- Property. On an edge that merges, the components without crossings are fixed. -/
theorem edgeMap_merge_loop {R : Type} [CommRing R] {D : PD} (a : Arrows D) (e : Edge D)
    (h : ¬ e.IsSplit) (l : Fin D.loops) :
    edgeMap R a e (ExteriorAlgebra.ι R (Finsupp.single (D.loopCircle e.source l) 1)) =
      ExteriorAlgebra.ι R (Finsupp.single (D.loopCircle e.target l) 1) := by
  rw [show edgeMap R a e = (transferHom R D e.source e.target).toLinearMap from
    if_neg h, AlgHom.toLinearMap_apply,
    transferHom, ExteriorAlgebra.map_apply_ι, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rfl

/-- Property. The map of the merge that undoes a split is the one induced by sending each circle to
the circle in which it lies. -/
theorem collapseHom_eq_transferHom (R : Type) [CommRing R] {D : PD} (e : Edge D) (h : e.IsSplit) :
    collapseHom R e h = transferHom R D e.target e.source :=
  rfl

/-- Property. On an edge that splits, the collapse sends the circle through each dart to the
circle through that dart, so it sends the two new circles to the circle that is split. -/
theorem collapseHom_circleGen {R : Type} [CommRing R] {D : PD} (e : Edge D) (h : e.IsSplit)
    (d : D.Dart) :
    collapseHom R e h (circleGen R D e.target d) = circleGen R D e.source d :=
  transferHom_circleGen_of_le ((dartCircle_of_edge e).2 h) d

/-- The difference of two circles squares to zero. -/
theorem diff_mul_self {R : Type} [CommRing R] {D : PD} (s : D.State) (x y : D.Dart) :
    (circleGen R D s x - circleGen R D s y) * (circleGen R D s x - circleGen R D s y) = 0 := by
  simp only [circleGen, ← map_sub]
  exact ExteriorAlgebra.ι_sq_zero _

/-- A vector times a product is the product with the sign changed by an odd factor. -/
theorem exists_swap {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (m : M)
    (z : ExteriorAlgebra R M) :
    ExteriorAlgebra.ι R m * z = CliffordAlgebra.involute z * ExteriorAlgebra.ι R m := by
  induction z using ExteriorAlgebra.induction with
  | algebraMap r => simp [Algebra.commutes]
  | ι x =>
    rw [CliffordAlgebra.involute_ι, neg_mul]
    exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap m x)
  | mul x y hx hy => rw [map_mul, ← mul_assoc, hx, mul_assoc, hy, mul_assoc]
  | add x y hx hy => rw [map_add, mul_add, add_mul, hx, hy]

/-- A retraction that moves every vector by a multiple of `m` does not change products with
`m`. -/
theorem mul_map_eq {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (m : M) (p : M →ₗ[R] M)
    (hp : ∀ x, ∃ r : R, x - p x = r • m) (z : ExteriorAlgebra R M) :
    ExteriorAlgebra.ι R m * ExteriorAlgebra.map p z = ExteriorAlgebra.ι R m * z := by
  induction z using ExteriorAlgebra.induction with
  | algebraMap r => simp
  | ι x =>
    obtain ⟨r, hr⟩ := hp x
    rw [ExteriorAlgebra.map_apply_ι, show p x = x - r • m by rw [← hr]; abel, map_sub, map_smul,
      mul_sub, mul_smul_comm, ExteriorAlgebra.ι_sq_zero, smul_zero, sub_zero]
  | mul x y hx hy =>
    rw [map_mul, ← mul_assoc, hx, ← mul_assoc, exists_swap, mul_assoc, hy, ← mul_assoc,
      ← exists_swap]
  | add x y hx hy => rw [map_add, mul_add, mul_add, hx, hy]

/-- At an edge that splits, the circles at the two ends of the turned arrow are different. -/
theorem dartCircle_turned_ne {D : PD} (a : Arrows D) (e : Edge D) (h : e.IsSplit) :
    D.dartCircle e.target (a.turnedTail e.crossing) ≠
      D.dartCircle e.target (a.turnedHead e.crossing) := by
  rcases KhovanovB.LadybugFace.merge_or_split D.isPlanar e.source e.crossing e.2 with
    ⟨hne, -, -⟩ | ⟨-, hq, -⟩
  · exact absurd h hne
  have ho : D.opp (a.turnedTail e.crossing) = a.turnedHead e.crossing := by
    unfold Arrows.turnedTail Arrows.turnedHead Arrows.tail Arrows.head PD.rot PD.opp
    cases a e.crossing <;> simp <;> decide
  rw [← ho]
  exact KhovanovB.LadybugFace.dartCircle_ne_opp hq _

/-- On an edge that splits, the transfer back and forth moves a vector at the target by a multiple
of the difference of the two new circles. -/
theorem exists_sub_transfer {R : Type} [CommRing R] {D : PD} (a : Arrows D) (e : Edge D)
    (h : e.IsSplit) : ∀ x : D.Circle e.target →₀ R,
    ∃ r : R, x - Finsupp.lmapDomain R R
        (circleTransfer D e.source e.target ∘ circleTransfer D e.target e.source) x =
      r • (Finsupp.single (D.dartCircle e.target (a.turnedTail e.crossing)) 1 -
        Finsupp.single (D.dartCircle e.target (a.turnedHead e.crossing)) 1) := by
  set T := e.target
  set u : D.Circle T →₀ R :=
    Finsupp.single (D.dartCircle T (a.turnedTail e.crossing)) 1 -
      Finsupp.single (D.dartCircle T (a.turnedHead e.crossing)) 1
  set g := circleTransfer D e.source T ∘ circleTransfer D T e.source
  have hbasic : ∀ C : D.Circle T, ∃ r : R,
      Finsupp.single C (1 : R) - Finsupp.single (g C) 1 = r • u := by
    intro C
    rcases D.exists_eq_dartCircle_or_eq_loopCircle T C with ⟨d, rfl⟩ | ⟨l, rfl⟩
    · have hs := (dartCircle_of_edge e).2 h
      have hg : g (D.dartCircle T d) = D.dartCircle T (D.circleRoot e.source d) :=
        congrArg (circleTransfer D e.source T) (circleTransfer_dartCircle_of_le hs d)
      have hd : D.dartCircle e.source d = D.dartCircle e.source (D.circleRoot e.source d) :=
        (D.dartCircle_eq_iff_circleSetoid _ _ _).2 (D.circleSetoid_circleRoot _ d)
      rcases KhovanovB.LadybugFace.merge_or_split D.isPlanar e.source e.crossing e.2 with
        ⟨hne, -, -⟩ | ⟨-, -, hiff⟩
      · exact absurd h hne
      rcases (hiff _ _).1 hd with heq | ⟨h₁, h₂⟩
      · exact ⟨0, by rw [hg, ← heq, sub_self, zero_smul]⟩
      · have hz : ∀ i : ZMod 4,
            D.dartCircle T (e.crossing, i) = D.dartCircle T (e.crossing, 0) ∨
              D.dartCircle T (e.crossing, i) = D.dartCircle T (e.crossing, 2) :=
          fun i => KhovanovB.LadybugFace.dartCircle_eq_or T e.crossing i
        have hne : D.dartCircle T (a.turnedTail e.crossing) ≠
            D.dartCircle T (a.turnedHead e.crossing) := dartCircle_turned_ne a e h
        have hcase : ∀ C' : D.Circle T, C' = D.dartCircle T (e.crossing, 0) ∨
            C' = D.dartCircle T (e.crossing, 2) →
            C' = D.dartCircle T (a.turnedTail e.crossing) ∨
              C' = D.dartCircle T (a.turnedHead e.crossing) := by
          have k₁ := hz (a.turnedTail e.crossing).2
          have k₂ := hz (a.turnedHead e.crossing).2
          have e₁ : (e.crossing, (a.turnedTail e.crossing).2) = a.turnedTail e.crossing := rfl
          have e₂ : (e.crossing, (a.turnedHead e.crossing).2) = a.turnedHead e.crossing := rfl
          rw [e₁] at k₁
          rw [e₂] at k₂
          rintro C' (rfl | rfl) <;> rcases k₁ with k₁ | k₁ <;> rcases k₂ with k₂ | k₂ <;>
            simp_all
        rw [hg]
        rcases hcase _ h₁ with h₁ | h₁ <;> rcases hcase _ h₂ with h₂ | h₂ <;> rw [h₁, h₂]
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp [u]⟩
        · exact ⟨-1, by simp [u]⟩
        · exact ⟨0, by simp⟩
    · exact ⟨0, by rw [show g (D.loopCircle T l) = D.loopCircle T l from rfl, sub_self, zero_smul]⟩
  intro x
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add x y hx hy =>
    obtain ⟨r, hr⟩ := hx
    obtain ⟨r', hr'⟩ := hy
    exact ⟨r + r', by rw [map_add, add_smul, ← hr, ← hr']; abel⟩
  | single C r =>
    obtain ⟨q, hq⟩ := hbasic C
    refine ⟨r * q, ?_⟩
    rw [← smul_smul, ← hq, smul_sub, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul,
      mul_one, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- Property. On an edge that splits a circle, the edge map sends `ω` to `(a₁ - a₂) ∧ ω'` for
every preimage `ω'` of `ω` under the collapse, `a₁` being the circle at the tail of the turned
arrow and `a₂` that at its head. -/
theorem edgeMap_split {R : Type} [CommRing R] {D : PD} (a : Arrows D) (e : Edge D) (h : e.IsSplit)
    (ω' : CircleExterior R D e.target) :
    edgeMap R a e (collapseHom R e h ω') =
      (circleGen R D e.target (a.turnedTail e.crossing) -
        circleGen R D e.target (a.turnedHead e.crossing)) * ω' := by
  rw [edgeMap, if_pos (show e.IsSplit from h), splitDifference]
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply,
    show collapseHom R e h = transferHom R D e.target e.source from collapseHom_eq_transferHom R e h,
    transferHom, circleGen, ← map_sub]
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, ← Finsupp.lmapDomain_comp]
  exact mul_map_eq _ _ (exists_sub_transfer a e h) _

/-- Property. The collapse sends a component without crossings to itself. -/
theorem collapseHom_loop {R : Type} [CommRing R] {D : PD} (e : Edge D) (h : e.IsSplit)
    (l : Fin D.loops) :
    collapseHom R e h (ExteriorAlgebra.ι R (Finsupp.single (D.loopCircle e.target l) 1)) =
      ExteriorAlgebra.ι R (Finsupp.single (D.loopCircle e.source l) 1) := by
  rw [show collapseHom R e h = transferHom R D e.target e.source from collapseHom_eq_transferHom R e h]
  rw [transferHom, ExteriorAlgebra.map_apply_ι, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single]
  rfl

/-- Property. The identification of the quotient sends the class of the circle through a dart to
the circle through that dart, and that of a component without crossings to this component. -/
theorem mergeQuotientEquiv_apply {R : Type} [CommRing R] {D : PD} (e : Edge D) (h : e.IsSplit) :
    (∀ d, mergeQuotientEquiv R e h
        (Submodule.Quotient.mk (Finsupp.single (D.dartCircle e.target d) 1)) =
      Finsupp.single (D.dartCircle e.source d) 1) ∧
      ∀ l, mergeQuotientEquiv R e h
        (Submodule.Quotient.mk (Finsupp.single (D.loopCircle e.target l) 1)) =
      Finsupp.single (D.loopCircle e.source l) 1 := by
  refine ⟨fun d => ?_, fun l => ?_⟩ <;>
    change Finsupp.lmapDomain R R (circleTransfer D e.target e.source) _ = _ <;>
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  · rw [circleTransfer_dartCircle_of_le ((dartCircle_of_edge e).2 h)]
  · rfl

/-- At an edge that splits, a circle at the source transferred to the target and back is itself. -/
theorem circleTransfer_source_target {D : PD} (e : Edge D) (h : e.IsSplit) :
    circleTransfer D e.target e.source ∘ circleTransfer D e.source e.target = id := by
  funext C
  rcases D.exists_eq_dartCircle_or_eq_loopCircle e.source C with ⟨d, rfl⟩ | ⟨l, rfl⟩
  · rw [Function.comp_apply, show circleTransfer D e.source e.target (D.dartCircle e.source d) =
      D.dartCircle e.target (D.circleRoot e.source d) from rfl,
      circleTransfer_dartCircle_of_le ((dartCircle_of_edge e).2 h)]
    exact (D.dartCircle_eq_iff_circleSetoid _ _ _).2
      (Setoid.symm' _ (D.circleSetoid_circleRoot _ d))
  · rfl

/-- Property. On an edge that splits, the collapse is onto, and its kernel consists of the
multiples of `a₁ - a₂`: it is the passage to the quotient by that element. -/
theorem collapseHom_surjective_and_ker {R : Type} [CommRing R] {D : PD} (a : Arrows D)
    (e : Edge D) (h : e.IsSplit) :
    Function.Surjective (collapseHom R e h) ∧
      ∀ z, collapseHom R e h z = 0 ↔ ∃ w,
        z = (circleGen R D e.target (a.turnedTail e.crossing) -
          circleGen R D e.target (a.turnedHead e.crossing)) * w := by
  have hinv : ∀ x, collapseHom R e h (transferHom R D e.source e.target x) = x := by
    intro x
    rw [show collapseHom R e h = transferHom R D e.target e.source from collapseHom_eq_transferHom R e h]
    rw [transferHom, transferHom, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
      ← Finsupp.lmapDomain_comp, circleTransfer_source_target e h, Finsupp.lmapDomain_id,
      ExteriorAlgebra.map_id, AlgHom.id_apply]
  refine ⟨fun x => ⟨_, hinv x⟩, fun z => ⟨fun hz => ?_, ?_⟩⟩
  · set u : D.Circle e.target →₀ R :=
      Finsupp.single (D.dartCircle e.target (a.turnedTail e.crossing)) 1 -
        Finsupp.single (D.dartCircle e.target (a.turnedHead e.crossing)) 1 with hu
    suffices ∀ y, ∃ w, y - transferHom R D e.source e.target (collapseHom R e h y) =
        ExteriorAlgebra.ι R u * w by
      obtain ⟨w, hw⟩ := this z
      rw [hz, map_zero, sub_zero, hu, map_sub] at hw
      exact ⟨w, hw⟩
    intro y
    induction y using ExteriorAlgebra.induction with
    | algebraMap r => exact ⟨0, by simp⟩
    | ι x =>
      obtain ⟨r, hr⟩ := exists_sub_transfer a e h x
      refine ⟨algebraMap R _ r, ?_⟩
      rw [Finsupp.lmapDomain_comp, LinearMap.comp_apply] at hr
      rw [show collapseHom R e h = transferHom R D e.target e.source from collapseHom_eq_transferHom R e h]
      rw [transferHom, transferHom, ExteriorAlgebra.map_apply_ι,
        ExteriorAlgebra.map_apply_ι, ← map_sub, hr, map_smul, Algebra.smul_def, Algebra.commutes]
    | mul x y hx hy =>
      obtain ⟨wx, hwx⟩ := hx
      obtain ⟨wy, hwy⟩ := hy
      set P := fun v => transferHom R D e.source e.target (collapseHom R e h v)
      refine ⟨wx * y + CliffordAlgebra.involute (P x) * wy, ?_⟩
      have hs : P x * ExteriorAlgebra.ι R u =
          ExteriorAlgebra.ι R u * CliffordAlgebra.involute (P x) := by
        rw [exists_swap, CliffordAlgebra.involute_involute]
      rw [map_mul, map_mul, mul_add, ← mul_assoc, ← hwx, ← mul_assoc, ← hs, mul_assoc (P x),
        ← hwy, sub_mul, mul_sub]
      exact (sub_add_sub_cancel _ _ _).symm
    | add x y hx hy =>
      obtain ⟨wx, hwx⟩ := hx
      obtain ⟨wy, hwy⟩ := hy
      exact ⟨wx + wy, by rw [map_add, map_add, mul_add, ← hwx, ← hwy]; abel⟩
  · rintro ⟨w, rfl⟩
    have hq : ∀ i, D.dartCircle e.source (e.crossing, i) = D.dartCircle e.source (e.crossing, 0) :=
      fun i => (KhovanovB.LadybugFace.dartCircle_eq_or e.source e.crossing i).elim id
        (fun h' => h'.trans (Eq.symm h))
    have hc : D.dartCircle e.source (a.turnedTail e.crossing) =
        D.dartCircle e.source (a.turnedHead e.crossing) := by
      rw [show a.turnedTail e.crossing = (e.crossing, (a.turnedTail e.crossing).2) from rfl,
        show a.turnedHead e.crossing = (e.crossing, (a.turnedHead e.crossing).2) from rfl, hq,
        hq (a.turnedHead e.crossing).2]
    rw [map_mul, map_sub, collapseHom_circleGen e h, collapseHom_circleGen e h, circleGen,
      circleGen, hc, sub_self, zero_mul]

/-- Property. The collapse is the map of exterior algebras induced by the projection
`V(S₂) → V(S₂)/(a₁ - a₂) ≅ V(S₁)` of the source, for the identification in which the class of the
circle through a dart is the circle through that dart. -/
theorem collapseHom_eq_map_quotient {R : Type} [CommRing R] {D : PD} (a : Arrows D)
    (e : Edge D) (h : e.IsSplit) :
    ∃ φ : ((D.Circle e.target →₀ R) ⧸ Submodule.span R
        {Finsupp.single (D.dartCircle e.target (a.turnedTail e.crossing)) (1 : R) -
          Finsupp.single (D.dartCircle e.target (a.turnedHead e.crossing)) 1}) ≃ₗ[R]
        (D.Circle e.source →₀ R),
      (∀ d, φ (Submodule.Quotient.mk (Finsupp.single (D.dartCircle e.target d) 1)) =
        Finsupp.single (D.dartCircle e.source d) 1) ∧
      collapseHom R e h = ExteriorAlgebra.map (φ.toLinearMap ∘ₗ Submodule.mkQ _) := by
  set u : D.Circle e.target →₀ R :=
    Finsupp.single (D.dartCircle e.target (a.turnedTail e.crossing)) 1 -
      Finsupp.single (D.dartCircle e.target (a.turnedHead e.crossing)) 1
  set p := Finsupp.lmapDomain R R (circleTransfer D e.target e.source)
  set g := Finsupp.lmapDomain R R (circleTransfer D e.source e.target)
  have hpd : ∀ d, p (Finsupp.single (D.dartCircle e.target d) 1) =
      Finsupp.single (D.dartCircle e.source d) 1 := fun d => by
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      circleTransfer_dartCircle_of_le ((dartCircle_of_edge e).2 h)]
  have hq : ∀ i, D.dartCircle e.source (e.crossing, i) = D.dartCircle e.source (e.crossing, 0) :=
    fun i => (KhovanovB.LadybugFace.dartCircle_eq_or e.source e.crossing i).elim id
      (fun h' => h'.trans (Eq.symm h))
  have hp : Submodule.span R {u} ≤ LinearMap.ker p := by
    refine (Submodule.span_singleton_le_iff_mem _ _).2 ?_
    rw [LinearMap.mem_ker, map_sub, hpd, hpd,
      show a.turnedTail e.crossing = (e.crossing, (a.turnedTail e.crossing).2) from rfl,
      show a.turnedHead e.crossing = (e.crossing, (a.turnedHead e.crossing).2) from rfl,
      hq (a.turnedTail e.crossing).2, hq (a.turnedHead e.crossing).2, sub_self]
  refine ⟨LinearEquiv.ofLinearMap ((Submodule.span R {u}).liftQ p hp)
    ((Submodule.span R {u}).mkQ ∘ₗ g) ?_ ?_, fun d => hpd d, ?_⟩
  · rw [← LinearMap.comp_assoc, Submodule.liftQ_mkQ, ← Finsupp.lmapDomain_comp,
      circleTransfer_source_target e h, Finsupp.lmapDomain_id]
  · refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
    obtain ⟨r, hr⟩ := exists_sub_transfer a e h x
    rw [Finsupp.lmapDomain_comp, LinearMap.comp_apply] at hr
    refine ((Submodule.Quotient.eq _).2 (Submodule.mem_span_singleton.2 ⟨r, ?_⟩)).symm
    exact hr.symm
  · exact collapseHom_eq_transferHom R e h

/-- Property. The quotient is by the difference of the two circles at the turned arrow, whichever
way the arrow points. -/
theorem span_newCircleDiff {R : Type} [CommRing R] {D : PD} (a : Arrows D) (e : Edge D) :
    Submodule.span R {newCircleDiff R e} = Submodule.span R
      {Finsupp.single (D.dartCircle e.target (a.turnedTail e.crossing)) (1 : R) -
        Finsupp.single (D.dartCircle e.target (a.turnedHead e.crossing)) 1} := by
  cases h : a e.crossing
  · rw [((turned_values a e.crossing).1 h).1, ((turned_values a e.crossing).1 h).2]
    rfl
  · rw [((turned_values a e.crossing).2 h).1, ((turned_values a e.crossing).2 h).2,
      show Finsupp.single (D.dartCircle e.target (e.crossing, 3)) (1 : R) -
        Finsupp.single (D.dartCircle e.target (e.crossing, 1)) 1 = -newCircleDiff R e from
        (neg_sub _ _).symm, ← Set.neg_singleton, Submodule.span_neg]

/-- Property. A split map is the identification of `Λ* V(S₁)` with `(a₁ - a₂) ∧ Λ* V(S₂)`: it is
one to one and its image is that wedge submodule, the image of `ω` under the collapse going to
`(a₁ - a₂) ∧ ω`. -/
theorem edgeMap_split_identification {R : Type} [CommRing R] {D : PD} (a : Arrows D)
    (e : Edge D) (h : e.IsSplit) :
    Function.Injective (edgeMap R a e) ∧
      LinearMap.range (edgeMap R a e) = LinearMap.range (LinearMap.mulLeft R
        (circleGen R D e.target (a.turnedTail e.crossing) -
          circleGen R D e.target (a.turnedHead e.crossing))) := by
  set u : D.Circle e.target →₀ R :=
    Finsupp.single (D.dartCircle e.target (a.turnedTail e.crossing)) 1 -
      Finsupp.single (D.dartCircle e.target (a.turnedHead e.crossing)) 1 with hu
  have hd : circleGen R D e.target (a.turnedTail e.crossing) -
      circleGen R D e.target (a.turnedHead e.crossing) = ExteriorAlgebra.ι R u := by
    simp only [circleGen, hu, map_sub]
  set p := Finsupp.lmapDomain R R (circleTransfer D e.target e.source)
  set g := Finsupp.lmapDomain R R (circleTransfer D e.source e.target)
  have hpg : p ∘ₗ g = LinearMap.id := by
    rw [← Finsupp.lmapDomain_comp, circleTransfer_source_target e h, Finsupp.lmapDomain_id]
  have hinv : ∀ x, collapseHom R e h (transferHom R D e.source e.target x) = x := fun x => by
    rw [show collapseHom R e h = transferHom R D e.target e.source from collapseHom_eq_transferHom R e h]
    rw [transferHom, transferHom, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
      hpg, ExteriorAlgebra.map_id, AlgHom.id_apply]
  let f : Module.Dual R (D.Circle e.target →₀ R) :=
    Finsupp.lapply (D.dartCircle e.target (a.turnedTail e.crossing)) ∘ₗ
      (LinearMap.id - g ∘ₗ p)
  have hpu : p u = 0 := by
    have hc := (collapseHom_surjective_and_ker a e h).2 (ExteriorAlgebra.ι R u)
    have h0 : collapseHom R e h (ExteriorAlgebra.ι R u) = 0 := hc.2 ⟨1, by rw [mul_one, hd]⟩
    rw [show collapseHom R e h = transferHom R D e.target e.source from collapseHom_eq_transferHom R e h] at h0
    rw [transferHom, ExteriorAlgebra.map_apply_ι] at h0
    exact (ExteriorAlgebra.ι_eq_zero_iff _).1 h0
  have hfu : f u = 1 := by
    change (u - g (p u)) (D.dartCircle e.target (a.turnedTail e.crossing)) = 1
    rw [hpu, map_zero, sub_zero, hu, Finsupp.sub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (dartCircle_turned_ne a e h), sub_zero]
  have hfg : ∀ ω, CliffordAlgebra.contractLeft f (transferHom R D e.source e.target ω) = 0 := by
    intro ω
    induction ω using CliffordAlgebra.left_induction with
    | algebraMap r => simp
    | add x y hx hy => simp [hx, hy]
    | ι_mul x m hx =>
      have : f (g m) = 0 := by
        simp [f, ← LinearMap.comp_apply p g, hpg]
      rw [map_mul, show transferHom R D e.source e.target (CliffordAlgebra.ι 0 m) =
          CliffordAlgebra.ι 0 (g m) from ExteriorAlgebra.map_apply_ι _ _,
        CliffordAlgebra.contractLeft_ι_mul, hx, this, zero_smul, mul_zero, sub_zero]
  have he : ∀ ω, edgeMap R a e ω =
      ExteriorAlgebra.ι R u * transferHom R D e.source e.target ω := fun ω => by
    rw [edgeMap, if_pos (show e.IsSplit from h), LinearMap.comp_apply, LinearMap.mulLeft_apply,
      AlgHom.toLinearMap_apply, splitDifference, hd]
  refine ⟨(injective_iff_map_eq_zero _).2 fun ω hω => ?_, ?_⟩
  · rw [he] at hω
    have hz := congrArg (CliffordAlgebra.contractLeft f) hω
    rw [CliffordAlgebra.contractLeft_ι_mul, hfg, hfu, one_smul, mul_zero, sub_zero, map_zero] at hz
    rw [← hinv ω, hz, map_zero]
  · refine le_antisymm ?_ ?_
    · rintro - ⟨ω, rfl⟩
      exact ⟨_, by rw [he, LinearMap.mulLeft_apply, hd]⟩
    · rintro - ⟨w, rfl⟩
      exact ⟨collapseHom R e h w, edgeMap_split a e h w⟩

/-- Property. A split sends `1` to tail minus head, and it kills nothing of degree zero: the
value is not zero. -/
theorem edgeMap_split_one {D : PD} (a : Arrows D) (e : Edge D) (h : e.IsSplit) :
    edgeMap ℤ a e 1 = circleGen ℤ D e.target (a.turnedTail e.crossing) -
      circleGen ℤ D e.target (a.turnedHead e.crossing) := by
  simpa using edgeMap_split (R := ℤ) a e h 1

/-- The only edge of a diagram with one crossing. -/
def kinkEdge₀ : Edge Example.kinkNeg := ⟨(fun _ => false, (0 : Fin 1)), rfl⟩

/-- The edge of the negative kink splits its circle. -/
theorem kinkEdge₀_isSplit : kinkEdge₀.IsSplit := isSplit_kinks.1

/-- The only edge of the other kink. -/
def kinkEdge₁ : Edge Example.kink := ⟨(fun _ => false, (0 : Fin 1)), rfl⟩

/-- Value. The kink `kinkNeg` splits its one circle, and with the tail through the dart `0` the
value at `1` is the circle through the dart `1` minus the circle through the dart `3`; it is not
zero. -/
theorem edgeMap_kinkNeg :
    edgeMap ℤ (fun _ => false : Arrows Example.kinkNeg) kinkEdge₀ 1 =
        circleGen ℤ Example.kinkNeg kinkEdge₀.target ((0 : Fin 1), 1) -
          circleGen ℤ Example.kinkNeg kinkEdge₀.target ((0 : Fin 1), 3) ∧
      edgeMap ℤ (fun _ => false : Arrows Example.kinkNeg) kinkEdge₀ 1 ≠ 0 := by
  have hs : kinkEdge₀.IsSplit := by decide +kernel
  have hv := edgeMap_split_one (fun _ => false : Arrows Example.kinkNeg) kinkEdge₀ hs
  have h1 := (turned_values (fun _ => false : Arrows Example.kinkNeg) kinkEdge₀.crossing).1 rfl
  rw [h1.1, h1.2] at hv
  refine ⟨hv, ?_⟩
  rw [hv, circleGen, circleGen, ← map_sub, ne_eq, ExteriorAlgebra.ι_eq_zero_iff, sub_eq_zero]
  intro hc
  exact absurd (Finsupp.single_left_injective one_ne_zero hc) (by decide +kernel)

/-- Value. The kink `kink` merges its two circles, so its edge map sends `1` to `1`. -/
theorem edgeMap_kink (a : Arrows Example.kink) : edgeMap ℤ a kinkEdge₁ 1 = 1 :=
  (edgeMap_merge a kinkEdge₁ (by decide +kernel)).2.1

/-- Value. On the negative kink the split sends the one circle to tail minus head, times the
circle that the transfer gives, with the difference standing on the left. -/
theorem edgeMap_kinkNeg_circle :
    edgeMap ℤ (fun _ => false : Arrows Example.kinkNeg) kinkEdge₀
        (circleGen ℤ Example.kinkNeg kinkEdge₀.source ((0 : Fin 1), 0)) =
      (circleGen ℤ Example.kinkNeg kinkEdge₀.target ((0 : Fin 1), 1) -
          circleGen ℤ Example.kinkNeg kinkEdge₀.target ((0 : Fin 1), 3)) *
        circleGen ℤ Example.kinkNeg kinkEdge₀.target ((0 : Fin 1), 0) := by
  have hs : kinkEdge₀.IsSplit := by decide +kernel
  have h1 := (turned_values (fun _ => false : Arrows Example.kinkNeg) kinkEdge₀.crossing).1 rfl
  have h := edgeMap_split (R := ℤ) (fun _ => false : Arrows Example.kinkNeg) kinkEdge₀ hs
    (circleGen ℤ Example.kinkNeg kinkEdge₀.target ((0 : Fin 1), 0))
  rw [collapseHom_circleGen kinkEdge₀ hs, h1.1, h1.2] at h
  exact h

/-- Value. The collapse of the negative kink sends its two circles to the one circle and kills
their difference. -/
theorem collapseHom_kinkNeg :
    collapseHom ℤ kinkEdge₀ kinkEdge₀_isSplit (circleGen ℤ Example.kinkNeg kinkEdge₀.target ((0 : Fin 1), 1)) =
        circleGen ℤ Example.kinkNeg kinkEdge₀.source ((0 : Fin 1), 0) ∧
      collapseHom ℤ kinkEdge₀ kinkEdge₀_isSplit (circleGen ℤ Example.kinkNeg kinkEdge₀.target ((0 : Fin 1), 1) -
          circleGen ℤ Example.kinkNeg kinkEdge₀.target ((0 : Fin 1), 3)) = 0 := by
  have hs : kinkEdge₀.IsSplit := by decide +kernel
  have hc : ∀ i : ZMod 4, Example.kinkNeg.dartCircle kinkEdge₀.source ((0 : Fin 1), i) =
      Example.kinkNeg.dartCircle kinkEdge₀.source ((0 : Fin 1), 0) := by decide +kernel
  rw [map_sub, collapseHom_circleGen kinkEdge₀ hs, collapseHom_circleGen kinkEdge₀ hs]
  unfold circleGen
  rw [hc 1, hc 3, sub_self]
  exact ⟨rfl, rfl⟩

/-- Value. On the negative kink the two new circles are different and have one class in the
quotient, which is sent to the one circle at the start. -/
theorem mergeQuotientEquiv_kinkNeg :
    newCircleDiff ℤ kinkEdge₀ ≠ 0 ∧
      ∀ i : ZMod 4, mergeQuotientEquiv ℤ kinkEdge₀ kinkEdge₀_isSplit
          (Submodule.Quotient.mk
            (Finsupp.single (Example.kinkNeg.dartCircle kinkEdge₀.target ((0 : Fin 1), i)) 1)) =
        Finsupp.single (Example.kinkNeg.dartCircle kinkEdge₀.source ((0 : Fin 1), 0)) 1 := by
  refine ⟨fun h => ?_, fun i => ?_⟩
  · exact absurd (Finsupp.single_left_injective (one_ne_zero (α := ℤ))
      (sub_eq_zero.1 h)) (by decide +kernel)
  · rw [(mergeQuotientEquiv_apply kinkEdge₀ kinkEdge₀_isSplit).1,
      show Example.kinkNeg.dartCircle kinkEdge₀.source ((0 : Fin 1), i) =
        Example.kinkNeg.dartCircle kinkEdge₀.source ((0 : Fin 1), 0) by revert i; decide +kernel]

/-- The first edge of the side of the square of the Hopf diagram that changes the crossing `c`
first. -/
def hopfFirst (c : Example.hopf.Crossing) : Edge Example.hopf := ⟨(fun _ => false, c), rfl⟩

/-- The edge that follows the first edge at the crossing `0`. -/
def hopfSecond₀ : Edge Example.hopf :=
  ⟨(Function.update (fun _ => false) (0 : Fin 2) true, (1 : Fin 2)), rfl⟩

/-- The edge that follows the first edge at the crossing `1`. -/
def hopfSecond₁ : Edge Example.hopf :=
  ⟨(Function.update (fun _ => false) (1 : Fin 2) true, (0 : Fin 2)), rfl⟩

/-- Value. Around the square of the Hopf diagram, a merge and then a split, the two composites
agree when the two arrows have the same label and differ by a sign otherwise. -/
theorem edgeMap_square_hopf (a : Arrows Example.hopf)
    (x : CircleExterior ℤ Example.hopf fun _ => false) :
    transferHom ℤ Example.hopf hopfSecond₁.target
        hopfSecond₀.target
        (edgeMap ℤ a hopfSecond₁
          (edgeMap ℤ a (hopfFirst (1 : Fin 2)) x)) =
      (if a (0 : Fin 2) = a (1 : Fin 2) then 1 else -1 : ℤ) •
        edgeMap ℤ a hopfSecond₀
          (edgeMap ℤ a (hopfFirst (0 : Fin 2)) x) := by
  set T := hopfSecond₀.target
  have hT : ∀ C : Example.hopf.Circle fun _ => false,
      circleTransfer Example.hopf hopfSecond₁.target T
          (circleTransfer Example.hopf (hopfFirst (1 : Fin 2)).target
            hopfSecond₁.target
            (circleTransfer Example.hopf (fun _ => false) (hopfFirst (1 : Fin 2)).target C)) =
        circleTransfer Example.hopf (hopfFirst (0 : Fin 2)).target T
          (circleTransfer Example.hopf (fun _ => false) (hopfFirst (0 : Fin 2)).target C) := by
    decide +kernel
  have hc : ∀ b : Arrows Example.hopf,
      circleTransfer Example.hopf hopfSecond₁.target T
          (Example.hopf.dartCircle _ (Arrows.turnedTail b (0 : Fin 2))) =
        (if b (0 : Fin 2) = b (1 : Fin 2) then
          Example.hopf.dartCircle T (Arrows.turnedTail b (1 : Fin 2))
        else Example.hopf.dartCircle T (Arrows.turnedHead b (1 : Fin 2))) ∧
      circleTransfer Example.hopf hopfSecond₁.target T
          (Example.hopf.dartCircle _ (Arrows.turnedHead b (0 : Fin 2))) =
        (if b (0 : Fin 2) = b (1 : Fin 2) then
          Example.hopf.dartCircle T (Arrows.turnedHead b (1 : Fin 2))
        else Example.hopf.dartCircle T (Arrows.turnedTail b (1 : Fin 2))) := by
    unfold Arrows.turnedTail Arrows.turnedHead Arrows.tail Arrows.head
    decide +kernel
  have hk : (¬ Edge.IsSplit (hopfFirst (1 : Fin 2)) ∧ ¬ Edge.IsSplit (hopfFirst (0 : Fin 2))) ∧
      Edge.IsSplit hopfSecond₁ ∧
      Edge.IsSplit hopfSecond₀ := by
    decide +kernel
  have hmerge : ∀ e : Edge Example.hopf, ¬ e.IsSplit → ∀ y,
      edgeMap ℤ a e y = transferHom ℤ Example.hopf e.source e.target y := fun e h y => by
    rw [edgeMap, if_neg (show ¬ e.IsSplit from h), AlgHom.toLinearMap_apply]
  have hsplit : ∀ e : Edge Example.hopf, e.IsSplit → ∀ y, edgeMap ℤ a e y =
      splitDifference ℤ a e * transferHom ℤ Example.hopf e.source e.target y := fun e h y => by
    rw [edgeMap, if_pos (show e.IsSplit from h)]
    rfl
  have hgen : ∀ (s t : Example.hopf.State) (d : Example.hopf.Dart),
      transferHom ℤ Example.hopf s t (circleGen ℤ Example.hopf s d) =
        ExteriorAlgebra.ι ℤ
          (Finsupp.single (circleTransfer Example.hopf s t (Example.hopf.dartCircle s d)) 1) :=
    fun s t d => by
      rw [circleGen, transferHom, ExteriorAlgebra.map_apply_ι, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single]
  have hcomp : transferHom ℤ Example.hopf hopfSecond₁.target T
      (transferHom ℤ Example.hopf (hopfFirst (1 : Fin 2)).target hopfSecond₁.target
        (transferHom ℤ Example.hopf (fun _ => false) (hopfFirst (1 : Fin 2)).target x)) =
      transferHom ℤ Example.hopf (hopfFirst (0 : Fin 2)).target T
        (transferHom ℤ Example.hopf (fun _ => false) (hopfFirst (0 : Fin 2)).target x) := by
    simp only [transferHom, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
      ← Finsupp.lmapDomain_comp]
    exact congrArg (fun g => ExteriorAlgebra.map (Finsupp.lmapDomain ℤ ℤ g) x) (funext hT)
  erw [hmerge _ hk.1.1, hmerge _ hk.1.2, hsplit _ hk.2.1, hsplit _ hk.2.2]
  rw [map_mul, splitDifference, map_sub, hgen, hgen, splitDifference]
  erw [hcomp, (hc a).1, (hc a).2]
  split_ifs
  · exact (one_zsmul _).symm
  · rw [neg_one_zsmul, ← neg_mul, neg_sub]
    rfl

/-- Property. Reversing the arrow at the crossing of an edge changes the sign of a split and
leaves a merge alone. -/
theorem edgeMap_reverse {R : Type} [CommRing R] {D : PD} (a : Arrows D) (e : Edge D) :
    let a' := Function.update a e.crossing (!a e.crossing)
    (e.IsSplit → edgeMap R a' e = -edgeMap R a e) ∧ (¬ e.IsSplit → edgeMap R a' e = edgeMap R a e) := by
  intro a'
  have ht : Arrows.turnedTail a' e.crossing = a.turnedHead e.crossing ∧
      Arrows.turnedHead a' e.crossing = a.turnedTail e.crossing := by
    simp only [a', Arrows.turnedTail, Arrows.turnedHead, Arrows.tail, Arrows.head,
      Function.update_self]
    cases a e.crossing <;> exact ⟨rfl, rfl⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [edgeMap, edgeMap, if_pos (show e.IsSplit from h), if_pos (show e.IsSplit from h),
      splitDifference, splitDifference, ht.1, ht.2]
    ext x
    simp [sub_mul]
  · rw [edgeMap, edgeMap, if_neg (show ¬ e.IsSplit from h), if_neg (show ¬ e.IsSplit from h)]

/-- Property. Modulo two the edge maps do not depend on the arrows. -/
theorem edgeMap_zmodTwo {D : PD} (a : Arrows D) (e : Edge D) :
    edgeMap (ZMod 2) (Function.update a e.crossing (!a e.crossing)) e = edgeMap (ZMod 2) a e := by
  by_cases h : e.IsSplit
  · rw [(edgeMap_reverse a e).1 h]
    refine LinearMap.ext fun x => neg_eq_iff_add_eq_zero.2 ?_
    rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]
  · exact (edgeMap_reverse a e).2 h

/-- Property. The difference of a split is killed by the merge that undoes the split, and the
edge map sends `1` to it; on an edge that merges, the turned arrow has both ends on one circle,
so the difference is zero. -/
theorem splitDifference_properties {R : Type} [CommRing R] {D : PD} (a : Arrows D) (e : Edge D) :
    (∀ h : e.IsSplit, collapseHom R e h (splitDifference R a e) = 0 ∧
      edgeMap R a e 1 = splitDifference R a e) ∧
      (¬ e.IsSplit → splitDifference R a e = 0) := by
  refine ⟨fun h => ⟨((collapseHom_surjective_and_ker a e h).2 _).2 ⟨1, ?_⟩, ?_⟩, fun h => ?_⟩
  · rw [mul_one]; rfl
  · simp [edgeMap, h]
  · rw [splitDifference, sub_eq_zero, circleGen, circleGen]
    rcases KhovanovB.LadybugFace.merge_or_split D.isPlanar e.source e.crossing e.2 with
      ⟨-, hq, -⟩ | ⟨heq, -, -⟩
    · have hz : ∀ i, D.dartCircle e.target (e.crossing, i) =
          D.dartCircle e.target (e.crossing, 0) := fun i =>
        (KhovanovB.LadybugFace.dartCircle_eq_or e.target e.crossing i).elim id
          (fun h' => h'.trans (Eq.symm hq))
      rw [show a.turnedTail e.crossing = (e.crossing, (a.turnedTail e.crossing).2) from rfl,
        show a.turnedHead e.crossing = (e.crossing, (a.turnedHead e.crossing).2) from rfl,
        hz, hz (a.turnedHead e.crossing).2]
    · exact absurd heq h

/-- Property. Reversing the arrow of a split changes the sign of its difference. -/
theorem splitDifference_reverse {R : Type} [CommRing R] {D : PD} (a : Arrows D) (e : Edge D) :
    splitDifference R (Function.update a e.crossing (!a e.crossing)) e =
      -splitDifference R a e := by
  simp only [splitDifference, Arrows.turnedTail, Arrows.turnedHead, Arrows.tail, Arrows.head,
    Function.update_self]
  cases a e.crossing <;> simp

/-- Value. On the negative kink the arrow with tail on the strand through the dart `0` gives the
circle through the dart `0` minus that through the dart `2`: here the turn keeps each end next to
its own strand. -/
theorem splitDifference_kinkNeg_darts :
    splitDifference ℤ (fun _ => false : Arrows Example.kinkNeg) kinkEdge₀ =
      circleGen ℤ Example.kinkNeg kinkEdge₀.target ((0 : Fin 1), 0) -
        circleGen ℤ Example.kinkNeg kinkEdge₀.target ((0 : Fin 1), 2) := by
  have h1 : Example.kinkNeg.dartCircle kinkEdge₀.target ((0 : Fin 1), 1) =
      Example.kinkNeg.dartCircle kinkEdge₀.target ((0 : Fin 1), 0) := by decide +kernel
  have h3 : Example.kinkNeg.dartCircle kinkEdge₀.target ((0 : Fin 1), 3) =
      Example.kinkNeg.dartCircle kinkEdge₀.target ((0 : Fin 1), 2) := by decide +kernel
  rw [splitDifference, circleGen, circleGen]
  simp only [circleGen]
  rw [← h1, ← h3]
  rfl

/-- Value. A counterclockwise turn, and not a clockwise one: on the second edge of the Hopf
diagram, whose crossing has its over strand through the darts `1` and `3`, the arrow with tail on
the strand through the dart `0` gives the circle through the dart `2` minus that through the dart
`0`. -/
theorem splitDifference_hopf :
    splitDifference ℤ (fun _ => false : Arrows Example.hopf) hopfSecond₀ =
      circleGen ℤ Example.hopf hopfSecond₀.target ((1 : Fin 2), 2) -
        circleGen ℤ Example.hopf hopfSecond₀.target ((1 : Fin 2), 0) := by
  have h1 : Example.hopf.dartCircle hopfSecond₀.target ((1 : Fin 2), 1) =
      Example.hopf.dartCircle hopfSecond₀.target ((1 : Fin 2), 2) := by decide +kernel
  have h3 : Example.hopf.dartCircle hopfSecond₀.target ((1 : Fin 2), 3) =
      Example.hopf.dartCircle hopfSecond₀.target ((1 : Fin 2), 0) := by decide +kernel
  rw [splitDifference, circleGen, circleGen]
  simp only [circleGen]
  rw [← h1, ← h3]
  rfl

end EdgeMapSanity

end OddKhovanov
